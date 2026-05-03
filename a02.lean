/-- Q1:
Did you know that you can match on Strings too? Modify the function below so the
wildcard case prints out the input string length
-/
def count : String → String
  | "" => "Empty string"
  -- The `_` prefix prevents the compiler from complaining about unused
  -- variables.
  | _x => "The length is " ++ toString _x.length

#eval count "hello"

/-- Q2:
Define a recursive function to evaluate the Collatz conjecture. i.e. it repeats

`f x = x / 2` if `x` is even
`f x = (3 x + 1) / 2` if `x` is even

Until `x` reaches 1.
-/
partial def collatz (x : Nat) : Nat :=
  if x == 1 then
    1
  else
    if x % 2 == 0
      then collatz (x / 2)
      else collatz $ (3 * x + 1) / 2

#eval collatz 500102223450987234509873452345

/-- Q3:
Create a function that generates a variable-sized Christmas tree. Below is an
example of tree size being 3.
```
  *
 ***
*****
  *
  *
```
-/

def christmasTree (n : Nat) : String :=
    String.intercalate "\n" (treetop n) ++ trunk n
  where
    treetop (max : Nat) : List String := List.map (λ n => treetopAt max n) $ List.range max

    treetopAt : Nat -> Nat → String
    | max, n => repeated (max - n - 1) " " ++ repeated (2 * n + 1) "*"

    repeated (n : Nat) (str : String) :=
      match n with
      | 0 => ""
      | m + 1 => str ++ repeated m str

    trunk (max : Nat) : String := "\n" ++
      repeated (max - 1) " " ++ "*" ++ "\n" ++
      repeated (max - 1) " " ++ "*"

#eval christmasTree 3

structure Point3 where
  x : Nat
  y : Nat
  z : Nat

/-- Q4:
Define a function that sorts the elements of a `Point3`.
-/
def Point3.sort (p : Point3) : Point3 :=
  let { x, y, z } := p
  let sorted : Vector Nat 3 := ⟨List.toArray $ List.mergeSort [x, y, z], by simp⟩

  let x' := sorted[0];
  let y' := sorted[1];
  let z' := sorted[2];

  ⟨x', y', z'⟩

inductive Tree where
  | leaf (x : Nat)
  | branch (x : Nat) (left right : Tree)

/-- Q5:
Define an infix traversal function of `Tree`
Hint: Use `++` to concatenate two lists.
-/
def Tree.infixTraverse : Tree → List Nat
| .leaf x => [x]
| .branch x left right => infixTraverse left ++ [x] ++ infixTraverse right

-- Should output [2, 5, 0]
#eval (Tree.branch 5 (.leaf 2) (.leaf 0)).infixTraverse

/-- Q6: Represents the result of a computation -/
inductive Result where
  | ok (x : Nat)
  | error (message : String)

/-- Q6.1:
Define a function which has the following behaviour: Given a `Result.ok x`, it
returns `x`. Given a `Result.error message`, it returns `0`.
-/
def Result.unwrapD : Result → Nat
| .ok x => x
| .error _ => 0

/-- Q6.2:
Define the same function but use the recursor `Result.casesOn` instead.
-/
def Result.unwrapD' : Result → Nat := λ value ↦ Result.casesOn value
  (λ x ↦ x)
  (λ _ ↦ 0)
