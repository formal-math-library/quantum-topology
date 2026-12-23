/-
Normal forms of the 2-morphisms to the empty word in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.CalcU
import Canon.Lemmas.KacMoody.Brundan.CyclicDot
import Canon.Lemmas.KacMoody.Brundan.DownCrossing

/-!
# Normal forms of the 2-morphisms to the empty word

Fix a 2-category presented with the generators of the 2-category of Khovanov and Lauda and a
base weight `a`. The 2-morphisms from a word to the empty word are the entries of the families
`rep p (seed a)`, where `KacMoody.Spanning.seed a` is the family whose only nonzero entry is
the identity of the empty word. This file defines the families in normal form.

* `KacMoody.Spanning.Eword x`, `KacMoody.Spanning.Fword b`: the words `E_x` and `F_b` of a
  sequence of colours.
* `KacMoody.Spanning.PosOp a ul x y T`: `T` is the operator of a combination of diagrams of dots
  and crossings from `E_x` to `E_y`, standing behind the word `ul.reverse`.
* `KacMoody.Spanning.capsOp a br`: the operator of the nested caps `ε'` from
  `F_b E_(b.reverse)` to the empty word, where `br = b.reverse`.
* `KacMoody.Spanning.farBub a`: the operators of the bubbles at the empty word.
* `KacMoody.Spanning.NF a w f`: the family `f` is a normal form at the word `w`: a combination
  of sideways crossings `σ` and caps `ε` with dots at pairs `E_i F_j` of adjacent letters,
  followed, at a word `F_b E_x`, by dots and crossings on `E_x`, the nested caps `ε'`, and
  bubbles at the empty word.
* `KacMoody.Spanning.BubbleSlide`, `KacMoody.Spanning.UnitBase`, `KacMoody.Spanning.Star`: the
  statements of the bubble slide through one strand, of the left partial trace, and of the
  spanning of the 2-morphisms from `F_b E_x` to the empty word by the normal forms.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The word `E_x = E_{x₁} ⋯ E_{xₙ}` of a sequence of colours. -/
def Eword (x : List I) : List (Letter I) :=
  x.map fun i => (1, i)

/-- The word `F_b = F_{b₁} ⋯ F_{bₙ}` of a sequence of colours. -/
def Fword (b : List I) : List (Letter I) :=
  b.map fun i => (-1, i)

/-- The word `E_x` of the empty sequence is empty. -/
@[simp]
theorem Eword_nil : Eword ([] : List I) = [] :=
  rfl

/-- The word `E_x` of a sequence that begins with the colour `i` begins with the letter `E_i`. -/
@[simp]
theorem Eword_cons (i : I) (x : List I) : Eword (i :: x) = (1, i) :: Eword x :=
  rfl

/-- The word `E_x` of a concatenation is the concatenation of the words. -/
@[simp]
theorem Eword_append (x y : List I) : Eword (x ++ y) = Eword x ++ Eword y :=
  List.map_append

/-- The word `F_b` of the empty sequence is empty. -/
@[simp]
theorem Fword_nil : Fword ([] : List I) = [] :=
  rfl

/-- The word `F_b` of a sequence that begins with the colour `i` begins with the letter `F_i`. -/
@[simp]
theorem Fword_cons (i : I) (b : List I) : Fword (i :: b) = (-1, i) :: Fword b :=
  rfl

/-- The word `F_b` of a concatenation is the concatenation of the words. -/
@[simp]
theorem Fword_append (b b' : List I) : Fword (b ++ b') = Fword b ++ Fword b' :=
  List.map_append

/-- The word `F_b` of a reversed sequence is the reversed word. -/
theorem Fword_reverse (b : List I) : Fword b.reverse = (Fword b).reverse :=
  List.map_reverse

variable (k α R) in
/-- The family whose only nonzero entry is the identity of the empty word. The 2-morphism of
a diagram `p` from a word `w` to the empty word is the entry at `w` of `rep p (seed a)`. -/
noncomputable def seed (a : X) : UFam k α R a :=
  P a [] [] (idFam k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a)

/-- `PosOp a ul x y T`: the operator `T` is a combination of composites of dots and crossings
going from the word `E_x` to the word `E_y`, behind the word `ul.reverse`. -/
inductive PosOp (a : X) (ul : List (Letter I)) :
    List I → List I → Module.End k (UFam k α R a) → Prop
  /-- The identity of `E_x`, as the projection onto the entries at `ul.reverse ++ E_x`. -/
  | id (x : List I) : PosOp a ul x x (P a ul (Eword x))
  /-- A dot on a strand of the source word, followed by a positive operator. -/
  | dot (x₁ : List I) (i : I) (x₂ y : List I) (T : Module.End k (UFam k α R a)) :
      PosOp a ul (x₁ ++ i :: x₂) y T →
        PosOp a ul (x₁ ++ i :: x₂) y (Zdot a ((Eword x₁).reverse ++ ul) i (Eword x₂) * T)
  /-- A crossing of two strands of the source word, followed by a positive operator. -/
  | cross (x₁ : List I) (i j : I) (x₂ y : List I) (T : Module.End k (UFam k α R a)) :
      PosOp a ul (x₁ ++ j :: i :: x₂) y T →
        PosOp a ul (x₁ ++ i :: j :: x₂) y
          (Zcross a ((Eword x₁).reverse ++ ul) i j (Eword x₂) * T)
  /-- A sum of positive operators. -/
  | add (x y : List I) (T T' : Module.End k (UFam k α R a)) :
      PosOp a ul x y T → PosOp a ul x y T' → PosOp a ul x y (T + T')
  /-- A multiple of a positive operator. -/
  | smul (x y : List I) (r : k) (T : Module.End k (UFam k α R a)) :
      PosOp a ul x y T → PosOp a ul x y (r • T)
  /-- The zero operator. -/
  | zero (x y : List I) : PosOp a ul x y 0

/-- The operator of the nested caps `ε'` from `F_b E_(b.reverse)` to the empty word, indexed by
`br = b.reverse`: the innermost cap, on the last letter of `F_b` and the first letter of
`E_(b.reverse)`, comes first. -/
noncomputable def capsOp (a : X) : List I → Module.End k (UFam k α R a)
  | [] => 1
  | j :: br => Zlcounit a (Fword br) j (Eword br) * capsOp a br

/-- The operator of the nested caps of the empty sequence is the identity. -/
@[simp]
theorem capsOp_nil (a : X) : (capsOp a [] : Module.End k (UFam k α R a)) = 1 :=
  rfl

/-- The operator of the nested caps of `j :: br`: the caps of `br` come first, then the cap on the
two letters of colour `j`. -/
theorem capsOp_cons (a : X) (j : I) (br : List I) :
    (capsOp a (j :: br) : Module.End k (UFam k α R a)) =
      Zlcounit a (Fword br) j (Eword br) * capsOp a br :=
  rfl

variable (k α R) in
/-- The operators of the bubbles, clockwise and counterclockwise, of all colours and with any
number of dots, at the empty word. -/
def farBub (a : X) : Set (Module.End k (UFam k α R a)) :=
  {B | ∃ (i : I) (m : ℕ), B = ZbubCW a [] i m [] ∨ B = ZbubCCW a [] i m []}

/-- `NF a w f`: the family `f` is in normal form at the word `w`. The normal forms at a word
`F_b E_x` are the combinations of the families `T (capsOp a b.reverse (B (seed a)))` with `T`
a positive operator from `E_x` to `E_(b.reverse)` behind `F_b` and `B` a polynomial in the
bubbles at the empty word; a normal form at a word with the letters `F_j E_i` in place of two
adjacent letters `E_i F_j` gives one by the sideways crossing `σ_ij`, and a normal form at the
word without two adjacent letters `E_i F_i` gives one by the cap `ε_i` with any number of
dots. -/
inductive NF (a : X) : List (Letter I) → UFam k α R a → Prop
  /-- The normal forms at a word `F_b E_x`, with `br = b.reverse`. -/
  | base (br x : List I) (T B : Module.End k (UFam k α R a)) :
      PosOp a (Fword br) x br T → B ∈ Algebra.adjoin k (farBub k α R a) →
        NF a ((Fword br).reverse ++ Eword x) (T (capsOp a br (B (seed k α R a))))
  /-- A sideways crossing `σ_ij` at two adjacent letters `E_i F_j`. -/
  | sigma (ur : List (Letter I)) (i j : I) (v : List (Letter I)) (f : UFam k α R a) :
      NF a (ur.reverse ++ (-1, j) :: (1, i) :: v) f →
        NF a (ur.reverse ++ (1, i) :: (-1, j) :: v) (Zsigma a ur i j v f)
  /-- A cap `ε_i` with `t` dots at two adjacent letters `E_i F_i`. -/
  | cap (ur : List (Letter I)) (i : I) (v : List (Letter I)) (t : ℕ) (f : UFam k α R a) :
      NF a (ur.reverse ++ v) f →
        NF a (ur.reverse ++ (1, i) :: (-1, i) :: v)
          ((Zdot a ur i ((-1, i) :: v) ^ t) (Zcounit a ur i v f))
  /-- A sum of normal forms. -/
  | add (w : List (Letter I)) (f g : UFam k α R a) : NF a w f → NF a w g → NF a w (f + g)
  /-- A multiple of a normal form. -/
  | smul (w : List (Letter I)) (r : k) (f : UFam k α R a) : NF a w f → NF a w (r • f)
  /-- The zero family. -/
  | zero (w : List (Letter I)) : NF a w 0

/-- The operator of the dot on the letter `l` between the words `ur.reverse` and `v`. -/
noncomputable def ZdotL (a : X) (ur : List (Letter I)) (l : Letter I) (v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  if l.1 = 1 then Zdot a ur l.2 v else ZdotF a ur l.2 v

variable (k α R) in
/-- The operators of the bubbles of colour `i`, clockwise and counterclockwise, with any number
of dots, in the region between the words `ur.reverse` and `v`. -/
def bubAt (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    Set (Module.End k (UFam k α R a)) :=
  {B | ∃ m : ℕ, B = ZbubCW a ur i m v ∨ B = ZbubCCW a ur i m v}

variable (k α R) in
/-- The single-strand bubble slide: every bubble of colour `i` on the left of a letter `l` is,
on the entries at its word, a polynomial in the dot on `l` and the bubbles of colour `i` on the
right of `l`. -/
def BubbleSlide (a : X) : Prop :=
  ∀ (ur : List (Letter I)) (i : I) (l : Letter I) (v : List (Letter I)),
    ∀ B ∈ bubAt k α R a ur i (l :: v),
      ∃ D ∈ Algebra.adjoin k (insert (ZdotL a ur l v) (bubAt k α R a (l :: ur) i v)),
        ∀ f : UFam k α R a, B f = D (P a ur (l :: v) f)

variable (k α R) in
/-- The left partial trace: if the normal forms at the word `F_b E_x` are stable under the
bubbles of colour `i` between `F_b` and `E_x`, then a unit `η_i` between `F_b` and `E_x` followed
by a normal form at `F_b F_i E_i E_x` is a normal form at `F_b E_x`. -/
def UnitBase (a : X) : Prop :=
  ∀ (br x : List I) (i : I) (T B : Module.End k (UFam k α R a)),
    (∀ (m : ℕ) (f : UFam k α R a), NF a ((Fword br).reverse ++ Eword x) f →
      NF a ((Fword br).reverse ++ Eword x) (ZbubCW a (Fword br) i m (Eword x) f) ∧
      NF a ((Fword br).reverse ++ Eword x) (ZbubCCW a (Fword br) i m (Eword x) f)) →
    PosOp a (Fword (i :: br)) (i :: x) (i :: br) T → B ∈ Algebra.adjoin k (farBub k α R a) →
      NF a ((Fword br).reverse ++ Eword x)
        (Zunit a (Fword br) i (Eword x) (T (capsOp a (i :: br) (B (seed k α R a)))))

variable (k α R) in
/-- The spanning statement: every 2-morphism from a word `F_b E_x` to the empty word is a
combination of the families `T (capsOp a b.reverse (B (seed a)))`, with `T` a positive operator
from `E_x` to `E_(b.reverse)` behind `F_b` and `B` a polynomial in the bubbles at the empty
word. -/
def Star (a : X) : Prop :=
  ∀ (br x : List I) (p : PreCell k (Letter I) (Gen I X (LeftGen I X))),
    p ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a
      ((Fword br).reverse ++ Eword x) [] →
    ∃ (n : ℕ) (T B : Fin n → Module.End k (UFam k α R a)),
      (∀ j, PosOp a (Fword br) x br (T j)) ∧
      (∀ j, B j ∈ Algebra.adjoin k (farBub k α R a)) ∧
      P a [] ((Fword br).reverse ++ Eword x)
        (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a p
          (seed k α R a)) = ∑ j, T j (capsOp a br (B j (seed k α R a)))

end Spanning

end KacMoody
