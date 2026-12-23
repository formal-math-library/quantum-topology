/-
Six-term relations are kernels of alternating sums.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Six-term relations

The four-dimensional simplices of a Kan complex whose boundary is constant carry a six-term
relation: six of them are related if they are the faces of a five-dimensional simplex.  Such a
relation can be completed when five terms are given, it holds for a pair of equal neighbours among
base points, and it satisfies a law for the seven faces of a six-dimensional simplex.  We show that
these three properties make the relation the kernel of an alternating sum with values in an
abelian group.  The commutativity is an instance of the Eckmann-Hilton argument.
-/

namespace Hurewicz

universe u

/-- A **six-term relation** on a pointed set: six elements are related if they are the faces of a
five-dimensional simplex.  In `rows` the element `w i j` is the common face of the faces `i` and
`j` of a six-dimensional simplex. -/
structure SixTermRelation (P : Type u) where
  /-- The base point. -/
  base : P
  /-- The relation. -/
  rel : (Fin 6 → P) → Prop
  /-- Five terms can be completed. -/
  fill (k : Fin 6) (x : Fin 6 → P) : ∃ y, rel (Function.update x k y)
  /-- If six of the seven faces of a six-dimensional simplex are related, so is the last. -/
  rows (w : Fin 7 → Fin 7 → P) (hw : ∀ i j, w i j = w j i) (k : Fin 7)
    (h : ∀ j, j ≠ k → rel fun i => w j (j.succAbove i)) : rel fun i => w k (k.succAbove i)
  /-- Two equal neighbours among base points are related. -/
  adjacent (k : Fin 5) (x : P) :
    rel fun i => if i = k.castSucc ∨ i = k.succ then x else base

namespace SixTermRelation

variable {P : Type u} (R : SixTermRelation P)

/-- The relation with its six arguments written out. -/
def six (a b c d e f : P) : Prop :=
  R.rel ![a, b, c, d, e, f]

/-- The seven faces of a six-dimensional simplex, written out. -/
theorem six_rows (a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25 a26 a34 a35 a36 a45 a46
    a56 : P) (k : Fin 7)
    (h : ∀ j, j ≠ k → R.rel ((![![a01, a02, a03, a04, a05, a06], ![a01, a12, a13, a14, a15, a16],
      ![a02, a12, a23, a24, a25, a26], ![a03, a13, a23, a34, a35, a36],
      ![a04, a14, a24, a34, a45, a46], ![a05, a15, a25, a35, a45, a56],
      ![a06, a16, a26, a36, a46, a56]] : Fin 7 → Fin 6 → P) j)) :
    R.rel ((![![a01, a02, a03, a04, a05, a06], ![a01, a12, a13, a14, a15, a16],
      ![a02, a12, a23, a24, a25, a26], ![a03, a13, a23, a34, a35, a36],
      ![a04, a14, a24, a34, a45, a46], ![a05, a15, a25, a35, a45, a56],
      ![a06, a16, a26, a36, a46, a56]] : Fin 7 → Fin 6 → P) k) := by
  set w : Fin 7 → Fin 7 → P := ![![a01, a01, a02, a03, a04, a05, a06],
    ![a01, a01, a12, a13, a14, a15, a16], ![a02, a12, a01, a23, a24, a25, a26],
    ![a03, a13, a23, a01, a34, a35, a36], ![a04, a14, a24, a34, a01, a45, a46],
    ![a05, a15, a25, a35, a45, a01, a56], ![a06, a16, a26, a36, a46, a56, a01]] with hw
  have key : ∀ j : Fin 7, (fun i => w j (j.succAbove i)) =
      (![![a01, a02, a03, a04, a05, a06], ![a01, a12, a13, a14, a15, a16],
      ![a02, a12, a23, a24, a25, a26], ![a03, a13, a23, a34, a35, a36],
      ![a04, a14, a24, a34, a45, a46], ![a05, a15, a25, a35, a45, a56],
      ![a06, a16, a26, a36, a46, a56]] : Fin 7 → Fin 6 → P) j := by
    intro j
    funext i
    fin_cases j <;> fin_cases i <;> rfl
  have hs : ∀ i j, w i j = w j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← key]
  exact R.rows w hs k fun j hj => (key j).symm ▸ h j hj

variable {R}
variable {a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25 a26 a34 a35 a36 a45 a46 a56 : P}

/-- The face 0 of a six-dimensional simplex. -/
theorem six_row0 (h1 : R.six a01 a12 a13 a14 a15 a16) (h2 : R.six a02 a12 a23 a24 a25 a26)
    (h3 : R.six a03 a13 a23 a34 a35 a36) (h4 : R.six a04 a14 a24 a34 a45 a46)
    (h5 : R.six a05 a15 a25 a35 a45 a56) (h6 : R.six a06 a16 a26 a36 a46 a56) :
    R.six a01 a02 a03 a04 a05 a06 := by
  refine R.six_rows a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25
    a26 a34 a35 a36 a45 a46 a56 0 fun j hj => ?_
  fin_cases j
  · exact absurd rfl hj
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- The face 1 of a six-dimensional simplex. -/
theorem six_row1 (h0 : R.six a01 a02 a03 a04 a05 a06) (h2 : R.six a02 a12 a23 a24 a25 a26)
    (h3 : R.six a03 a13 a23 a34 a35 a36) (h4 : R.six a04 a14 a24 a34 a45 a46)
    (h5 : R.six a05 a15 a25 a35 a45 a56) (h6 : R.six a06 a16 a26 a36 a46 a56) :
    R.six a01 a12 a13 a14 a15 a16 := by
  refine R.six_rows a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25
    a26 a34 a35 a36 a45 a46 a56 1 fun j hj => ?_
  fin_cases j
  · exact h0
  · exact absurd rfl hj
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- The face 2 of a six-dimensional simplex. -/
theorem six_row2 (h0 : R.six a01 a02 a03 a04 a05 a06) (h1 : R.six a01 a12 a13 a14 a15 a16)
    (h3 : R.six a03 a13 a23 a34 a35 a36) (h4 : R.six a04 a14 a24 a34 a45 a46)
    (h5 : R.six a05 a15 a25 a35 a45 a56) (h6 : R.six a06 a16 a26 a36 a46 a56) :
    R.six a02 a12 a23 a24 a25 a26 := by
  refine R.six_rows a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25
    a26 a34 a35 a36 a45 a46 a56 2 fun j hj => ?_
  fin_cases j
  · exact h0
  · exact h1
  · exact absurd rfl hj
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- The face 3 of a six-dimensional simplex. -/
theorem six_row3 (h0 : R.six a01 a02 a03 a04 a05 a06) (h1 : R.six a01 a12 a13 a14 a15 a16)
    (h2 : R.six a02 a12 a23 a24 a25 a26) (h4 : R.six a04 a14 a24 a34 a45 a46)
    (h5 : R.six a05 a15 a25 a35 a45 a56) (h6 : R.six a06 a16 a26 a36 a46 a56) :
    R.six a03 a13 a23 a34 a35 a36 := by
  refine R.six_rows a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25
    a26 a34 a35 a36 a45 a46 a56 3 fun j hj => ?_
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact absurd rfl hj
  · exact h4
  · exact h5
  · exact h6

/-- The face 4 of a six-dimensional simplex. -/
theorem six_row4 (h0 : R.six a01 a02 a03 a04 a05 a06) (h1 : R.six a01 a12 a13 a14 a15 a16)
    (h2 : R.six a02 a12 a23 a24 a25 a26) (h3 : R.six a03 a13 a23 a34 a35 a36)
    (h5 : R.six a05 a15 a25 a35 a45 a56) (h6 : R.six a06 a16 a26 a36 a46 a56) :
    R.six a04 a14 a24 a34 a45 a46 := by
  refine R.six_rows a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25
    a26 a34 a35 a36 a45 a46 a56 4 fun j hj => ?_
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact absurd rfl hj
  · exact h5
  · exact h6

/-- The face 5 of a six-dimensional simplex. -/
theorem six_row5 (h0 : R.six a01 a02 a03 a04 a05 a06) (h1 : R.six a01 a12 a13 a14 a15 a16)
    (h2 : R.six a02 a12 a23 a24 a25 a26) (h3 : R.six a03 a13 a23 a34 a35 a36)
    (h4 : R.six a04 a14 a24 a34 a45 a46) (h6 : R.six a06 a16 a26 a36 a46 a56) :
    R.six a05 a15 a25 a35 a45 a56 := by
  refine R.six_rows a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25
    a26 a34 a35 a36 a45 a46 a56 5 fun j hj => ?_
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact absurd rfl hj
  · exact h6

/-- The face 6 of a six-dimensional simplex. -/
theorem six_row6 (h0 : R.six a01 a02 a03 a04 a05 a06) (h1 : R.six a01 a12 a13 a14 a15 a16)
    (h2 : R.six a02 a12 a23 a24 a25 a26) (h3 : R.six a03 a13 a23 a34 a35 a36)
    (h4 : R.six a04 a14 a24 a34 a45 a46) (h5 : R.six a05 a15 a25 a35 a45 a56) :
    R.six a06 a16 a26 a36 a46 a56 := by
  refine R.six_rows a01 a02 a03 a04 a05 a06 a12 a13 a14 a15 a16 a23 a24 a25
    a26 a34 a35 a36 a45 a46 a56 6 fun j hj => ?_
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact absurd rfl hj

variable (R)

/-- Equal neighbours at the places 0 and 1. -/
theorem six_adjacent0 (x : P) : R.six x x R.base R.base R.base R.base := by
  have h := R.adjacent 0 x
  rwa [show (fun i : Fin 6 => if i = (0 : Fin 5).castSucc ∨ i = (0 : Fin 5).succ then x else R.base)
    = ![x, x, R.base, R.base, R.base, R.base] by funext i; fin_cases i <;> rfl] at h

/-- The base points are related. -/
theorem six_base : R.six R.base R.base R.base R.base R.base R.base :=
  R.six_adjacent0 R.base

/-- Equal neighbours at the places 1 and 2. -/
theorem six_adjacent1 (x : P) : R.six R.base x x R.base R.base R.base := by
  have h := R.adjacent 1 x
  rwa [show (fun i : Fin 6 => if i = (1 : Fin 5).castSucc ∨ i = (1 : Fin 5).succ then x else R.base)
    = ![R.base, x, x, R.base, R.base, R.base] by funext i; fin_cases i <;> rfl] at h

/-- Equal neighbours at the places 2 and 3. -/
theorem six_adjacent2 (x : P) : R.six R.base R.base x x R.base R.base := by
  have h := R.adjacent 2 x
  rwa [show (fun i : Fin 6 => if i = (2 : Fin 5).castSucc ∨ i = (2 : Fin 5).succ then x else R.base)
    = ![R.base, R.base, x, x, R.base, R.base] by funext i; fin_cases i <;> rfl] at h

/-- Equal neighbours at the places 3 and 4. -/
theorem six_adjacent3 (x : P) : R.six R.base R.base R.base x x R.base := by
  have h := R.adjacent 3 x
  rwa [show (fun i : Fin 6 => if i = (3 : Fin 5).castSucc ∨ i = (3 : Fin 5).succ then x else R.base)
    = ![R.base, R.base, R.base, x, x, R.base] by funext i; fin_cases i <;> rfl] at h

/-- Equal neighbours at the places 4 and 5. -/
theorem six_adjacent4 (x : P) : R.six R.base R.base R.base R.base x x := by
  have h := R.adjacent 4 x
  rwa [show (fun i : Fin 6 => if i = (4 : Fin 5).castSucc ∨ i = (4 : Fin 5).succ then x else R.base)
    = ![R.base, R.base, R.base, R.base, x, x] by funext i; fin_cases i <;> rfl] at h

/-- The relation, with its arguments written out. -/
theorem rel_iff_six (x : Fin 6 → P) : R.rel x ↔ R.six (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [h]
  exact Iff.rfl

/-- Two elements are **equivalent** if they are related as the last two of six terms. -/
def Equiv (x y : P) : Prop :=
  R.six R.base R.base R.base R.base x y

variable {R} {x y z x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅ : P}

/-- The equivalence can be read at the first two places. -/
theorem equiv_iff : R.Equiv x y ↔ R.six x y R.base R.base R.base R.base :=
  ⟨fun h => six_row6 (R.six_adjacent4 x) h R.six_base R.six_base R.six_base (R.six_adjacent0 x),
    fun h => six_row1 (R.six_adjacent4 x) R.six_base R.six_base R.six_base (R.six_adjacent0 x) h⟩

/-- The equivalence is reflexive. -/
theorem Equiv.refl (x : P) : R.Equiv x x :=
  R.six_adjacent4 x

/-- The equivalence is symmetric. -/
theorem Equiv.symm (h : R.Equiv x y) : R.Equiv y x :=
  six_row0 (R.six_adjacent4 y) R.six_base R.six_base R.six_base (R.six_adjacent0 y)
    (equiv_iff.1 h)

/-- Equivalent elements can be exchanged in the relation. -/
theorem six_congr (h₀ : R.Equiv x₀ y₀) (h₁ : R.Equiv x₁ y₁) (h₂ : R.Equiv x₂ y₂)
    (h₃ : R.Equiv x₃ y₃) (h₄ : R.Equiv x₄ y₄) (h₅ : R.Equiv x₅ y₅)
    (h : R.six x₀ x₁ x₂ x₃ x₄ x₅) : R.six y₀ y₁ y₂ y₃ y₄ y₅ :=
  six_row1 (six_row6 h₀ h₁ h₂ h₃ h₄ h) (R.six_adjacent0 y₁) (R.six_adjacent0 y₂)
    (R.six_adjacent0 y₃) (R.six_adjacent0 y₄) (equiv_iff.1 h₅)

/-- The equivalence is transitive. -/
theorem Equiv.trans (h : R.Equiv x y) (h' : R.Equiv y z) : R.Equiv x z :=
  six_congr (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) h' h

variable (R) in
/-- The set of equivalence classes of a six-term relation. -/
def setoid : Setoid P where
  r := R.Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- A representative of the class of an element is equivalent to the element. -/
theorem equiv_out (x : P) : R.Equiv (Quotient.mk R.setoid x).out x :=
  Quotient.exact (s := R.setoid) (Quotient.out_eq _)

variable (R) in
/-- The relation on the set of equivalence classes. -/
def quotient : SixTermRelation (Quotient R.setoid) where
  base := Quotient.mk _ R.base
  rel x := R.rel fun i => (x i).out
  fill k x := by
    obtain ⟨y, hy⟩ := R.fill k fun i => (x i).out
    refine ⟨Quotient.mk _ y, ?_⟩
    rw [rel_iff_six] at hy ⊢
    have h : ∀ i, R.Equiv (Function.update (fun i => (x i).out) k y i)
        (Function.update x k (Quotient.mk _ y) i).out := by
      intro i
      by_cases hi : i = k
      · subst hi
        simpa using (equiv_out y).symm
      · simpa [hi] using Equiv.refl _
    exact six_congr (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) hy
  rows w hw k h := R.rows (fun i j => (w i j).out) (fun i j => by rw [hw]) k h
  adjacent k x := by
    have hx := R.adjacent k x.out
    rw [rel_iff_six] at hx ⊢
    have h : ∀ i : Fin 6, R.Equiv (if i = k.castSucc ∨ i = k.succ then x.out else R.base)
        (if i = k.castSucc ∨ i = k.succ then x else Quotient.mk _ R.base).out := by
      intro i
      split_ifs
      · exact .refl _
      · exact (equiv_out _).symm
    exact six_congr (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) hx

/-- The relation on the classes, in terms of elements. -/
theorem quotient_rel (x : Fin 6 → P) :
    R.quotient.rel (fun i => Quotient.mk _ (x i)) ↔ R.rel x := by
  change R.rel (fun i => (Quotient.mk R.setoid (x i)).out) ↔ _
  rw [rel_iff_six, rel_iff_six]
  have h : ∀ i, R.Equiv (Quotient.mk R.setoid (x i)).out (x i) := fun i => equiv_out _
  exact ⟨six_congr (h 0) (h 1) (h 2) (h 3) (h 4) (h 5),
    six_congr (h 0).symm (h 1).symm (h 2).symm (h 3).symm (h 4).symm (h 5).symm⟩

variable (R) in
/-- A six-term relation is **separated** if equivalent elements are equal. -/
def IsSeparated : Prop :=
  ∀ x y, R.Equiv x y → x = y

/-- The relation on the set of classes is separated. -/
theorem isSeparated_quotient : R.quotient.IsSeparated := by
  intro x y h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  refine Quotient.sound (s := R.setoid) ?_
  refine (quotient_rel ![R.base, R.base, R.base, R.base, x, y]).1 ?_
  have e : (fun i => Quotient.mk R.setoid (![R.base, R.base, R.base, R.base, x, y] i)) =
      ![R.quotient.base, R.quotient.base, R.quotient.base, R.quotient.base,
        Quotient.mk R.setoid x, Quotient.mk R.setoid y] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h

section Separated

/-- In a separated relation the term at the place 1 is determined by the others. -/
theorem IsSeparated.eq1 (hR : R.IsSeparated) (h : R.six x₀ x x₂ x₃ x₄ x₅)
    (h' : R.six x₀ y x₂ x₃ x₄ x₅) : x = y :=
  hR _ _ (six_row1 (R.six_adjacent4 _) (R.six_adjacent4 _) (R.six_adjacent4 _)
    (R.six_adjacent4 _) h h')

/-- In a separated relation the term at the place 2 is determined by the others. -/
theorem IsSeparated.eq2 (hR : R.IsSeparated) (h : R.six x₀ x₁ x x₃ x₄ x₅)
    (h' : R.six x₀ x₁ y x₃ x₄ x₅) : x = y :=
  hR _ _ (six_row2 (R.six_adjacent4 _) (R.six_adjacent4 _) (R.six_adjacent4 _)
    (R.six_adjacent4 _) h h')

/-- In a separated relation the term at the place 3 is determined by the others. -/
theorem IsSeparated.eq3 (hR : R.IsSeparated) (h : R.six x₀ x₁ x₂ x x₄ x₅)
    (h' : R.six x₀ x₁ x₂ y x₄ x₅) : x = y :=
  hR _ _ (six_row3 (R.six_adjacent4 _) (R.six_adjacent4 _) (R.six_adjacent4 _)
    (R.six_adjacent4 _) h h')

/-- In a separated relation the term at the place 4 is determined by the others. -/
theorem IsSeparated.eq4 (hR : R.IsSeparated) (h : R.six x₀ x₁ x₂ x₃ x x₅)
    (h' : R.six x₀ x₁ x₂ x₃ y x₅) : x = y :=
  hR _ _ (six_row4 (R.six_adjacent4 _) (R.six_adjacent4 _) (R.six_adjacent4 _)
    (R.six_adjacent4 _) h h')

variable (R) in
/-- There is a sum at the places 0, 1 and 2. -/
theorem exists_sum0 (x y : P) : ∃ z, R.six x z y R.base R.base R.base := by
  obtain ⟨z, hz⟩ := R.fill 1 ![x, x, y, R.base, R.base, R.base]
  exact ⟨z, by simpa using (R.rel_iff_six _).1 hz⟩

variable (R) in
/-- There is a sum at the places 1, 2 and 3. -/
theorem exists_sum1 (x y : P) : ∃ z, R.six R.base x z y R.base R.base := by
  obtain ⟨z, hz⟩ := R.fill 2 ![R.base, x, x, y, R.base, R.base]
  exact ⟨z, by simpa using (R.rel_iff_six _).1 hz⟩

variable (R) in
/-- There is a sum at the places 2, 3 and 4. -/
theorem exists_sum2 (x y : P) : ∃ z, R.six R.base R.base x z y R.base := by
  obtain ⟨z, hz⟩ := R.fill 3 ![R.base, R.base, x, x, y, R.base]
  exact ⟨z, by simpa using (R.rel_iff_six _).1 hz⟩

variable (R) in
/-- There is a sum at the places 3, 4 and 5. -/
theorem exists_sum3 (x y : P) : ∃ z, R.six R.base R.base R.base x z y := by
  obtain ⟨z, hz⟩ := R.fill 4 ![R.base, R.base, R.base, x, x, y]
  exact ⟨z, by simpa using (R.rel_iff_six _).1 hz⟩

variable (R) in
/-- The sum of two elements, read at the places 0, 1 and 2. -/
noncomputable def sum0 (x y : P) : P :=
  (R.exists_sum0 x y).choose

variable (R) in
/-- The sum of two elements, read at the places 1, 2 and 3. -/
noncomputable def sum1 (x y : P) : P :=
  (R.exists_sum1 x y).choose

variable (R) in
/-- The sum of two elements, read at the places 2, 3 and 4. -/
noncomputable def sum2 (x y : P) : P :=
  (R.exists_sum2 x y).choose

variable (R) in
/-- The sum of two elements, read at the places 3, 4 and 5. -/
noncomputable def sum3 (x y : P) : P :=
  (R.exists_sum3 x y).choose

variable (R) in
/-- The defining property of the first sum. -/
theorem six_sum0 (x y : P) : R.six x (R.sum0 x y) y R.base R.base R.base :=
  (R.exists_sum0 x y).choose_spec

variable (R) in
/-- The defining property of the second sum. -/
theorem six_sum1 (x y : P) : R.six R.base x (R.sum1 x y) y R.base R.base :=
  (R.exists_sum1 x y).choose_spec

variable (R) in
/-- The defining property of the third sum. -/
theorem six_sum2 (x y : P) : R.six R.base R.base x (R.sum2 x y) y R.base :=
  (R.exists_sum2 x y).choose_spec

variable (R) in
/-- The defining property of the fourth sum. -/
theorem six_sum3 (x y : P) : R.six R.base R.base R.base x (R.sum3 x y) y :=
  (R.exists_sum3 x y).choose_spec

/-- The base point is a unit of the first sum. -/
theorem IsSeparated.isUnital0 (hR : R.IsSeparated) : EckmannHilton.IsUnital R.sum0 R.base where
  left_id x := hR.eq1 (R.six_sum0 _ _) (R.six_adjacent1 x)
  right_id x := hR.eq1 (R.six_sum0 _ _) (R.six_adjacent0 x)

/-- The base point is a unit of the second sum. -/
theorem IsSeparated.isUnital1 (hR : R.IsSeparated) : EckmannHilton.IsUnital R.sum1 R.base where
  left_id x := hR.eq2 (R.six_sum1 _ _) (R.six_adjacent2 x)
  right_id x := hR.eq2 (R.six_sum1 _ _) (R.six_adjacent1 x)

/-- The base point is a unit of the third sum. -/
theorem IsSeparated.isUnital2 (hR : R.IsSeparated) : EckmannHilton.IsUnital R.sum2 R.base where
  left_id x := hR.eq3 (R.six_sum2 _ _) (R.six_adjacent3 x)
  right_id x := hR.eq3 (R.six_sum2 _ _) (R.six_adjacent2 x)

/-- The base point is a unit of the fourth sum. -/
theorem IsSeparated.isUnital3 (hR : R.IsSeparated) : EckmannHilton.IsUnital R.sum3 R.base where
  left_id x := hR.eq4 (R.six_sum3 _ _) (R.six_adjacent4 x)
  right_id x := hR.eq4 (R.six_sum3 _ _) (R.six_adjacent3 x)

/-- The interchange law for the first and the third sum. -/
theorem IsSeparated.sum0_sum2 (hR : R.IsSeparated) (a b c d : P) :
    R.sum0 (R.sum2 a b) (R.sum2 c d) = R.sum2 (R.sum0 a c) (R.sum0 b d) :=
  hR.eq1 (R.six_sum0 _ _) (six_row4 (R.six_sum2 a b) (R.six_sum2 (R.sum0 a c) (R.sum0 b d))
    (R.six_sum2 c d) (R.six_sum0 a c) (R.six_sum0 b d) R.six_base)

/-- The interchange law for the first and the fourth sum. -/
theorem IsSeparated.sum0_sum3 (hR : R.IsSeparated) (a b c d : P) :
    R.sum0 (R.sum3 a b) (R.sum3 c d) = R.sum3 (R.sum0 a c) (R.sum0 b d) :=
  hR.eq1 (R.six_sum0 _ _) (six_row5 (R.six_sum3 a b) (R.six_sum3 (R.sum0 a c) (R.sum0 b d))
    (R.six_sum3 c d) R.six_base (R.six_sum0 a c) (R.six_sum0 b d))

/-- The interchange law for the second and the fourth sum. -/
theorem IsSeparated.sum1_sum3 (hR : R.IsSeparated) (a b c d : P) :
    R.sum1 (R.sum3 a b) (R.sum3 c d) = R.sum3 (R.sum1 a c) (R.sum1 b d) :=
  hR.eq2 (R.six_sum1 _ _) (six_row5 R.six_base (R.six_sum3 a b)
    (R.six_sum3 (R.sum1 a c) (R.sum1 b d)) (R.six_sum3 c d) (R.six_sum1 a c) (R.six_sum1 b d))

/-- The first and the second sum are equal. -/
theorem IsSeparated.sum1_eq (hR : R.IsSeparated) : R.sum1 = R.sum0 := by
  rw [EckmannHilton.mul hR.isUnital1 hR.isUnital3 hR.sum1_sum3,
    EckmannHilton.mul hR.isUnital0 hR.isUnital3 hR.sum0_sum3]

/-- The first and the third sum are equal. -/
theorem IsSeparated.sum2_eq (hR : R.IsSeparated) : R.sum2 = R.sum0 :=
  (EckmannHilton.mul hR.isUnital0 hR.isUnital2 hR.sum0_sum2).symm

/-- The first and the fourth sum are equal. -/
theorem IsSeparated.sum3_eq (hR : R.IsSeparated) : R.sum3 = R.sum0 :=
  (EckmannHilton.mul hR.isUnital0 hR.isUnital3 hR.sum0_sum3).symm

variable (R) in
/-- There is an opposite element. -/
theorem exists_neg (x : P) : ∃ y, R.six y R.base x R.base R.base R.base := by
  obtain ⟨z, hz⟩ := R.fill 0 ![x, R.base, x, R.base, R.base, R.base]
  exact ⟨z, by simpa using (R.rel_iff_six _).1 hz⟩

/-- The abelian group of a separated six-term relation. -/
noncomputable abbrev IsSeparated.addCommGroup (hR : R.IsSeparated) : AddCommGroup P where
  add := R.sum0
  zero := R.base
  neg x := (R.exists_neg x).choose
  nsmul := @nsmulRec P ⟨R.base⟩ ⟨R.sum0⟩
  zsmul := @zsmulRec P ⟨R.base⟩ ⟨R.sum0⟩ ⟨fun x => (R.exists_neg x).choose⟩
    (@nsmulRec P ⟨R.base⟩ ⟨R.sum0⟩)
  add_assoc := by
    have h := EckmannHilton.mul_assoc hR.isUnital0 hR.isUnital2 hR.sum0_sum2
    rw [hR.sum2_eq] at h
    exact h.assoc
  zero_add := hR.isUnital0.left_id
  add_zero := hR.isUnital0.right_id
  neg_add_cancel x := hR.eq1 (R.six_sum0 _ _) (R.exists_neg x).choose_spec
  add_comm := by
    have h := EckmannHilton.mul_comm hR.isUnital0 hR.isUnital2 hR.sum0_sum2
    rw [hR.sum2_eq] at h
    exact h.comm

/-- **A separated six-term relation is the kernel of the alternating sum.** -/
theorem IsSeparated.six_iff (hR : R.IsSeparated) :
    letI := hR.addCommGroup
    R.six x₀ x₁ x₂ x₃ x₄ x₅ ↔ x₀ - x₁ + x₂ - x₃ + x₄ - x₅ = 0 := by
  let _ := hR.addCommGroup
  have h0 : ∀ a b : P, R.six a (a + b) b R.base R.base R.base := R.six_sum0
  have h1 : ∀ a b : P, R.six R.base a (a + b) b R.base R.base := fun a b => by
    have h := R.six_sum1 a b
    rwa [hR.sum1_eq] at h
  have h2 : ∀ a b : P, R.six R.base R.base a (a + b) b R.base := fun a b => by
    have h := R.six_sum2 a b
    rwa [hR.sum2_eq] at h
  have h3 : ∀ a b : P, R.six R.base R.base R.base a (a + b) b := fun a b => by
    have h := R.six_sum3 a b
    rwa [hR.sum3_eq] at h
  obtain ⟨y₁, rfl⟩ : ∃ y, x₁ = x₀ + y := ⟨x₁ - x₀, by abel⟩
  obtain ⟨y₂, rfl⟩ : ∃ y, x₂ = y₁ + y := ⟨x₂ - y₁, by abel⟩
  obtain ⟨y₃, rfl⟩ : ∃ y, x₃ = y₂ + y := ⟨x₃ - y₂, by abel⟩
  obtain ⟨y₄, rfl⟩ : ∃ y, x₄ = y₃ + y := ⟨x₄ - y₃, by abel⟩
  have e1 : R.six x₀ (x₀ + y₁) (y₁ + y₂) (y₂ + y₃) (y₃ + y₄) x₅ ↔
      R.six R.base y₁ (y₁ + y₂) (y₂ + y₃) (y₃ + y₄) x₅ :=
    ⟨fun h => six_row3 (R.six_adjacent0 x₀) (h0 x₀ y₁) h (R.six_adjacent2 _) (R.six_adjacent2 _)
      (R.six_adjacent2 _), fun h => six_row2 (R.six_adjacent0 x₀) (h0 x₀ y₁) h
      (R.six_adjacent2 _) (R.six_adjacent2 _) (R.six_adjacent2 _)⟩
  have e2 : R.six R.base y₁ (y₁ + y₂) (y₂ + y₃) (y₃ + y₄) x₅ ↔
      R.six R.base R.base y₂ (y₂ + y₃) (y₃ + y₄) x₅ :=
    ⟨fun h => six_row4 R.six_base (R.six_adjacent1 y₁) (h1 y₁ y₂) h (R.six_adjacent3 _)
      (R.six_adjacent3 _), fun h => six_row3 R.six_base (R.six_adjacent1 y₁) (h1 y₁ y₂) h
      (R.six_adjacent3 _) (R.six_adjacent3 _)⟩
  have e3 : R.six R.base R.base y₂ (y₂ + y₃) (y₃ + y₄) x₅ ↔
      R.six R.base R.base R.base y₃ (y₃ + y₄) x₅ :=
    ⟨fun h => six_row5 R.six_base R.six_base (R.six_adjacent2 y₂) (h2 y₂ y₃) h
      (R.six_adjacent4 _), fun h => six_row4 R.six_base R.six_base (R.six_adjacent2 y₂)
      (h2 y₂ y₃) h (R.six_adjacent4 _)⟩
  have e4 : R.six R.base R.base R.base y₃ (y₃ + y₄) x₅ ↔
      R.six R.base R.base R.base R.base y₄ x₅ :=
    ⟨fun h => six_row6 R.six_base R.six_base R.six_base (R.six_adjacent3 y₃) (h3 y₃ y₄) h,
      fun h => six_row5 R.six_base R.six_base R.six_base (R.six_adjacent3 y₃) (h3 y₃ y₄) h⟩
  rw [e1, e2, e3, e4, show x₀ - (x₀ + y₁) + (y₁ + y₂) - (y₂ + y₃) + (y₃ + y₄) - x₅ = y₄ - x₅ by
    abel, sub_eq_zero]
  exact ⟨hR _ _, fun h => h ▸ Equiv.refl y₄⟩

end Separated

variable (R) in
/-- **A six-term relation is the kernel of an alternating sum** with values in an abelian group. -/
theorem exists_addCommGroup : ∃ (G : Type u) (_ : AddCommGroup G) (θ : P → G),
    Function.Surjective θ ∧ θ R.base = 0 ∧ ∀ x : Fin 6 → P,
      R.rel x ↔ θ (x 0) - θ (x 1) + θ (x 2) - θ (x 3) + θ (x 4) - θ (x 5) = 0 := by
  refine ⟨Quotient R.setoid, R.isSeparated_quotient.addCommGroup, Quotient.mk _,
    Quotient.exists_rep, rfl, fun x => ?_⟩
  rw [← quotient_rel, rel_iff_six]
  exact R.isSeparated_quotient.six_iff

end SixTermRelation

end Hurewicz
