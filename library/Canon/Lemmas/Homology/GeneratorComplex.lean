/-
Cochain complexes of vector spaces of functions on generators, with matrix differentials.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Canon.Lemmas.Homology.EulerPoincare

/-!
# Cochain complexes on generators

For finite sets of generators `ι i` (`i : ℤ`) and matrices `M i` from the generators of degree
`i` to those of degree `i + 1` with `M (i + 1) * M i = 0`, the spaces of functions `ι i → k`
form a cochain complex of vector spaces.  A degree function on the generators grades every
term by coordinate subspaces.  This file provides these complexes, their cycles and
boundaries in simple cases, and the ranks of images in quotients that compute the ranks of
cohomology.

## Main definitions and results

* `CochainComplex.generatorComplex ι M hM`: the complex with terms `ι i → k`.
* `CochainComplex.coordinatePiece deg j`: the functions supported on the generators of
  degree `j`; `CochainComplex.finrank_coordinatePiece` counts the generators.
* `CochainComplex.finrank_map_mkQ_of_eq_bot`, `CochainComplex.finrank_map_mkQ_of_eq_top`: ranks
  of images in a quotient.
* `CochainComplex.twoTerm c`: the complex `k → k` in degrees `0` and `1` with differential
  the multiplication by `c`, with its cycles and boundaries.
-/

namespace CochainComplex

universe u

open Module

variable {k : Type u} [Field k]

section Quotient

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The image of `Z` in the quotient by the zero subspace has the rank of `Z`. -/
theorem finrank_map_mkQ_of_eq_bot {B : Submodule k V} (hB : B = ⊥) (Z : Submodule k V) :
    finrank k (Z.map B.mkQ) = finrank k Z := by
  have hinj : Function.Injective B.mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hB]
  exact (Submodule.equivMapOfInjective B.mkQ hinj Z).finrank_eq.symm

/-- The image of `Z` in the quotient by the whole space has rank `0`. -/
theorem finrank_map_mkQ_of_eq_top {B : Submodule k V} (hB : B = ⊤) (Z : Submodule k V) :
    finrank k (Z.map B.mkQ) = 0 := by
  have : Subsingleton (V ⧸ B) := Submodule.Quotient.subsingleton_iff.2 hB
  exact finrank_zero_of_subsingleton

/-- The image in a quotient of the zero subspace has rank `0`. -/
theorem finrank_map_mkQ_bot (B : Submodule k V) :
    finrank k ((⊥ : Submodule k V).map B.mkQ) = 0 := by
  rw [Submodule.map_bot, finrank_bot]

/-- In a space with one element, images in quotients have rank `0`. -/
theorem finrank_map_mkQ_of_subsingleton [Subsingleton V] (B Z : Submodule k V) :
    finrank k (Z.map B.mkQ) = 0 :=
  finrank_zero_of_subsingleton

end Quotient

section Sums

/-- An alternating sum over the integers of a function that vanishes outside `0` and `1`. -/
theorem finsum_negOnePow_mul_eq_sub (φ : ℤ → ℤ) (h : ∀ i, i ≠ 0 → i ≠ 1 → φ i = 0) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * φ i = φ 0 - φ 1 := by
  rw [finsum_eq_sum_of_support_subset _ (s := {0, 1})]
  · rw [Finset.sum_pair (by decide)]
    simp [Int.negOnePow_one]
    ring
  · intro i hi
    by_contra hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hne
    exact hi (by simp [h i hne.1 hne.2])

/-- A sum over the integers of a function that vanishes outside `0` and `1`. -/
theorem finsum_eq_add (φ : ℤ → ℤ) (h : ∀ i, i ≠ 0 → i ≠ 1 → φ i = 0) :
    ∑ᶠ i : ℤ, φ i = φ 0 + φ 1 := by
  rw [finsum_eq_sum_of_support_subset _ (s := {0, 1})]
  · rw [Finset.sum_pair (by decide)]
  · intro i hi
    by_contra hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hne
    exact hi (h i hne.1 hne.2)

end Sums

section Generators

variable (ι : ℤ → Type) [∀ i, Fintype (ι i)]

/-- The cochain complex of vector spaces with terms the spaces of functions `ι i → k` on finite
sets of generators and with differentials the matrices `M i`. -/
noncomputable def generatorComplex (M : ∀ i, Matrix (ι (i + 1)) (ι i) k)
    (hM : ∀ i, M (i + 1) * M i = 0) : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of k (ι i → k))
    (fun i => ModuleCat.ofHom (Matrix.mulVecLin (M i)))
    (fun i => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, hM i]
      ext
      simp)

variable {ι}
variable (M : ∀ i, Matrix (ι (i + 1)) (ι i) k) (hM : ∀ i, M (i + 1) * M i = 0)

/-- The differential out of degree `i` is the matrix `M i`. -/
theorem generatorComplex_d_hom (i : ℤ) :
    ((generatorComplex ι M hM).d i (i + 1)).hom = Matrix.mulVecLin (M i) := by
  have h : (generatorComplex ι M hM).d i (i + 1) = ModuleCat.ofHom (Matrix.mulVecLin (M i)) := by
    unfold generatorComplex
    exact CochainComplex.of_d (fun i => ModuleCat.of k (ι i → k))
      (fun i => ModuleCat.ofHom (Matrix.mulVecLin (M i))) i
  rw [h]
  rfl

/-- The boundaries in degree `m + 1` are the image of the matrix `M m`. -/
theorem range_generatorComplex_d (m : ℤ) :
    LinearMap.range ((generatorComplex ι M hM).d (m + 1 - 1) (m + 1)).hom =
      LinearMap.range (Matrix.mulVecLin (M m)) := by
  have hm : m + 1 - 1 = m := by omega
  rw [hm, generatorComplex_d_hom]
  rfl

/-- Where the matrix `M i` vanishes every vector of degree `i` is a cycle. -/
theorem ker_generatorComplex_d_of_eq_zero {i : ℤ} (h : M i = 0) :
    LinearMap.ker ((generatorComplex ι M hM).d i (i + 1)).hom = ⊤ := by
  rw [generatorComplex_d_hom, h, Matrix.mulVecLin_zero]
  exact LinearMap.ker_zero

/-- Where the matrix `M m` vanishes there are no boundaries in degree `m + 1`. -/
theorem range_generatorComplex_d_of_eq_zero {i : ℤ} (h : M (i - 1) = 0) :
    LinearMap.range ((generatorComplex ι M hM).d (i - 1) i).hom = ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have hm : m + 1 - 1 = m := by omega
  rw [hm] at h
  rw [range_generatorComplex_d, h, Matrix.mulVecLin_zero]
  exact LinearMap.range_zero

end Generators

section Pieces

variable {G : Type*} {X : Type*}

/-- The coordinate subspace of the functions on a set of generators that are supported on the
generators of degree `j`. -/
def coordinatePiece (deg : X → G) (j : G) : Submodule k (X → k) where
  carrier := {f | ∀ x, f x ≠ 0 → deg x = j}
  add_mem' := by
    intro f g hf hg x hx
    by_contra h
    have hf0 : f x = 0 := by
      by_contra h0
      exact h (hf x h0)
    have hg0 : g x = 0 := by
      by_contra h0
      exact h (hg x h0)
    exact hx (by simp [hf0, hg0])
  zero_mem' := fun x hx => absurd rfl hx
  smul_mem' := by
    intro c f hf x hx
    refine hf x fun h0 => hx ?_
    simp [h0]

/-- A function `f` lies in `coordinatePiece deg j` if and only if every generator `x` with `f x ≠ 0`
has degree `j`. -/
theorem mem_coordinatePiece {deg : X → G} {j : G} {f : X → k} :
    f ∈ coordinatePiece deg j ↔ ∀ x, f x ≠ 0 → deg x = j :=
  Iff.rfl

/-- The rank of a coordinate piece is the number of generators of that degree. -/
theorem finrank_coordinatePiece [Finite X] (deg : X → G) (j : G) :
    finrank k (coordinatePiece (k := k) deg j) = Nat.card {x // deg x = j} :=
  EulerPoincare.finrank_of_mem_iff_supported _ _ fun _ => Iff.rfl

/-- If all generators have degree `j`, the piece of degree `j` is everything. -/
theorem coordinatePiece_const_self (j : G) :
    coordinatePiece (k := k) (fun _ : X => j) j = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => rfl

/-- If all generators have degree `g ≠ j`, the piece of degree `j` is zero. -/
theorem coordinatePiece_const_of_ne {g j : G} (h : g ≠ j) :
    coordinatePiece (k := k) (fun _ : X => g) j = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [Submodule.mem_bot]
  funext x
  by_contra h0
  exact h (hf x h0)

end Pieces

section TwoTerm

/-- The generators of the two-term complex: one in each of the degrees `0` and `1`. -/
abbrev TwoTermIndex (i : ℤ) : Type :=
  PLift (i = 0 ∨ i = 1)

/-- The matrices of the two-term complex: the scalar `c` from degree `0` to degree `1`. -/
def twoTermMatrix (c : k) (i : ℤ) : Matrix (TwoTermIndex (i + 1)) (TwoTermIndex i) k :=
  fun _ _ => if i = 0 then c else 0

/-- Two consecutive matrices of the two-term complex have product zero. -/
theorem twoTermMatrix_mul (c : k) (i : ℤ) : twoTermMatrix c (i + 1) * twoTermMatrix c i = 0 := by
  ext x y
  simp only [Matrix.mul_apply, twoTermMatrix, Matrix.zero_apply]
  by_cases h : i = 0
  · have h1 : i + 1 ≠ 0 := by omega
    simp [h1]
  · simp [h]

/-- The matrix of the two-term complex out of a degree `i ≠ 0` is zero. -/
theorem twoTermMatrix_of_ne (c : k) {i : ℤ} (hi : i ≠ 0) : twoTermMatrix c i = 0 := by
  ext x y
  simp [twoTermMatrix, hi]

/-- For the scalar `0` every matrix of the two-term complex is zero. -/
theorem twoTermMatrix_zero (i : ℤ) : twoTermMatrix (0 : k) i = 0 := by
  ext x y
  simp [twoTermMatrix]

/-- The two-term complex `k → k`, in degrees `0` and `1`, with differential the multiplication
by `c`. -/
noncomputable def twoTerm (c : k) : CochainComplex (ModuleCat.{u} k) ℤ :=
  generatorComplex TwoTermIndex (twoTermMatrix c) (twoTermMatrix_mul c)

/-- The one generator of the two-term complex in degree `0` or `1`. -/
@[instance_reducible]
def uniqueTwoTermIndex {i : ℤ} (h : i = 0 ∨ i = 1) : Unique (TwoTermIndex i) :=
  ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩

/-- The module of the two-term complex in a degree other than `0` and `1` has only one element. -/
theorem subsingleton_twoTerm_X (c : k) {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    Subsingleton ((twoTerm c).X i) := by
  have : IsEmpty (TwoTermIndex i) := ⟨fun x => by rcases x.down with h | h <;> contradiction⟩
  show Subsingleton (TwoTermIndex i → k)
  infer_instance

/-- The module of the two-term complex in degree `0` or `1` has rank `1`. -/
theorem finrank_twoTerm_X (c : k) {i : ℤ} (h : i = 0 ∨ i = 1) :
    finrank k ((twoTerm c).X i) = 1 := by
  have := uniqueTwoTermIndex h
  show finrank k (TwoTermIndex i → k) = 1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unique]

/-- For `c ≠ 0` the two-term complex has no cycles in degree `0`. -/
theorem ker_twoTerm_d_of_ne_zero {c : k} (hc : c ≠ 0) {i : ℤ} (hi : i = 0) :
    LinearMap.ker ((twoTerm c).d i (i + 1)).hom = ⊥ := by
  subst hi
  unfold twoTerm
  rw [generatorComplex_d_hom]
  show LinearMap.ker (Matrix.mulVecLin (twoTermMatrix c 0)) = ⊥
  rw [LinearMap.ker_eq_bot']
  intro f hf
  have := uniqueTwoTermIndex (i := 0) (Or.inl rfl)
  have h1 := congrFun hf ⟨Or.inr rfl⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, twoTermMatrix, if_true,
    Fintype.sum_unique, Pi.zero_apply, mul_eq_zero] at h1
  funext y
  rw [Subsingleton.elim y default]
  exact h1.resolve_left hc

/-- Off degree `0` every vector of the two-term complex is a cycle. -/
theorem ker_twoTerm_d_of_ne (c : k) {i : ℤ} (hi : i ≠ 0) :
    LinearMap.ker ((twoTerm c).d i (i + 1)).hom = ⊤ :=
  ker_generatorComplex_d_of_eq_zero _ _ (twoTermMatrix_of_ne c hi)

/-- For `c ≠ 0` every vector of degree `1` of the two-term complex is a boundary. -/
theorem range_twoTerm_d_of_ne_zero {c : k} (hc : c ≠ 0) {i : ℤ} (hi : i = 1) :
    LinearMap.range ((twoTerm c).d (i - 1) i).hom = ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  obtain rfl : m = 0 := by omega
  unfold twoTerm
  rw [range_generatorComplex_d]
  show LinearMap.range (Matrix.mulVecLin (twoTermMatrix c 0)) = ⊤
  rw [LinearMap.range_eq_top]
  intro g
  have := uniqueTwoTermIndex (i := 0) (Or.inl rfl)
  have h1 := uniqueTwoTermIndex (i := 0 + 1) (Or.inr rfl)
  refine ⟨fun _ => c⁻¹ * g default, ?_⟩
  funext x
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, twoTermMatrix, if_true,
    Fintype.sum_unique]
  rw [Subsingleton.elim x default, mul_inv_cancel_left₀ hc]

/-- Off degree `1` the two-term complex has no boundaries. -/
theorem range_twoTerm_d_of_ne (c : k) {i : ℤ} (hi : i ≠ 1) :
    LinearMap.range ((twoTerm c).d (i - 1) i).hom = ⊥ :=
  range_generatorComplex_d_of_eq_zero _ _ (twoTermMatrix_of_ne c (by omega))

/-- For `c = 0` every vector of the two-term complex is a cycle. -/
theorem ker_twoTerm_zero_d (i : ℤ) :
    LinearMap.ker ((twoTerm (0 : k)).d i (i + 1)).hom = ⊤ :=
  ker_generatorComplex_d_of_eq_zero _ _ (twoTermMatrix_zero i)

/-- For `c = 0` the two-term complex has no boundaries. -/
theorem range_twoTerm_zero_d (i : ℤ) :
    LinearMap.range ((twoTerm (0 : k)).d (i - 1) i).hom = ⊥ :=
  range_generatorComplex_d_of_eq_zero _ _ (twoTermMatrix_zero (i - 1))

end TwoTerm

section Degrees

/-- The degree `n / D` in the group `(1/D)ℤ` of rational numbers with denominator
dividing `D`. -/
def gradeOfInt (D : ℕ+) (n : ℤ) : AddSubgroup.zmultiples ((D : ℚ)⁻¹) :=
  ⟨n • (D : ℚ)⁻¹, AddSubgroup.zsmul_mem_zmultiples _ n⟩

/-- As a rational number, `gradeOfInt D n` is `n / D`. -/
theorem gradeOfInt_coe (D : ℕ+) (n : ℤ) : ((gradeOfInt D n : ℚ)) = n / D := by
  simp [gradeOfInt, div_eq_mul_inv]

/-- The map `gradeOfInt D` is injective. -/
theorem gradeOfInt_injective (D : ℕ+) : Function.Injective (gradeOfInt D) := by
  intro n m h
  have h1 := congrArg (fun x : AddSubgroup.zmultiples ((D : ℚ)⁻¹) => (x : ℚ)) h
  simp only [gradeOfInt_coe] at h1
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast D.pos.ne'
  rw [div_left_inj' hD] at h1
  exact_mod_cast h1

/-- Every element of the group of integer multiples of `1 / D` is `gradeOfInt D n` for some integer
`n`. -/
theorem gradeOfInt_surjective (D : ℕ+) : Function.Surjective (gradeOfInt D) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
  exact ⟨n, rfl⟩

/-- Two integers have the same image under `gradeOfInt D` if and only if they are equal. -/
theorem gradeOfInt_eq_iff (D : ℕ+) {n m : ℤ} : gradeOfInt D n = gradeOfInt D m ↔ n = m :=
  (gradeOfInt_injective D).eq_iff

end Degrees

section TwoTermGrading

variable {G : Type*}

/-- The grading of the two-term complex with its generator of degree `0` in degree `a` and its
generator of degree `1` in degree `b`. -/
def twoTermGrading (c : k) (a b : G) (i : ℤ) (j : G) : Submodule k ((twoTerm c).X i) :=
  coordinatePiece (fun _ : TwoTermIndex i => if i = 0 then a else b) j

/-- In degree `0` the piece of degree `a` of the grading of the two-term complex is the whole
module. -/
theorem twoTermGrading_zero_self (c : k) (a b : G) : twoTermGrading c a b 0 a = ⊤ :=
  coordinatePiece_const_self _

/-- In degree `1` the piece of degree `b` of the grading of the two-term complex is the whole
module. -/
theorem twoTermGrading_one_self (c : k) (a b : G) : twoTermGrading c a b 1 b = ⊤ :=
  coordinatePiece_const_self _

/-- In degree `0` the piece of a degree `j ≠ a` of the grading of the two-term complex is zero. -/
theorem twoTermGrading_zero_of_ne (c : k) {a j : G} (b : G) (h : a ≠ j) :
    twoTermGrading c a b 0 j = ⊥ :=
  coordinatePiece_const_of_ne h

/-- In degree `1` the piece of a degree `j ≠ b` of the grading of the two-term complex is zero. -/
theorem twoTermGrading_one_of_ne (c : k) (a : G) {b j : G} (h : b ≠ j) :
    twoTermGrading c a b 1 j = ⊥ :=
  coordinatePiece_const_of_ne h

/-- The rank of the whole space in degrees `0` and `1` of the two-term complex is `1`. -/
theorem finrank_top_twoTerm_X (c : k) {i : ℤ} (h : i = 0 ∨ i = 1) :
    finrank k (⊤ : Submodule k ((twoTerm c).X i)) = 1 := by
  rw [finrank_top, finrank_twoTerm_X c h]

end TwoTermGrading

section Bigraded

variable {S : Type} [Fintype S] (bd : S → ℤ × ℤ)

/-- The generators of first degree `i` among generators with bidegrees `bd`. -/
abbrev BidegreeIndex (i : ℤ) : Type :=
  {s : S // (bd s).1 = i}

/-- The matrices between the generators of consecutive first degrees cut out of one square
matrix `A` on all generators. -/
def bigradedMatrix (A : Matrix S S k) (i : ℤ) :
    Matrix (BidegreeIndex bd (i + 1)) (BidegreeIndex bd i) k :=
  fun x y => A x.1 y.1

/-- If every non-zero entry of the square matrix `A` raises the first degree by one and `A * A = 0`,
two consecutive matrices cut out of `A` have product zero. -/
theorem bigradedMatrix_mul {A : Matrix S S k}
    (hA : ∀ s t, A s t ≠ 0 → (bd s).1 = (bd t).1 + 1) (hAA : A * A = 0) (i : ℤ) :
    bigradedMatrix bd A (i + 1) * bigradedMatrix bd A i = 0 := by
  classical
  ext x y
  have h0 : (A * A) x.1 y.1 = 0 := by rw [hAA]; rfl
  rw [Matrix.mul_apply] at h0
  rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
  simp only [bigradedMatrix]
  rw [← Finset.sum_subtype (Finset.univ.filter fun s : S => (bd s).1 = i + 1)
    (fun s => by simp) (fun s => A x.1 s * A s y.1)]
  refine Finset.sum_filter_of_ne fun s _ hs => ?_
  have hsy : A s y.1 ≠ 0 := right_ne_zero_of_mul hs
  rw [hA s y.1 hsy, y.2]

/-- The complex on generators with bidegrees `bd` whose differential is the matrix `A`, which
raises the first degree by one. -/
noncomputable def bigradedComplex (A : Matrix S S k)
    (hA : ∀ s t, A s t ≠ 0 → (bd s).1 = (bd t).1 + 1) (hAA : A * A = 0) :
    CochainComplex (ModuleCat.{u} k) ℤ :=
  generatorComplex (BidegreeIndex bd) (bigradedMatrix bd A) (bigradedMatrix_mul bd hA hAA)

/-- The grading of the complex on generators with bidegrees `bd`: a generator of bidegree
`(i, n)` has degree `n / D`. -/
def bigradedGrading (D : ℕ+) (A : Matrix S S k)
    (hA : ∀ s t, A s t ≠ 0 → (bd s).1 = (bd t).1 + 1) (hAA : A * A = 0) (i : ℤ)
    (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) : Submodule k ((bigradedComplex bd A hA hAA).X i) :=
  coordinatePiece (fun x : BidegreeIndex bd i => gradeOfInt D (bd x.1).2) j

/-- The rank of a piece of the grading counts the generators of that bidegree. -/
theorem finrank_bigradedGrading (D : ℕ+) (A : Matrix S S k)
    (hA : ∀ s t, A s t ≠ 0 → (bd s).1 = (bd t).1 + 1) (hAA : A * A = 0) (i n : ℤ) :
    finrank k (bigradedGrading bd D A hA hAA i (gradeOfInt D n)) =
      Nat.card {s : S // bd s = (i, n)} := by
  refine (finrank_coordinatePiece (k := k)
    (fun x : BidegreeIndex bd i => gradeOfInt D (bd x.1).2) _).trans ?_
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, Prod.ext x.1.2 ((gradeOfInt_eq_iff D).1 x.2)⟩
      invFun := fun s => ⟨⟨s.1, by rw [s.2]⟩, by simp [s.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A signed count of bigraded generators: the alternating sum over the first degree of the
numbers of generators of bidegree `(i, n)`. -/
theorem finsum_negOnePow_mul_card_bidegree (n : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Nat.card {s : S // bd s = (i, n)} : ℤ) =
      ∑ s : S, if (bd s).2 = n then ((bd s).1.negOnePow : ℤ) else 0 := by
  classical
  have h := EulerPoincare.finsum_card_fiber_smul (X := {s : S // (bd s).2 = n})
    (fun x => (bd x.1).1) (fun i : ℤ => (i.negOnePow : ℤ))
  have hs : ∑ x : {s : S // (bd s).2 = n}, ((bd x.1).1.negOnePow : ℤ) =
      ∑ s : S, if (bd s).2 = n then ((bd s).1.negOnePow : ℤ) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun s : S => (bd s).2 = n) (fun s => by simp)
      (fun s => ((bd s).1.negOnePow : ℤ)), Finset.sum_filter]
  rw [← hs, ← h]
  refine finsum_congr fun i => ?_
  rw [nsmul_eq_mul, mul_comm]
  congr 2
  exact Nat.card_congr
    { toFun := fun s => ⟨⟨s.1, by rw [s.2]⟩, by simp [s.2]⟩
      invFun := fun x => ⟨x.1.1, Prod.ext x.2 x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The complex on generators with bidegrees `bd` and zero differential. -/
noncomputable def bigradedZeroComplex : CochainComplex (ModuleCat.{u} k) ℤ :=
  bigradedComplex bd 0 (fun _ _ h => absurd rfl h) (mul_zero 0)

/-- The grading of the complex on generators with bidegrees `bd` and zero differential. -/
def bigradedZeroGrading (D : ℕ+) (i : ℤ) (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    Submodule k ((bigradedZeroComplex (k := k) bd).X i) :=
  bigradedGrading bd D 0 (fun _ _ h => absurd rfl h) (mul_zero 0) i j

/-- Every differential of the complex with zero differential on generators with bidegrees `bd` has
the whole module as kernel. -/
theorem ker_bigradedZeroComplex_d (i : ℤ) :
    LinearMap.ker ((bigradedZeroComplex (k := k) bd).d i (i + 1)).hom = ⊤ := by
  unfold bigradedZeroComplex bigradedComplex
  exact ker_generatorComplex_d_of_eq_zero _ _ rfl

/-- Every differential of the complex with zero differential on generators with bidegrees `bd` has
zero range. -/
theorem range_bigradedZeroComplex_d (i : ℤ) :
    LinearMap.range ((bigradedZeroComplex (k := k) bd).d (i - 1) i).hom = ⊥ := by
  unfold bigradedZeroComplex bigradedComplex
  exact range_generatorComplex_d_of_eq_zero _ _ rfl

end Bigraded

section Subquotient

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Rank and nullity of a linear map on a finite-dimensional subspace. -/
theorem finrank_ker_inf_add_finrank_map (f : V →ₗ[k] W) (A : Submodule k V)
    [FiniteDimensional k A] :
    finrank k (LinearMap.ker f ⊓ A : Submodule k V) + finrank k (A.map f) = finrank k A := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict A)
  have hr : LinearMap.range (f.domRestrict A) = A.map f := by
    ext y
    simp [LinearMap.domRestrict, Submodule.mem_map]
  have hk : finrank k (LinearMap.ker (f.domRestrict A)) =
      finrank k (LinearMap.ker f ⊓ A : Submodule k V) := by
    have e : (LinearMap.ker (f.domRestrict A)) ≃ₗ[k] (LinearMap.ker f ⊓ A : Submodule k V) :=
      { toFun := fun x => ⟨(x.1 : V), ⟨by simpa [LinearMap.domRestrict] using x.2, x.1.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.2⟩, by
          have := y.2.1
          simpa [LinearMap.domRestrict] using this⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hr, hk] at h
  omega

/-- The rank of the image of a finite-dimensional subspace `Z` in the quotient by `B`. -/
theorem finrank_inf_add_finrank_map_mkQ (B Z : Submodule k V) [FiniteDimensional k Z] :
    finrank k (B ⊓ Z : Submodule k V) + finrank k (Z.map B.mkQ) = finrank k Z := by
  have h := finrank_ker_inf_add_finrank_map B.mkQ Z
  rwa [Submodule.ker_mkQ] at h

/-- Homogeneous boundaries: if `f` maps the pieces `𝒜 l`, which span, into independent pieces
`ℬ l`, then the elements of `ℬ j` in the image of `f` are the images of the elements
of `𝒜 j`. -/
theorem inf_range_eq_map_of_homogeneous {G : Type*} (f : V →ₗ[k] W) (𝒜 : G → Submodule k V)
    (ℬ : G → Submodule k W) (htop : ⨆ l, 𝒜 l = ⊤) (hind : iSupIndep ℬ)
    (hf : ∀ l, ∀ x ∈ 𝒜 l, f x ∈ ℬ l) (j : G) :
    ℬ j ⊓ LinearMap.range f = (𝒜 j).map f := by
  classical
  apply le_antisymm
  · rintro x ⟨hxj, y, rfl⟩
    have hy : y ∈ ⨆ l, 𝒜 l := by rw [htop]; trivial
    obtain ⟨g, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' 𝒜 y).1 hy
    refine ⟨(g j : V), (g j).2, ?_⟩
    rw [DFinsupp.sum, map_sum] at hxj ⊢
    have hsplit : ∑ l ∈ g.support, f (g l : V) =
        f (g j : V) + ∑ l ∈ g.support.erase j, f (g l : V) := by
      by_cases hj : j ∈ g.support
      · exact (Finset.add_sum_erase _ (fun l => f (g l : V)) hj).symm
      · have h0 : g j = 0 := by simpa using hj
        rw [Finset.erase_eq_of_notMem hj, h0]
        simp
    have hrest : ∑ l ∈ g.support.erase j, f (g l : V) ∈ ⨆ (l) (_ : l ≠ j), ℬ l := by
      refine Submodule.sum_mem _ fun l hl => ?_
      exact Submodule.mem_iSup_of_mem l
        (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hl) (hf l _ (g l).2))
    have hmem : ∑ l ∈ g.support.erase j, f (g l : V) ∈ ℬ j := by
      have : ∑ l ∈ g.support.erase j, f (g l : V) =
          ∑ l ∈ g.support, f (g l : V) - f (g j : V) := by
        rw [hsplit]; abel
      rw [this]
      exact Submodule.sub_mem _ hxj (hf j _ (g j).2)
    have hzero : ∑ l ∈ g.support.erase j, f (g l : V) = 0 := by
      have := (hind j).le_bot ⟨hmem, hrest⟩
      simpa using this
    rw [hsplit, hzero, add_zero]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hf j x hx, x, rfl⟩

/-- Homogeneous cycles: if `f` maps the pieces `𝒜 l`, which span, into independent pieces
`ℬ (σ l)` for an injective `σ`, then the homogeneous components of an element of the kernel
of `f` lie in the kernel: the kernel is spanned by its elements in the pieces `𝒜 l`. -/
theorem ker_eq_iSup_ker_inf_of_homogeneous {G : Type*} (f : V →ₗ[k] W) (𝒜 : G → Submodule k V)
    (ℬ : G → Submodule k W) (htop : ⨆ l, 𝒜 l = ⊤) (hind : iSupIndep ℬ) (σ : G → G)
    (hσ : Function.Injective σ) (hf : ∀ l, ∀ x ∈ 𝒜 l, f x ∈ ℬ (σ l)) :
    LinearMap.ker f = ⨆ l, LinearMap.ker f ⊓ 𝒜 l := by
  classical
  apply le_antisymm
  · intro y hy
    have hy' : y ∈ ⨆ l, 𝒜 l := by rw [htop]; trivial
    obtain ⟨g, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' 𝒜 y).1 hy'
    have hsum : ∑ l ∈ g.support, f (g l : V) = 0 := by
      have h0 := LinearMap.mem_ker.1 hy
      rwa [DFinsupp.sum, map_sum] at h0
    have hz : ∀ j, f (g j : V) = 0 := by
      intro j
      by_cases hj : j ∈ g.support
      · have hsplit := Finset.add_sum_erase _ (fun l => f (g l : V)) hj
        have hrest : ∑ l ∈ g.support.erase j, f (g l : V) ∈ ⨆ (l) (_ : l ≠ σ j), ℬ l := by
          refine Submodule.sum_mem _ fun l hl => ?_
          exact Submodule.mem_iSup_of_mem (σ l) (Submodule.mem_iSup_of_mem
            (fun e => Finset.ne_of_mem_erase hl (hσ e)) (hf l _ (g l).2))
        have hj' : f (g j : V) ∈ ⨆ (l) (_ : l ≠ σ j), ℬ l := by
          have h1 : f (g j : V) = -∑ l ∈ g.support.erase j, f (g l : V) := by
            rw [eq_neg_iff_add_eq_zero, hsplit, hsum]
          rw [h1]
          exact Submodule.neg_mem _ hrest
        have h2 := (hind (σ j)).le_bot ⟨hf j _ (g j).2, hj'⟩
        simpa using h2
      · have h0 : g j = 0 := by simpa using hj
        rw [h0]
        simp
    rw [DFinsupp.sum]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.mem_iSup_of_mem l ⟨LinearMap.mem_ker.2 (hz l), (g l).2⟩
  · exact iSup_le fun l => inf_le_left

end Subquotient

section Telescope

/-- Telescoping of an alternating sum. -/
theorem finsum_negOnePow_mul_sub_shift (z b : ℤ → ℤ) (hz : (Function.support z).Finite)
    (hb : (Function.support b).Finite) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (z i - b (i - 1)) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (z i + b i) := by
  have hsz : (Function.support fun i : ℤ => (i.negOnePow : ℤ) * z i).Finite :=
    hz.subset fun i hi => by
      simp only [Function.mem_support, ne_eq] at hi ⊢
      exact fun h0 => hi (by simp [h0])
  have hsb : (Function.support fun i : ℤ => (i.negOnePow : ℤ) * b i).Finite :=
    hb.subset fun i hi => by
      simp only [Function.mem_support, ne_eq] at hi ⊢
      exact fun h0 => hi (by simp [h0])
  have hshift : (fun i : ℤ => (i.negOnePow : ℤ) * b (i - 1)) =
      fun i : ℤ => -(((i - 1).negOnePow : ℤ) * b (i - 1)) := by
    funext i
    rw [Int.negOnePow_sub, Int.negOnePow_one]
    simp
  have hsb' : (Function.support fun i : ℤ => (i.negOnePow : ℤ) * b (i - 1)).Finite := by
    have : (Function.support fun i : ℤ => (i.negOnePow : ℤ) * b (i - 1)) =
        (Equiv.subRight (1 : ℤ)) ⁻¹' (Function.support fun i : ℤ => (i.negOnePow : ℤ) * b i) := by
      ext i
      simp [Int.negOnePow_sub]
    rw [this]
    exact hsb.preimage (Equiv.subRight (1 : ℤ)).injective.injOn
  have h1 : ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (z i - b (i - 1)) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * z i - ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * b (i - 1) := by
    rw [← finsum_sub_distrib hsz hsb']
    exact finsum_congr fun i => mul_sub _ _ _
  have h2 : ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * b (i - 1) = -∑ᶠ i : ℤ, (i.negOnePow : ℤ) * b i := by
    rw [hshift, finsum_neg_distrib]
    congr 1
    exact finsum_comp_equiv (Equiv.subRight (1 : ℤ))
      (f := fun i : ℤ => (i.negOnePow : ℤ) * b i)
  have h3 : ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (z i + b i) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * z i + ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * b i := by
    rw [← finsum_add_distrib hsz hsb]
    exact finsum_congr fun i => mul_add _ _ _
  rw [h1, h2, h3]
  ring

end Telescope

section PieceDecomposition

variable {G : Type*} {X : Type*}

/-- The coordinate pieces of the functions on a finite set of generators span. -/
theorem iSup_coordinatePiece [Finite X] (deg : X → G) :
    ⨆ j, coordinatePiece (k := k) deg j = ⊤ := by
  classical
  have := Fintype.ofFinite X
  refine eq_top_iff.2 fun f _ => ?_
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun x _ => ?_
  refine Submodule.mem_iSup_of_mem (deg x) fun y hy => ?_
  by_cases hxy : y = x
  · rw [hxy]
  · exact absurd (Pi.single_eq_of_ne hxy _) hy

/-- The coordinate pieces of the functions on a set of generators are independent. -/
theorem iSupIndep_coordinatePiece (deg : X → G) : iSupIndep (coordinatePiece (k := k) deg) := by
  intro j
  rw [Submodule.disjoint_def]
  intro f hfj hf
  let N : Submodule k (X → k) :=
    { carrier := {g | ∀ x, deg x = j → g x = 0}
      add_mem' := fun {g g'} hg hg' x hx => by simp [hg x hx, hg' x hx]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c g hg x hx => by simp [hg x hx] }
  have hle : ⨆ (l) (_ : l ≠ j), coordinatePiece (k := k) deg l ≤ N := by
    refine iSup₂_le fun l hl g hg x hx => ?_
    by_contra h0
    exact hl ((hg x h0).symm.trans hx)
  funext x
  by_contra h0
  exact h0 (hle hf x (hfj x h0))

end PieceDecomposition

section BigradedHomogeneous

variable {S : Type} [Fintype S] (bd : S → ℤ × ℤ) (D : ℕ+) (A : Matrix S S k)
  (hA : ∀ s t, A s t ≠ 0 → (bd s).1 = (bd t).1 + 1) (hAA : A * A = 0)

/-- If the matrix `A` keeps the second degree of the generators, the differential of the complex
on bigraded generators maps the piece of degree `j` into the piece of degree `j`. -/
theorem bigradedComplex_d_mem (hq : ∀ s t, A s t ≠ 0 → (bd s).2 = (bd t).2) (i : ℤ)
    (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) (f : (bigradedComplex bd A hA hAA).X i)
    (hf : f ∈ bigradedGrading bd D A hA hAA i j) :
    ((bigradedComplex bd A hA hAA).d i (i + 1)).hom f ∈
      bigradedGrading bd D A hA hAA (i + 1) j := by
  unfold bigradedComplex
  rw [generatorComplex_d_hom]
  intro x hx
  have hx' : ∑ y : BidegreeIndex bd i, A x.1 y.1 * (f : BidegreeIndex bd i → k) y ≠ 0 := hx
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
  show gradeOfInt D (bd x.1).2 = j
  rw [hq x.1 y.1 (left_ne_zero_of_mul hy)]
  exact hf y (right_ne_zero_of_mul hy)

/-- The pieces of the grading of the complex on bigraded generators span. -/
theorem iSup_bigradedGrading (i : ℤ) : ⨆ j, bigradedGrading bd D A hA hAA i j = ⊤ :=
  iSup_coordinatePiece (k := k) fun x : BidegreeIndex bd i => gradeOfInt D (bd x.1).2

/-- The pieces of the grading of the complex on bigraded generators are independent. -/
theorem iSupIndep_bigradedGrading (i : ℤ) : iSupIndep (bigradedGrading bd D A hA hAA i) :=
  iSupIndep_coordinatePiece (k := k) fun x : BidegreeIndex bd i => gradeOfInt D (bd x.1).2

/-- The terms of the complex on finitely many bigraded generators are finite-dimensional. -/
theorem finite_bigradedComplex_X (i : ℤ) : Module.Finite k ((bigradedComplex bd A hA hAA).X i) :=
  inferInstanceAs (Module.Finite k (BidegreeIndex bd i → k))

/-- The complex on finitely many bigraded generators is bounded. -/
theorem finite_setOf_nontrivial_bigradedComplex_X :
    {i : ℤ | Nontrivial ((bigradedComplex bd A hA hAA).X i)}.Finite := by
  refine (Set.finite_range fun s : S => (bd s).1).subset fun i hi => ?_
  by_contra hne
  have hempty : IsEmpty (BidegreeIndex bd i) := ⟨fun x => hne ⟨x.1, x.2⟩⟩
  have hsub : Subsingleton (BidegreeIndex bd i → k) := inferInstance
  have hi' : Nontrivial (BidegreeIndex bd i → k) := hi
  exact not_subsingleton (BidegreeIndex bd i → k) hsub

end BigradedHomogeneous

section Tower

/-- The complex with one generator in every degree and zero differential. -/
noncomputable def towerComplex : CochainComplex (ModuleCat.{u} k) ℤ :=
  generatorComplex (fun _ => Unit) (fun _ => 0) (fun _ => mul_zero 0)

/-- The grading of the tower complex: the generator of degree `i` has degree `i / D`. -/
def towerGrading (D : ℕ+) (i : ℤ) (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    Submodule k ((towerComplex (k := k)).X i) :=
  coordinatePiece (fun _ : Unit => gradeOfInt D i) j

/-- Every differential of the tower complex has the whole module as kernel. -/
theorem ker_towerComplex_d (i : ℤ) :
    LinearMap.ker ((towerComplex (k := k)).d i (i + 1)).hom = ⊤ := by
  unfold towerComplex
  exact ker_generatorComplex_d_of_eq_zero _ _ rfl

/-- Every differential of the tower complex has zero range. -/
theorem range_towerComplex_d (i : ℤ) :
    LinearMap.range ((towerComplex (k := k)).d (i - 1) i).hom = ⊥ := by
  unfold towerComplex
  exact range_generatorComplex_d_of_eq_zero _ _ rfl

/-- The piece of degree `n / D` of the term of degree `i` of the tower complex is a line for
`i = n` and zero otherwise. -/
theorem finrank_towerGrading (D : ℕ+) (i n : ℤ) :
    finrank k (towerGrading (k := k) D i (gradeOfInt D n)) = if i = n then 1 else 0 := by
  by_cases h : i = n
  · subst h
    rw [if_pos rfl]
    have h1 : towerGrading (k := k) D i (gradeOfInt D i) = ⊤ := coordinatePiece_const_self _
    rw [h1, finrank_top]
    show finrank k (Unit → k) = 1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unique]
  · rw [if_neg h]
    have h1 : towerGrading (k := k) D i (gradeOfInt D n) = ⊥ :=
      coordinatePiece_const_of_ne fun h' => h ((gradeOfInt_eq_iff D).1 h')
    rw [h1, finrank_bot]

/-- The grading of the tower complex with all its generators in degree `0`. -/
def towerConstGrading (D : ℕ+) (i : ℤ) (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    Submodule k ((towerComplex (k := k)).X i) :=
  coordinatePiece (fun _ : Unit => (0 : AddSubgroup.zmultiples ((D : ℚ)⁻¹))) j

/-- With all generators in degree `0`, the piece of degree `0` of every term of the tower
complex is a line. -/
theorem finrank_towerConstGrading_zero (D : ℕ+) (i : ℤ) :
    finrank k (towerConstGrading (k := k) D i 0) = 1 := by
  have h1 : towerConstGrading (k := k) D i 0 = ⊤ := coordinatePiece_const_self _
  rw [h1, finrank_top]
  show finrank k (Unit → k) = 1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unique]

end Tower

section GradingLaws

/-! ### The laws of a grading for the coordinate pieces -/

/-- The functions on a finite set of generators are the direct sum of their coordinate
pieces. -/
theorem isInternal_coordinatePiece {G : Type*} {X : Type*} [Finite X] [DecidableEq G]
    (deg : X → G) : DirectSum.IsInternal (coordinatePiece (k := k) deg) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_coordinatePiece deg)
    (iSup_coordinatePiece deg)

/-- Where the matrix `M i` vanishes, the differential out of degree `i` is zero. -/
theorem generatorComplex_d_hom_of_eq_zero {ι : ℤ → Type} [∀ i, Fintype (ι i)]
    (M : ∀ i, Matrix (ι (i + 1)) (ι i) k) (hM : ∀ i, M (i + 1) * M i = 0) {i : ℤ}
    (h : M i = 0) : ((generatorComplex ι M hM).d i (i + 1)).hom = 0 := by
  rw [generatorComplex_d_hom, h, Matrix.mulVecLin_zero]
  rfl

/-- Each term of the two-term complex is the direct sum of the pieces of its grading. -/
theorem isInternal_twoTermGrading {G : Type*} [DecidableEq G] (c : k) (a b : G) (i : ℤ) :
    DirectSum.IsInternal (twoTermGrading c a b i) :=
  isInternal_coordinatePiece (k := k) fun _ : TwoTermIndex i => if i = 0 then a else b

/-- The differentials of the two-term complex are homogeneous for the grading with its
generators in degrees `a` and `b`: the differential out of degree `0` raises the degree by
`-a + b`, and the others are zero. -/
theorem exists_map_twoTermGrading_le {G : Type*} [AddGroup G] (c : k) (a b : G) (i : ℤ) :
    ∃ δ : G, ∀ j : G, (twoTermGrading c a b i j).map ((twoTerm c).d i (i + 1)).hom ≤
      twoTermGrading c a b (i + 1) (j + δ) := by
  by_cases hi : i = 0
  · subst hi
    refine ⟨-a + b, fun j => ?_⟩
    rintro _ ⟨f, hf, rfl⟩ x hx
    have hfne : f ≠ 0 := fun h0 => hx (by rw [h0, map_zero]; rfl)
    obtain ⟨y, hy⟩ : ∃ y : TwoTermIndex 0, (f : TwoTermIndex 0 → k) y ≠ 0 := by
      by_contra hcon
      exact hfne (funext fun y => not_not.1 fun h => hcon ⟨y, h⟩)
    have hj : (if (0 : ℤ) = 0 then a else b) = j := hf y hy
    rw [if_pos rfl] at hj
    show (if (0 : ℤ) + 1 = 0 then a else b) = j + (-a + b)
    rw [if_neg (by norm_num), ← hj, add_neg_cancel_left]
  · refine ⟨0, fun j => ?_⟩
    have hd : ((twoTerm c).d i (i + 1)).hom = 0 :=
      generatorComplex_d_hom_of_eq_zero _ _ (twoTermMatrix_of_ne c hi)
    rw [hd, Submodule.map_zero]
    exact bot_le

section Bigraded

variable {S : Type} [Fintype S] (bd : S → ℤ × ℤ) (D : ℕ+) (A : Matrix S S k)
  (hA : ∀ s t, A s t ≠ 0 → (bd s).1 = (bd t).1 + 1) (hAA : A * A = 0)

/-- Each term of the complex on bigraded generators is the direct sum of the pieces of its
grading. -/
theorem isInternal_bigradedGrading (i : ℤ) :
    DirectSum.IsInternal (bigradedGrading bd D A hA hAA i) :=
  isInternal_coordinatePiece (k := k) fun x : BidegreeIndex bd i => gradeOfInt D (bd x.1).2

/-- If the matrix `A` keeps the second degree of the generators, the differentials of the
complex on bigraded generators are homogeneous of degree `0`. -/
theorem exists_map_bigradedGrading_le (hq : ∀ s t, A s t ≠ 0 → (bd s).2 = (bd t).2) (i : ℤ) :
    ∃ δ : AddSubgroup.zmultiples ((D : ℚ)⁻¹), ∀ j : AddSubgroup.zmultiples ((D : ℚ)⁻¹),
      (bigradedGrading bd D A hA hAA i j).map ((bigradedComplex bd A hA hAA).d i (i + 1)).hom ≤
        bigradedGrading bd D A hA hAA (i + 1) (j + δ) := by
  refine ⟨0, fun j => ?_⟩
  rw [add_zero]
  rintro _ ⟨f, hf, rfl⟩
  exact bigradedComplex_d_mem bd D A hA hAA hq i j f hf

/-- If two generators `t`, `t'` of different second degrees both map onto the generator `s`,
the differential out of their cohomological degree is not homogeneous: no single shift of the
degree fits both. -/
theorem not_exists_map_bigradedGrading_le {s t t' : S} (ht : A s t ≠ 0) (ht' : A s t' ≠ 0)
    (hne : (bd t).2 ≠ (bd t').2) {i : ℤ} (hi : (bd t).1 = i) :
    ¬ ∃ δ : AddSubgroup.zmultiples ((D : ℚ)⁻¹), ∀ j : AddSubgroup.zmultiples ((D : ℚ)⁻¹),
      (bigradedGrading bd D A hA hAA i j).map ((bigradedComplex bd A hA hAA).d i (i + 1)).hom ≤
        bigradedGrading bd D A hA hAA (i + 1) (j + δ) := by
  classical
  rintro ⟨δ, hδ⟩
  have hs : (bd s).1 = i + 1 := by rw [hA s t ht, hi]
  have hi' : (bd t').1 = i := by
    have h := hA s t' ht'
    omega
  have key : ∀ u : S, ∀ hu : (bd u).1 = i, A s u ≠ 0 →
      gradeOfInt D (bd s).2 = gradeOfInt D (bd u).2 + δ := by
    intro u hu hsu
    set y : BidegreeIndex bd i := ⟨u, hu⟩ with hy
    have hf : (Pi.single y (1 : k) : BidegreeIndex bd i → k) ∈
        bigradedGrading bd D A hA hAA i (gradeOfInt D (bd u).2) := by
      intro z hz
      have hzy : z = y := by
        by_contra hzy
        exact hz (Pi.single_eq_of_ne hzy _)
      rw [hzy]
    have hmem := hδ (gradeOfInt D (bd u).2) (Submodule.mem_map_of_mem hf)
    unfold bigradedComplex at hmem
    rw [generatorComplex_d_hom] at hmem
    refine hmem ⟨s, hs⟩ ?_
    show (bigradedMatrix bd A i).mulVec (Pi.single y (1 : k)) ⟨s, hs⟩ ≠ 0
    rw [Matrix.mulVec_single_one]
    exact hsu
  have h1 := key t hi ht
  have h2 := key t' hi' ht'
  exact hne ((gradeOfInt_eq_iff D).1 (add_right_cancel (h1.symm.trans h2)))

/-- Each term of the complex on bigraded generators with zero differential is the direct sum of
the pieces of its grading. -/
theorem isInternal_bigradedZeroGrading (i : ℤ) :
    DirectSum.IsInternal (bigradedZeroGrading (k := k) bd D i) :=
  isInternal_bigradedGrading bd D 0 _ _ i

/-- The zero differentials of the complex on bigraded generators are homogeneous of degree
`0`. -/
theorem exists_map_bigradedZeroGrading_le (i : ℤ) :
    ∃ δ : AddSubgroup.zmultiples ((D : ℚ)⁻¹), ∀ j : AddSubgroup.zmultiples ((D : ℚ)⁻¹),
      (bigradedZeroGrading (k := k) bd D i j).map
          ((bigradedZeroComplex (k := k) bd).d i (i + 1)).hom ≤
        bigradedZeroGrading bd D (i + 1) (j + δ) :=
  exists_map_bigradedGrading_le bd D 0 _ _ (fun _ _ h => absurd rfl h) i

end Bigraded

section Skew

/-! ### A differential without a degree -/

/-- The bidegrees of three generators: two in cohomological degree `0`, of the degrees `0` and
`1`, and one in cohomological degree `1`, of degree `0`. -/
def skewBidegree : Fin 3 → ℤ × ℤ :=
  ![(0, 0), (0, 1), (1, 0)]

/-- The differential that sends both generators of cohomological degree `0` to the generator of
cohomological degree `1`. -/
def skewMatrix : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 1, 0]]

/-- If the entry of `skewMatrix` in row `s` and column `t` is not zero, the first degree of `s` is
that of `t` plus one. -/
theorem skewMatrix_degree (s t : Fin 3) (h : (skewMatrix (k := k)) s t ≠ 0) :
    (skewBidegree s).1 = (skewBidegree t).1 + 1 := by
  fin_cases s <;> fin_cases t <;> simp [skewMatrix, skewBidegree] at h ⊢

/-- The square of `skewMatrix` is zero. -/
theorem skewMatrix_mul_self : (skewMatrix (k := k)) * skewMatrix = 0 := by
  ext s t
  fin_cases s <;> fin_cases t <;> simp [skewMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

end Skew

/-- Each term of the tower complex is the direct sum of the pieces of its grading. -/
theorem isInternal_towerGrading (D : ℕ+) (i : ℤ) :
    DirectSum.IsInternal (towerGrading (k := k) D i) :=
  isInternal_coordinatePiece (k := k) fun _ : Unit => gradeOfInt D i

/-- The zero differentials of the tower complex are homogeneous for its grading: they raise
the degree by `1 / D`. -/
theorem exists_map_towerGrading_le (D : ℕ+) (i : ℤ) :
    ∃ δ : AddSubgroup.zmultiples ((D : ℚ)⁻¹), ∀ j : AddSubgroup.zmultiples ((D : ℚ)⁻¹),
      (towerGrading (k := k) D i j).map ((towerComplex (k := k)).d i (i + 1)).hom ≤
        towerGrading D (i + 1) (j + δ) := by
  refine ⟨gradeOfInt D 1, fun j => ?_⟩
  have hd : ((towerComplex (k := k)).d i (i + 1)).hom = 0 :=
    generatorComplex_d_hom_of_eq_zero _ _ rfl
  rw [hd, Submodule.map_zero]
  exact bot_le

/-- Each term of the tower complex is the direct sum of the pieces of its grading with all
generators in degree `0`. -/
theorem isInternal_towerConstGrading (D : ℕ+) (i : ℤ) :
    DirectSum.IsInternal (towerConstGrading (k := k) D i) :=
  isInternal_coordinatePiece (k := k) fun _ : Unit => (0 : AddSubgroup.zmultiples ((D : ℚ)⁻¹))

/-- The zero differentials of the tower complex are homogeneous of degree `0` for its grading
with all generators in degree `0`. -/
theorem exists_map_towerConstGrading_le (D : ℕ+) (i : ℤ) :
    ∃ δ : AddSubgroup.zmultiples ((D : ℚ)⁻¹), ∀ j : AddSubgroup.zmultiples ((D : ℚ)⁻¹),
      (towerConstGrading (k := k) D i j).map ((towerComplex (k := k)).d i (i + 1)).hom ≤
        towerConstGrading D (i + 1) (j + δ) := by
  refine ⟨0, fun j => ?_⟩
  have hd : ((towerComplex (k := k)).d i (i + 1)).hom = 0 :=
    generatorComplex_d_hom_of_eq_zero _ _ rfl
  rw [hd, Submodule.map_zero]
  exact bot_le

end GradingLaws

end CochainComplex
