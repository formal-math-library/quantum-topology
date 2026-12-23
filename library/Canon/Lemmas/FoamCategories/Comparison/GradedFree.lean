/-
Homogeneous elements of graded free modules over polynomial rings.
-/
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Graded free modules over polynomial rings

The basis of a free module over a polynomial ring carries labels and degrees.  Maps that keep
homogeneous elements homogeneous commute with the projections to them, so a homogeneous value of
such a map has a homogeneous preimage.

* `FoamCat.gradedPiece`: the homogeneous elements of a label and a degree.
* `FoamCat.gradedProjection`: the projection to them.
* `FoamCat.gradedProjection_map`: homogeneous maps commute with the projections.
-/

open MvPolynomial

namespace FoamCat

variable {k σ τ I J A B : Type*} [CommRing k] (w : σ → ℤ) (lbl : I → A) (deg : I → ℤ)

/-- The combinations of the basis elements of label `a` with homogeneous coefficients, of total
degree `j`. -/
def gradedPiece (a : A) (j : ℤ) : Submodule k (I →₀ MvPolynomial σ k) where
  carrier := {x | ∀ i, (lbl i ≠ a → x i = 0) ∧ IsWeightedHomogeneous w (x i) (j - deg i)}
  add_mem' {x y} hx hy i :=
    ⟨fun h => by simp [(hx i).1 h, (hy i).1 h], by simpa using (hx i).2.add (hy i).2⟩
  zero_mem' i := ⟨fun _ => rfl, by simpa using isWeightedHomogeneous_zero k w _⟩
  smul_mem' c x hx i := by
    refine ⟨fun h => by simp [(hx i).1 h], ?_⟩
    rw [Finsupp.smul_apply]
    exact (weightedHomogeneousSubmodule k w _).smul_mem c (hx i).2

variable {w lbl deg}

/-- A homogeneous multiple of a homogeneous element is homogeneous. -/
theorem smul_mem_gradedPiece {a : A} {j e : ℤ} {p : MvPolynomial σ k}
    (hp : IsWeightedHomogeneous w p e) {x : I →₀ MvPolynomial σ k}
    (hx : x ∈ gradedPiece w lbl deg a j) : p • x ∈ gradedPiece w lbl deg a (e + j) := fun i => by
  refine ⟨fun h => by simp [(hx i).1 h], ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul, add_sub_assoc]
  exact hp.mul (hx i).2

/-- A basis element is homogeneous of its label and degree. -/
theorem single_one_mem_gradedPiece (i : I) :
    Finsupp.single i (1 : MvPolynomial σ k) ∈ gradedPiece w lbl deg (lbl i) (deg i) := fun i' => by
  by_cases h : i = i'
  · subst h
    exact ⟨fun h => absurd rfl h, by simpa using isWeightedHomogeneous_one k w⟩
  · rw [Finsupp.single_eq_of_ne' h]
    exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k w _⟩

variable (w lbl deg) [DecidableEq A]

/-- The projection to the homogeneous elements of a label and a degree. -/
noncomputable def gradedProjection (a : A) (j : ℤ) :
    (I →₀ MvPolynomial σ k) →ₗ[k] (I →₀ MvPolynomial σ k) :=
  Finsupp.lsum k fun i => if lbl i = a then
    Finsupp.lsingle i ∘ₗ weightedHomogeneousComponent w (j - deg i) else 0

variable {w lbl deg}

/-- The coefficients of a projection. -/
theorem gradedProjection_apply (a : A) (j : ℤ) (x : I →₀ MvPolynomial σ k) (i : I) :
    gradedProjection w lbl deg a j x i =
      if lbl i = a then weightedHomogeneousComponent w (j - deg i) (x i) else 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
    split_ifs <;> simp
  | single i' c =>
    rw [gradedProjection, Finsupp.lsum_single]
    by_cases h : i' = i
    · subst h
      split_ifs <;> simp
    · split_ifs <;> simp [h]

/-- A projection lands in its homogeneous elements. -/
theorem gradedProjection_mem (a : A) (j : ℤ) (x : I →₀ MvPolynomial σ k) :
    gradedProjection w lbl deg a j x ∈ gradedPiece w lbl deg a j := fun i => by
  rw [gradedProjection_apply]
  split_ifs with h
  · exact ⟨fun hne => absurd h hne, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k w _⟩

/-- A projection fixes its homogeneous elements and kills the others. -/
theorem gradedProjection_of_mem {a a' : A} {j j' : ℤ} {x : I →₀ MvPolynomial σ k}
    (hx : x ∈ gradedPiece w lbl deg a' j') :
    gradedProjection w lbl deg a j x = if a = a' ∧ j = j' then x else 0 := by
  ext1 i
  rw [gradedProjection_apply]
  split_ifs with h₁ h₂ h₂
  · rw [h₂.2, (hx i).2.weightedHomogeneousComponent_same]
  · rw [Finsupp.zero_apply]
    by_cases ha : a = a'
    · exact (hx i).2.weightedHomogeneousComponent_ne _
        fun e => h₂ ⟨ha, sub_left_inj.1 e⟩
    · rw [(hx i).1 fun e => ha (h₁ ▸ e), map_zero]
  · exact ((hx i).1 fun e => h₁ (e.trans h₂.1.symm)).symm
  · rw [Finsupp.zero_apply]

omit [DecidableEq A] in
/-- Maps that agree on all homogeneous elements are equal. -/
theorem ext_gradedPiece {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : (I →₀ MvPolynomial σ k) →ₗ[k] M}
    (h : ∀ a j, ∀ x ∈ gradedPiece w lbl deg a j, f x = g x) : f = g := by
  refine Finsupp.lhom_ext fun i p => ?_
  induction p using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [← mul_one (monomial μ c), ← smul_eq_mul, ← Finsupp.smul_single]
    exact h _ _ _ (smul_mem_gradedPiece (isWeightedHomogeneous_monomial w μ c rfl)
      (single_one_mem_gradedPiece i))
  | add p q hp hq => rw [Finsupp.single_add, map_add, map_add, hp, hq]

omit [DecidableEq A] in
/-- A map that is semilinear over a homogeneous homomorphism and homogeneous on the basis is
homogeneous. -/
theorem map_mem_gradedPiece {v : τ → ℤ} {lbl' : J → B} {deg' : J → ℤ}
    {φ : MvPolynomial σ k →+* MvPolynomial τ k}
    (hφ : ∀ p e, IsWeightedHomogeneous w p e → IsWeightedHomogeneous v (φ p) e)
    {T : (I →₀ MvPolynomial σ k) →ₛₗ[φ] (J →₀ MvPolynomial τ k)} {f : A → B} {γ : ℤ}
    (hT : ∀ i, T (Finsupp.single i 1) ∈ gradedPiece v lbl' deg' (f (lbl i)) (deg i + γ))
    {a : A} {j : ℤ} {x : I →₀ MvPolynomial σ k} (hx : x ∈ gradedPiece w lbl deg a j) :
    T x ∈ gradedPiece v lbl' deg' (f a) (j + γ) := by
  classical
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine sum_mem fun i hi => ?_
  have hl : lbl i = a := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hi ((hx i).1 h)
  rw [← mul_one (x i), ← smul_eq_mul, ← Finsupp.smul_single, map_smulₛₗ, ← hl,
    show j + γ = (j - deg i) + (deg i + γ) by ring]
  exact smul_mem_gradedPiece (hφ _ _ (hx i).2) (hT i)

variable [DecidableEq B] {v : τ → ℤ} {lbl' : J → B} {deg' : J → ℤ}

/-- Homogeneous maps commute with the projections. -/
theorem gradedProjection_map {T : (I →₀ MvPolynomial σ k) →ₗ[k] (J →₀ MvPolynomial τ k)}
    {f : A → B} (hf : Function.Injective f) {γ : ℤ}
    (hT : ∀ a j, ∀ x ∈ gradedPiece w lbl deg a j, T x ∈ gradedPiece v lbl' deg' (f a) (j + γ))
    (a : A) (j : ℤ) (x : I →₀ MvPolynomial σ k) :
    gradedProjection v lbl' deg' (f a) (j + γ) (T x) = T (gradedProjection w lbl deg a j x) := by
  refine LinearMap.congr_fun (ext_gradedPiece (w := w) (lbl := lbl) (deg := deg)
    (f := gradedProjection v lbl' deg' (f a) (j + γ) ∘ₗ T)
    (g := T ∘ₗ gradedProjection w lbl deg a j) fun a' j' y hy => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gradedProjection_of_mem (hT a' j' y hy),
    gradedProjection_of_mem hy]
  simp only [hf.eq_iff, add_left_inj]
  split_ifs <;> simp

end FoamCat
