/-
Invertible functions on an open part of a vector space that is stable under scalars.
-/
import Canon.Lemmas.Algebra.MvPolynomialFactors
import Canon.Lemmas.FurtherProofs.TwistedModuli.UnitValues
import Canon.Lemmas.FurtherProofs.TwistedPicard.FactorialOpen
import Canon.Lemmas.FurtherProofs.TwistedPicard.FibreFunctions
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weights of invertible functions

An invertible function on an open part of a vector space is a quotient of polynomials without zeros
there.  If the open part is stable under scalars, these are homogeneous, so that the scalars act on
the function with a weight.

## Main definitions

* `TwistedPicard.IsWeight`: the weight of a function.

## Main results

* `TwistedPicard.exists_isWeight`: invertible functions have a weight.
-/

open CategoryTheory AlgebraicGeometry Scheme.ValuedPoints StatementNotions StatementNotions.SchemePoints

noncomputable section

namespace TwistedPicard

section Polynomial

open Polynomial

/-- A complex polynomial without zeros off the origin has at most one coefficient. -/
theorem coeff_eq_zero_or_coeff_eq_zero {f : ℂ[X]} (hf : ∀ c, c ≠ 0 → f.eval c ≠ 0) {i j : ℕ}
    (hij : i ≠ j) : f.coeff i = 0 ∨ f.coeff j = 0 := by
  have h1 : f.roots = Multiset.replicate f.roots.card 0 :=
    Multiset.eq_replicate.2 ⟨rfl, fun c hc => by
      by_contra h
      exact hf c h (isRoot_of_mem_roots hc)⟩
  have h2 := (IsAlgClosed.splits f).eq_prod_roots
  rw [h1, Multiset.map_replicate, Multiset.prod_replicate, C_0, sub_zero] at h2
  rw [h2, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  grind

end Polynomial

open MvPolynomial

/-- A polynomial without zeros at the multiples of the vectors of a dense set is homogeneous. -/
theorem exists_isHomogeneous {σ : Type*} {P : MvPolynomial σ ℂ} {S : Set (σ → ℂ)}
    (hS : ∀ Q : MvPolynomial σ ℂ, (∀ v ∈ S, eval v Q = 0) → Q = 0)
    (hP : ∀ v ∈ S, ∀ c : ℂ, c ≠ 0 → eval (c • v) P ≠ 0) : ∃ n, P.IsHomogeneous n := by
  by_cases h : ∃ i, homogeneousComponent i P ≠ 0
  · obtain ⟨i, hi⟩ := h
    have h1 (j : ℕ) (hj : j ≠ i) : homogeneousComponent j P = 0 := by
      refine (mul_eq_zero.1 (hS (homogeneousComponent i P * homogeneousComponent j P)
        fun v hv => ?_)).resolve_left hi
      let f : Polynomial ℂ := ∑ k ∈ Finset.range (P.totalDegree + 1),
        Polynomial.monomial k (eval v (homogeneousComponent k P))
      have hf (c : ℂ) : f.eval c = eval (c • v) P := by
        conv_rhs => rw [← sum_homogeneousComponent P]
        rw [Polynomial.eval_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.eval_monomial, eval_smul_of_isHomogeneous
          (homogeneousComponent_isHomogeneous k P), mul_comm]
      have hk (k : ℕ) : f.coeff k = eval v (homogeneousComponent k P) := by
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs with h
        · rfl
        · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
      have h2 := coeff_eq_zero_or_coeff_eq_zero (f := f)
        (fun c hc => (hf c).trans_ne (hP v hv c hc)) hj
      rw [hk, hk] at h2
      rw [map_mul]
      exact mul_eq_zero.2 h2.symm
    refine ⟨i, ?_⟩
    rw [← sum_homogeneousComponent P]
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    obtain rfl | hj := eq_or_ne j i
    · exact homogeneousComponent_isHomogeneous j P
    · rw [h1 j hj]
      exact isHomogeneous_zero _ _ _
  · refine ⟨0, ?_⟩
    push Not at h
    rw [← sum_homogeneousComponent P, Finset.sum_eq_zero fun i _ => h i]
    exact isHomogeneous_zero _ _ _

variable {σ : Type} (Y : (Spec (.of (MvPolynomial σ ℂ))).Opens)

/-- An open part of a vector space as a complex scheme. -/
abbrev part : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Y.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ))))

theorem locallyOfFiniteType_part [Finite σ] : LocallyOfFiniteType (part Y).hom := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  exact inferInstanceAs (LocallyOfFiniteType (_ ≫ _))

variable {Y}

/-- A complex point of an open part of a vector space lies at a vector. -/
def IsAt (p : analyticPoints (part Y)) (v : σ → ℂ) : Prop :=
  p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom (aeval v).toRingHom)

/-- Every complex point has coordinates. -/
theorem exists_isAt (p : analyticPoints (part Y)) : ∃ v, IsAt p v := by
  obtain ⟨f, hf⟩ := Spec.map_surjective (p.1 ≫ Y.ι)
  have h : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ)) ≫ f = 𝟙 _ := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, hf, Category.assoc, Spec.map_id]
    exact toHom_comp p
  refine ⟨fun i => f (X i), hf.symm.trans (congrArg Spec.map ?_)⟩
  ext i
  · exact (ConcreteCategory.congr_hom h i).trans (aeval_C _ i).symm
  · exact (aeval_X (R := ℂ) (fun i => f (X i)) i).symm

/-- A polynomial has no zero at a point exactly when it has none at the vector. -/
theorem IsAt.mem_pointsIn_basicOpen_iff {p : analyticPoints (part Y)} {v : σ → ℂ} (h : IsAt p v)
    (Q : MvPolynomial σ ℂ) :
    p ∈ pointsIn (Y.ι ⁻¹ᵁ PrimeSpectrum.basicOpen Q) ↔ eval v Q ≠ 0 := by
  have h1 : Y.ι (basePoint p) = (Spec.map (CommRingCat.ofHom (aeval v).toRingHom)) default := by
    rw [← h]
    rfl
  rw [mem_pointsIn_iff]
  change Y.ι (basePoint p) ∈ PrimeSpectrum.basicOpen Q ↔ _
  rw [h1]
  rfl

/-- Polynomials are determined by their values at the points of a nonempty open set. -/
theorem eq_zero_of_forall_eval_eq_zero [Finite σ] {U : (part Y).left.Opens}
    (hU : (U : Set (part Y).left).Nonempty) {Q : MvPolynomial σ ℂ}
    (hQ : ∀ (p : analyticPoints (part Y)) v, p ∈ pointsIn U → IsAt p v → eval v Q = 0) : Q = 0 := by
  by_contra h
  obtain ⟨x, hx⟩ := hU
  have : Nonempty Y.toScheme := ⟨x⟩
  have := isIntegral_of_isOpenImmersion Y.ι
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have := locallyOfFiniteType_part Y
  have h1 := (basicOpen_eq_bot_iff _).not.2
    ((map_ne_zero_iff _ (functionOn_injective Y.ι U)).2 h)
  rw [basicOpen_functionOn, ← ne_eq, TopologicalSpace.Opens.ne_bot_iff_nonempty] at h1
  obtain ⟨p, hp⟩ := exists_mem_pointsIn (X := part Y) h1
  obtain ⟨v, hv⟩ := exists_isAt p
  exact (hv.mem_pointsIn_basicOpen_iff Q).1 (pointsIn_mono inf_le_right hp)
    (hQ p v (pointsIn_mono inf_le_left hp) hv)

/-- The scalars act on a function with the weight `k`. -/
def IsWeight {U : (part Y).left.Opens} (u : Γ((part Y).left, U)) (k : ℤ) : Prop :=
  ∀ (p p' : analyticPoints (part Y)) v (c : ℂ), c ≠ 0 → IsAt p v → IsAt p' (c • v) →
    p ∈ pointsIn U → p' ∈ pointsIn U → evalOrZero u p' = c ^ k * evalOrZero u p

/-- **The weight** of an invertible function on an open set that is stable under scalars. -/
theorem exists_isWeight [Finite σ] {U : (part Y).left.Opens}
    (hU : (U : Set (part Y).left).Nonempty) (hc : ∀ (p : analyticPoints (part Y)) v (c : ℂ), c ≠ 0 →
      p ∈ pointsIn U → IsAt p v → ∃ p' ∈ pointsIn U, IsAt p' (c • v)) {u : Γ((part Y).left, U)}
    (hu : IsUnit u) : ∃ k : ℤ, IsWeight u k := by
  obtain ⟨P, Q, hPQ⟩ := TwistedModuli.exists_eval_eq_of_isUnit hu
  have h1 {F : MvPolynomial σ ℂ} (hF : ∀ (p : analyticPoints (part Y)) v, p ∈ pointsIn U →
      IsAt p v → eval v F ≠ 0) : ∃ n, F.IsHomogeneous n :=
    exists_isHomogeneous (S := {v | ∃ p ∈ pointsIn U, IsAt (Y := Y) p v})
      (fun Q hQ => eq_zero_of_forall_eval_eq_zero hU fun p v hp hv => hQ v ⟨p, hp, hv⟩)
      fun v ⟨p, hp, hv⟩ c hc' => by
        obtain ⟨p', hp', hv'⟩ := hc p v c hc' hp hv
        exact hF p' _ hp' hv'
  obtain ⟨n, hn⟩ := h1 fun p v hp hv => (hPQ p (aeval v) hv hp).1
  obtain ⟨m, hm⟩ := h1 fun p v hp hv => (hPQ p (aeval v) hv hp).2.1
  refine ⟨n - m, fun p p' v c hc hv hv' hp hp' => ?_⟩
  obtain ⟨-, h2, h3⟩ := hPQ p (aeval v) hv hp
  obtain ⟨-, h2', h3'⟩ := hPQ p' (aeval (c • v)) hv' hp'
  simp only [aeval_eq_eval, eval_smul_of_isHomogeneous hn,
    eval_smul_of_isHomogeneous hm] at h2 h2' h3 h3'
  refine mul_left_cancel₀ h2' ?_
  rw [zpow_sub₀ hc, zpow_natCast, zpow_natCast, h3', ← h3]
  field_simp

/-- The weight of a product. -/
theorem IsWeight.mul {U : (part Y).left.Opens} {u u' : Γ((part Y).left, U)} {k l : ℤ}
    (hu : IsWeight u k) (hu' : IsWeight u' l) : IsWeight (u * u') (k + l) :=
  fun p p' v c h0 hv hv' hp hp' => by
    rw [evalOrZero_mul _ _ hp, evalOrZero_mul _ _ hp', hu p p' v c h0 hv hv' hp hp',
      hu' p p' v c h0 hv hv' hp hp', zpow_add₀ h0]
    ring

end TwistedPicard
