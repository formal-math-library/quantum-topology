/-
The average of a monomial action of a finite group, as an orthogonal projection.
-/
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Averages of monomial actions

Let a finite group `K` permute a finite set `ι` of basis states and let `P` be a set of states
that it preserves. Suppose that a phase `phase k c` is given that is multiplicative in `k` on
`P`, and that the operators `U k` send the basis vector of `c` to the phase times the basis vector
of `act k c` for `c` in `P` and kill the others. Then the average of the `U k` is an orthogonal
projection.

## Main results

* `isStarProjection_average`: the average is an orthogonal projection.
* `average_apply_eq_self_iff`: a vector supported in `P` is fixed by the average exactly when it
  moves by the phases.
-/

namespace LatticeConjectures.LevinWen

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Group K] [Fintype K] {P : ι → Prop}
  [DecidablePred P] {act : K → ι → ι} {phase : K → ι → Circle}
  {U : K → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

omit [Fintype ι] [DecidableEq ι] [Fintype K] [DecidablePred P] in
/-- The phases at a fixed state of a multiplicative family are one at the unit and the phase of
an element at the state moved by its inverse is inverse to the phase of that inverse. -/
theorem phase_mul_phase_inv (h1 : ∀ c, act 1 c = c)
    (hphase : ∀ s t c, P c → phase (s * t) c = phase s (act t c) * phase t c)
    {c : ι} (hc : P c) (s : K) : phase s (act s⁻¹ c) * phase s⁻¹ c = 1 := by
  have h := hphase 1 1 c hc
  rw [mul_one, h1, left_eq_mul] at h
  rw [← hphase s s⁻¹ c hc, mul_inv_cancel, h]

variable (h1 : ∀ c, act 1 c = c) (hact : ∀ s t c, act (s * t) c = act s (act t c))
  (hP : ∀ s c, P (act s c) ↔ P c)
  (hphase : ∀ s t c, P c → phase (s * t) c = phase s (act t c) * phase t c)
  (hU : ∀ s c, U s (EuclideanSpace.single c 1) =
    if P c then (phase s c : ℂ) • EuclideanSpace.single (act s c) 1 else 0)

include hU in
omit [Fintype ι] [Group K] [Fintype K] in
/-- The component at `c'` of the image of a basis vector under a monomial operator. -/
theorem monomial_single_apply (s : K) (c c' : ι) :
    (U s (EuclideanSpace.single c 1)).ofLp c' =
      if P c ∧ act s c = c' then (phase s c : ℂ) else 0 := by
  rw [hU]
  by_cases hc : P c
  · by_cases h : act s c = c'
    · subst h
      simp [hc]
    · simp [hc, h, Ne.symm h]
  · simp [hc]

include h1 hact hU in
omit [Fintype K] in
/-- The value of the image of a vector under a monomial operator at a moved state. -/
theorem monomial_apply_act (s : K) (ψ : EuclideanSpace ℂ ι) (c : ι) :
    (U s ψ).ofLp (act s c) = if P c then (phase s c : ℂ) * ψ.ofLp c else 0 := by
  have key : (EuclideanSpace.proj (act s c) : EuclideanSpace ℂ ι →L[ℂ] ℂ).toLinearMap ∘ₗ
      (U s).toLinearMap =
      (if P c then (phase s c : ℂ) else 0) •
        (EuclideanSpace.proj c : EuclideanSpace ℂ ι →L[ℂ] ℂ).toLinearMap := by
    apply (EuclideanSpace.basisFun ι ℂ).toBasis.ext
    intro c₁
    have hinj : act s c₁ = act s c ↔ c₁ = c := ⟨fun h => by
      simpa [← hact, h1] using congrArg (act s⁻¹) h, fun h => h ▸ rfl⟩
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, LinearMap.smul_apply, PiLp.proj_apply,
      monomial_single_apply hU, hinj]
    by_cases h : c₁ = c
    · subst h
      simp
    · simp [h, Ne.symm h]
  have h := LinearMap.congr_fun key ψ
  by_cases hc : P c
  · simpa [hc] using h
  · simpa [hc] using h

include hact hP hphase hU in
omit [Fintype K] in
/-- The monomial operators multiply as the group does. -/
theorem monomial_mul (s t : K) : U s * U t = U (s * t) := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun ι ℂ).toBasis.ext fun c => ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, mul_apply_eq_comp]
  by_cases hc : P c
  · rw [hU t, if_pos hc, map_smul, hU, if_pos ((hP t c).2 hc), hU, if_pos hc, hact, hphase s t c hc,
      smul_smul, Circle.coe_mul, mul_comm]
  · rw [hU t, if_neg hc, map_zero, hU, if_neg hc]

include h1 hact hP hphase hU in
omit [Fintype K] in
/-- The adjoint of a monomial operator is the operator of the inverse element. -/
theorem star_monomial (s : K) : star (U s) = U s⁻¹ := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun ι ℂ).toBasis.ext fun c => PiLp.ext fun c' => ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe]
  have h : (star (U s) (EuclideanSpace.single c 1)).ofLp c' =
      starRingEnd ℂ ((U s (EuclideanSpace.single c' 1)).ofLp c) := by
    have := EuclideanSpace.inner_single_left c' (1 : ℂ) (star (U s) (EuclideanSpace.single c 1))
    rw [map_one, one_mul] at this
    rw [← this, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [h, monomial_single_apply hU, monomial_single_apply hU]
  by_cases hc : act s c' = c
  · have hc' : act s⁻¹ c = c' := by rw [← hc, ← hact, inv_mul_cancel, h1]
    by_cases hp : P c
    · have hp' : P c' := (hP s c').1 (hc ▸ hp)
      rw [if_pos ⟨hp', hc⟩, if_pos ⟨hp, hc'⟩, ← Circle.coe_inv_eq_conj]
      have h2 := phase_mul_phase_inv h1 hphase hp s
      rw [hc'] at h2
      rw [inv_eq_of_mul_eq_one_right h2]
    · rw [if_neg fun h => hp (hc ▸ (hP s c').2 h.1), if_neg fun h => hp h.1, map_zero]
  · rw [if_neg fun h => hc h.2, if_neg fun h => hc (by rw [← h.2, ← hact, mul_inv_cancel, h1]),
      map_zero]

include h1 hact hP hphase hU in
/-- The average of the monomial operators is an orthogonal projection. -/
theorem isStarProjection_average :
    IsStarProjection ((Fintype.card K : ℂ)⁻¹ • ∑ s, U s) where
  isIdempotentElem := by
    have h : (∑ s, U s) * ∑ t, U t = (Fintype.card K : ℂ) • ∑ s, U s := by
      rw [Finset.sum_mul]
      have hs : ∀ s, U s * ∑ t, U t = ∑ t, U t := fun s => by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t => monomial_mul hact hP hphase hU s t
      simp [hs, ← Nat.cast_smul_eq_nsmul ℂ]
    have h' : ∀ a : ℂ, (a • ∑ s, U s) * (a • ∑ s, U s) = (a * a) • ((∑ s, U s) * ∑ s, U s) :=
      fun a => ContinuousLinearMap.ext fun x => by
        simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul]
    rw [IsIdempotentElem, h', h, smul_smul]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_one]
  isSelfAdjoint := by
    have hs : ∑ s, star (U s) = ∑ s, U s := by
      simp only [star_monomial h1 hact hP hphase hU]
      exact Fintype.sum_equiv (Equiv.inv K) _ _ fun _ => rfl
    simp only [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint] at hs ⊢
    rw [LinearIsometryEquiv.map_smulₛₗ, map_sum, hs]
    simp

include h1 hact hP hphase hU in
/-- A vector that vanishes outside a set `R` of states inside `P` is fixed by the average exactly
when it moves by the phases. -/
theorem average_apply_eq_self_iff {R : ι → Prop} (hR : ∀ c, R c → P c)
    (hRact : ∀ s c, R (act s c) ↔ R c) {ψ : EuclideanSpace ℂ ι}
    (hψ : ∀ c, ¬R c → ψ.ofLp c = 0) :
    ((Fintype.card K : ℂ)⁻¹ • ∑ s, U s) ψ = ψ ↔
      ∀ s c, R c → ψ.ofLp (act s c) = phase s c * ψ.ofLp c := by
  constructor
  · intro h s c hc
    have hfix : U s ψ = ψ := by
      conv_lhs => rw [← h]
      conv_rhs => rw [← h]
      simp only [smul_apply, map_smul, sum_apply, map_sum, ← mul_apply_eq_comp,
        monomial_mul hact hP hphase hU]
      exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t => rfl)
    conv_lhs => rw [← hfix]
    rw [monomial_apply_act h1 hact hU, if_pos (hR c hc)]
  · intro h
    have hfix : ∀ s, U s ψ = ψ := fun s => PiLp.ext fun c' => by
      have hc' : c' = act s (act s⁻¹ c') := by rw [← hact, mul_inv_cancel, h1]
      rw [hc', monomial_apply_act h1 hact hU]
      generalize act s⁻¹ c' = c
      by_cases hc : R c
      · rw [if_pos (hR c hc), h s c hc]
      · rw [hψ c hc, hψ _ fun h => hc ((hRact s c).1 h), mul_zero, ite_self]
    simp only [smul_apply, sum_apply, hfix, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := K)) : (_ : ℂ) ≠ 0), one_smul]

end LatticeConjectures.LevinWen
