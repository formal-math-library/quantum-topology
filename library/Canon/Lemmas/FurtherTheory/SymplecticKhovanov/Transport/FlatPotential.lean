/-
The flat Kähler potential on the slice.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Lines
import Canon.Lemmas.Symplectic.LiouvilleForm

/-!
# The flat Kähler potential on the slice

Seidel and Smith construct rescaled parallel transport for every exact Kähler form `-ddᶜψ` whose
potential `ψ` is proper and bounded below, with `‖∇ψ‖² ≤ ρ ψ` for some `ρ`, and has, over a compact
set of the base, a compact set of critical points on the fibres.  The flat form of the matrices of
the slice is of this kind.

## Main results

* `SeidelSmith.Transport.IsTameFamily.isCompact_critical`
* `SeidelSmith.flatPotential_conditions`
-/

open EmbeddedKahler Function Set SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff InnerProductSpace

namespace SeidelSmith

/-- The critical points of the norm on the members of a tame family form a compact set over a
compact set of parameters. -/
theorem Transport.IsTameFamily.isCompact_critical {B E W : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {G : B × E → W} {O K : Set B} (h : IsTameFamily G O) (hK : IsCompact K) (hKO : K ⊆ O) :
    IsCompact {p : B × E | p.1 ∈ K ∧ p.2 ∈ level G p.1 ∧
      ∀ v ∈ tangent (level G p.1) p.2, ⟪p.2, v⟫_ℂ = 0} := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨R, hR⟩ := h.exists_bound K hKO hK
  obtain ⟨Λ, Z, N, C, hL, -, -, -, hN⟩ := h.exists_isLift hK hKO
  have hS : {p : B × E | p.1 ∈ K ∧ p.2 ∈ level G p.1 ∧
      ∀ v ∈ tangent (level G p.1) p.2, ⟪p.2, v⟫_ℂ = 0} =
      {p | p.1 ∈ K} ∩ {p | G p = 0} ∩ {p | Z p = 0} := by
    ext p
    simp only [mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    refine and_congr_right fun hp => and_congr_right fun hG => ?_
    have hpN : p ∈ N := hN p.1 hp p.2 hG
    have ht := h.mem_tangent_iff (hKO hp) (y := p.2) hG
    have hZ : ∀ v, Transport.slope G p v = 0 → ⟪Z p, v⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * ⟪p.2, v⟫_ℂ := by
      intro v hv
      have := hL.inner_radial p hpN v hv
      rwa [inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_eq_zero] at this
    constructor
    · intro hc
      refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
      have h1 := hL.slope_radial p hpN
      rw [hZ _ h1, hc _ ((ht _).2 h1), mul_zero]
    · intro hc v hv
      have h1 := hZ v ((ht v).1 hv)
      rw [hc, inner_zero_left] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (by norm_num)
  refine (hK.prod (isCompact_closedBall (0 : E) R)).of_isClosed_subset ?_ fun p hp =>
    ⟨hp.1, mem_closedBall_zero_iff.2 (hR p.1 hp.1 p.2 hp.2.1 fun v hv =>
      hp.2.2 v ((h.mem_tangent_iff (hKO hp.1) hp.2.1 v).2 hv))⟩
  rw [hS]
  exact ((hK.isClosed.preimage continuous_fst).inter
    (isClosed_eq h.contDiff.continuous continuous_const)).inter
      (isClosed_eq hL.contDiff_radial.continuous continuous_const)

/-- **The flat Kähler form of the slice is one for which the source constructs transport.**  Its
potential `ψ(y) = ‖y‖² / 4` is proper and bounded below, the form `-ddᶜψ` is the Kähler form of the
matrices, the gradient satisfies `‖∇ψ‖² ≤ ψ`, and the critical points of `ψ` on the fibres map
properly to the configurations of distinct points. -/
theorem flatPotential_conditions {n : ℕ} (hn : 1 ≤ n) {ψ : Slice n → ℝ}
    (hψ : ∀ y, ψ y = ‖y‖ ^ 2 / 4) :
    (∀ a, IsCompact {y | ψ y ≤ a}) ∧ (∀ y, 0 ≤ ψ y) ∧
      (∀ y v w : Slice n, symplecticForm v w =
        fderiv ℝ (fun z => fderiv ℝ ψ z (Complex.I • v)) y w -
          fderiv ℝ (fun z => fderiv ℝ ψ z (Complex.I • w)) y v) ∧
      (∀ y, ‖fderiv ℝ ψ y‖ ^ 2 ≤ ψ y) ∧
      ∀ K : Set (Fin (2 * n) → ℂ), IsCompact K → (∀ μ ∈ K, Injective μ) →
        IsCompact {p : (Fin (2 * n) → ℂ) × Slice n | p.1 ∈ K ∧ p.2 ∈ fibre n p.1 ∧
          ∀ v ∈ tangent (fibre n p.1) p.2, fderiv ℝ ψ p.2 v = 0} := by
  have hd : ∀ y v, fderiv ℝ ψ y v = (⟪y, v⟫_ℂ).re / 2 := fun y v => by
    let := InnerProductSpace.rclikeToReal ℂ (Slice n)
    have h : HasFDerivAt ψ ((1 / 4 : ℝ) • (2 • innerSL ℝ y)) y :=
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun z => by rw [hψ]; ring)
    rw [h.fderiv]
    simp [real_inner_eq_re_inner ℂ]
    ring
  have := FiniteDimensional.proper ℂ (Slice n)
  refine ⟨fun a => ?_, fun y => ?_, fun y v w => ?_, fun y => ?_, fun K hK hi => ?_⟩
  · refine (isCompact_closedBall (0 : Slice n) (1 + 4 * |a|)).of_isClosed_subset ?_ fun y hy => ?_
    · simp only [hψ]
      exact isClosed_le (by fun_prop) continuous_const
    · have h1 : ‖y‖ ^ 2 / 4 ≤ a := hψ y ▸ hy
      rw [mem_closedBall_zero_iff]
      nlinarith [le_abs_self a, abs_nonneg a, norm_nonneg y, sq_nonneg (‖y‖ - 1)]
  · rw [hψ]
    positivity
  · have h1 := fun u => funext fun z => (liouvilleForm_eq_neg_dc hψ z u 0).1
    rw [← (liouvilleForm_eq_neg_dc hψ y v w).2.2, h1 v, h1 w, fderiv_fun_neg, fderiv_fun_neg]
    simp only [neg_apply]
    ring
  · have h1 : ‖fderiv ℝ ψ y‖ ≤ ‖y‖ / 2 := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun v => by
        rw [hd, norm_div, Real.norm_two, div_mul_eq_mul_div]
        gcongr
        exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm y v)
    rw [hψ]
    nlinarith [norm_nonneg (fderiv ℝ ψ y)]
  · have h := Transport.isTameFamily_fibreEquation hn
    have h1 := h.isCompact_critical hK hi
    simp only [Transport.level_fibreEquation hn] at h1
    refine (congrArg IsCompact (Set.ext fun p => and_congr_right fun hp => and_congr_right fun hy =>
      ?_)).mpr h1
    have ht := h.mem_tangent_iff (hi p.1 hp) (y := p.2)
      ((Transport.level_fibreEquation hn p.1).symm ▸ hy)
    rw [Transport.level_fibreEquation hn] at ht
    constructor
    · intro hc v hv
      have h2 := hc v hv
      have h3 := hc (Complex.I • v) ((ht _).2 (by rw [map_smul, (ht v).1 hv, smul_zero]))
      have h4 : ⟪p.2, Complex.I • v⟫_ℂ = Complex.I * ⟪p.2, v⟫_ℂ :=
        inner_smul_right (𝕜 := ℂ) (E := Slice n) p.2 v Complex.I
      rw [hd] at h2 h3
      rw [h4, Complex.I_mul_re] at h3
      exact Complex.ext (by simpa using h2) (by simpa using h3)
    · intro hc v hv
      rw [hd, hc v hv, Complex.zero_re, zero_div]

end SeidelSmith
