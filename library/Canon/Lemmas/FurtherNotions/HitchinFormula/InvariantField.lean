/-
A closed surface of genus at least two has no holomorphic vector field.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.EichlerField

/-!
# Holomorphic vector fields of a closed surface

The product of a holomorphic vector field and a holomorphic differential is a holomorphic function,
hence constant.  In genus at least two there are two independent differentials, so the field is
zero.  The field of a real matrix that commutes with the group of the surface is invariant, so only
the scalars do.

## Main results

* `FurtherNotions.HitchinFormula.eqOn_zero_of_field`
* `FurtherNotions.HitchinFormula.eq_smul_one_of_conj_eq`
-/

open Complex Matrix Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- An invariant holomorphic function is constant. -/
theorem eqOn_const_of_invariant {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} (h : IsProperCocompact ι)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, F (moebius (ι γ) z) = F z) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : F z = F I := by
  have hU := isOpen_upperHalfPlaneSet
  have hd : ∀ w ∈ upperHalfPlaneSet, dz F w = deriv F w ∧ dzbar F w = 0 := fun w hw =>
    have h1 := (hF.differentiableAt (hU.mem_nhds hw)).hasDerivAt.hasFDerivAt
    dz_eq_of_hasFDerivAt (h1.restrictScalars ℝ) fun v => by simp
  have key : ∀ w ∈ upperHalfPlaneSet, deriv F w = 0 := fun w hw => by
    rw [← (hd w hw).1]
    exact (harmonic_coboundary_eq_zero (R := (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ))) h (X := 0) (P := F)
      (fun γ w hw => by simp [hFγ γ w hw]) ((hF.contDiffOn hU).restrict_scalars ℝ)
      ((hF.deriv hU).congr fun w hw => (hd w hw).1)
      (fun v => (differentiableOn_const 0).congr fun w hw => by simp [(hd w hw).2]) hw).1
  exact eqOn_of_hasDerivAt (q := 0) (G := fun _ => F I)
    (fun w hw => (hF.differentiableAt (hU.mem_nhds hw)).hasDerivAt.congr_deriv (key w hw))
    (fun w _ => hasDerivAt_const w _) rfl hz

variable {g : ℕ} {ι : RelatorGroup g →* SL(2, ℝ)}

/-- **A closed surface of genus at least two has no holomorphic vector field.** -/
theorem eqOn_zero_of_field (hg : 2 ≤ g) (h : IsProperCocompact ι) {V : ℂ → ℂ}
    (hV : DifferentiableOn ℂ V upperHalfPlaneSet) (hVγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      V (moebius (ι γ) z) = deriv (moebius (ι γ)) z * V z) : EqOn V 0 upperHalfPlaneSet := by
  have hU := isOpen_upperHalfPlaneSet
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hfin : Module.finrank ℂ (differentials ι) = g := finrank_differentials h
  have := Module.nontrivial_of_finrank_pos (R := ℂ) (M := differentials ι) (by omega)
  have hconst : ∀ q : differentials ι, ∀ z ∈ upperHalfPlaneSet, V z * q.1 z = V I * q.1 I :=
    fun q z hz => eqOn_const_of_invariant h (F := fun z => V z * q.1 z) (hV.mul q.2.1)
      (fun γ z hz => by
        have h0 := automorphyFactor_ne_zero (ι γ) hz
        rw [hVγ γ z hz, q.2.2.1 γ z hz, deriv_moebius_eq _ hz]
        field_simp) hz
  obtain ⟨q, hq, hVq⟩ : ∃ q : differentials ι, q ≠ 0 ∧
      ∀ z ∈ upperHalfPlaneSet, V z * q.1 z = 0 := by
    obtain ⟨p, hp⟩ := exists_ne (0 : differentials ι)
    by_cases h0 : V I * p.1 I = 0
    · exact ⟨p, hp, fun z hz => (hconst p z hz).trans h0⟩
    obtain ⟨p₁, hq⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) (by omega) hp
    refine ⟨(V I * p₁.1 I) • p - (V I * p.1 I) • p₁, fun hn => h0 ?_, fun z hz => ?_⟩
    · have h1 := LinearIndependent.pair_iff.1 hq (V I * p₁.1 I) (-(V I * p.1 I))
        (by rw [neg_smul, ← sub_eq_add_neg, hn])
      exact neg_eq_zero.1 h1.2
    · have h1 := hconst p z hz
      have h2 := hconst p₁ z hz
      simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (V I * p₁.1 I) * h1 - (V I * p.1 I) * h2
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, q.1 z₀ ≠ 0 := by
    by_contra! hn
    exact hq (Subtype.ext (funext hn))
  have hz₀U : z₀ ∈ upperHalfPlaneSet := by_contra fun hn => hz₀ (q.2.2.2 z₀ hn)
  refine (hV.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    convex_upperHalfPlaneSet.isPreconnected hz₀U ?_
  filter_upwards [hU.mem_nhds hz₀U, (q.2.1.differentiableAt
    (hU.mem_nhds hz₀U)).continuousAt.eventually_ne hz₀] with z hz hzq
  exact (mul_eq_zero.1 (hVq z hz)).resolve_right hzq

/-- **Only scalars commute with the group of a closed surface** of genus at least two. -/
theorem eq_smul_one_of_conj_eq (hg : 2 ≤ g) (h : IsProperCocompact ι)
    {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : ∀ γ, (ι γ).1 * X * (ι γ)⁻¹.1 = X) : X = X 0 0 • 1 := by
  have h1 := eqOn_zero_of_field hg h (V := fun z => (complexify X * fieldMatrix z).trace) (by
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, fieldMatrix]
    simp
    fun_prop) fun γ z hz => by
      rw [← trace_mul_fieldMatrix_moebius _ _ hz, hX]
  have h2 : ∀ y : ℝ, 0 < y → X 0 1 + X 1 0 * y ^ 2 = 0 ∧ X 0 0 * y - X 1 1 * y = 0 := fun y hy => by
    have h3 := h1 (show I * y ∈ upperHalfPlaneSet by simpa [upperHalfPlaneSet] using hy)
    have h4 := congrArg re h3
    have h5 := congrArg im h3
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, fieldMatrix, mul_pow] at h4 h5
    norm_cast at h4 h5
    exact ⟨h4, by linarith⟩
  have h3 := h2 1 one_pos
  have h4 := h2 2 two_pos
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end FurtherNotions.HitchinFormula
