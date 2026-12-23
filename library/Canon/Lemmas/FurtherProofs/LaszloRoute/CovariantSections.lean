/-
The vacua of covariantly constant sections are horizontal.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.HorizontalSections

/-!
# The vacua of covariantly constant sections

If a connection moves the sections of horizontal vacua by numbers, the sections that it moves by
numbers are the sections of horizontal vacua.

## Main result

* `LaszloRoute.MovesVacua.exists_isHorizontalAt`
-/

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace LaszloRoute

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- **The vacua of covariantly constant sections are horizontal.** -/
theorem MovesVacua.exists_isHorizontalAt (hu : MovesVacua Q hN k u)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) {W : Set ℝ}
    {κ : ℝ → Q.Total → List (RootFactor N) → ℂ} (hκ : IsComparisonFamily Q hN c hc.1 W κ)
    {S : ℝ → IrrTotal Q → ℂ}
    (hS : ∀ t, S t ∈ Q.verlindeFibre k (c t) (hc.1 t) ∧ S t ≠ 0)
    (hSd : ∀ t, ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => S τ p)
      (u (c t) (markingVelocity c t) (S t) p + a * S t p) t) {t₀ : ℝ} (ht₀ : t₀ ∈ W) :
    ∃ ψ : ℝ → Module.Dual ℂ (vacuumModule hN k), ∀ᶠ t in 𝓝 t₀,
      IsSectionOf hN k (c t) (κ t) (ψ t) (S t) ∧
        IsHorizontalAt hN k (fun τ => mirrorMarking (c τ)) ψ t := by
  obtain ⟨U, d, F, ht₀', hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k (c := c) (t₀ := t₀)
    (.of_forall hc.1) (.of_forall fun t x i j => (hc.2 x i j).contDiffAt)
  obtain ⟨s, hs⟩ := hκ.exists_frame hc.2 hF
  have hsF : ∀ t ∈ W ∩ U, ∀ i, s i t ∈ Q.verlindeFibre k (c t) (hc.1 t) ∧
      IsSectionOf hN k (c t) (κ t) (F i t) (s i t) := fun t ht i =>
    ⟨((hs t ht).1 i).1, ((hs t ht).1 i).2.2⟩
  obtain ⟨O, x, m, hO, htO, hOU, hm, hmS⟩ := exists_coefficients (F := s)
    (hκ.isOpen.inter hF.isOpen) ⟨ht₀, ht₀'⟩ (fun i p t ht =>
      (((hs t ht).1 i).2.1.contDiffAt p).contDiffWithinAt) (hs _ ⟨ht₀, ht₀'⟩).2.1
  let f (i : Fin d) (t : ℝ) : ℂ := ∑ j, m i j t * S t (x j)
  have hSf : ∀ t ∈ O, S t = ∑ i, f i t • s i t := fun t ht =>
    hmS t ht _ ((hs t (hOU ht)).2.2 (hS t).1)
  refine ⟨fun t => ∑ i, f i t • F i t, ?_⟩
  filter_upwards [hO.mem_nhds htO] with t ht
  have htU := hOU ht
  obtain ⟨a, ha⟩ := hu.exists_hasDerivAt hκ hc.2 hF hsF (γ := id) (e := 1) (t := t)
    (fun τ => by simp) htU (hs t htU).2.1
  obtain ⟨b, hb⟩ := hSd t
  have hfd : ∀ i, HasDerivAt (f i) (deriv (f i) t) t := fun i =>
    (DifferentiableAt.fun_sum fun j _ => (((hm i j).contDiffAt (hO.mem_nhds ht)).differentiableAt
      (by simp)).fun_mul (hb (x j)).differentiableAt).hasDerivAt
  -- the coefficients are multiplied with one number
  have hf : ∀ i, deriv (f i) t = (b - a) * f i t := fun i => by
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hs t htU).2.1
      (fun i => deriv (f i) t - (b - a) * f i t) (funext fun p => ?_) i)
    have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hfd i).fun_mul (ha i p)
    have h2 := (h1.congr_of_eventuallyEq (f₁ := fun τ => S τ p) ((hO.eventually_mem ht).mono
      fun τ hτ => by simp [hSf τ hτ])).unique (hb p)
    rw [hSf t ht] at h2
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id, Pi.zero_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib] at h2 ⊢
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hSf t ht ▸ IsSectionOf.sum_smul (fun i => (hsF t htU i).2) _, ⟨?_, fun h0 => (hS t).2 ?_⟩,
    hF.exists_isVectorFieldLift htU.2, fun v ℓ hv hℓ => ?_⟩
  · rw [← hF.span_eq t htU.2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [hSf t ht]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Fintype.linearIndependent_iff.1 (hF.linearIndependent t htU.2) _ h0 i, zero_smul]
  · obtain ⟨a', ha'⟩ := hF.hasDerivAt id contDiff_id t htU.2 v ℓ hv hℓ
    refine ⟨a' + (b - a), fun w => ?_⟩
    have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hfd i).fun_mul (ha' i w)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine h1.congr_deriv ?_
    simp only [hf, id, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

end LaszloRoute

end
