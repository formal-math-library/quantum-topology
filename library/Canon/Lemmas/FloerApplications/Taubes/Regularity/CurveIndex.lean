/-
The index of a holomorphic curve and the index of its normal operator.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.CurveIndex
import Canon.Lemmas.FloerApplications.Taubes.Regularity.ChernSum
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Potential
import Canon.Lemmas.FloerApplications.Taubes.Surface.IndexSum

/-!
# The index of a curve with critical points

The normal operator of a holomorphic curve, on functions and over the critical points, has an index
which is smaller than the index of the curve by at least twice the number of critical points.

## Main results

* `FarFloer.Taubes.HasSurfaceIndex.unique`
* `FarFloer.Taubes.IsTransverseFrame.add_two_mul_le`
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- The index of an operator on a punctured surface is unique. -/
theorem HasSurfaceIndex.unique {M : Type u} {v : Parametrisation M} [T1Space v.Domain]
    {σ : v.Domain → ℤˣ} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {n n' : ℤ}
    (h : HasSurfaceIndex v σ X T n) (h' : HasSurfaceIndex v σ X T n') : n = n' := by
  obtain ⟨hD, -, -, h1⟩ := hasSurfaceIndex_iff.1 h
  obtain ⟨_, -, -, h2⟩ := hasSurfaceIndex_iff.1 h'
  exact h1.symm.trans h2

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {n m : ℤ}

/-- **The index of a curve** is at least that of its normal operator on functions and twice the
number of its critical points. -/
theorem IsTransverseFrame.add_two_mul_le [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : IsTransverseFrame α J.1 v σ l e X T A)
    (h : HasSurfaceIndex v σ X T n) (hm : HasCurveIndex α J.1 v m) :
    n + 2 * (v.interior \ immersedPart v).ncard ≤ m := by
  have hJ := J.2
  have : CompactSpace v.Domain := hv.isCurve.1
  have : T2Space v.Domain := hv.isCurve.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.isCurve.2.2.2.1
  obtain ⟨ψ, k, hψ, hk⟩ := hv.exists_turns
  obtain ⟨C, d, hC⟩ := hψ.exists_isFrameOn
  obtain ⟨φ, x, τ, θ, i, hφ, hx, hi⟩ := hψ.exists_flow hα hn hJ hC
  -- the potential near the punctures
  obtain ⟨T', hT', hT'e⟩ := exists_isSurfacePotential_of_section hα hn hv.isCurve hv.isSmoothAlong
    hv.normalPart_ne_zero hv.isPullbackAt hψ.contMDiff hψ.contact_apply hC hk hv.isSurfaceField
    hφ hx
  have hfin := finite_diff_immersedPart hα hn hv.isCurve
  have hT (z) (hz : z ∈ immersedPart v) : T z = T' z := by
    ext1 w
    have h1 (T : v.Domain → ℂ →L[ℝ] ℂ) : surfaceOperator v X T (fun _ => w) z = T z w := by
      obtain ⟨L, hL, h⟩ := surfaceOperator_of_mem (X := X) (T := T) (f := fun _ => w) hz.1
      have h0 : L = 0 := hL.trans mfderiv_const
      rw [h, h0, zero_apply, zero_apply, mul_zero, zero_add, zero_add]
    rw [← h1, ← h1, ← hv.sectionVariation_eq _ contMDiffOn_const z hz,
      hT'e _ contMDiffOn_const z hz]
  have hT1 : IsSurfacePotential v σ l T (fun p => turnedLoop (k p) fun t =>
      asymptoticPotential α J.1 ψ φ (x p) (τ p) (t + θ p)) := by
    refine ⟨hv.isSurfacePotential.contMDiffOn, hT'.isSymmetricLoop, fun p hp =>
      (hT'.tendsto p hp).congr' ?_⟩
    filter_upwards [nhdsNE_le_cofinite p (hfin.union v.punctures.finite_toSet).compl_mem_cofinite]
      with z hz
    rw [hT z (by_contra fun h => hz (.inl ⟨fun h' => hz (.inr h'), h⟩))]
  have h1 := h.unique (hasSurfaceIndex_sum hv.isSurfaceField hT1 fun p hp =>
    hasLoopIndex_turnedLoop (hi p hp).2 (k p) (θ p))
  -- the relative Chern number
  obtain ⟨c, hc⟩ := exists_hasRelativeChernNumber (u := v) hα hψ.contMDiff hψ.contact_apply
    ⟨hv.isCurve.2.2.2.1, hv.isCurve.1, hv.isCurve.2.1, hv.isCurve.2.2.2.2.1, fun p hp =>
      ⟨σ p, C p, d p, (hC p hp).1, (hC p hp).2.1, fun y _ => hψ.contMDiff.continuous.continuousAt⟩⟩
  obtain ⟨a, ha, rfl⟩ := hv.exists_eq_sum_sub hα hn hψ hk hc (Z := hfin.toFinset) (by simp)
  have h2 := hm.unique hα hJ hv.isCurve ⟨ψ, σ, C, d, l, i, X, _, hψ.contMDiff, hψ.contact_apply,
    fun p hp => ⟨(hC p hp).1, (hi p hp).1⟩, hv.isSurfaceField, hc, rfl⟩
  have h3 : ((v.interior \ immersedPart v).ncard : ℤ) ≤ ∑ z ∈ hfin.toFinset, (a z : ℤ) := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
    push_cast
    exact Finset.sum_le_sum fun z hz => by exact_mod_cast ha z hz
  have h4 : ∑ p ∈ v.punctures, (σ p : ℤ) * (i p - 2 * k p - l p) =
      ∑ p ∈ v.punctures, (σ p : ℤ) * (l p + i p) -
        2 * ∑ p ∈ v.punctures, (σ p : ℤ) * (k p + l p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith

end FarFloer.Taubes
