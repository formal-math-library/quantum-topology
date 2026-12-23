/-
Maps of orbits to orbits adjusted along the target flow.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Adjusting times

A local diffeomorphism which sends orbits to orbits stays one when its values are pushed along
the target flow by a smooth time, as long as the new time along an orbit keeps moving.

## Main results

* `HandleCalculus.isLocalDiffeomorphAt_flow_adjust`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {X' : M' → EuclideanSpace ℝ (Fin n)}
  {φ' : ℝ → M' → M'}

/-- A local diffeomorphism carrying the orbit of `x` to an orbit, pushed along the flow by a
smooth time, is a local diffeomorphism if the new time along the orbit has nonzero speed. -/
theorem isLocalDiffeomorphAt_flow_adjust (hφ : IsFlowOf φ X) (hφ' : IsFlowOf φ' X') {G : M → M'}
    {Δ : M → ℝ} {x : M} (hG : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ G x)
    (hΔ : ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ Δ z) (hX : X x ≠ 0) {θ : ℝ → ℝ} {κ e : ℝ}
    (hθ0 : θ 0 = 0) (hθ : HasDerivAt θ κ 0)
    (horb : ∀ᶠ s in 𝓝 (0 : ℝ), G (φ s x) = φ' (θ s) (G x))
    (he : HasDerivAt (fun s => θ s + Δ (φ s x)) e 0) (he0 : e ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z => φ' (Δ z) (G z)) x := by
  -- reduce to a time which vanishes at the point
  suffices h0 : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z => φ' (Δ z - Δ x) (G z)) x by
    refine (h0.comp (K := 𝓡 n) (P := M')
      (hφ'.isLocalDiffeomorph_time (Δ x) _)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    rw [comp_apply, ← hφ'.map_add, add_sub_cancel]
  have hsm : ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun z => φ' (Δ z - Δ x) (G z)) z := by
    obtain ⟨P, hxP, hPG⟩ := hG
    filter_upwards [P.open_source.mem_nhds hxP, hΔ] with z hz hΔz
    exact hφ'.contMDiff.contMDiffAt.comp z ((hΔz.sub contMDiffAt_const).prodMk
      (IsLocalDiffeomorphAt.contMDiffAt ⟨P, hz, hPG⟩))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hsm ?_
  set dG := differential (𝓡 n) (𝓡 n) G x
  set dΔ := differential (𝓡 n) 𝓘(ℝ, ℝ) Δ x
  have hGd : MDifferentiableAt (𝓡 n) (𝓡 n) G x := hG.contMDiffAt.mdifferentiableAt (by simp)
  have hΔd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) Δ x := hΔ.self_of_nhds.mdifferentiableAt (by simp)
  have horbit := hφ.isIntegralCurve x 0
  simp only [hφ.map_zero] at horbit
  have hGX : dG (X x) = κ • X' (G x) := by
    have h1 := HasMFDerivAt.comp (0 : ℝ) (f := fun s => φ s x) (g := G)
      (by rw [hφ.map_zero]; exact hGd.hasMFDerivAt) horbit
    have h2 := HasMFDerivAt.comp (0 : ℝ) (f := θ) (g := fun r => φ' r (G x))
      (hφ'.isIntegralCurve (G x) (θ 0)) hθ.hasFDerivAt.hasMFDerivAt
    have h3 := h1.congr_of_eventuallyEq (f₁ := (fun r => φ' r (G x)) ∘ θ)
      (horb.mono fun s hs => hs.symm)
    have h4 := DFunLike.congr_fun (h3.mfderiv.symm.trans h2.mfderiv) (1 : ℝ)
    change dG ((1 : ℝ) • X x) = ((1 : ℝ) • κ : ℝ) • X' (φ' (θ 0) (G x)) at h4
    simpa [hθ0, hφ'.map_zero] using h4
  have hΔX : e = κ + dΔ (X x) := by
    have h1 := HasMFDerivAt.comp (0 : ℝ) (f := fun s => φ s x) (g := Δ)
      (by rw [hφ.map_zero]; exact hΔd.hasMFDerivAt) horbit
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 : HasDerivAt (fun s => Δ (φ s x)) (dΔ (X x)) 0 := by
      have h3 : HasFDerivAt (fun s => Δ (φ s x))
          (dΔ.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X x))) 0 := h1
      simpa using h3.hasDerivAt
    exact he.unique (hθ.add h2)
  -- the differential of the flow at time zero adds the field
  set P : ℝ × M' → M' := fun q => φ' q.1 q.2
  have hP : ∀ (a : ℝ) (w : EuclideanSpace ℝ (Fin n)),
      differential (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) P (0, G x) (a, w) = a • X' (G x) + w := by
    intro a w
    refine (mfderiv_prod_eq_add_apply (p := ((0 : ℝ), G x)) (v := (a, w))
      (hφ'.contMDiff.mdifferentiable (by simp) _)).trans ?_
    have h1 := (hφ'.isIntegralCurve (G x) 0).mfderiv
    simp only [h1, hφ'.map_zero]
    have h2 : (fun z : M' => φ' 0 z) = id := funext hφ'.map_zero
    rw [h2, mfderiv_id]
    rfl
  have hF : HasMFDerivAt (𝓡 n) (𝓡 n) (fun z => φ' (Δ z - Δ x) (G z)) x
      ((differential (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) P (0, G x)).comp (dΔ.prod dG)) :=
    HasMFDerivAt.comp x (g := P) (f := fun z => (Δ z - Δ x, G z))
      (by rw [sub_self]; exact (hφ'.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt)
      (((hΔd.hasMFDerivAt.sub (hasMFDerivAt_const (Δ x) x)).congr_mfderiv (sub_zero _)).prodMk
        hGd.hasMFDerivAt)
  rw [hF.mfderiv]
  have hX' : X' (G x) ≠ 0 ∧ κ ≠ 0 := by
    have hne : dG (X x) ≠ 0 := fun h0 => hX <|
      (hG.mfderivToContinuousLinearEquiv (by simp)).injective
        (show dG (X x) = dG 0 by rw [map_zero, h0])
    rw [hGX] at hne
    exact ⟨right_ne_zero_of_smul hne, left_ne_zero_of_smul hne⟩
  set D := (differential (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) P (0, G x)).comp (dΔ.prod dG)
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    change differential (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) P (0, G x) (dΔ v, dG v) = 0 at hv
    rw [hP] at hv
    have hvX : v = (-(dΔ v) / κ) • X x :=
      (hG.mfderivToContinuousLinearEquiv (by simp)).injective (show dG v = dG _ by
        rw [map_smul, hGX, smul_smul, div_mul_cancel₀ _ hX'.2, neg_smul]
        exact eq_neg_of_add_eq_zero_right hv)
    obtain ⟨c, rfl⟩ : ∃ c, v = c • X x := ⟨_, hvX⟩
    rw [map_smul, map_smul, hGX, smul_smul, smul_eq_mul, ← add_smul, smul_eq_zero] at hv
    have hc : c * e = 0 := by
      rw [hΔX, mul_add]
      linarith [hv.resolve_right hX'.1]
    rw [(mul_eq_zero.1 hc).resolve_right he0, zero_smul]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

end HandleCalculus

end
