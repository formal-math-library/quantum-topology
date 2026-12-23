/-
Orbit spaces of involutions as manifolds with a surface of cone angle `π`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.OrbitSpace

/-!
# The orbit space of the involution of a branched double cover

If the orbits of an involution are the fibres of a branched double cover, then the orbit space is
the manifold with cone angle `π` along the branch set.

## Main result

* `FurtherProofs.Orbifold.SmoothInvolution.exists_homeomorph`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M}

/-- Branched double covers are open. -/
theorem ConeStructure.isOpenMap_of_isCoverAt {π : N → M} (hE : finrank ℝ E = finrank ℝ F)
    (hπ : ∀ y, D.IsCoverAt I π y) : IsOpenMap π := by
  let p (y : N) : ConeManifold D := π y
  refine (isOpenMap_iff_nhds_le.2 fun y => ?_ : IsOpenMap p)
  obtain ⟨φ, h1, -, -, -, h2⟩ := (hπ y).exists_openPartialHomeomorph
    (ConeManifold.isCoverAt _) (OrbifoldSpace.proj_lift (X := ConeManifold D) _) hE rfl
  have h3 : p =ᶠ[𝓝 y] (OrbifoldSpace.proj : _ → ConeManifold D) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds h1] with u hu using (h2 u hu).symm
  rw [Filter.map_congr h3, ← Filter.map_map, φ.map_nhds_eq h1,
    OrbifoldSpace.isOpenMap_proj.map_nhds_eq OrbifoldSpace.continuous_proj.continuousAt, h2 y h1]

variable [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **The quotient of a branched double cover** by its involution is the manifold with the cone
angle `π` along the branch set. -/
theorem SmoothInvolution.exists_homeomorph (ι : SmoothInvolution I N) {π : N → M}
    (hE : finrank ℝ E = finrank ℝ F) (hπ : ∀ y, D.IsCoverAt I π y) (hs : Surjective π)
    (h : ∀ {y z}, π y = π z ↔ z = y ∨ z = ι.toFun y) :
    ∃ q : ι.OrbitSpace ≃ₜ M, (∀ y, q (ι.orbit y) = π y) ∧
      ∀ x, OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) I 𝓘(ℝ, F) q x := by
  let _ := ι.mulAction
  have h1 := ι.isFiniteQuotient
  have hc : Continuous π := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨k, w, -, hw⟩ := hπ y
    exact hw.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
  let g : ι.OrbitSpace → M := Quotient.lift π fun y z hyz =>
    h.2 (orbit_eq_iff.1 (Quotient.sound hyz))
  have hg (y : N) : g (ι.orbit y) = π y := rfl
  have hgi : Bijective g := by
    refine ⟨fun x x' hx => ?_, fun y => ?_⟩
    · obtain ⟨y, rfl⟩ := h1.surjective x
      obtain ⟨y', rfl⟩ := h1.surjective x'
      exact orbit_eq_iff.2 (h.1 hx)
    · obtain ⟨z, rfl⟩ := hs y
      exact ⟨ι.orbit z, rfl⟩
  have hgo : IsOpenMap g := .of_comp h1.continuous h1.surjective
    (D.isOpenMap_of_isCoverAt hE hπ)
  let q : ι.OrbitSpace ≃ₜ M := (Equiv.ofBijective g hgi).toHomeomorphOfContinuousOpen
    (hc.quotient_lift _) hgo
  refine ⟨q, hg, fun x => ?_⟩
  let q' : ι.OrbitSpace ≃ₜ ConeManifold D := q
  exact D.isLocalDiffeomorphAt ι.isSharp ConeManifold.isSharp (j := q'.toOpenPartialHomeomorph)
    (mem_univ x) (π := q) (π' := id) (fun _ _ => rfl) (injOn_id _) (hπ _)
      (ConeManifold.isCoverAt _) hE rfl

end FurtherProofs.Orbifold
