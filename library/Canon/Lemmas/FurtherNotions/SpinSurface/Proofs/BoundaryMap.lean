/-
The result of surgery on a framed link is the smooth boundary of the 2-handlebody of the link.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.Kirby.SurgerySolidTorus
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.BoundaryExterior

/-!
# The boundary map of a 2-handlebody

Surgery on a framed link in the 3-sphere gives a 3-manifold `M`, and 2-handles attached to the
4-ball along the same link give a 4-manifold `W`.  The boundary of `W` is the manifold `M`: both
are smooth, contain the exterior of the link and are filled by the same solid tori, so a
homeomorphism that is the identity on the exterior becomes a diffeomorphism, with no change away
from the tori.

## Main results

* `FurtherNotions.SpinSurface.exists_preserves_diffeomorph`: two results of surgery along one tube are
  diffeomorphic relative to a given part of the exterior.
* `FurtherNotions.SpinSurface.exists_isBoundary_eqOn`, `FurtherNotions.SpinSurface.exists_isBoundaryMap`:
  every result of surgery is the boundary of every 2-handlebody of the tube.
* `FurtherNotions.SpinSurface.exists_twoHandlebodyData_isBoundaryMap`: such a 2-handlebody exists.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module Kirby

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ}

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink}

section Uniqueness

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N}

/-- The inclusion of the exterior is smooth near each point off the closed tube. -/
theorem eventually_contMDiffAt (hg : IsSurgeryExterior L T M o g)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ T.closedTube) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y := by
  have hU : IsOpen T.closedTubeᶜ := T.isClosed_closedTube.isOpen_compl
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hg.2.2.1.contMDiffAt (hU.mem_nhds hy)

/-- The inclusion of the exterior is a local diffeomorphism off the closed tube. -/
theorem isLocalDiffeomorphAt (hg : IsSurgeryExterior L T M o g)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ T.closedTube) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x :=
  (hg.2.2.2 x hx).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
    (eventually_contMDiffAt hg hx)

/-- **Surgery along a tube is unique.**  Two results of surgery along one tube are diffeomorphic
with their orientations, by a diffeomorphism that is the identity on a given closed part of the
exterior. -/
theorem exists_preserves_diffeomorph (hg : IsSurgeryExterior L T M o g)
    (hg' : IsSurgeryExterior L T N o' g') {P : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hP : IsClosed P) (hPT : Disjoint P T.closedTube) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, o.Preserves o' Φ ∧ ∀ x ∈ P, Φ (g x) = g' x := by
  obtain ⟨h, hh⟩ := hg.2.1
  obtain ⟨h', hh'⟩ := hg'.2.1
  have := hg.t2Space
  have := Trace.connectedSpace_boundary_attachingMap T
  have := Trace.compactSpace_boundary_attachingMap T
  have : CompactSpace M := h.symm.compactSpace
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  have hsub : ∀ x, x ∉ T.closedTube → x ∉ T.openTube := fun x hx h =>
    hx (interior_subset (T.interior_closedTube ▸ h))
  let F : M ≃ₜ N := h.trans h'.symm
  have hF : ∀ x, x ∉ T.openTube → F (g x) = g' x := fun x hx =>
    h'.symm_apply_eq.2 (Subtype.ext ((hh x hx).trans (hh' x hx).symm))
  -- near the exterior the homeomorphism is smooth
  have hev : ∀ x, x ∉ T.closedTube → ∀ᶠ y in 𝓝 x, F (g y) = g' y := fun x hx => by
    filter_upwards [T.isClosed_closedTube.isOpen_compl.mem_nhds hx] with y hy
    exact hF y (hsub y hy)
  have hreg : ∀ x, x ∉ T.closedTube → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (g x) := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorphAt hg hx)
      (isLocalDiffeomorphAt hg' hx) (hev x hx)
  -- enlarge the closed set by a ball of the exterior
  obtain ⟨x₀, hx₀⟩ := exists_notMem_closedTube T
  obtain ⟨K, hK, hKc, hKT⟩ := exists_mem_nhds_isClosed_subset
    (T.isClosed_closedTube.isOpen_compl.mem_nhds hx₀)
  have hoff : ∀ x ∈ P ∪ K, x ∉ T.closedTube := by
    rintro x (hx | hx)
    · exact hPT.notMem_of_mem_left hx
    · exact hKT hx
  have hcl : IsClosed (g '' (P ∪ K)) := by
    refine ((hP.union hKc).isCompact.image_of_continuousOn ?_).isClosed
    exact hg.2.2.1.continuousOn.mono hoff
  obtain ⟨Φ, hΦ⟩ := BordismPresentation.exists_diffeomorph_eqOn_of_boundary (I := 𝓡 3) (by simp) F
    (fun x => ⟨fun _ => BoundarylessManifold.isInteriorPoint,
      fun _ => BoundarylessManifold.isInteriorPoint⟩) hcl
    (fun x hx => (hx BoundarylessManifold.isInteriorPoint).elim)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact hreg x (hoff x hx))
  have hΦg : ∀ x ∈ P ∪ K, Φ (g x) = g' x := fun x hx =>
    (hΦ (mem_image_of_mem g hx)).trans (hF x (hsub x (hoff x hx)))
  refine ⟨Φ, fun y => ?_, fun x hx => hΦg x (Or.inl hx)⟩
  have h₀ : o.PreservesAt o' Φ (g x₀) := by
    refine (hg.2.2.2 x₀ hx₀).of_comp_right (ψ := Φ) ?_ ?_ ?_
    · refine (hg'.2.2.2 x₀ hx₀).congr_of_eventuallyEq ?_
      filter_upwards [hK] with x hx
      exact (hΦg x (Or.inr hx)).symm
    · exact Φ.contMDiff.mdifferentiable (by simp) _
    · exact (eventually_contMDiffAt hg hx₀).self_of_nhds.mdifferentiableAt (by simp)
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun z _ => Φ.isLocalDiffeomorph z) (mem_univ _) (mem_univ y)

end Uniqueness

section Handlebody

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {φ : Trace (attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **Surgery bounds the 2-handlebody.**  A result `M` of surgery along a tube is the oriented
boundary of every 2-handlebody of the tube, by a smooth map that is the inclusion of the sphere on
a given closed part of the exterior. -/
theorem exists_isBoundary_eqOn (hg : IsSurgeryExterior L T M o g)
    (hW : IsTwoHandlebodyData oW T φ b η) {P : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hP : IsClosed P) (hPT : Disjoint P T.closedTube) :
    ∃ j : M → W, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧ o.IsBoundary j oW ∧ ∀ x ∈ P, j (g x) = b x := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 4 W
  obtain ⟨oN, γ, hoN, hγ, hN⟩ := exists_isBoundary_isSurgeryExterior hg.1 hW
  obtain ⟨Φ, hΦ, hΦP⟩ := exists_preserves_diffeomorph hg hN hP hPT
  refine ⟨Subtype.val ∘ Φ, fun x => ?_, ?_, fun x hx => ?_⟩
  · exact ((Manifold.contMDiffWithinAt_boundary_iff (m := 3)
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 4 W)).1
        (Φ.contMDiff x).contMDiffWithinAt).contMDiffAt Filter.univ_mem
  · exact hoN.comp_of_preserves (Φ.contMDiff.of_le (by simp)) Φ.toHomeomorph.isEmbedding
      Φ.surjective hΦ
  · rw [comp_apply, hΦP x hx]
    exact hγ x fun h => hPT.notMem_of_mem_left hx (interior_subset (T.interior_closedTube ▸ h))

/-- A result of surgery along a tube is the boundary of every 2-handlebody of the tube, by a map
that is the inclusion of the sphere off the tubes of radius `2`. -/
theorem exists_isBoundaryMap (hg : IsSurgeryExterior L T M o g)
    (hW : IsTwoHandlebodyData oW T φ b η) :
    ∃ j : M → W, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧ IsBoundaryMap o oW T g b j := by
  have hU : IsOpen (⋃ i, T i '' univ ×ˢ ball (0 : ℂ) 2) :=
    isOpen_iUnion fun i => T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)
  obtain ⟨j, hj, hjo, hjP⟩ := exists_isBoundary_eqOn hg hW hU.isClosed_compl
    (disjoint_compl_left_iff_subset.2 (iUnion_mono fun i =>
      image_mono (prod_mono_right (closedBall_subset_ball (by norm_num)))))
  exact ⟨j, hj, hjo, fun x hx => hjP x (by simpa using hx)⟩

end Handlebody

/-- **The 2-handlebody of a surgery exists**: a result of surgery on a framed link is the oriented
boundary of a compact smooth 4-manifold, the ball with a 2-handle attached along each component,
compatibly with the inclusions of the exterior of the link. -/
theorem exists_twoHandlebodyData_isBoundaryMap {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : IsSurgeryExterior L T M o g) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (φ : Trace (attachingMap T) ≃ₜ W)
      (b : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W) (j : M → W),
      IsTwoHandlebodyData oW T φ b η ∧ ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧
        IsBoundaryMap o oW T g b j := by
  obtain ⟨W, _, _, _, _, _, oW, b, η, φ, hW⟩ := exists_compact_twoHandlebodyData_of_tube T
  obtain ⟨j, hj, hj'⟩ := exists_isBoundaryMap hg hW
  exact ⟨W, _, inferInstance, inferInstance, _, inferInstance, oW, φ, b, η, j, hW, hj, hj'⟩

end FurtherNotions.SpinSurface

end
