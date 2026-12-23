/-
The surface of a tube with tunnels as a smooth surface with a collar.
-/
import Canon.Bridge.Proofs.Heegaard.HandlebodyBicollar
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Lemmas.Manifold3.SmoothHandlebodyOpens
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.FillingSplitting

/-!
# The collar of the surface of a tube with tunnels

If the exterior of a tube with tunnels is a smooth handlebody, the surface of the tube with
tunnels is an oriented smooth surface with a product neighbourhood in the complement of the knot,
and the same surface and neighbourhood serve in every filling.

## Main definitions and results

* `FloerAnalysis.Surgery.SurfaceCollar`: such a surface with its neighbourhood.
* `FloerAnalysis.Surgery.exists_surfaceCollar`: existence.
* `FloerAnalysis.Surgery.SurfaceCollar.mem_upperBody_iff`: it serves in every filling.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y}

/-- The oriented surface `X` with the product neighbourhood `C` in the complement of the knot is
the surface of the tube `T` with the tunnels `φ`, the exterior on the non-positive side. -/
structure SurfaceCollar (oY : Manifold.Orientation (𝓡 3) Y) (T : Knot.Tube K)
    (φ : Fin t → E3 → Y) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → Y) : Prop where
  /-- The neighbourhood is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C
  /-- The neighbourhood is injective. -/
  injective : Injective C
  /-- It preserves orientation. -/
  preserves : (oX.prod lineOrientation).Preserves oY C
  /-- It avoids the knot. -/
  mem_complement : ∀ z, C z ∈ K.complement
  /-- The exterior is on the non-positive side. -/
  mem_exterior_iff : ∀ x u, C (x, u) ∈ tunnelExterior T φ ↔ u ≤ 0
  /-- The tube with tunnels is on the non-negative side. -/
  mem_body_iff : ∀ x u, C (x, u) ∈ tunnelBody T φ ↔ 0 ≤ u
  /-- At height zero it is the surface of the tube with tunnels. -/
  range_level : range (level C) = frontier (tunnelBody T φ)

/-- **The surface of a tube with tunnels has a collar**, if the exterior is a handlebody. -/
theorem exists_surfaceCollar (oY : Manifold.Orientation (𝓡 3) Y)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → Y), SurfaceCollar oY T φ oX C := by
  set f := Bridge.defectFunction (t + 1) with hf
  obtain ⟨u, hu⟩ := Bridge.exists_isSideBicollar_of_isSmoothHandlebody
    (hH.preimage_opens K.complement tunnelExterior_subset_complement)
  set C : f.ZeroSet × ℝ → Y := Subtype.val ∘ u with hC
  have hCd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C := fun z =>
    (hu.isLocalDiffeomorph z).comp _ _ (Manifold.isLocalDiffeomorph_subtype_val K.complement _)
  have hCi : Injective C := Subtype.val_injective.comp hu.injective
  have hCmem : ∀ z, C z ∈ K.complement := fun z => (u z).2
  have hext : ∀ x r, C (x, r) ∈ tunnelExterior T φ ↔ r ≤ 0 := hu.mem_iff
  have hlev : range (level C) = frontier (tunnelBody T φ) := by
    rw [← frontier_tunnelExterior hφ]
    have hfr := hu.frontier_eq
    replace hfr : Subtype.val ⁻¹' frontier (tunnelExterior T φ) = range fun p => u (p, 0) :=
      (K.complement.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_frontier_eq_frontier_preimage
        continuous_subtype_val _).trans hfr
    have hsub : frontier (tunnelExterior T φ) ⊆ range (Subtype.val : K.complement → Y) := by
      rw [Subtype.range_coe]
      exact (isClosed_closure.frontier_subset).trans tunnelExterior_subset_complement
    rw [← image_preimage_eq_of_subset hsub, hfr, ← range_comp]
    rfl
  have hconn : IsPathConnected (Surface.StandardModel.carrier (t + 1)) :=
    Surface.StandardModel.isPathConnected_carrier _
  have : ConnectedSpace f.ZeroSet := by
    have h := hconn.isConnected
    rw [Surface.StandardModel.carrier_eq_zeroSet] at h
    exact isConnected_iff_connectedSpace.1 h
  obtain ⟨c⟩ := f.nonempty_levelCollar
    ((Surface.StandardModel.carrier_eq_zeroSet (t + 1)) ▸
      (Surface.StandardModel.isCompact_carrier (t + 1)).isBounded)
  obtain ⟨o₀, -⟩ := c.exists_orientation
  obtain ⟨oX, hoX⟩ := exists_orientation_preserves_collar
    (Manifold.Orientation.ofOther o₀) oY hCd
  refine ⟨f.ZeroSet, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oX, C, hCd, hCi, hoX, hCmem, hext, fun x r => ?_, hlev⟩
  constructor
  · intro hb
    by_contra hr
    have h2 : C (x, r) ∈ frontier (tunnelBody T φ) :=
      tunnelExterior_inter_tunnelBody hφ ▸ ⟨(hext x r).2 (le_of_lt (not_le.1 hr)), hb⟩
    obtain ⟨x', hx'⟩ := hlev ▸ h2
    exact hr (congrArg Prod.snd (hCi hx')).le
  · intro hr
    by_contra hb
    have h3 : C (x, r) ∈ tunnelExterior T φ := subset_closure hb
    have h4 : r = 0 := le_antisymm ((hext x r).1 h3) hr
    subst h4
    have h5 : C (x, (0 : ℝ)) ∈ frontier (tunnelBody T φ) := hlev ▸ mem_range_self x
    exact hb ((isCompact_tunnelBody hφ).isClosed.frontier_subset h5)

namespace SurfaceCollar

variable {oY : Manifold.Orientation (𝓡 3) Y} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} (h : SurfaceCollar oY T φ oX C)
  {p q r s : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} (F : Filling oY T p q r s M oM)

include h

/-- In a filling the neighbourhood is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (F.extend ∘ C) := fun z =>
  (h.isLocalDiffeomorph z).comp _ _ (F.isLocalDiffeomorphAt_extend (h.mem_complement z))

/-- In a filling the neighbourhood is injective. -/
theorem injective_comp : Injective (F.extend ∘ C) := fun z z' e =>
  h.injective (F.extend_injOn (h.mem_complement z) (h.mem_complement z') e)

/-- In a filling the neighbourhood preserves orientation. -/
theorem preserves_comp : (oX.prod lineOrientation).Preserves oM (F.extend ∘ C) := fun z =>
  (F.preservesAt_extend (h.mem_complement z)).comp (h.preserves z)
    ((F.isLocalDiffeomorphAt_extend (h.mem_complement z)).mdifferentiableAt (by simp))
    (h.isLocalDiffeomorph.mdifferentiable (by simp) z)

/-- In a filling the lower piece is on the non-positive side. -/
theorem mem_lowerBody_iff (x : X) (u : ℝ) : F.extend (C (x, u)) ∈ F.lowerBody φ ↔ u ≤ 0 :=
  (F.extend_mem_lowerBody_iff (h.mem_complement _)).trans (h.mem_exterior_iff x u)

/-- In a filling the upper piece is on the non-negative side. -/
theorem mem_upperBody_iff (hφ : IsTunnelCharts T.closedTube φ) (x : X) (u : ℝ) :
    F.extend (C (x, u)) ∈ F.upperBody φ ↔ 0 ≤ u :=
  (F.extend_mem_upperBody_iff hφ (h.mem_complement _)).trans (h.mem_body_iff x u)

/-- In a filling the surface is the common boundary of the two pieces. -/
theorem range_level_comp (hφ : IsTunnelCharts T.closedTube φ) :
    range (level (F.extend ∘ C)) = F.lowerBody φ ∩ F.upperBody φ := by
  rw [F.lowerBody_inter_upperBody hφ, ← h.range_level, ← range_comp]
  rfl

end SurfaceCollar

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
