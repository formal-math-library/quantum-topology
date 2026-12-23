import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Links2.Proofs.Hierarchy.InjectiveEdge
import Canon.Lemmas.Links2.Proofs.Hierarchy.StageChain
import Canon.Lemmas.Links2.Proofs.Manifold3.CompactSide
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Published2.HakenStage

/-!
# Stages of a hierarchy

A stage in a set `O`, in the sense of the proofs, is the region `{0 ≤ h}` of an oriented 3-manifold
cut out by a smooth function `h`. This region is an official regular sublevel set of `-h` and, as a
manifold with boundary, an official stage; it lies in `O`, and its inclusion in `O` is injective on
fundamental groups. These conditions are also sufficient.

## Main results

* `Published2.Links.Hierarchy.isIrreducible_side_iff`: irreducible regions.
* `Published2.Links.Hierarchy.isStage_iff`: stages.
-/

open Set Metric Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Hierarchy

/-- The bicollar of a sphere lies in the interior of a manifold. -/
theorem apply_mem_manifoldInterior {M : Type*} [TopologicalSpace M]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : c p ∈ Canon.manifoldInterior 3 M := by
  let φ := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm
  let ψ := (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).prodCongr
    Real.expOrderIso.toHomeomorph
  have hi : IsOpenEmbedding fun q => (φ (ψ q)).1 :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      (φ.isOpenEmbedding.comp ψ.isOpenEmbedding)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨p⟩
  exact ⟨(hc.toOpenPartialHomeomorph c).symm.trans (hi.toOpenPartialHomeomorph _), by simp⟩

/-- A manifold is irreducible if an open part that holds the interior is. -/
theorem isIrreducible_of_isOpen {M : Type*} [TopologicalSpace M] {O : Set M} (hO : IsOpen O)
    (hM : Canon.manifoldInterior 3 M ⊆ O) (h : Manifold3.IsIrreducible O) :
    Manifold3.IsIrreducible M := by
  intro c hc
  have hcO p : c p ∈ O := hM (apply_mem_manifoldInterior hc p)
  obtain ⟨f, hf, hfo, hfS⟩ := h (fun p => ⟨c p, hcO p⟩)
    (IsOpenEmbedding.of_comp _ hO.isOpenEmbedding_subtypeVal hc)
  refine ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact hO.isOpenMap_subtype_val _ hfo
  · rw [image_comp, hfS, ← range_comp]
    rfl

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {h : N → ℝ}

/-- A compact side is a 3-manifold whose boundary is the edge. -/
theorem isTopologicalManifold_side (hh : IsCompactSide h) :
    TopManifold.IsTopologicalManifold 3 {x // 0 ≤ h x} ∧
      TopManifold.boundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0} := by
  obtain ⟨_, _, -, hbd, -⟩ := hh.exists_sideManifold
  have : SecondCountableTopology {x // 0 ≤ h x} := IsEmbedding.subtypeVal.secondCountableTopology
  exact ⟨.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace,
    TopManifold.boundary_eq_other_of_chartedSpace.trans hbd⟩

/-- The interior of a compact side, in the side and in the manifold. -/
def interiorHomeomorph (h : N → ℝ) : {x : {x // 0 ≤ h x} | 0 < h x} ≃ₜ {x | 0 < h x} :=
  (IsEmbedding.subtypeVal.homeomorphImage _).trans <| Homeomorph.setCongr <| by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, le_of_lt hx⟩, hx, rfl⟩⟩

/-- A compact side of an oriented 3-manifold is irreducible exactly when smooth spheres in its
interior bound smooth balls there. -/
theorem isIrreducible_side_iff (o : Canon.ManifoldOrientation (𝓡 3) N) (hh : IsCompactSide h) :
    Manifold3.IsIrreducible {x // 0 ≤ h x} ↔ SpheresBoundBalls {x | 0 < h x} := by
  obtain ⟨hM, hbd⟩ := isTopologicalManifold_side hh
  have hint : Canon.manifoldInterior 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | 0 < h x} := by
    rw [← hM.compl_boundary_eq_other, hbd]
    ext x
    exact ⟨fun hx => lt_of_le_of_ne x.2 (Ne.symm hx), fun hx => ne_of_gt hx⟩
  constructor
  · intro hirr
    have := (hirr.toOther hM).isIrreducible_manifoldInterior
    rw [hint] at this
    exact spheresBoundBalls_of_isIrreducible o ⟨_, hh.isOpen_pos⟩
      (this.of_homeomorph (interiorHomeomorph h))
  · intro hb
    exact isIrreducible_of_isOpen (hh.isOpen_pos.preimage continuous_subtype_val) hint.subset
      ((hb.isIrreducible o hh.isOpen_pos).of_homeomorph (interiorHomeomorph h).symm).toManifold3

/-- A component of the edge, in the side and in the manifold. -/
def edgeComponentHomeomorph (h : N → ℝ) (x : {x // 0 ≤ h x}) :
    connectedComponentIn {y : {x // 0 ≤ h x} | h y = 0} x ≃ₜ
      connectedComponentIn {y | h y = 0} (x : N) :=
  (IsEmbedding.subtypeVal.homeomorphImage _).trans <| Homeomorph.setCongr <| by
    rw [IsEmbedding.subtypeVal.image_connectedComponentIn_eq]
    congr 1
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨⟨y, ge_of_eq hy⟩, hy, rfl⟩⟩

/-- **The stages of a hierarchy agree.** In an oriented 3-manifold the function `h` gives a stage in
the set `O`, in the sense of the proofs, exactly when `{0 ≤ h}` is the official regular sublevel set
of `-h`, is an official stage, lies in `O` and is π₁-injective in `O`. -/
theorem isStage_iff (o : Canon.ManifoldOrientation (𝓡 3) N) : IsStage O h ↔
    RegularDomain.IsRegularSublevelSet (𝓡 3) (-h) 0 {x | 0 ≤ h x} ∧
      HakenStage.IsStage {x // 0 ≤ h x} ∧ ∃ _ : {x | 0 ≤ h x} ⊆ O,
        _root_.Manifold3.IsPi1Injective (Subtype.val ⁻¹' {x | 0 ≤ h x} : Set O) := by
  constructor
  · intro hs
    have hh := hs.isCompactSide
    obtain ⟨hM, hbd⟩ := isTopologicalManifold_side hh
    refine ⟨(Manifold3.isCompactSide_iff.1 hh).1, ⟨isCompact_iff_compactSpace.1 hh.isCompact,
      isConnected_iff_connectedSpace.1 hs.isConnected, hM,
      (isIrreducible_side_iff o hh).2 hs.spheresBoundBalls, ?_, ?_, ?_⟩, hs.subset,
      (isPi1Injective_iff hs.subset).2 hs.discsRetreat⟩
    · obtain ⟨x, hx⟩ := hs.nonempty_edge
      exact hbd ▸ ⟨⟨x, hx.ge⟩, hx⟩
    · rw [hbd]
      exact fun x hx ⟨e⟩ =>
        (hs.not_sphere x hx).false ((edgeComponentHomeomorph h x).symm.trans e)
    · exact hbd ▸ hasInjectiveEdge_iff.1 hs.hasInjectiveEdge
  · rintro ⟨hr, ⟨hc, hconn, hM, hirr, hne, hsph, hinj⟩, hsub, hO⟩
    have hh := Manifold3.isCompactSide_iff.2 ⟨hr, isCompact_iff_compactSpace.2 hc⟩
    have hbd := (isTopologicalManifold_side hh).2
    rw [hbd] at hne hsph hinj
    exact
      { isCompactSide := hh
        isConnected := isConnected_iff_connectedSpace.2 hconn
        subset := hsub
        spheresBoundBalls := (isIrreducible_side_iff o hh).1 hirr
        discsRetreat := (isPi1Injective_iff hsub).1 hO
        hasInjectiveEdge := hasInjectiveEdge_iff.2 hinj
        nonempty_edge := let ⟨x, hx⟩ := hne; ⟨x, hx⟩
        not_sphere := fun x hx => ⟨fun e => hsph ⟨x, hx.ge⟩ hx
          ⟨(edgeComponentHomeomorph h ⟨x, hx.ge⟩).trans e⟩⟩ }

end Published2.Links.Hierarchy
