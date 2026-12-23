/-
Compact domains of level surfaces in space.
-/
import Canon.Lemmas.GordonLitherland.LineLink
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.Signature.RegularLevel

/-!
# Compact domains of level surfaces

Let `f` and `g` be smooth functions on an open set of `ℝ³`. If the points with `f = 0` and `g ≥ 0`
form a compact set, and the values are regular, each component of this set is a surface with
boundary a link, and the normalised gradient of `f` is a field of unit normals.

## Main results

* `Knot.exists_isOrientedSpan_of_level`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A surface with edge `C` near a point has as its edge there also the part of `C` in it. -/
theorem IsSurfaceWithEdgeAt.inter {F C : Set E3} {p : E3} (h : IsSurfaceWithEdgeAt F C p) :
    IsSurfaceWithEdgeAt F (C ∩ F) p := by
  obtain ⟨φ, hφ, hp, hF, hC⟩ := h
  refine ⟨φ, hφ, hp, hF, hC ▸ congrArg (φ '' ·) (Set.ext fun x => ⟨fun hx => ⟨hx.1, hx.2.1⟩,
    fun hx => ⟨hx.1, hx.2, IsSurfaceWithEdgeAt.mem ⟨φ, hφ, hx.1, hF, hC⟩ hx.2⟩⟩)⟩

/-- A compact set that is the edge of a surface near each of its points is the image of a link. -/
theorem exists_link_of_isSurfaceWithEdgeAt {F C : Set E3} (hC : IsCompact C)
    (h : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    ∃ (n : ℕ) (L : Link (𝓡 3) E3 n), L.carrier = C := by
  refine GordonLitherland.exists_link_of_lineCharts hC fun p hp => ?_
  obtain ⟨φ, hφ, hpφ, -, hφC⟩ := h p hp
  refine ⟨φ, hφ, hpφ, fun q hq => ⟨fun hqC => chart_mem_of_mem hφC hq hqC, fun hq0 => ?_⟩⟩
  obtain ⟨x, ⟨hx, hxC⟩, hxq⟩ := hφC.superset ⟨φ.map_source hq, hq0⟩
  rwa [← φ.injOn hx hq hxq]

/-- **Components of compact domains of level surfaces.** Let `f` and `g` be smooth functions on the
open set `W`, such that the points of `W` with `f = 0` and `g ≥ 0` form a compact set `G`, the
differential of `f` does not vanish where `f = 0`, and that of `g` does not vanish on its kernel
where also `g = 0`. Each component of `G` is a surface with boundary a link, and the normalised
gradient of `f` is a field of unit normals. -/
theorem exists_isOrientedSpan_of_level {W : Set E3} (hW : IsOpen W) {f g : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) {G : Set E3} (hG : IsCompact G)
    (hGW : ∀ x, x ∈ G ↔ x ∈ W ∧ f x = 0 ∧ 0 ≤ g x)
    (hd : ∀ x ∈ W, f x = 0 → fderiv ℝ f x ≠ 0)
    (hd' : ∀ x ∈ W, f x = 0 → g x = 0 → ∃ w, fderiv ℝ f x w = 0 ∧ fderiv ℝ g x w ≠ 0)
    {p : E3} (hp : p ∈ G) :
    ∃ (n : ℕ) (L : Link (𝓡 3) E3 n), IsOrientedSpan L (connectedComponentIn G p) fun x =>
      NormedSpace.normalize ((InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f x)) := by
  set S := connectedComponentIn G p
  have hSG : S ⊆ G := connectedComponentIn_subset G p
  have hSc : IsClosed S := by
    rw [show S = _ from connectedComponentIn_eq_image hp]
    exact hG.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hS : IsCompact S := hG.of_isClosed_subset hSc hSG
  have hSW : S ⊆ W := fun x hx => ((hGW x).1 (hSG hx)).1
  have hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f W := hf.contMDiffOn
  have hg' : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ g W := hg.contMDiffOn
  -- the edge
  set C : Set E3 := {x | x ∈ W ∧ f x = 0 ∧ g x = 0}
  have hedge : ∀ x ∈ S, x ∈ C → IsSurfaceWithEdgeAt S (C ∩ S) x := fun x hxS hx => by
    obtain ⟨w, hw, hw'⟩ := hd' x hx.1 hx.2.1 hx.2.2
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f x v ≠ 0 := by
      by_contra! h
      exact hd x hx.1 hx.2.1 (ContinuousLinearMap.ext h)
    refine ((isSurfaceWithEdgeAt_of_levelSet (F := G) (C := C) hW hx.1 hf' hg' (v := v) (w := w)
      ?_ ?_ ?_ ?_ ?_).connectedComponentIn hxS).inter
    · rwa [mfderiv_eq_fderiv]
    · rwa [mfderiv_eq_fderiv]
    · rwa [mfderiv_eq_fderiv]
    · ext y
      simp only [mem_inter_iff, hGW, mem_ofPred_eq]
      tauto
    · ext y
      simp only [C, mem_inter_iff, mem_ofPred_eq]
      tauto
  have hCS : IsCompact (C ∩ S) := by
    have : C ∩ S = S ∩ g ⁻¹' {0} := by
      ext y
      refine ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨hSW h.1, ((hGW y).1 (hSG h.1)).2.1, h.2⟩, h.1⟩⟩
    rw [this]
    exact hS.of_isClosed_subset ((hg.continuousOn.mono hSW).preimage_isClosed_of_isClosed hSc
      isClosed_singleton) inter_subset_left
  obtain ⟨n, L, hL⟩ := exists_link_of_isSurfaceWithEdgeAt hCS fun x hx => hedge x hx.2 hx.1
  have hgrad : ∀ x ∈ S, (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f x) ≠ 0 := fun x hx h =>
    hd x (hSW hx) ((hGW x).1 (hSG hx)).2.1
      ((InnerProductSpace.toDual ℝ E3).symm.map_eq_zero_iff.1 h)
  refine ⟨n, L, hS, isConnected_connectedComponentIn_iff.2 hp, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => NormedSpace.norm_normalize (hgrad x hx), fun γ w hγ hw => ?_⟩
  · rw [hL] at hx
    have hxG := (hGW x).1 (hSG hx.1)
    have hx0 : 0 < g x := hxG.2.2.lt_of_ne' fun h => hx.2 ⟨⟨hxG.1, hxG.2.1, h⟩, hx.1⟩
    refine (isSurfaceAt_of_levelSet (F := G) (U := W ∩ g ⁻¹' Ioi 0)
      (hg.continuousOn.isOpen_inter_preimage hW isOpen_Ioi) ⟨hxG.1, hx0⟩
      (hf'.mono inter_subset_left) ?_ ?_).connectedComponentIn hx.1
    · rw [mfderiv_eq_fderiv]
      exact hd x hxG.1 hxG.2.1
    · ext y
      simp only [mem_inter_iff, hGW, mem_ofPred_eq, mem_preimage, mem_Ioi]
      exact ⟨fun h => ⟨h.1.2.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1, h.2.2.le⟩, h.2⟩⟩
  · rw [hL] at hx ⊢
    exact hedge x hx.2 hx.1
  · have h1 : ContinuousAt (fun y => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f y)) x :=
      (InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp
        ((hf.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds (hSW hx)))
    exact ((h1.norm.inv₀ (norm_ne_zero_iff.2 (hgrad x hx))).smul h1).continuousWithinAt
  · rw [inner_normalize_toDual_symm]
    have hx := hγ 0 le_rfl
    have h1 := ((hf.contDiffAt (hW.mem_nhds (hSW hx))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivWithinAt 0 hw
    have h2 : HasDerivWithinAt (f ∘ γ) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr
        (fun s hs => ((hGW _).1 (hSG (hγ s hs))).2.1) ((hGW _).1 (hSG hx)).2.1
    rw [(uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _ h1 h2, mul_zero]

end Knot
