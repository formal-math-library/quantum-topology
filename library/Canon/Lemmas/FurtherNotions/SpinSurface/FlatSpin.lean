/-
Spin structures of the complement of a flat subset of codimension two.
-/
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameRotationMap
import Canon.Lemmas.FurtherNotions.SpinSurface.FlatFrame
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenFrames

/-!
# Spin structures off a flat subset of codimension two

Let `U ⊆ V` be open subsets of an oriented manifold `M` such that the points of `V` off `U` form a
flat subset of codimension two.  A spin structure of `U` is the restriction of one of `V` when it
has the value of a disc on the meridians, framed by frames that are constant in a chart.

## Main results

* `FurtherNotions.SpinSurface.isSpinClass_of_forall`: one frame suffices for the condition on a spin
  structure.
* `FurtherNotions.SpinSurface.exists_comp_inclFrames`: the extension of a spin structure.
-/

open Set Topology Metric Module Manifold SimplyConnectedFour TopologicalSpace
open scoped Manifold

noncomputable section

namespace FurtherNotions.SpinSurface

open PlaneChart OrientedFrameBundle

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- The turns of a plane of two frames of a connected manifold are freely homotopic. -/
theorem homotopic_rotationLoop [ConnectedSpace M] (p q : OrientedFrameBundle o)
    {i j : Fin (finrank ℝ E)} (h : i ≠ j) :
    (rotationLoop p i j h).Homotopic (rotationLoop q i j h) := by
  obtain ⟨γ⟩ := OrientedFrameBundle.joined p q
  refine ⟨⟨⟨fun x => rotationMap i j h (x.2, γ x.1), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩
  · show rotationLoop (γ 0) i j h z = _
    rw [γ.source]
  · show rotationLoop (γ 1) i j h z = _
    rw [γ.target]

/-- A character of the frame bundle is a spin structure if it has the value `-1` on one turn of
each plane. -/
theorem isSpinClass_of_forall [ConnectedSpace M] {p₀ : OrientedFrameBundle o}
    {ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ}
    (hξ : ∀ (i j : Fin (finrank ℝ E)) (h : i ≠ j), ∃ (p : OrientedFrameBundle o)
      (g : FundamentalGroup (OrientedFrameBundle o) p₀),
        FundamentalGroup.RepresentsLoop g (rotationLoop p i j h) ∧ ξ g = -1) : IsSpinClass ξ := by
  intro p i j h g hg
  obtain ⟨p', g', hg', h1⟩ := hξ i j h
  exact ((hg.of_homotopic (homotopic_rotationLoop p p' h)).map_eq ξ hg').trans h1

/-- The projection of the frame bundle is open. -/
theorem isOpenMap_proj : IsOpenMap (proj : OrientedFrameBundle o → M) := by
  refine IsOpenMap.of_nhds_le fun p => ?_
  obtain ⟨O, hO, hpO, T, hT, hTproj, hTself⟩ := exists_isOpen_transport o (proj p)
  have hs : ContinuousAt (T p) (proj p) :=
    (hT.comp (Continuous.prodMk_right p).continuousOn fun y hy => ⟨hpO, hy⟩).continuousAt
      (hO.mem_nhds hpO)
  rw [ContinuousAt, hTself p hpO] at hs
  refine le_trans ?_ (Filter.map_mono hs)
  rw [Filter.map_map]
  refine le_of_eq ((Filter.map_congr ?_).trans Filter.map_id).symm
  filter_upwards [hO.mem_nhds hpO] with y hy
  exact hTproj p y hpO hy

/-- The frames over a connected closed set are connected. -/
theorem isConnected_preimage_proj (hE : 0 < finrank ℝ E) {K : Set M} (hK : IsClosed K)
    (hK' : IsConnected K) : IsConnected (proj ⁻¹' K : Set (OrientedFrameBundle o)) := by
  have hfib : ∀ x : M, IsConnected (proj ⁻¹' {x} : Set (OrientedFrameBundle o)) := by
    intro x
    obtain ⟨p, hp⟩ := exists_proj_eq o hE x
    refine IsPathConnected.isConnected ⟨p, hp, fun {q} hq => ?_⟩
    obtain ⟨γ, hγ⟩ := exists_path_forall_proj_eq p q (hp.trans (Eq.symm hq))
    exact ⟨γ, fun t => (hγ t).trans hp⟩
  refine Topology.IsCoinducing.isConnected_preimage_of_isClosed hfib ?_ hK hK'
  exact (isOpenMap_proj.isQuotientMap proj.continuous fun x => exists_proj_eq o hE x).isCoinducing

variable {U V : Opens M} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : Set M}

/-- The frames of the complement of `F` are the frames off those over `F`. -/
theorem range_inclFrames_eq_compl (h : U ≤ V) (hU : (U : Set M) = Fᶜ) :
    range (inclFrames (o := o) h) = (proj ⁻¹' (Subtype.val ⁻¹' F))ᶜ := by
  rw [range_inclFrames]
  ext p
  show ((proj p : V) : M) ∈ (U : Set M) ↔ _
  rw [hU]
  rfl

/-- **Extension of spin structures.**  Let `U ⊆ V` be open, `U` the complement of a set `F`.  If a
spin structure of `U` is trivial on the meridians of charts of the frame bundle of `V` which cover
the frames over `F`, then it is the restriction of a spin structure of `V`. -/
theorem exists_comp_inclFrames [FiniteDimensional ℝ E] [ConnectedSpace U] [ConnectedSpace V]
    (h : U ≤ V) (hU : (U : Set M) = Fᶜ) {J : Type*} {q : OrientedFrameBundle (o.restrictOpens U)}
    (s : SpinStructureB (o.restrictOpens U) q)
    (c : J → PlaneChart B (OrientedFrameBundle (o.restrictOpens V)) (proj ⁻¹' (Subtype.val ⁻¹' F)))
    (hcov : proj ⁻¹' (Subtype.val ⁻¹' F) ⊆ ⋃ j, (c j).source)
    (hs : ∀ j, IsTrivialAt (c j) (inclFrames h) s.1) :
    ∃ t : SpinStructureB (o.restrictOpens V) (inclFrames h q),
      t.1.comp (FundamentalGroup.map (inclFrames h) q) = s.1 := by
  have hP : PathConnectedSpace (OrientedFrameBundle (o.restrictOpens U)) :=
    ⟨⟨q⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
  have hF : IsClosed F := by rw [← isOpen_compl_iff, ← hU]; exact U.isOpen
  obtain ⟨-, ξ, hξ⟩ := exists_comp_map_eq
    ((hF.preimage continuous_subtype_val).preimage proj.continuous) c hcov
    (isOpenEmbedding_inclFrames (o := o) h) (range_inclFrames_eq_compl h hU) hs
  refine ⟨⟨ξ, isSpinClass_of_forall fun i j hij => ?_⟩, hξ⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop q (rotationLoop q i j hij)
  refine ⟨inclFrames h q, FundamentalGroup.map (inclFrames h) q g, ?_, ?_⟩
  · have h1 := hg.map (inclFrames h)
    rwa [show (inclFrames h).comp (rotationLoop q i j hij) = rotationLoop (inclFrames h q) i j hij
      from pushMap_comp_rotationLoop (hf := preserves_inclusion h) (hc := contMDiff_inclusion h)
        (h := rfl) q hij] at h1
  · exact (DFunLike.congr_fun hξ g).trans (s.2 q i j hij g hg)

end FurtherNotions.SpinSurface

end
