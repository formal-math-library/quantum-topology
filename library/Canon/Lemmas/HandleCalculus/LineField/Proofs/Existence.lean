/-
Line fields on the regions of flat simple polyhedra exist.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.BoundaryField
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Lemmas.HandleCalculus.LineField.Proofs.DiscCharts
import Canon.Lemmas.HandleCalculus.LineField.Proofs.ChartIndex
import Canon.Lemmas.HandleCalculus.LineField.Proofs.PairsComplex
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.SpineComplex
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# Existence of line fields

Each region of a flat simple polyhedron in an oriented 4-manifold has a cut-open surface with a
normal line field: straight pairs along the boundary extend over the interior outside finitely
many points, each of which has an index.

## Main results

* `HandleCalculus.LineField.nonempty_regionLineField`: regions have line fields.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {W X : Set E}
  {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {P P' : (Fin k → ℝ) → ℝ → Sym2 E}
  {y : Fin k → ℝ}

/-- Pushes off the sheet matter only near the point. -/
theorem isPushOffAt_congr (h : IsPushOffAt W X C B f P y) (hP : ∀ᶠ z in 𝓝[C] y, P' z = P z) :
    IsPushOffAt W X C B f P' y := by
  obtain ⟨g, N, ε, a, b, ⟨h1, h2, h3, h4, hNC, hN, hinj, hplane, hX⟩, h2s, hε, hc, h0, hs⟩ := h
  refine ⟨g, N ∩ {z | P' z = P z}, ε, a, b, ⟨h1, h2, h3, h4, inter_subset_left.trans hNC,
    inter_mem hN hP, hinj.mono inter_subset_left, fun z hz => hplane z hz.1, hX⟩, h2s, hε,
    hc.mono (prod_mono inter_subset_left Subset.rfl), fun z hz => h0 z hz.1, fun z hz s hsI => ?_⟩
  have he : P' z = P z := hz.2
  rw [he]
  exact hs z hz.1 s hsI

/-- Pairs off the polyhedron near an interior point over a disc point are pushes off the sheet. -/
theorem pushOff_of_hasPairs (hX : IsFlatSimpleSubpolyhedron X W) (hXW : X ⊆ W)
    (hfc : ContinuousOn f C) (hfX : MapsTo f C X) (hinj : ∃ N ∈ 𝓝[C] y, InjOn f N)
    (hB : IsClosed B) (hy : y ∈ C) (hyB : y ∉ B) (hd : f y ∈ discPoints X)
    (h : HasPairs W X f C P y) : IsPushOffAt W X C B f P y := by
  obtain ⟨g, hg, hg0, hgW, hgn, hgX⟩ := exists_discChart hX hd
  obtain ⟨N₀, hN₀, hi⟩ := hinj
  obtain ⟨M, hM, ε, hε, A, hA, hA0, hAP⟩ := h
  have hev : ∀ᶠ z in 𝓝[C] y, f z ∈ g '' Icc (-1) 1 :=
    (tendsto_nhdsWithin_iff.2 ⟨hfc y hy, eventually_nhdsWithin_of_forall fun z hz =>
      hXW (hfX hz)⟩ : Tendsto f (𝓝[C] y) (𝓝[W] f y)).eventually_mem hgn
  set N := C ∩ (N₀ ∩ (M ∩ ({z | f z ∈ g '' Icc (-1) 1} ∩ Bᶜ)))
  have hN : N ∈ 𝓝[C] y := inter_mem self_mem_nhdsWithin (inter_mem hN₀ (inter_mem hM
    (inter_mem hev (mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds hyB)))))
  refine (pushOff_of_chart hXW hy hB (g := g) (N := N) ⟨hg, hgW, hgn, hg0, inter_subset_left, hN,
    hi.mono (inter_subset_right.trans inter_subset_left), fun z hz => ?_,
    fun q hq hqX => ((hgX q hq).1 hqX).2⟩ (fun hb => absurd hb hyB)
    (fun z hz => hfX hz.1) hε (U := fun p => (A p).1) (V := fun p => (A p).2)
    (continuous_fst.comp_continuousOn (hA.mono (prod_mono (fun z hz => hz.2.2.1) Subset.rfl)))
    (continuous_snd.comp_continuousOn (hA.mono (prod_mono (fun z hz => hz.2.2.1) Subset.rfl)))
    (fun z hz => by simp [hA0 z hz.2.2.1]) (fun z hz s hs => ?_) (fun z hz _ s hs => ?_)
    (fun z hz s hs q hq hqe => ?_) fun z hz hzB => absurd hzB hz.2.2.2.2).1
  · obtain ⟨q, hq, hqe⟩ := hz.2.2.2.1
    obtain ⟨h2, h3⟩ := (hgX q hq).1 (hqe ▸ hfX hz.1)
    exact ⟨q, hq, by simp [normalCoord, h2, h3]; rfl, hqe⟩
  · obtain ⟨h1, h2, h3, -⟩ := hAP z hz.2.2.1 s hs
    exact ⟨h1.1, h2.1, h3⟩
  · obtain ⟨h1, h2, -, h4⟩ := hAP z hz.2.2.1 s hs
    exact ⟨h1.2, h2.2, h4⟩
  · intro hzero
    have hgqX : g q ∈ X := (hgX q hq).2
      ⟨by simpa [normalCoord] using congrArg Complex.re hzero,
        by simpa [normalCoord] using congrArg Complex.im hzero⟩
    obtain ⟨h1, h2, -⟩ := hAP z hz.2.2.1 s hs
    rcases hqe with e | e
    exacts [h1.2 (e ▸ hgqX), h2.2 (e ▸ hgqX)]

variable [DecidableEq E] [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {x : E}

/-- A cut-open surface of a region carries a line field. -/
theorem nonempty_regionLineField_of_cutSurface (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) {C : SimplicialComplex ℝ (Fin k → ℝ)}
    {f : (Fin k → ℝ) → E} (h : IsCutSurface X (regionAt X x) C f) :
    Nonempty (RegionLineField ω X (regionAt X x)) := by
  classical
  have hB : IsClosed (C.boundary 2).space :=
    ((h.manifold.1.subset fun r hr => hr.1).isCompact_biUnion fun t _ =>
      t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hXW : X ⊆ W.space := fun e he => by
    obtain ⟨g, -, -, -, hg0, hgW, -, -⟩ := hX.2 e he
    exact hg0 ▸ hgW (mem_image_of_mem g (by simp))
  have hdisc : MapsTo f (C.space \ (C.boundary 2).space) (discPoints X) := fun z hz =>
    regionAt_subset (h.interior.mapsTo hz)
  obtain ⟨P₀, U, hU, hBU, hP₀, hP₀U⟩ := exists_boundary_pairs ω hW hX h
  obtain ⟨P, S, hS, hPB, hP⟩ := exists_pairs_extension hX h.manifold.1
    (fun t ht => card_le_of_isCombinatorialManifoldWithBoundary h.manifold ht) hXW h.continuousOn
    hdisc hB IsCutSurface.boundary_subset hU hBU hP₀U
  have hidx : ∀ y ∈ S, ∃ c, HasIndexAt ω X C.space (C.boundary 2).space f P S y c :=
    fun y hy => exists_hasIndexAt ω hW hX h hS hP hy
  choose! index hindex using hidx
  exact ⟨{
    ambientDim := k
    surface := C
    map := f
    singular := S
    pair := P
    index := index
    surface_manifold := h.manifold
    map_isPL := h.isPL
    map_immersive := h.immersive
    map_interior := h.interior
    map_boundary := h.boundary
    singular_interior := hS
    isPushOffAt := fun y hy hyS => by
      by_cases hyB : y ∈ (C.boundary 2).space
      · exact isPushOffAt_congr (hP₀ y hyB) (hPB y hyB)
      · exact pushOff_of_hasPairs hX hXW h.continuousOn (fun z hz => map_mem_of_mem_space h hz)
          (h.immersive y hy) hB hy hyB (hdisc ⟨hy, hyB⟩) (hP y hy hyB hyS)
    hasIndexAt := hindex }⟩

/-- **Line fields exist.**  Every region of a flat simple polyhedron has a line field. -/
theorem nonempty_regionLineField (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hx : x ∈ discPoints X) :
    Nonempty (RegionLineField ω X (regionAt X x)) := by
  classical
  obtain ⟨T, hT, rfl⟩ := hX.1.2.1
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx.1
  obtain ⟨t₀, ht₀, hst, h3⟩ :=
    (Canon.GluingSpines.isSpineComplex_of_isClosedPLSimplePolyhedron hT hX.1).exists_triangle s hs
  exact nonempty_regionLineField_of_cutSurface ω hW hX (isCutSurface_sheetSurface hT hX.1 hx ht₀ h3
    (convexHull_mono (Finset.coe_subset.2 hst) hxs))

end HandleCalculus.LineField

end
