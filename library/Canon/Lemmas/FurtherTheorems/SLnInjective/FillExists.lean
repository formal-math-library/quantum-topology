/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomMember
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceBox
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceValue
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillGlue
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedReplace
import Canon.Lemmas.Tangle.ProductWords

/-!
# Webs with given tangles over the faces

## Main definitions

* `FurtherTheorems.SLnInjective.faceShift`: the box over a face in the coordinates of the face.
* `FurtherTheorems.SLnInjective.fillPicture`: a tangle above the picture at the bottom of a face.

## Main results

* `FurtherTheorems.SLnInjective.exists_isPlaced_of_continuesBottom`: the web in standard position with
  given tangles over the faces.
* `FurtherTheorems.SLnInjective.exists_isFilled`: the web with given classes of tangles over the faces.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The points of the box over a face in the coordinates of the face. -/
def faceShift (q : Space) : Space :=
  !₂[q 0 + 1 / 8, q 1 + 3, q 2]

theorem faceShift_eq (q : Space) : faceShift q = q + !₂[1 / 8, 3, 0] := by
  ext i
  fin_cases i
  exacts [rfl, rfl, (add_zero _).symm]

/-- The change of coordinates is a translation. -/
theorem hasMFDerivAt_faceShift (q : Space) :
    HasMFDerivAt (𝓡 3) (𝓡 3) faceShift q (ContinuousLinearMap.id ℝ Space) := by
  rw [show faceShift = fun q => q + !₂[1 / 8, 3, 0] from funext faceShift_eq]
  exact ((hasFDerivAt_id q).add_const _).hasMFDerivAt

/-- The change of coordinates is a chart. -/
theorem isOpenChart_faceShift : IsOpenChart (𝓡 3) (𝓡 3) faceShift univ where
  isOpen := isOpen_univ
  contMDiffOn := by
    rw [show faceShift = fun q => q + !₂[1 / 8, 3, 0] from funext faceShift_eq]
    exact (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  injOn p _ q _ h := by
    rw [faceShift_eq, faceShift_eq] at h
    exact add_right_cancel h
  injective_mfderiv q _ := by
    rw [(hasMFDerivAt_faceShift q).mfderiv]
    exact injective_id
  isOpen_image O _ hO := by
    rw [show faceShift = Homeomorph.addRight (!₂[1 / 8, 3, 0] : Space) from funext faceShift_eq]
    exact (Homeomorph.isOpen_image _).2 hO

/-- The pairs of tangent vectors in the coordinates of the face. -/
theorem tangentPairMap_faceShift (x : TangentPair (𝓡 3) Space) :
    tangentPairMap (J' := 𝓡 3) faceShift x = ⟨faceShift x.1, x.2⟩ := by
  have h := (hasMFDerivAt_faceShift x.1).mfderiv
  exact tangentPair_ext rfl (congrArg (fun L : Space →L[ℝ] Space => L x.2.1) h)
    (congrArg (fun L : Space →L[ℝ] Space => L x.2.2) h)

variable {a c n : ℕ} {w : Fin 3 → List Bool} {v : List Bool} {T : FramedTangleB a c}
  {x : TangentPair (𝓡 3) Space}

/-- The picture over a face: a framed tangle above the picture at the bottom. -/
def fillPicture (n : ℕ) (w : Fin 3 → List Bool) (v : List Bool) (T : FramedTangleB a c) :
    Set (TangentPair (𝓡 3) Space) :=
  {x | (x.1 0 < 3 / 16 ∧ x ∈ bottomPicture n w v) ∨
    x ∈ tangentPairMap (J' := 𝓡 3) faceShift '' tanglePicture T}

/-- The lower part of the picture. -/
theorem mem_fillPicture_of_lt (hT : ContinuesBottom n w v T) (hx : x.1 0 < 3 / 16) :
    x ∈ fillPicture n w v T ↔ x ∈ bottomPicture n w v := by
  refine ⟨?_, fun h => Or.inl ⟨hx, h⟩⟩
  rintro (h | ⟨y, hy, rfl⟩)
  · exact h.2
  · have h0 : y.1 0 + 1 / 8 < 3 / 16 := hx
    rw [tangentPairMap_faceShift]
    exact ((hT y (by linarith)).1 hy).2

/-- The upper part of the picture. -/
theorem mem_fillPicture_of_le (hT : ContinuesBottom n w v T) (hx : 1 / 8 ≤ x.1 0) :
    x ∈ fillPicture n w v T ↔ x ∈ tangentPairMap (J' := 𝓡 3) faceShift '' tanglePicture T := by
  refine ⟨?_, Or.inr⟩
  rintro (⟨h0, h⟩ | h)
  · have h1 : faceShift (x.1 - !₂[1 / 8, 3, 0]) = x.1 := by rw [faceShift_eq, sub_add_cancel]
    have h2 : (x.1 - !₂[1 / 8, 3, 0] : Space) 0 = x.1 0 - 1 / 8 := rfl
    have h3 : (⟨faceShift (x.1 - !₂[1 / 8, 3, 0]), x.2⟩ : TangentPair (𝓡 3) Space) = x := by
      rw [h1]
    refine ⟨⟨x.1 - !₂[1 / 8, 3, 0], x.2⟩, (hT _ ?_).2 ⟨?_, ?_⟩, ?_⟩
    · show (x.1 - !₂[1 / 8, 3, 0] : Space) 0 < 1 / 16
      linarith
    · show 0 ≤ (x.1 - !₂[1 / 8, 3, 0] : Space) 0
      linarith
    · exact h3.symm ▸ h
    · rw [tangentPairMap_faceShift]
      exact h3
  · exact h

/-- The points of a tangle with the empty word on the top line. -/
theorem bounds_of_mem_carrier (h : T.topWord = []) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    0 < p.1 ∧ |p.2.1| < 1 ∧ p.2.2 < T.height := by
  have key : ∀ {q}, q ∈ TangleB.openBox T.width T.height →
      0 < q.1 ∧ |q.2.1| < 1 ∧ q.2.2 < T.height := fun hq =>
    ⟨hq.1, abs_lt.2 ⟨hq.2.2.1, hq.2.2.2.1⟩, hq.2.2.2.2.2⟩
  have key' : ∀ {q}, q ∈ TangleB.endLines T.width T.height → q.2.2 ≠ T.height →
      0 < q.1 ∧ |q.2.1| < 1 ∧ q.2.2 < T.height := fun hq h1 =>
    ⟨hq.1, by rw [hq.2.2.1, abs_zero]; exact one_pos,
      (hq.2.2.2.resolve_right h1).trans_lt T.height_pos⟩
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases ht.1.eq_or_lt with rfl | h0
    · exact key' (T.arc_zero_mem i) (not_isTopEnd h (i, false))
    rcases ht.2.eq_or_lt with rfl | h1
    · exact key' (T.arc_one_mem i) (not_isTopEnd h (i, true))
    · exact key (T.arc_mem_openBox i t ⟨h0, h1⟩)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact key (T.circle_mem_openBox j t)

/-- The points of the picture of a tangle are points of the tangle. -/
theorem exists_of_mem_tanglePicture (hx : x ∈ tanglePicture T) :
    ∃ p ∈ T.carrier, boxCoord p = x.1 := by
  obtain ⟨p, u, f, hu, -, b, r, -, rfl⟩ := hx
  exact ⟨p, T.toTangleB.mem_carrier_iff_exists.2 ⟨u, hu⟩, rfl⟩

/-- There are framed points at every place of a graph. -/
theorem exists_mem_graphRay (g : ℝ → ℝ) (b : Bool) (t : ℝ) :
    ∃ x ∈ graphRay g b t, x.1 = !₂[t, g t, 0] :=
  ⟨⟨!₂[t, g t, 0], (1 : ℝ) • dirSign b • !₂[1, deriv g t, 0],
    (1 : ℝ) • upVector + (0 : ℝ) • dirSign b • !₂[1, deriv g t, 0]⟩,
    ⟨1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

/-- The vertices are points of the picture at the bottom. -/
theorem bottomVertices_subset (hn : 0 < n) :
    bottomVertices v ⊆ Sigma.fst '' bottomPicture n w v := by
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨x, hx, hx1⟩ := exists_mem_graphRay (fanGraph n (vertexPlace i) ⟨0, hn⟩) (v.get ⟨i, hi⟩)
    (1 / 16)
  rw [fanGraph_vertex] at hx1
  have h0 : x.1 0 = 1 / 16 := congrArg (fun q : Space => q 0) hx1
  exact ⟨x, mem_bottomPicture_iff_graph.2 (Or.inr ⟨h0.ge, ⟨i, hi⟩, ⟨0, hn⟩, h0.symm ▸ hx⟩), hx1⟩

/-- There are finitely many vertices. -/
theorem finite_bottomVertices (v : List Bool) : (bottomVertices v).Finite := by
  refine ((finite_lt_nat v.length).image fun i => (!₂[1 / 16, vertexPlace i, 0] : Space)).subset ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl⟩

/-- The picture over a face is compact off the edges. -/
theorem isCompact_fillPicture (hT : ContinuesBottom n w v T) :
    IsCompact (Sigma.fst '' fillPicture n w v T ∩ {p | 1 / 32 ≤ p 0}) := by
  have hK : Sigma.fst '' fillPicture n w v T ∩ {p | 1 / 32 ≤ p 0} =
      ((⋃ k, ⋃ j, (fun t : ℝ => (!₂[t, strandPlace k (w k).length j, 0] : Space)) ''
        Icc (1 / 32) (1 / 8)) ∪ ⋃ i : Fin v.length, ⋃ j, (fun t : ℝ =>
          (!₂[t, fanGraph n (vertexPlace i) j t, 0] : Space)) '' Icc (1 / 16) (1 / 8)) ∪
            (fun p => faceShift (boxCoord p)) '' T.carrier := by
    refine Subset.antisymm ?_ (union_subset (union_subset ?_ ?_) ?_)
    · rintro _ ⟨⟨x, hx, rfl⟩, h0⟩
      have h0' : 1 / 32 ≤ x.1 0 := h0
      rcases le_total (x.1 0) (1 / 8) with h1 | h1
      · rw [mem_fillPicture_of_lt hT (by linarith), mem_bottomPicture_iff_graph] at hx
        rcases hx with ⟨k, j, hj⟩ | ⟨h2, i, j, hj⟩
        · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨k, j, _, ⟨h0', h1⟩, (fst_of_mem_graphRay hj).symm⟩))
        · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, j, _, ⟨h2, h1⟩, (fst_of_mem_graphRay hj).symm⟩))
      · obtain ⟨y, hy, rfl⟩ := (mem_fillPicture_of_le hT h1).1 hx
        obtain ⟨p, hp, hpy⟩ := exists_of_mem_tanglePicture hy
        exact Or.inr ⟨p, hp, congrArg faceShift hpy⟩
    · refine iUnion₂_subset fun k j => ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨x, hx, hx1⟩ :=
        exists_mem_graphRay (fun _ => strandPlace k (w k).length j) ((w k).get j) t
      have h0 : x.1 0 = t := congrArg (fun q : Space => q 0) hx1
      refine ⟨⟨x, (mem_fillPicture_of_lt hT (by linarith [ht.2])).2 (mem_bottomPicture_iff_graph.2
        (Or.inl ⟨k, j, h0.symm ▸ hx⟩)), hx1⟩, ht.1⟩
    · refine iUnion₂_subset fun i j => ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨x, hx, hx1⟩ := exists_mem_graphRay (fanGraph n (vertexPlace i) j) (v.get i) t
      have h0 : x.1 0 = t := congrArg (fun q : Space => q 0) hx1
      refine ⟨⟨x, (mem_fillPicture_of_lt hT (by linarith [ht.2])).2 (mem_bottomPicture_iff_graph.2
        (Or.inr ⟨h0.symm ▸ ht.1, i, j, h0.symm ▸ hx⟩)), hx1⟩, ?_⟩
      exact (show (1 / 32 : ℝ) ≤ 1 / 16 by norm_num).trans ht.1
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨y, hy, hyp⟩ := mem_carrier_iff_mem_tanglePicture.1 hp
      refine ⟨⟨_, Or.inr ⟨y, hy, rfl⟩, congrArg faceShift hyp⟩, ?_⟩
      have h0 : 0 ≤ p.2.2 := (mem_closedBox_of_mem_carrier hp).2.2.1
      show 1 / 32 ≤ p.2.2 + 1 / 8
      linarith
  have hg : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Continuous fun t : ℝ => (!₂[t, g t, 0] : Space) :=
    fun g hg => (contDiff_euclidean.2 fun i => by
      fin_cases i
      exacts [contDiff_id, hg, contDiff_const]).continuous
  rw [hK]
  refine ((isCompact_iUnion fun k => isCompact_iUnion fun j => isCompact_Icc.image
    (hg _ contDiff_const)).union (isCompact_iUnion fun i => isCompact_iUnion fun j =>
      isCompact_Icc.image (hg _ (contDiff_fanGraph n _ j)))).union
        (T.isCompact_carrier.image ?_)
  exact (continuousOn_univ.1 isOpenChart_faceShift.contMDiffOn.continuousOn).comp
    boxCoord.continuous

/-- **The picture over a face.** -/
theorem isFacePicture_fillPicture (hn : 0 < n) (hT : ContinuesBottom n w v T) (h : T.topWord = []) :
    IsFacePicture n w (fillPicture n w v T) (bottomVertices v) := by
  have hc : Continuous fun q : Space => q 0 :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  refine ⟨fun x hx h0 => ?_, fun k x h0 hk => ?_, fun x hx h0 h1 => ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge (x.1 0) (3 / 16) with h1 | h1
    · refine (isInnerWebAt_bottomPicture ((mem_fillPicture_of_lt hT h1).1 hx)).congr ?_ Iff.rfl
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h1] with q hq y hy
      exact (mem_fillPicture_of_lt hT (hy.symm ▸ hq)).symm
    · obtain ⟨y, hy, rfl⟩ := (mem_fillPicture_of_le hT (by linarith)).1 hx
      have h2 : 3 / 16 ≤ y.1 0 + 1 / 8 := h1
      obtain ⟨p, hp, hpy⟩ := exists_of_mem_tanglePicture hy
      have hp0 : p.2.2 = y.1 0 := congrArg (fun q : Space => q 0) hpy
      refine (isInnerWebAt_tanglePicture (V := ∅) hy ⟨p, mem_openBox_of_mem_carrier hp
        (by linarith) (bounds_of_mem_carrier h hp).2.2, hpy⟩ (notMem_empty _)).image
          isOpenChart_faceShift (mem_univ _) ?_ (iff_of_false (notMem_empty _) ?_)
      · have h3 : (1 : ℝ) / 8 < faceShift y.1 0 := by
          show 1 / 8 < y.1 0 + 1 / 8
          linarith
        filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h3] with q hq z hz
        rw [show tanglePicture T ∩ pairsOver univ = tanglePicture T from inter_univ _]
        exact mem_fillPicture_of_le hT (hz.symm ▸ hq.le)
      · rintro ⟨i, -, hi⟩
        have h3 : y.1 0 + 1 / 8 = 1 / 16 := congrArg (fun q : Space => q 0) hi
        linarith
  · rw [mem_fillPicture_of_lt hT ((le_abs_self _).trans_lt hk.1)]
    exact mem_bottomPicture_iff_of_abs_lt hk.2
  · rw [mem_fillPicture_of_lt hT (by linarith), mem_bottomPicture_iff_graph] at hx
    obtain ⟨k, j, hj⟩ := hx.resolve_right fun h2 => by linarith [h2.1]
    refine ⟨k, ?_, abs_sub_lt_of_mem_portPicture (mem_portPicture_iff_graph.2 ⟨j, hj⟩)⟩
    show |x.1 0| < 3 / 16
    rw [abs_of_pos h0]
    linarith
  · exact isCompact_fillPicture hT
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := bottomVertices_subset (w := w) hn hp
    obtain ⟨i, -, hi⟩ := hp
    have h0 : x.1 0 = 1 / 16 := congrArg (fun q : Space => q 0) hi
    exact ⟨⟨x, (mem_fillPicture_of_lt hT (by rw [h0]; norm_num)).2 hx, rfl⟩,
      show 1 / 32 ≤ x.1 0 by rw [h0]; norm_num⟩
  · exact fun p hp k hk => (le_of_mem_bottomVertices hp k).not_gt hk.2
  · exact finite_bottomVertices v

/-- The points of the picture over a face are in the region of the boxes. -/
theorem bounds_of_mem_fillPicture (hT : ContinuesBottom n w v T) (h : T.topWord = [])
    (hx : x ∈ fillPicture n w v T) : |x.1 2| < 1 ∧ x.1 1 < 3 := by
  have hcol : ∀ {m : ℕ} {y : ℝ}, |y - columnPlace m| < 1 / 4 → y < 3 := fun {m y} hy => by
    have h1 := (abs_lt.1 hy).2
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [columnPlace] at h1
    linarith
  have hgr : ∀ {g : ℝ → ℝ} {b : Bool} {t : ℝ}, x ∈ graphRay g b t → |x.1 2| < 1 ∧ x.1 1 = g t :=
    fun hg => by
      rw [fst_of_mem_graphRay hg]
      exact ⟨by simp, rfl⟩
  rcases lt_or_ge (x.1 0) (1 / 8) with h0 | h0
  · rw [mem_fillPicture_of_lt hT (by linarith), mem_bottomPicture_iff_graph] at hx
    rcases hx with ⟨k, j, hj⟩ | ⟨h2, i, j, hj⟩
    · exact ⟨(hgr hj).1, (hgr hj).2 ▸ hcol (abs_strandPlace_sub k j)⟩
    · exact ⟨(hgr hj).1, (hgr hj).2 ▸ hcol (abs_fanGraph_sub i j h2)⟩
  · obtain ⟨y, hy, rfl⟩ := (mem_fillPicture_of_le hT h0).1 hx
    obtain ⟨p, hp, hpy⟩ := exists_of_mem_tanglePicture hy
    obtain ⟨h1, h2, -⟩ := bounds_of_mem_carrier h hp
    have h3 : -p.1 = y.1 1 := congrArg (fun q : Space => q 1) hpy
    have h4 : -p.2.1 = y.1 2 := congrArg (fun q : Space => q 2) hpy
    refine ⟨?_, ?_⟩
    · show |y.1 2| < 1
      rwa [← h4, abs_neg]
    · show y.1 1 + 3 < 3
      linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

/-- **The web with given tangles over the faces.**  Let the slopes `ε` at the two sides of an
interior edge be opposite, and let the directions `w` at these sides fit together.  Then framed
tangles which continue the pictures at the bottom of the faces are plugged into a web in standard
position, and it has no other points above the bottom. -/
theorem exists_isPlaced_of_continuesBottom [T2Space S] (hn : 0 < n) (hk : IsFaceCharts o lam κ)
    {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {v : F → List Bool}
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hε0 : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → ε f k ≠ 0)
    (hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse)
    {a c : F → ℕ} {T : ∀ f, FramedTangleB (a f) (c f)}
    (hT : ∀ f, ContinuesBottom n (w f) (v f) (T f)) (h : ∀ f, (T f).topWord = []) :
    ∃ W : FramedWeb (𝓡∂ 2) S n, IsPlaced lam κ ε w v W ∧ HasHighestStates W ∧
      ∀ f, IsPlugged (boxChart (κ f) (ε f)) (T f) W ∧ ∀ q, 0 ≤ q 0 →
        boxChart (κ f) (ε f) q ∈ W.carrier → q ∈ tangleBox (T f).width (T f).height := by
  obtain ⟨W, hst, hB, hI, hpic⟩ := exists_framedWeb_of_isFacePicture hk hε hw
    (fun f => isFacePicture_fillPicture hn (hT f) (h f)) hn hε0
  have hfr : ∀ {f} {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {p : Space}, x ∈ W.frames →
      0 < p 0 → thickChart (κ f) (ε f) p = x.1 → ∃ y ∈ fillPicture n (w f) (v f) (T f), y.1 = p ∧
        tangentPairMap (thickChart (κ f) (ε f)) y = x := fun {f x p} hx hp hpx => by
    obtain ⟨y, ⟨hy, hy0⟩, rfl⟩ := (hpic f).1.subset ⟨hx, p, hp, hpx⟩
    exact ⟨y, hy, hk.injOn_thickChart f _ hy0 hp hpx.symm, rfl⟩
  have hvert : ∀ {f} {p : Space}, 0 < p 0 → thickChart (κ f) (ε f) p ∈ W.vertices → p 0 = 1 / 16 :=
    fun {f p} hp hpv => by
      obtain ⟨q, ⟨⟨i, -, hi⟩, hq0⟩, hqp⟩ := (hpic f).2.1.subset ⟨hpv, p, hp, rfl⟩
      rw [← hk.injOn_thickChart f _ hq0 hp hqp, hi]
      rfl
  have hbox : ∀ {f} {q : Space}, 0 ≤ q 0 → 0 < faceShift q 0 ∧ 1 / 8 ≤ faceShift q 0 ∧
      thickChart (κ f) (ε f) (faceShift q) = boxChart (κ f) (ε f) q := fun {f q} hq =>
    ⟨show 0 < q 0 + 1 / 8 by linarith, show 1 / 8 ≤ q 0 + 1 / 8 by linarith,
      (boxChart_of_nonneg _ _ hq).symm⟩
  have hmap : ∀ {f} {y : TangentPair (𝓡 3) Space}, 0 ≤ y.1 0 →
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (boxChart (κ f) (ε f)) y =
        tangentPairMap (thickChart (κ f) (ε f)) (tangentPairMap (J' := 𝓡 3) faceShift y) :=
    fun {f y} hy => by
      rw [tangentPairMap_faceShift]
      exact hk.tangentPairMap_boxChart f (ε f) hy y.2.1 y.2.2
  refine ⟨W, ⟨hB, hI, fun f => ?_, fun f p hp hpv => ?_, fun f p hp hpc => ?_⟩, hst,
    fun f => ⟨⟨inter_pairsOver_eq (fun x hx q hq hqx => ?_) fun y hy hyB => ?_, ?_, fun l => ?_⟩,
      fun q hq hqc => ?_⟩⟩
  · have h1 := (hpic f).mono (hk.injOn_thickChart f (ε f))
      (fun p hp => hp.1 : {p : Space | p 0 ∈ Ioo (0 : ℝ) (3 / 16)} ⊆ {p | 0 < p 0})
    refine ⟨h1.1.trans (congrArg _ (ext fun x => and_congr_left fun hx => ?_)), h1.2⟩
    exact mem_fillPicture_of_lt (hT f) hx.2
  · rw [hvert (by linarith) hpv] at hp
    norm_num at hp
  · obtain ⟨x, hx, hxp⟩ := hpc
    obtain ⟨y, hy, rfl, -⟩ := hfr hx hp hxp.symm
    exact bounds_of_mem_fillPicture (hT f) (h f) hy
  · obtain ⟨h1, h2, h3⟩ := hbox (f := f) (nonneg_of_mem_tangleBox hq)
    obtain ⟨z, hz, hzq, rfl⟩ := hfr hx h1 (h3.trans hqx)
    obtain ⟨y, hy, rfl⟩ := (mem_fillPicture_of_le (hT f) (hzq.symm ▸ h2)).1 hz
    obtain rfl : y.1 = q := isOpenChart_faceShift.injOn (mem_univ _) (mem_univ _) hzq
    exact ⟨y, hy, rfl, hmap (nonneg_of_mem_tangleBox hq)⟩
  · have h0 := nonneg_of_mem_tangleBox hyB
    rw [hmap h0]
    exact ((hpic f).1.superset ⟨_, ⟨Or.inr ⟨y, hy, rfl⟩, (hbox (f := f) h0).1⟩, rfl⟩).1
  · rw [empty_inter, image_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hv, q, hq, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hbox (f := f) (nonneg_of_mem_tangleBox hq)
    rw [← h3] at hv
    rw [hvert h1 hv] at h2
    norm_num at h2
  · rw [empty_inter, image_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hs, q, hq, rfl⟩
    obtain ⟨h1, -, h3⟩ := hbox (f := f) (nonneg_of_mem_tangleBox hq)
    obtain ⟨p, ⟨hp, -⟩, -⟩ := ((hpic f).2.2 l).subset ⟨hs, _, h1, h3⟩
    exact hp
  · obtain ⟨h1, h2, h3⟩ := hbox (f := f) hq
    obtain ⟨x, hx, hxq⟩ := hqc
    obtain ⟨z, hz, hzq, -⟩ := hfr hx h1 (h3.trans hxq.symm)
    obtain ⟨y, hy, rfl⟩ := (mem_fillPicture_of_le (hT f) (hzq.symm ▸ h2)).1 hz
    obtain rfl : y.1 = q := isOpenChart_faceShift.injOn (mem_univ _) (mem_univ _) hzq
    exact tanglePicture_subset hy

/-- **The web with given classes of tangles over the faces** exists if the directions `w` at the two
sides of every interior edge fit together. -/
theorem exists_isFilled [T2Space S] (hn : 0 < n) (hk : IsFaceCharts o lam κ) {ε : F → Fin 3 → ℝ}
    {w : F → Fin 3 → List Bool}
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hε0 : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → ε f k ≠ 0)
    (hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse)
    (x : ∀ f, FaceTangle n (portWord (w f))) : ∃ W, IsFilled lam κ ε w x W := by
  choose a c T hT hp h0 hc using fun f => exists_isMember_continuesBottom (w f) (x f).1 (x f).2
  obtain ⟨W, hW, hst, h⟩ := exists_isPlaced_of_continuesBottom hn hk hε hε0 hw hc h0
  exact ⟨W, hW, hst, fun f => ⟨a f, c f, T f, hT f, hp f, h f⟩⟩

end FurtherTheorems.SLnInjective
