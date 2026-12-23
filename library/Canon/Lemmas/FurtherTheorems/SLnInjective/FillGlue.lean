/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillPicture
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopPart

/-!
# Webs from pictures over the faces of an ideal triangulation

Pictures of webs over the open faces of a triangulated surface which are near the edges straight
strands through the ports are together a web.

## Main results

* `FurtherTheorems.SLnInjective.exists_framedWeb_of_isFacePicture`: the web.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The strands through a port are a web near each of their points. -/
theorem isInnerWebAt_portPicture {n : ℕ} {k : Fin 3} {w : List Bool} {x : TangentPair (𝓡 3) Space}
    (hx : x ∈ portPicture k w) : IsInnerWebAt (portPicture k w) n ∅ x.1 := by
  have h1 : bottomPicture n (update (fun _ => []) k w) [] = portPicture k w := by
    ext y
    rw [bottomPicture, mem_union, mem_iUnion, mem_iUnion]
    constructor
    · rintro (⟨k', h⟩ | ⟨i, -⟩)
      · by_cases hk : k' = k
        · subst hk
          rwa [update_self] at h
        · rw [update_of_ne hk] at h
          obtain ⟨j, -⟩ := mem_iUnion.1 h
          exact j.elim0
      · exact i.elim0
    · exact fun h => Or.inl ⟨k, by rwa [update_self]⟩
  have h2 : bottomVertices [] = ∅ := by
    ext p
    simp [bottomVertices]
  rw [← h1] at hx ⊢
  exact h2 ▸ isInnerWebAt_bottomPicture hx

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {P : F → Set (TangentPair (𝓡 3) Space)}
  {V : F → Set Space}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The coordinates at a boundary edge are those of the face. -/
theorem thickChart_toSpace (c : EuclideanSpace ℝ (Fin 2) → S) (η : Fin 3 → ℝ)
    (p : EuclideanHalfSpace 2 × ℝ) : thickChart c η (toSpace p) = halfThickChart c η p :=
  Prod.ext (congrArg c (by ext i; fin_cases i <;> rfl)) rfl

/-- The ends of the strands at the boundary of the half-plane. -/
theorem exists_place_of_mem_halfPortPicture {k : Fin 3} {l : List Bool}
    {y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hy : y ∈ halfPortPicture k l) (h0 : y.1.1.1 0 = 0) :
    ∃ j, toSpace y.1 = !₂[0, strandPlace k l.length j, 0] := by
  obtain ⟨j, hj⟩ := mem_portPicture_iff_graph.1 (mem_halfPortPicture_iff.1 hy)
  have h1 : toSpace y.1 = !₂[y.1.1.1 0, strandPlace k l.length j, 0] := fst_of_mem_graphRay hj
  exact ⟨j, by rwa [h0] at h1⟩

/-- The points of the strands through a port. -/
theorem exists_mem_portPicture (k : Fin 3) (l : List Bool) (j : Fin l.length) (t : ℝ) :
    ∃ y ∈ portPicture k l, y.1 = !₂[t, strandPlace k l.length j, 0] :=
  ⟨⟨!₂[t, strandPlace k l.length j, 0], (1 : ℝ) • dirSign (l.get j) • !₂[1, deriv (fun _ : ℝ =>
      strandPlace k l.length j) t, 0], (1 : ℝ) • upVector + (0 : ℝ) • dirSign (l.get j) • !₂[1,
        deriv (fun _ : ℝ => strandPlace k l.length j) t, 0]⟩,
    mem_portPicture_iff_graph.2 ⟨j, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

/-- The ends of the glued picture. -/
theorem exists_end_gluedFrames (hk : IsFaceCharts o lam κ)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ gluedFrames lam κ ε w P)
    (hb : x.1.1 ∈ (𝓡∂ 2).boundary S) : ∃ f k, lam.IsBoundaryEdge (lam.side f k) ∧
      ∃ j : Fin (w f k).length,
        thickChart (κ f) (ε f) !₂[0, strandPlace k (w f k).length j, 0] = x.1 := by
  obtain ⟨e, he, hxe⟩ := Surface.IdealTriangulation.mem_boundary_iff.1 hb
  obtain ⟨f, k, rfl, ⟨hb', -⟩ | ⟨-, y, hy, hy0, rfl⟩⟩ := exists_port_of_mem_edgeSet hk hx hxe
  · exact absurd he hb'
  · obtain ⟨j, hj⟩ := exists_place_of_mem_halfPortPicture hy hy0
    exact ⟨f, k, he, j, hj ▸ thickChart_toSpace _ _ _⟩

/-- The strands at a port, from the edge on, are continuous curves. -/
theorem continuousOn_port (hk : IsFaceCharts o lam κ) (f : F) (k : Fin 3) {N : ℕ} (j : Fin N) :
    ContinuousOn (fun t : ℝ => thickChart (κ f) (ε f) !₂[t, strandPlace k N j, 0])
      (Icc 0 (1 / 32)) := by
  have hj := (abs_strandPlace_sub k j).trans (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  have ht : ∀ t ∈ Icc (0 : ℝ) (1 / 32), |t| < 1 / 2 := fun t ht => by
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  by_cases hb : lam.IsBoundaryEdge (lam.side f k)
  · have h1 := (contMDiffOn_halfCurve (s := Icc (0 : ℝ) (1 / 32)) contDiffOn_id
      (contDiffOn_const (c := strandPlace k N j)) (contDiffOn_const (c := (0 : ℝ)))
      fun t ht => ht.1).continuousOn
    have h2 : ∀ t ∈ Icc (0 : ℝ) (1 / 32),
        (halfPoint t (strandPlace k N j)).1 = !₂[t, strandPlace k N j] := fun t ht =>
      coe_halfPoint ht.1 _
    refine ((hk.isOpenChart_wall hb (ε f)).contMDiffOn.continuousOn.comp h1 fun t ht' => ?_).congr
      fun t ht' => ?_
    · show (halfPoint t (strandPlace k N j)).1 ∈ openWindow k
      rw [h2 t ht']
      exact ⟨ht t ht', hj⟩
    · rw [comp_apply, ← thickChart_toSpace]
      refine congrArg (thickChart (κ f) (ε f)) ?_
      show _ = !₂[(halfPoint t (strandPlace k N j)).1 0, (halfPoint t (strandPlace k N j)).1 1, 0]
      rw [h2 t ht']
      rfl
  · refine (hk.isOpenChart_port hb (ε f)).contMDiffOn.continuousOn.comp ?_
      fun t ht' => ⟨ht t ht', hj⟩
    exact ((contDiff_euclidean (n := 0)).2 fun i => by
      fin_cases i
      exacts [contDiff_id, contDiff_const, contDiff_const]).continuous.continuousOn

/-- **The glued picture is compact.** -/
theorem isCompact_gluedFrames (hk : IsFaceCharts o lam κ)
    (hP : ∀ f, IsFacePicture n (w f) (P f) (V f)) :
    IsCompact (Sigma.fst '' gluedFrames lam κ ε w P) := by
  have := lam.finite_faces
  have hC : Sigma.fst '' gluedFrames lam κ ε w P =
      (⋃ f, thickChart (κ f) (ε f) '' (Sigma.fst '' P f ∩ {p | 1 / 32 ≤ p 0})) ∪
        ⋃ f, ⋃ k, ⋃ j : Fin (w f k).length,
          (fun t : ℝ => thickChart (κ f) (ε f) !₂[t, strandPlace k (w f k).length j, 0]) ''
            Icc 0 (1 / 32) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, ⟨f, y, hy, h0, rfl⟩ | ⟨f, k, -, y, hy, h0, rfl⟩ | ⟨f, k, -, y, hy, h0, rfl⟩, rfl⟩
      · by_cases h : 1 / 32 ≤ y.1 0
        · exact Or.inl (mem_iUnion.2 ⟨f, y.1, ⟨⟨y, hy, rfl⟩, h⟩, rfl⟩)
        · rw [not_le] at h
          obtain ⟨k, hk'⟩ := (hP f).low y hy h0 (by linarith)
          obtain ⟨j, hj⟩ := mem_portPicture_iff_graph.1 (((hP f).port k y h0 hk').1 hy)
          exact Or.inr (mem_iUnion.2 ⟨f, mem_iUnion₂.2 ⟨k, j, y.1 0, ⟨h0.le, h.le⟩,
            congrArg (thickChart (κ f) (ε f)) (fst_of_mem_graphRay hj).symm⟩⟩)
      · obtain ⟨j, hj⟩ := mem_portPicture_iff_graph.1 hy
        exact Or.inr (mem_iUnion.2 ⟨f, mem_iUnion₂.2 ⟨k, j, y.1 0,
          ⟨h0.ge, h0.le.trans (by norm_num)⟩,
            congrArg (thickChart (κ f) (ε f)) (fst_of_mem_graphRay hj).symm⟩⟩)
      · obtain ⟨j, hj⟩ := exists_place_of_mem_halfPortPicture hy h0
        exact Or.inr (mem_iUnion.2 ⟨f, mem_iUnion₂.2 ⟨k, j, 0, ⟨le_rfl, by norm_num⟩,
            (congrArg (thickChart (κ f) (ε f)) hj).symm.trans (thickChart_toSpace _ _ _)⟩⟩)
    · refine iUnion_subset fun f => ?_
      rintro _ ⟨_, ⟨⟨y, hy, rfl⟩, h⟩, rfl⟩
      exact ⟨_, Or.inl ⟨f, y, hy, (show (0 : ℝ) < 1 / 32 by norm_num).trans_le h, rfl⟩, rfl⟩
    · refine iUnion_subset fun f => iUnion₂_subset fun k j => ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y, hy, hyt⟩ := exists_mem_portPicture k (w f k) j t
      have hy0 : y.1 0 = t := congrArg (fun v : Space => v 0) hyt
      show thickChart (κ f) (ε f) !₂[t, strandPlace k (w f k).length j, 0] ∈ _
      rw [← hyt]
      rcases ht.1.lt_or_eq with h0 | h0
      · refine ⟨_, mem_gluedFrames_of_port hP hy (hy0.symm ▸ h0) ⟨?_, ?_⟩, rfl⟩
        · show |y.1 0| < 3 / 16
          rw [hy0, abs_of_pos h0]
          linarith [ht.2]
        · exact abs_sub_lt_of_mem_portPicture hy
      · by_cases hb : lam.IsBoundaryEdge (lam.side f k)
        · obtain ⟨z, ⟨hz, -⟩, rfl⟩ := (image_halfPortPicture k (w f k) univ).superset
            ⟨hy, (⟨!₂[t, strandPlace k (w f k).length j], ht.1⟩, 0), mem_univ _, hyt.symm⟩
          exact ⟨_, Or.inr (Or.inr ⟨f, k, hb, z, hz, hy0.trans h0.symm, rfl⟩),
            (thickChart_toSpace _ _ _).symm⟩
        · exact ⟨_, Or.inr (Or.inl ⟨f, k, hb, y, hy, hy0.trans h0.symm, rfl⟩), rfl⟩
  rw [hC]
  refine (isCompact_iUnion fun f => ?_).union (isCompact_iUnion fun f => isCompact_iUnion fun k =>
    isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (continuousOn_port hk f k j))
  refine (hP f).isCompact.image_of_continuousOn
    ((hk.isOpenChart_face f (ε f)).contMDiffOn.continuousOn.mono fun p hp => ?_)
  exact (show (0 : ℝ) < 1 / 32 by norm_num).trans_le hp.2

/-- A set which is in coordinates a given picture agrees with it. -/
theorem agreeNear_of_inter_pairsOver {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H₁ M] {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N] {φ : M → N} {U B : Set M}
    (h : IsOpenChart J₁ J₂ φ U) (hB : IsOpen B) (hBU : B ⊆ U) {A : Set (TangentPair J₂ N)}
    {Q : Set (TangentPair J₁ M)}
    (hA : A ∩ pairsOver (φ '' B) = tangentPairMap φ '' (Q ∩ pairsOver B)) {p : M} (hp : p ∈ B) :
    AgreeNear A (tangentPairMap φ '' (Q ∩ pairsOver U)) (φ p) := by
  filter_upwards [(h.isOpen_image B hBU hB).mem_nhds ⟨p, hp, rfl⟩] with q hq x hx
  constructor
  · intro hxA
    obtain ⟨z, ⟨hz, hzB⟩, rfl⟩ := hA.subset ⟨hxA, show x.1 ∈ φ '' B from hx.symm ▸ hq⟩
    exact ⟨z, ⟨hz, hBU hzB⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩
    obtain ⟨b, hb, hbq⟩ := hq
    obtain rfl : b = z.1 := h.injOn (hBU hb) hzU (hbq.trans hx.symm)
    exact (hA.superset ⟨z, ⟨hz, hb⟩, rfl⟩).1

/-- The window at a port is open. -/
theorem isOpen_portWindow (k : Fin 3) (δ : ℝ) : IsOpen (portWindow k δ) := by
  have hc : ∀ i : Fin 2, Continuous fun p : EuclideanSpace ℝ (Fin 2) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  exact (isOpen_lt (hc 0).abs continuous_const).inter
    (isOpen_lt ((hc 1).sub continuous_const).abs continuous_const)

/-- The points at the port of an interior edge are not on the boundary. -/
theorem notMem_boundary_of_mem_openWindow (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openWindow k) : κ f p ∉ (𝓡∂ 2).boundary S := by
  obtain ⟨v, rfl⟩ := exists_toPort_eq_of_mem hp
  exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hk.isInteriorPoint_toPort hb v)

section Web

variable (hk : IsFaceCharts o lam κ)
  (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
  (hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
    w g l = ((w f k).map not).reverse)
  (hP : ∀ f, IsFacePicture n (w f) (P f) (V f))
include hk hP

/-- The vertices over a face. -/
theorem mem_gluedVertices_iff {f : F} {p : Space} (hp : 0 < p 0) :
    thickChart (κ f) (ε f) p ∈ ⋃ g, thickChart (κ g) (ε g) '' V g ↔ p ∈ V f := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨f, p, h, rfl⟩⟩
  obtain ⟨g, v, hv, he⟩ := mem_iUnion.1 h
  have h0 : 0 < v 0 := (show (0 : ℝ) < 1 / 32 by norm_num).trans_le ((hP g).subset hv).2
  obtain ⟨rfl, -⟩ := hk.eq_of_pos (p := !₂[v 0, v 1]) (q := !₂[p 0, p 1]) h0 hp
    (congrArg Prod.fst he)
  rwa [← hk.injOn_thickChart _ _ h0 hp he]

/-- The vertices are not on the edges. -/
theorem notMem_vertices_of_mem_edgeSet {p : S × ℝ} {e : E} (hp : p.1 ∈ lam.edgeSet e) :
    p ∉ ⋃ g, thickChart (κ g) (ε g) '' V g := by
  intro h
  obtain ⟨g, v, hv, rfl⟩ := mem_iUnion.1 h
  exact hk.apply_notMem_edgeSet g e (p := !₂[v 0, v 1])
    ((show (0 : ℝ) < 1 / 32 by norm_num).trans_le ((hP g).subset hv).2) hp

include hε hw

omit hw in
/-- There are no vertices at the port of an interior edge. -/
theorem notMem_vertices_of_mem_portWindow {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) {p : Space}
    (hp : !₂[p 0, p 1] ∈ portWindow k (3 / 16)) :
    thickChart (κ f) (ε f) p ∉ ⋃ g, thickChart (κ g) (ε g) '' V g := by
  have hp1 : |p 1 - portPlace k| < 3 / 8 := hp.2
  rcases lt_trichotomy 0 (p 0) with h0 | h0 | h0
  · rw [mem_gluedVertices_iff hk hP h0]
    exact fun h => (hP f).notMem p h k hp
  · exact notMem_vertices_of_mem_edgeSet hk hP (hk.apply_mem_edgeSet_of_eq_zero f
      (p := !₂[p 0, p 1]) h0.symm (hp1.trans (by norm_num)))
  · obtain ⟨g, l, hne, hs⟩ := exists_second_side hb
    rw [(thickChart_eventuallyEq hk hne hs (hε f k g l hne hs) (hp.1.trans (by norm_num))
      (hp1.trans (by norm_num))).eq_of_nhds, comp_apply,
      mem_gluedVertices_iff hk hP (by rw [portTurn_apply]; exact neg_pos.2 h0)]
    exact fun h => (hP g).notMem _ h l (portTurn_mem_portWindow k l hp)

/-- **The glued picture is a web near each of its points**, with the highest states at its ends. -/
theorem isWebAt_gluedFrames (hn : 0 < n) {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x ∈ gluedFrames lam κ ε w P) : IsWebAt (gluedFrames lam κ ε w P)
      (⋃ g, thickChart (κ g) (ε g) '' V g) (fun l : Fin n => {p | (l : ℕ) + 1 = n ∧
        p ∈ Sigma.fst '' gluedFrames lam κ ε w P ∧ p.1 ∈ (𝓡∂ 2).boundary S}) x.1 := by
  have hint : ∀ s : S, s ∉ (𝓡∂ 2).boundary S → s ∈ (𝓡∂ 2).interior S := fun s hs =>
    (𝓡∂ 2).compl_boundary.subset hs
  have hx' := hx
  rcases hx with ⟨f, y, hy, h0, rfl⟩ | ⟨f, k, hb, y, hy, h0, rfl⟩ | ⟨f, k, hb, y, hy, h0, rfl⟩
  · have h1 := hk.notMem_boundary (f := f) (p := !₂[y.1 0, y.1 1]) h0
    have h2 := hk.isOpenChart_face f (ε f)
    exact Or.inl ⟨hint _ h1, fun l hl => h1 hl.2.2, ((hP f).web y hy h0).image h2 h0
      (agreeNear_of_inter_pairsOver h2 h2.isOpen subset_rfl (gluedFrames_inter_face hk f) h0)
      (mem_gluedVertices_iff hk hP h0).symm⟩
  · have hp : !₂[y.1 0, y.1 1] ∈ portWindow k (3 / 16) :=
      ⟨by show |y.1 0| < 3 / 16; rw [h0]; norm_num, abs_sub_lt_of_mem_portPicture hy⟩
    have hsub : {p : Space | !₂[p 0, p 1] ∈ portWindow k (3 / 16)} ⊆
        {p | !₂[p 0, p 1] ∈ openWindow k} := fun p hp =>
      ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
    have h1 := notMem_boundary_of_mem_openWindow hk hb (hsub hp)
    have h2 := hk.isOpenChart_port hb (ε f)
    refine Or.inl ⟨hint _ h1, fun l hl => h1 hl.2.2,
      (isInnerWebAt_portPicture hy).image h2 (hsub hp)
      (agreeNear_of_inter_pairsOver h2 ?_ hsub (gluedFrames_inter_port hk hε hw hP hb) hp)
      (iff_of_false (notMem_empty _) (notMem_vertices_of_mem_portWindow hk hε hP hb hp))⟩
    exact (isOpen_portWindow k _).preimage planeCoordinates.continuous
  · have hy' := abs_sub_lt_of_mem_portPicture (mem_halfPortPicture_iff.1 hy)
    have hp : y.1.1.1 ∈ portWindow k (3 / 16) := ⟨by rw [h0]; norm_num, hy'⟩
    have hsub : {p : EuclideanHalfSpace 2 × ℝ | p.1.1 ∈ portWindow k (3 / 16)} ⊆
        {p | p.1.1 ∈ openWindow k} := fun p hp =>
      ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
    have h1 := hk.apply_mem_edgeSet_of_eq_zero f h0 (hy'.trans (by norm_num))
    have h2 := hk.isOpenChart_wall hb (ε f)
    have h3 := Surface.IdealTriangulation.edgeSet_subset_boundary hb h1
    obtain ⟨s, hs⟩ := exists_star_halfPortPicture hy h0
    have : T2Space (EuclideanHalfSpace 2) :=
      inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    refine Or.inr ⟨h3, notMem_vertices_of_mem_edgeSet hk hP h1,
      ⟨⟨n - 1, Nat.sub_lt hn one_pos⟩, ⟨Nat.sub_add_cancel hn, ⟨_, hx', rfl⟩, h3⟩, fun l hl => ?_⟩,
      hs.exists_image h2 (hsub hp) (mfderiv_halfThickChart_up (h2.mdifferentiableAt (hsub hp)))
        (agreeNear_of_inter_pairsOver h2 ?_ hsub (gluedFrames_inter_wall hk hP hb) hp)⟩
    · exact Fin.ext (Nat.eq_sub_of_add_eq hl.1)
    · exact (isOpen_portWindow k _).preimage (continuous_subtype_val.comp continuous_fst)

omit hε hw hP in
/-- The ends of the glued picture on one boundary edge have different heights. -/
theorem eq_of_end (hε0 : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → ε f k ≠ 0)
    {x y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ gluedFrames lam κ ε w P)
    (hy : y ∈ gluedFrames lam κ ε w P) (hxb : x.1.1 ∈ (𝓡∂ 2).boundary S)
    (hyb : y.1.1 ∈ (𝓡∂ 2).boundary S) (h : connectedComponentIn ((𝓡∂ 2).boundary S) x.1.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) y.1.1) (hh : x.1.2 = y.1.2) : x.1 = y.1 := by
  have hend : ∀ {f k}, ∀ j : Fin (w f k).length,
      κ f !₂[0, strandPlace k (w f k).length j] ∈ lam.edgeSet (lam.side f k) := fun {f k} j =>
    hk.apply_mem_edgeSet_of_eq_zero f rfl ((abs_strandPlace_sub k j).trans (by norm_num))
  obtain ⟨f, k, hb, i, hi⟩ := exists_end_gluedFrames hk hx hxb
  obtain ⟨g, l, hb', j, hj⟩ := exists_end_gluedFrames hk hy hyb
  rw [← hi, ← hj] at h hh ⊢
  have h1 := (Surface.IdealTriangulation.connectedComponentIn_boundary_eq hb (hend i)).symm.trans
    (h.trans (Surface.IdealTriangulation.connectedComponentIn_boundary_eq hb' (hend j)))
  have h2 : lam.side f k = lam.side g l := by_contra fun hne =>
    disjoint_left.1 (lam.edgeSet_disjoint hne) (hend i) (h1 ▸ hend i)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hb.unique (y₁ := (f, k)) rfl (y₂ := (g, l)) h2.symm)
  have h3 : 0 + heightTilt (ε f) (strandPlace k (w f k).length i) =
    0 + heightTilt (ε f) (strandPlace k (w f k).length j) := hh
  rw [strandPlace, strandPlace, heightTilt_port, heightTilt_port, zero_add, zero_add] at h3
  have h4 := mul_left_cancel₀ (hε0 f k hb) h3
  rw [strandPlace, strandPlace, h4]

/-- **Pictures over the faces are a web.** -/
theorem exists_framedWeb_of_isFacePicture [T2Space S] (hn : 0 < n)
    (hε0 : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → ε f k ≠ 0) :
    ∃ W : FramedWeb (𝓡∂ 2) S n, HasHighestStates W ∧ HasBoundaryPorts lam κ ε w (3 / 16) W ∧
      HasInteriorPorts lam κ ε w (3 / 16) W ∧
      ∀ f, W.HasPicture (thickChart (κ f) (ε f)) {p | 0 < p 0} (P f) (V f) fun _ => ∅ := by
  have := lam.finite_faces
  set A := gluedFrames lam κ ε w P with hA
  set T : Fin n → Set (S × ℝ) := fun l => {p | (l : ℕ) + 1 = n ∧ p ∈ Sigma.fst '' A ∧
    p.1 ∈ (𝓡∂ 2).boundary S} with hT
  set V' : Set (S × ℝ) := ⋃ g, thickChart (κ g) (ε g) '' V g with hV'
  have hTfin : ∀ l, (T l).Finite := fun l => by
    refine (finite_iUnion fun f => finite_iUnion fun k => finite_range fun j : Fin (w f k).length =>
      thickChart (κ f) (ε f) !₂[0, strandPlace k (w f k).length j, 0]).subset ?_
    rintro _ ⟨-, ⟨x, hx, rfl⟩, hb⟩
    obtain ⟨f, k, -, j, hj⟩ := exists_end_gluedFrames hk hx hb
    exact mem_iUnion₂.2 ⟨f, k, j, hj⟩
  have hVA : V' ⊆ Sigma.fst '' A := iUnion_subset fun f => by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨⟨y, hy, rfl⟩, h0⟩ := (hP f).subset hv
    exact ⟨_, Or.inl ⟨f, y, hy, (show (0 : ℝ) < 1 / 32 by norm_num).trans_le h0, rfl⟩, rfl⟩
  obtain ⟨W, hWf, hWv, hWs⟩ := exists_framedWeb (A := A) (V := V') (T := T)
    (isCompact_gluedFrames hk hP)
    (fun p ⟨x, hx, hxp⟩ => hxp ▸ isWebAt_gluedFrames hk hε hw hP hn hx)
    (finite_iUnion fun f => (hP f).finite.image _) hTfin hVA (fun l p hp => hp.2.1) (by
      intro p hp q hq h hh
      obtain ⟨l, -, ⟨x, hx, rfl⟩, hxb⟩ := mem_iUnion.1 hp
      obtain ⟨l', -, ⟨y, hy, rfl⟩, hyb⟩ := mem_iUnion.1 hq
      exact eq_of_end hk hε0 hx hy hxb hyb h hh)
  have hcar : W.carrier = Sigma.fst '' A := congrArg (Sigma.fst '' ·) hWf
  have hempty : ∀ {φ : Space → S × ℝ} {B : Set Space} (l : Fin n),
      (∀ p ∈ B, (φ p).1 ∉ (𝓡∂ 2).boundary S) → W.states l ∩ φ '' B = φ '' (∅ ∩ B) :=
    fun {φ B} l h => by
      rw [empty_inter, image_empty, hWs]
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨hp, p, hpB, rfl⟩
      exact h p hpB hp.2.2
  have hwin : ∀ {k : Fin 3} {p : Space}, !₂[p 0, p 1] ∈ portWindow k (3 / 16) →
      !₂[p 0, p 1] ∈ openWindow k := fun hp =>
    ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
  refine ⟨W, fun l hl => ?_, ⟨fun f k hb => ?_, fun p hp hpb => ?_⟩,
    ⟨fun f k hb => ⟨?_, ?_, fun l => ?_⟩, fun p hp hpe => ?_⟩, fun f => ⟨?_, ?_, fun l => ?_⟩⟩
  · rw [hWs]
    exact eq_empty_of_forall_notMem fun p hp => hl hp.1
  · rw [hWf]
    exact gluedFrames_inter_wall hk hP hb
  · obtain ⟨x, hx, rfl⟩ := hcar.subset hp
    obtain ⟨f, k, hb, j, hj⟩ := exists_end_gluedFrames hk hx hpb
    exact ⟨f, k, hb, _, strandPos_mem_Ioo j, (congrArg Prod.fst hj).symm⟩
  · rw [hWf]
    exact gluedFrames_inter_port hk hε hw hP hb
  · rw [empty_inter, image_empty, hWv]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hp, p, hpB, rfl⟩
    exact notMem_vertices_of_mem_portWindow hk hε hP hb hpB hp
  · exact hempty l fun p hp => notMem_boundary_of_mem_openWindow hk hb (hwin hp)
  · obtain ⟨x, hx, rfl⟩ := hcar.subset hp
    obtain ⟨⟨e, he⟩, hxe⟩ := mem_iUnion.1 hpe
    obtain ⟨f, k, rfl, ⟨hb, y, hy, hy0, rfl⟩ | ⟨hb, -⟩⟩ := exists_port_of_mem_edgeSet hk hx hxe
    · obtain ⟨j, hj⟩ := mem_portPicture_iff_graph.1 hy
      refine ⟨f, k, hb, _, strandPos_mem_Ioo j, ?_⟩
      have h1 := fst_of_mem_graphRay hj
      rw [hy0] at h1
      exact congrArg (fun p => (thickChart (κ f) (ε f) p).1) h1
    · exact absurd hb he
  · rw [hWf]
    exact gluedFrames_inter_face hk f
  · rw [hWv]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hp, p, hpB, rfl⟩
      exact ⟨p, ⟨(mem_gluedVertices_iff hk hP hpB).1 hp, hpB⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, hpB⟩, rfl⟩
      exact ⟨(mem_gluedVertices_iff hk hP hpB).2 hp, p, hpB, rfl⟩
  · exact hempty l fun p hp => hk.notMem_boundary (p := !₂[p 0, p 1]) hp

end Web

end FurtherTheorems.SLnInjective
