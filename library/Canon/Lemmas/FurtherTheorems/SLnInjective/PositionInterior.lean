/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionInteriorEdge
import Canon.Lemmas.Skein.SLnCut.FanTangle
import Canon.Lemmas.Skein.Wall.WallArcFinite

/-!
# Standard position at the interior edges

A web that is transverse to the interior edges of an ideal triangulation is isotopic to one that
crosses every interior edge only at its port, in straight strands at the standard places and
heights, first the strands of one direction and then those of the other.

## Main results

* `FurtherTheorems.SLnInjective.eventually_hasInteriorPorts`: standard position at the interior edges,
  from the strands seen from one side of each edge.
* `FurtherTheorems.SLnInjective.exists_isotopic_hasInteriorPorts`: webs have this position.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.KRel Skein.SLnCut Skein.Fibred Skein.WebPicture Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The coordinates of a wall chart at the port of the side `k`, from the chart `c` of the face. -/
def portChart {S : Type*} (c : EuclideanSpace ℝ (Fin 2) → S) (k : Fin 3) (q : Space) : S × ℝ :=
  (c (toPort k !₂[q 0, q 1]), q 2)

/-- The place of the `j`-th of `N` strands through the port of the side `k` in these
coordinates. -/
def portPoint (ε : Fin 3 → ℝ) (k : Fin 3) (N : ℕ) (j : Fin N) : Space :=
  !₂[0, tan (π * (strandPos N j / 4)), heightTilt ε (strandPlace k N j)]

/-- The place in the squeezed coordinates. -/
theorem squeeze_portPoint (ε : Fin 3 → ℝ) (k : Fin 3) {N : ℕ} (j : Fin N) :
    squeeze (portPoint ε k N j 1) = strandPos N j / 4 := by
  have h := strandPos_mem_Ioo j
  exact squeeze_tan ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The places are different. -/
theorem portPoint_injective (ε : Fin 3 → ℝ) (k : Fin 3) (N : ℕ) : Injective (portPoint ε k N) :=
  fun i j hij => by
    have h := squeeze_portPoint ε k i
    rw [hij, squeeze_portPoint, div_left_inj' (by norm_num)] at h
    exact (strandPos_injective N h).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : Surface.IdealTriangulation S F E} {n : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {W : FramedWeb (𝓡∂ 2) S n}

/-- A web transverse to a closed wall crosses every part of it finitely often. -/
theorem crossesWall_of_isTransverse {A B : Set S} (hA : IsClosed A) (hBA : B ⊆ A)
    (hW : W.IsTransverse A) : CrossesWall B W where
  vertices p hp hpB := by
    obtain ⟨nC, nE, c, e, s, -, -, hv, -, hT⟩ := hW
    obtain ⟨-, x, rfl⟩ := hv.subset hp
    exact hT.end_notMem x (hBA hpB)
  across x hx hxB := by
    obtain ⟨φ, hφ, h0, hd⟩ := isAcross_of_isTransverse hW hx (hBA hxB)
    exact ⟨φ, hφ, h0.mono fun z hz hzB => hz (hBA hzB), hd⟩
  finite := by
    obtain ⟨nC, nE, c, e, s, hp, hf, -, -, hT⟩ := hW
    refine (finite_webPoints_over hA hp (fun i t ht => (hT.circle i t ht).1) fun j t ht htA => ?_
      ).subset fun p hp => ⟨hf ▸ hp.1, hBA hp.2⟩
    have h0 : t ≠ 0 := fun h => hT.end_notMem (j, false) (by subst h; exact htA)
    have h1 : t ≠ 1 := fun h => hT.end_notMem (j, true) (by subst h; exact htA)
    have hio : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
    exact ⟨hio, (hT.edge j t hio htA).1⟩

/-- **A wall chart meets only one interior edge.** -/
theorem isWallChart_edgeSet {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : Space → S × ℝ} (hψ : IsWallChart o lam.interiorEdgeSet ch ψ) {e : E}
    (he : ¬ lam.IsBoundaryEdge e) {q : Space} (hq : (ψ q).1 ∈ lam.edgeSet e) :
    IsWallChart o (lam.edgeSet e) ch ψ ∧ ∀ e', ¬ lam.IsBoundaryEdge e' → e' ≠ e →
      ∀ p ∈ range ψ, p.1 ∉ lam.edgeSet e' := by
  have := lam.finite_edges
  have hF := hψ.isFibreChart
  have hA : ∀ {e}, ¬ lam.IsBoundaryEdge e → lam.edgeSet e ⊆ lam.interiorEdgeSet := fun he x hx =>
    mem_iUnion.2 ⟨⟨_, he⟩, hx⟩
  -- the part of the wall in the chart is connected
  have hc : ∀ q, (ψ q).1 ∈ lam.interiorEdgeSet → (ψ q).1 ∈ lam.edgeSet e := by
    have h1 : IsPreconnected ((fun q => (ψ q).1) '' {q : Space | q 0 = 0}) := by
      refine IsPreconnected.image (Convex.isPreconnected ?_) _
        (continuous_fst.comp hF.contMDiff.continuous).continuousOn
      intro x hx y hy a b _ _ _
      show a * x 0 + b * y 0 = 0
      rw [show x 0 = 0 from hx, show y 0 = 0 from hy]
      simp
    have h2 := FinitePieces.subset_of_inter_nonempty
      (C := fun e : {e // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1)
      (fun e => lam.isClosed_edgeSet e.1)
      (fun e e' hne => lam.edgeSet_disjoint fun h => hne (Subtype.ext h)) h1
      (by rintro _ ⟨q, hq, rfl⟩; exact (fst_mem_iff hψ q).2 hq) (i := ⟨e, he⟩)
      ⟨_, mem_image_of_mem _ ((fst_mem_iff hψ q).1 (hA he hq)), hq⟩
    exact fun q hq => h2 (mem_image_of_mem _ ((fst_mem_iff hψ q).1 hq))
  refine ⟨⟨hF, hψ.height, fun x hx => ⟨fun h => (hψ.mem_wall_iff x hx).1 (hA he h), fun h => ?_⟩⟩,
    ?_⟩
  · have h1 := apply_of_mem_source hψ (p := (x, 0)) hx
    have h2 := hc _ (by rw [h1]; exact (hψ.mem_wall_iff x hx).2 h)
    rwa [h1] at h2
  · rintro e' he' hne _ ⟨q, rfl⟩ hq'
    exact disjoint_left.1 (lam.edgeSet_disjoint hne) hq' (hc q (hA he' hq'))

/-- The wall chart at a port. -/
theorem IsFaceCharts.exists_isWallChart_portChart (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) :
    ∃ ch, IsWallChart o lam.interiorEdgeSet ch (portChart (κ f) k) := by
  obtain ⟨ch, ψ, hψ, hch⟩ := hk.exists_isWallChart hb
  have h : ψ = portChart (κ f) k := funext fun q =>
    Prod.ext ((hψ.isFibreChart.proj q).trans (hch _)) (hψ.height q)
  exact ⟨ch, h ▸ hψ⟩

/-- The strands of a row seen from the other side of the edge. -/
theorem exists_equiv_reverse (w : List Bool) :
    ∃ e : Fin w.length ≃ Fin (w.map not).reverse.length, ∀ i,
      strandPos _ (e i) = -strandPos _ i ∧ (w.map not).reverse.get (e i) = !w.get i := by
  have hlen : w.length = (w.map not).reverse.length := by simp
  refine ⟨Fin.revPerm.trans (finCongr hlen), fun i => ⟨?_, ?_⟩⟩
  · rw [← strandPos_rev]
    have key : ∀ {N N' : ℕ} (h : N = N') (j : Fin N),
        strandPos N' (finCongr h j) = strandPos N j := fun h j => by subst h; rfl
    exact key hlen (Fin.rev i)
  · have h : w.length - 1 - (w.length - (i + 1)) = (i : ℕ) := by omega
    simp only [List.get_eq_getElem, List.getElem_reverse, List.getElem_map, List.length_map,
      Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev, h]

/-- **The pictures on both sides of an interior edge.**  A web that crosses an interior edge in
standard strands has near the edge the picture of standard position on both sides. -/
theorem HasStrands.eventually_hasPicture [T2Space S] (hk : IsFaceCharts o lam κ) {f : F}
    {k : Fin 3} (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) {w : List Bool}
    (h : HasStrands (lam.edgeSet (lam.side f k)) (portChart (κ f) k)
      (portPoint (ε f) k w.length) w.get W) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), W.HasPicture (thickChart (κ f) (ε f))
        {p | !₂[p 0, p 1] ∈ portWindow k (squeeze δ)} (portPicture k w) ∅ (fun _ => ∅) ∧
      ∀ g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l →
        W.HasPicture (thickChart (κ g) (ε g)) {p | !₂[p 0, p 1] ∈ portWindow l (squeeze δ)}
          (portPicture l (w.map not).reverse) ∅ fun _ => ∅ := by
  obtain ⟨ch, hψ⟩ := hk.exists_isWallChart_portChart hb
  have hedge : (portChart (κ f) k 0).1 ∈ lam.edgeSet (lam.side f k) := hk.toPort_mem_edgeSet rfl
  replace hψ := (isWallChart_edgeSet hψ hb hedge).1
  -- the strands in a strip along the edge
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_mem_frames_iff hψ (portPoint_injective (ε f) k w.length)
    (fun _ => rfl) (M := tan (π * (3 / 8))) (fun q hq hq0 _ => by
      obtain ⟨i, hi⟩ := h.crossings.subset ⟨hq, (fst_mem_iff hψ q).2 hq0⟩
      exact ⟨i, (hψ.isFibreChart.injective hi).symm⟩) h.frames
  have hM : ∀ t : ℝ, |squeeze t| < 3 / 8 → |t| ≤ tan (π * (3 / 8)) := fun t ht => by
    by_contra hcon
    have h2 := strictMono_squeeze (not_le.1 hcon)
    rw [squeeze_tan (by norm_num)] at h2
    rcases le_total 0 t with h3 | h3
    · rw [abs_of_nonneg h3] at h2
      linarith [le_abs_self (squeeze t)]
    · rw [abs_of_nonpos h3, squeeze_neg] at h2
      linarith [neg_le_abs (squeeze t)]
  -- no vertices near the edge
  have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ W.vertices, ∀ q : Space, |q 0| < δ →
      portChart (κ f) k q ≠ p := by
    rw [eventually_all_finite W.finite_vertices]
    intro p hp
    by_cases hpr : p ∈ range (portChart (κ f) k)
    · obtain ⟨q, rfl⟩ := hpr
      have hq : q 0 ≠ 0 := fun h0 => h.vertices _ hp ((fst_mem_iff hψ q).2 h0)
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hq)] with δ hδ q' hq' heq
      rw [hψ.isFibreChart.injective heq] at hq'
      exact absurd (hq'.trans hδ.2) (lt_irrefl _)
    · exact Eventually.of_forall fun δ q _ hq => hpr ⟨q, hq⟩
  filter_upwards [h₂, Ioo_mem_nhdsGT hδ₁] with δ hv hδ
  refine ⟨hasPicture_port hk hb (.inl rfl) hψ (fun q => by simp [portChart])
    (fun q hq0 hq1 => h₁ q (hq0.trans hδ.2) (hM _ hq1)) (fun q hq0 _ hq => hv _ hq q hq0 rfl)
    (Equiv.refl _) (fun i => ?_) (fun i => rfl) (fun i => (one_mul _).symm), ?_⟩
  · rw [one_mul, squeeze_portPoint]
    rfl
  intro g l hne hs hε
  obtain ⟨e, he⟩ := exists_equiv_reverse w
  refine hasPicture_port hk (hs ▸ hb) (.inr rfl) hψ (fun q => ?_)
    (fun q hq0 hq1 => h₁ q (hq0.trans hδ.2) (hM _ hq1)) (fun q hq0 _ hq => hv _ hq q hq0 rfl)
    e (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · have h3 := hk.apply_toPort hne hs !₂[q 0, q 1]
    refine Prod.ext (h3.trans (congrArg (fun v => κ g (toPort l v)) ?_)) rfl
    ext i
    fin_cases i <;> simp
  · rw [neg_one_mul, squeeze_neg, squeeze_portPoint, (he i).1, neg_div]
  · show heightTilt (ε f) (strandPlace k w.length i) = _
    rw [strandPlace, strandPlace, heightTilt_port_of_le _ _ (abs_strandPos_div_le _),
      heightTilt_port_of_le _ _ (abs_strandPos_div_le _), (he i).1, hε]
    ring
  · rw [(he i).2]
    cases w.get i <;> simp [dirSign]

/-- **The interior edges one after the other.**  With one side `s e` of every interior edge chosen,
a transverse web is moved until it crosses given interior edges in standard strands. -/
theorem exists_isotopic_forall_hasStrands (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hk : IsFaceCharts o lam κ) (ε : F → Fin 3 → ℝ) (hW : W.IsTransverse lam.interiorEdgeSet)
    {s : {e // ¬ lam.IsBoundaryEdge e} → F × Fin 3} (hs : ∀ e, lam.side (s e).1 (s e).2 = e.1)
    (T : Finset {e // ¬ lam.IsBoundaryEdge e}) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (w : {e // ¬ lam.IsBoundaryEdge e} → List Bool),
      W.Isotopic W' ∧
      (∀ e ∈ T, HasStrands (lam.edgeSet e) (portChart (κ (s e).1) (s e).2)
          (portPoint (ε (s e).1) (s e).2 (w e).length) (w e).get W' ∧
        (w e).length = (W.carrier ∩ Prod.fst ⁻¹' lam.edgeSet e).ncard ∧
        ∃ a c, w e = List.replicate a true ++ List.replicate c false) ∧
      ∀ e ∉ T, CrossesWall (lam.edgeSet e) W' ∧
        W'.carrier ∩ Prod.fst ⁻¹' lam.edgeSet e = W.carrier ∩ Prod.fst ⁻¹' lam.edgeSet e := by
  classical
  have := lam.t2Space
  have hsub : ∀ e : {e // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e ⊆ lam.interiorEdgeSet :=
    fun e x hx => mem_iUnion.2 ⟨e, hx⟩
  induction T using Finset.induction_on with
  | empty => exact ⟨W, fun _ => [], .refl _, fun e he => absurd he (Finset.notMem_empty e),
      fun e _ => ⟨crossesWall_of_isTransverse lam.isClosed_interiorEdgeSet (hsub e) hW, rfl⟩⟩
  | @insert e T he ih =>
    obtain ⟨W₁, w, hW₁, hT, hT'⟩ := ih
    obtain ⟨h₁, hc₁⟩ := hT' e he
    -- the wall chart at the port, and one that contains it and the crossings
    have hb : ¬ lam.IsBoundaryEdge (lam.side (s e).1 (s e).2) := (hs e).symm ▸ e.2
    obtain ⟨ch', hψ'⟩ := hk.exists_isWallChart_portChart hb
    have hp : (portChart (κ (s e).1) (s e).2 0).1 ∈ lam.edgeSet e :=
      hs e ▸ hk.toPort_mem_edgeSet rfl
    obtain ⟨hψ', hd'⟩ := isWallChart_edgeSet hψ' e.2 hp
    have hwall : IsWallCurve (𝓡∂ 2) lam.interiorEdgeSet := hlam.isWallCurve_iUnion_interiorEdges
    obtain ⟨ch, ψ, hψ, hpc, hPc⟩ := hwall.exists_isWallChart_of_finite finrank_euclideanSpace_fin o
      (hsub e hp) (h₁.finite.image Prod.fst) (by
        rintro _ ⟨p, hp', rfl⟩
        exact (lam.isConnected_edgeSet e.1).isPreconnected.subset_connectedComponentIn hp (hsub e)
          hp'.2)
    obtain ⟨hψ, hd⟩ := isWallChart_edgeSet hψ e.2 (q := !₂[ch (portChart (κ (s e).1) (s e).2 0).1 0,
      ch (portChart (κ (s e).1) (s e).2 0).1 1, 0]) (by
        rw [apply_of_mem_source hψ (p := ((portChart (κ (s e).1) (s e).2 0).1, 0)) hpc]
        exact hp)
    obtain ⟨W₂, L, w', hW₂, hLc, hL, ha, h₂, hlen, hac⟩ := h₁.exists_isotopic_sorted
      (lam.isClosed_edgeSet e.1) hψ hψ' (fun p hp hpe => hPc (mem_image_of_mem _ ⟨hp, hpe⟩)) hpc
      (r := portPoint (ε (s e).1) (s e).2) (portPoint_injective _ _) fun _ _ => rfl
    have hLe : ∀ e' : {e // ¬ lam.IsBoundaryEdge e}, e' ≠ e → ∀ p ∈ L, p.1 ∉ lam.edgeSet e' :=
      fun e' hne p hp => (hL hp).elim (hd e'.1 e'.2 (fun h => hne (Subtype.ext h)) p)
        (hd' e'.1 e'.2 (fun h => hne (Subtype.ext h)) p)
    refine ⟨W₂, update w e w', hW₁.trans _ _ _ hW₂, fun e' he' => ?_, fun e' he' => ?_⟩
    · rcases Finset.mem_insert.1 he' with rfl | heT
      · rw [update_self]
        exact ⟨h₂, hlen.trans (congrArg ncard hc₁), hac⟩
      · have hne : e' ≠ e := fun h => he (h ▸ heT)
        rw [update_of_ne hne]
        obtain ⟨h3, h4⟩ := hT e' heT
        refine ⟨h3.congr ?_ hLc ha (hLe e' hne), h4⟩
        obtain ⟨ch'', hψ''⟩ := hk.exists_isWallChart_portChart (f := (s e').1) (k := (s e').2)
          ((hs e').symm ▸ e'.2)
        exact hψ''.isFibreChart.contMDiff.continuous
    · obtain ⟨hne, heT⟩ := not_or.1 fun h => he' (Finset.mem_insert.2 h)
      obtain ⟨h3, h4⟩ := hT' e' heT
      exact ⟨h3.congr ha (hLe e' hne), (ha.crossings_eq_of_notMem (hLe e' hne)).trans h4⟩

/-- **From the strands to standard position.**  A web which crosses every interior edge, seen from
one side, in standard strands is in standard position at the interior edges. -/
theorem eventually_hasInteriorPorts [T2Space S] (hk : IsFaceCharts o lam κ)
    {w : F → Fin 3 → List Bool}
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      ¬ lam.IsBoundaryEdge (lam.side f k) → w g l = ((w f k).map not).reverse)
    {s : {e // ¬ lam.IsBoundaryEdge e} → F × Fin 3} (hs : ∀ e, lam.side (s e).1 (s e).2 = e.1)
    (h : ∀ e, HasStrands (lam.edgeSet e.1) (portChart (κ (s e).1) (s e).2)
      (portPoint (ε (s e).1) (s e).2 (w (s e).1 (s e).2).length) (w (s e).1 (s e).2).get W) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasInteriorPorts lam κ ε w (squeeze δ) W := by
  have := lam.finite_edges
  have hb : ∀ e : {e // ¬ lam.IsBoundaryEdge e}, ¬ lam.IsBoundaryEdge (lam.side (s e).1 (s e).2) :=
    fun e => by rw [hs]; exact e.2
  have hst : ∀ e : {e // ¬ lam.IsBoundaryEdge e}, HasStrands
      (lam.edgeSet (lam.side (s e).1 (s e).2)) (portChart (κ (s e).1) (s e).2)
      (portPoint (ε (s e).1) (s e).2 (w (s e).1 (s e).2).length) (w (s e).1 (s e).2).get W :=
    fun e => by rw [hs]; exact h e
  filter_upwards [eventually_all.2 fun e => (hst e).eventually_hasPicture hk (hb e)] with δ hδ
  refine ⟨fun g l hgl => ?_, fun p hp hpA => ?_⟩
  · obtain ⟨h1, h2⟩ := hδ ⟨_, hgl⟩
    obtain ⟨⟨f, k⟩, hfk⟩ : ∃ x, s ⟨_, hgl⟩ = x := ⟨_, rfl⟩
    have hs' := hs ⟨_, hgl⟩
    rw [hfk] at h1 h2 hs'
    by_cases hne : (f, k) = (g, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      exact h1
    · rw [hw f k g l hne hs' (by rw [hs']; exact hgl)]
      exact h2 g l hne hs' (hε _ _ _ _ hne hs')
  · obtain ⟨e, he⟩ := mem_iUnion.1 hpA
    obtain ⟨j, rfl⟩ := (h e).crossings.subset ⟨hp, he⟩
    refine ⟨(s e).1, (s e).2, hb e, _, strandPos_mem_Ioo j, ?_⟩
    show κ (s e).1 !₂[squeeze 0,
      portPlace (s e).2 + squeeze (portPoint (ε (s e).1) (s e).2 _ j 1)] = _
    rw [squeeze_zero, squeeze_portPoint]

/-- **Standard position at the interior edges.**  A web that is transverse to the interior edges is
isotopic to one that crosses every interior edge in standard strands at its port, as often as
before, on every side first the strands that enter the face there and then the others. -/
theorem exists_isotopic_hasInteriorPorts (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hk : IsFaceCharts o lam κ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (W : FramedWeb (𝓡∂ 2) S n) (hW : W.IsTransverse lam.interiorEdgeSet) :
    ∃ (w : F → Fin 3 → List Bool) (δ : ℝ) (W' : FramedWeb (𝓡∂ 2) S n), 0 < δ ∧ δ < 1 / 2 ∧
      W.Isotopic W' ∧ HasInteriorPorts lam κ ε w δ W' ∧
      (∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) → (w f k).length =
        (W.carrier ∩ Prod.fst ⁻¹' lam.edgeSet (lam.side f k)).ncard) ∧
      (∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) →
        ∃ a b, w f k = List.replicate a true ++ List.replicate b false) ∧
      ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
        w g l = ((w f k).map not).reverse := by
  classical
  have := lam.t2Space
  have := lam.finite_edges
  have := Fintype.ofFinite {e // ¬ lam.IsBoundaryEdge e}
  choose f k hfk using lam.side_surjective
  let s : {e // ¬ lam.IsBoundaryEdge e} → F × Fin 3 := fun e => (f e, k e)
  have hs : ∀ e, lam.side (s e).1 (s e).2 = e.1 := fun e => hfk e
  obtain ⟨W', w, hWW', h, -⟩ := exists_isotopic_forall_hasStrands hlam hk ε hW hs Finset.univ
  replace h := fun e => h e (Finset.mem_univ e)
  -- the strands at the chosen sides and at the other ones
  let u : E → List Bool := fun e => if h : lam.IsBoundaryEdge e then [] else w ⟨e, h⟩
  let w' : F → Fin 3 → List Bool := fun g l =>
    if (f (lam.side g l), k (lam.side g l)) = (g, l) then u (lam.side g l)
    else ((u (lam.side g l)).map not).reverse
  have hw : ∀ g l, ¬ lam.IsBoundaryEdge (lam.side g l) →
      (w' g l).length = (W.carrier ∩ Prod.fst ⁻¹' lam.edgeSet (lam.side g l)).ncard ∧
      ∃ a b, w' g l = List.replicate a true ++ List.replicate b false := fun g l hb => by
    obtain ⟨-, h3, a, b, h4⟩ := h ⟨_, hb⟩
    have hu : u (lam.side g l) = w ⟨_, hb⟩ := dif_neg hb
    by_cases hgl : (f (lam.side g l), k (lam.side g l)) = (g, l)
    · have hw : w' g l = w ⟨_, hb⟩ := (if_pos hgl).trans hu
      exact hw ▸ ⟨h3, a, b, h4⟩
    · have hw : w' g l = ((w ⟨_, hb⟩).map not).reverse := (if_neg hgl).trans (hu ▸ rfl)
      exact hw ▸ ⟨by simpa using h3, b, a, by simp [h4]⟩
  have hglue : ∀ g l g' l', (g, l) ≠ (g', l') → lam.side g l = lam.side g' l' →
      w' g' l' = ((w' g l).map not).reverse := fun g l g' l' hne hs => by
    have h1 := lam.side_le_two (f (lam.side g l), k (lam.side g l)) (g, l) (g', l') (hfk _) hs
    have h2 : ∀ v : List Bool, ((((v.map not).reverse).map not).reverse) = v := fun v => by
      simp [Function.comp_def]
    by_cases hgl : (f (lam.side g l), k (lam.side g l)) = (g, l)
    · have hgl' : (f (lam.side g' l'), k (lam.side g' l')) ≠ (g', l') := by
        rw [← hs, hgl]
        exact hne
      rw [show w' g l = _ from if_pos hgl, show w' g' l' = _ from if_neg hgl', hs]
    · have hgl' : (f (lam.side g' l'), k (lam.side g' l')) = (g', l') := by
        rw [← hs]
        exact (h1.resolve_left hgl).resolve_left hne
      rw [show w' g l = _ from if_neg hgl, show w' g' l' = _ from if_pos hgl', hs, h2]
  obtain ⟨δ, hI, hδ⟩ := ((eventually_hasInteriorPorts hk hε (fun g l g' l' hne hs _ =>
    hglue g l g' l' hne hs) hs fun e => by
      have h1 : w' (s e).1 (s e).2 = w e := by
        show ite _ _ _ = _
        rw [hs e, if_pos rfl]
        exact dif_neg e.2
      rw [h1]
      exact (h e).1).and self_mem_nhdsWithin).exists
  exact ⟨w', squeeze δ, W', squeeze_zero ▸ strictMono_squeeze hδ, (squeeze_mem δ).2, hWW', hI,
    fun g l hb => (hw g l hb).1, fun g l hb => (hw g l hb).2, hglue⟩

end FurtherTheorems.SLnInjective
