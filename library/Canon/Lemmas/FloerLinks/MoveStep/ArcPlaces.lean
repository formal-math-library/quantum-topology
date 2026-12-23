/-
The places of the edges of rim polygons on the arcs.
-/
import Canon.Lemmas.FloerLinks.MoveStep.RimDrawing

/-!
# Edges placed on arcs

An edge along the arcs has one place, an arc and a node on it at which it starts, and following
edges have following places.  So in the drawing of the polygons two segments in the disc are on
one arc when their places are, and come in the order of their nodes.

## Main definitions

* `FloerLinks.MoveStep.LiesAt`: the edge starts at the node of the arc.

## Main results

* `FloerLinks.MoveStep.IsRimPolygon.sameArc_iff`, `IsRimPolygon.precedes_iff`:
  arcs and their order in the drawing.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold ContDiff

open Diagram (SameParam PlaneDiagram polygonAngle polygonEdgeAt)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem inArc_of_mem)
open FloerLinks.Picture (polygonShadows IsDrawable angleOf toPlane step nextEdge)
open FloerLinks.Picture.IsDrawable (edgeAt)

namespace FloerLinks.MoveStep

variable {n a N : ℕ}

/-- The edge of the `j`-th polygon that starts at a node. -/
def edgeFrom (N : ℕ) (j : Fin n) (z : ℤ) : Σ _j : Fin n, Fin (N + 1) :=
  ⟨j, polygonEdgeAt N (z : ℝ)⟩

/-- The edge runs along the `q`-th arc from the node `z`. -/
def LiesAt (I : Fin a → Fin n) (lo hi : Fin a → ℝ) (x : Σ _j : Fin n, Fin (N + 1)) (q : Fin a)
    (z : ℤ) : Prop :=
  lo q ≤ polygonAngle N z ∧ polygonAngle N z < hi q ∧ x = edgeFrom N (I q) z

/-- The edge after the one from a node starts at the next. -/
theorem nextEdge_edgeFrom (j : Fin n) (z : ℤ) :
    nextEdge (m := fun _ => N) (edgeFrom N j z) = edgeFrom N j (z + 1) := by
  simp only [edgeFrom, nextEdge, Int.cast_add, Int.cast_one, Diagram.polygonEdgeAt_add_one]

/-- A position of the edge from a node, up to periods. -/
theorem exists_angleOf_edgeFrom (j : Fin n) (z : ℤ) (s : ℝ) : ∃ w : ℤ,
    angleOf (edgeFrom N j z, s) = polygonAngle N z + step N * s + w * (2 * Real.pi) := by
  obtain ⟨w, hw⟩ := exists_turns_edgeAt N z
  refine ⟨w, ?_⟩
  rw [Picture.angleOf_eq]
  show polygonAngle N (polygonEdgeAt N (z : ℝ) : ℕ) + _ = _
  rw [hw]
  ring

/-- The next node is a step on. -/
theorem polygonAngle_succ (N : ℕ) (z : ℤ) :
    polygonAngle N (z + 1 : ℤ) = polygonAngle N z + step N := by
  simp only [polygonAngle, step]
  push_cast
  ring

variable {D : Fin 2 → PlaneDiagram n}
  {L : Fin 2 → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}
  {v : Fin 2 → Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)}
  {x y : Σ _j : Fin n, Fin (N + 1)} {q q' : Fin a} {z z' : ℤ}

namespace IsRimPolygon

variable (h : IsRimPolygon D L c r I lo hi v)

include h

/-- The node after one on an arc, before its end, is on it. -/
theorem succ_le (hz : LiesAt I lo hi x q z) : polygonAngle N z + step N ≤ hi q := by
  obtain ⟨-, zβ, hβ⟩ := h.node q
  rw [← hβ]
  exact step_le_of_lt (hβ.symm ▸ hz.2.1)

/-- A position of an edge at a place is on its arc, an inner one on the open arc. -/
theorem onArc_of_liesAt (hz : LiesAt I lo hi x q z) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    OnArc (I q) (lo q) (hi q) x.1 (angleOf (x, s)) := by
  obtain ⟨w, hw⟩ := exists_angleOf_edgeFrom (N := N) (I q) z s
  have hx := hz.2.2
  subst hx
  refine ⟨rfl, -w, ?_⟩
  rw [hw]
  push_cast
  have := h.succ_le hz
  constructor <;> nlinarith [hz.1, Picture.step_pos N, hs.1, hs.2]

/-- An edge with a place runs along the arcs. -/
theorem isArcEdge_of_liesAt (hz : LiesAt I lo hi x q z) : IsArcEdge I lo hi x :=
  ⟨⟨q, h.onArc_of_liesAt hz ⟨le_rfl, zero_le_one⟩⟩,
    ⟨q, h.onArc_of_liesAt hz ⟨zero_le_one, le_rfl⟩⟩⟩

/-- An edge along the arcs has a place. -/
theorem exists_liesAt (hx : IsArcEdge I lo hi x) : ∃ q z, LiesAt I lo hi x q z := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨q, hq⟩ := h.onArcs_of_isArcEdge hx (Ioo_subset_Icc_self hhalf)
  obtain ⟨hj, w, h1, h2⟩ := h.inArc_of_onArc hhalf hq
  obtain ⟨⟨zα, hα⟩, -⟩ := h.node q
  set z : ℤ := (x.2 : ℕ) + w * ((N : ℤ) + 1)
  have hz : polygonAngle N z = angleOf (x, 0) + w * (2 * Real.pi) := by
    rw [← polygonAngle_add_turns, Int.cast_natCast, Picture.angleOf_eq, mul_zero, add_zero]
  rw [Picture.angleOf_eq] at h1 h2
  rw [Picture.angleOf_eq, mul_zero, add_zero] at hz
  have hs := Picture.step_pos N
  refine ⟨q, z, ?_, by linarith, Sigma.ext hj (heq_of_eq ?_)⟩
  · by_contra hlt
    have := step_le_of_lt (z := z) (z' := zα) (by rw [hα]; exact not_le.1 hlt)
    rw [hα] at this
    linarith
  · show x.2 = polygonEdgeAt N (z : ℝ)
    rw [← (by simpa using Diagram.polygonEdgeAt_natCast_add x.2 (s := 0) ⟨le_rfl, one_pos⟩ :
      polygonEdgeAt N ((x.2 : ℕ) : ℝ) = x.2)]
    refine Diagram.polygonEdgeAt_eq_iff.2 ⟨w, ?_⟩
    rw [Int.floor_intCast, Int.floor_natCast]

/-- Following edges have following places. -/
theorem liesAt_next (hA : IsMoveArcs D c r I lo hi) (hz : LiesAt I lo hi x q z)
    (hz' : LiesAt I lo hi y q' z') (hy : y = nextEdge (m := fun _ => N) x) :
    q' = q ∧ z' = z + 1 := by
  have h1 := h.onArc_of_liesAt hz ⟨zero_le_one, le_rfl⟩
  have h0 := h.onArc_of_liesAt hz' ⟨le_rfl, zero_le_one⟩
  obtain ⟨w, hw⟩ := Picture.exists_angleOf_next x 0
  rw [← hy, add_zero] at hw
  obtain ⟨-, k, hk⟩ := h1
  have hyj : y.1 = x.1 := by rw [hy]; rfl
  have hqq : q' = q := by
    refine hA.pair.disjoint q' q y.1 _ h0 ⟨hyj.trans (by rw [hz.2.2]; rfl), k - w, ?_⟩
    rw [hw]
    push_cast
    convert hk using 1
    ring
  subst hqq
  refine ⟨rfl, ?_⟩
  have e : edgeFrom N (I q') z' = edgeFrom N (I q') (z + 1) := by
    rw [← hz'.2.2, ← nextEdge_edgeFrom, ← hz.2.2, hy]
  obtain ⟨l, hl⟩ := exists_turns_edgeAt N z'
  obtain ⟨l', hl'⟩ := exists_turns_edgeAt N (z + 1)
  rw [show polygonEdgeAt N ((z' : ℝ)) = polygonEdgeAt N (((z + 1 : ℤ) : ℝ)) from
    eq_of_heq (Sigma.mk.inj_iff.1 e).2] at hl
  have key : polygonAngle N z' = polygonAngle N (z + 1 : ℤ) :=
    PlaneDiagram.eq_of_sameParam_of_mem_Icc (i := I q') (j := I q') (hA.pair.short q')
      ⟨hz'.1, hz'.2.1.le⟩
      ⟨hz.1.trans (by rw [polygonAngle_succ]; linarith [Picture.step_pos N]),
        (polygonAngle_succ N z).trans_le (h.succ_le hz)⟩
      ⟨rfl, l' - l, by push_cast at hl hl' ⊢; linarith⟩
  exact_mod_cast (Diagram.polygonAngle_strictMono N).injective key

/-- An edge has one place. -/
theorem liesAt_unique (hA : IsMoveArcs D c r I lo hi) (hz : LiesAt I lo hi x q z)
    (hz' : LiesAt I lo hi x q' z') : q = q' ∧ z = z' := by
  obtain rfl := hA.pair.disjoint q q' _ _ (h.onArc_of_liesAt hz ⟨le_rfl, zero_le_one⟩)
    (h.onArc_of_liesAt hz' ⟨le_rfl, zero_le_one⟩)
  refine ⟨rfl, ?_⟩
  obtain ⟨l, hl⟩ := exists_turns_edgeAt N z
  obtain ⟨l', hl'⟩ := exists_turns_edgeAt N z'
  rw [show polygonEdgeAt N (z : ℝ) = polygonEdgeAt N (z' : ℝ) from
    eq_of_heq (Sigma.mk.inj_iff.1 (hz.2.2.symm.trans hz'.2.2)).2] at hl
  have key : polygonAngle N z = polygonAngle N z' :=
    PlaneDiagram.eq_of_sameParam_of_mem_Icc (i := I q) (j := I q) (hA.pair.short q)
      ⟨hz.1, hz.2.1.le⟩ ⟨hz'.1, hz'.2.1.le⟩ ⟨rfl, l' - l, by push_cast; linarith⟩
  exact_mod_cast (Diagram.polygonAngle_strictMono N).injective key

/-! ### The arcs of the drawing -/

variable {e : Fin 2} (hv : IsDrawable (m := fun _ : Fin n => N) (v e))

omit h in
/-- Segments that follow each other are along following edges. -/
theorem tail_eq_head_iff (f f' : Fin hv.drawing.numEdges) :
    hv.drawing.tail f' = hv.drawing.head f ↔
      edgeAt (fun _ : Fin n => N) f' = nextEdge (edgeAt (fun _ : Fin n => N) f) :=
  ⟨fun he => hv.shadowStart_injective he,
    fun he => congrArg (Picture.shadowStart (m := fun _ => N) (v e)) he⟩

variable (hA : IsMoveArcs D c r I lo hi) {f f' : Fin hv.drawing.numEdges}
include hA

/-- A segment at a place is in the disc. -/
theorem inDisc_of_liesAt (hz : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z) :
    InDisc hv.drawing (roundDisc (toPlane c) r) f :=
  (h.inDisc_drawing_iff hA.pair.pos hv f).2 (h.isArcEdge_of_liesAt hz)

/-- Between two places of an arc the segments run one after the other. -/
theorem precedes_of_le (hz : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z)
    (hz' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f') q z') (hle : z ≤ z') :
    MovePlacement.Precedes hv.drawing (roundDisc (toPlane c) r) f f' := by
  induction z', hle using Int.leInduction generalizing f' with
  | base =>
    obtain rfl : f = f' := (edgeAt _).injective (hz.2.2.trans hz'.2.2.symm)
    exact Relation.ReflTransGen.refl
  | succ k hk ih =>
    obtain ⟨g, hg⟩ := (edgeAt (fun _ : Fin n => N)).surjective (edgeFrom N (I q) k)
    have hk' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) g) q k := by
      refine ⟨hz.1.trans ((Diagram.polygonAngle_strictMono N).monotone (by exact_mod_cast hk)),
        lt_of_le_of_lt ?_ hz'.2.1, hg⟩
      exact (Diagram.polygonAngle_strictMono N).monotone (by push_cast; linarith)
    refine (ih hk').tail ⟨h.inDisc_of_liesAt hv hA hk', h.inDisc_of_liesAt hv hA hz', ?_⟩
    refine (tail_eq_head_iff hv _ _).2 ?_
    rw [hz'.2.2, hg, nextEdge_edgeFrom]

/-- Where a segment follows another on its arc. -/
theorem exists_le_of_precedes (hz : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z)
    (hp : MovePlacement.Precedes hv.drawing (roundDisc (toPlane c) r) f f') :
    ∃ z', z ≤ z' ∧ LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f') q z' := by
  induction hp with
  | refl => exact ⟨z, le_rfl, hz⟩
  | @tail g g' _ hst ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    obtain ⟨q', k', hk''⟩ := h.exists_liesAt ((h.inDisc_drawing_iff hA.pair.pos hv g').1 hst.2.1)
    obtain ⟨rfl, rfl⟩ := h.liesAt_next hA hk' hk'' ((tail_eq_head_iff hv _ _).1 hst.2.2)
    exact ⟨k + 1, by omega, hk''⟩

/-- The order of two placed segments on the arcs. -/
theorem precedes_iff (hz : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z)
    (hz' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f') q' z') :
    MovePlacement.Precedes hv.drawing (roundDisc (toPlane c) r) f f' ↔ q = q' ∧ z ≤ z' := by
  refine ⟨fun hp => ?_, fun ⟨hq, hle⟩ => h.precedes_of_le hv hA hz (hq.symm ▸ hz') hle⟩
  obtain ⟨k, hk, hk'⟩ := h.exists_le_of_precedes hv hA hz hp
  obtain ⟨rfl, rfl⟩ := h.liesAt_unique hA hk' hz'
  exact ⟨rfl, hk⟩

/-- Two placed segments are on one arc of the drawing when their places are. -/
theorem sameArc_iff (hz : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z)
    (hz' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f') q' z') :
    SameArc hv.drawing (roundDisc (toPlane c) r) f f' ↔ q = q' := by
  refine ⟨fun hs => ?_, fun hq => ?_⟩
  · suffices ∀ g, SameArc hv.drawing (roundDisc (toPlane c) r) f g →
        ∃ k, LiesAt I lo hi (edgeAt (fun _ : Fin n => N) g) q k by
      obtain ⟨k, hk⟩ := this f' hs
      exact (h.liesAt_unique hA hk hz').1
    intro g hg
    induction hg with
    | refl => exact ⟨z, hz⟩
    | @tail g g' _ hst ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨p, k', hk'⟩ := h.exists_liesAt ((h.inDisc_drawing_iff hA.pair.pos hv g').1 hst.2.1)
      rcases hst.2.2 with he | he
      · obtain ⟨rfl, -⟩ := h.liesAt_next hA hk hk' ((tail_eq_head_iff hv _ _).1 he)
        exact ⟨k', hk'⟩
      · obtain ⟨rfl, -⟩ := h.liesAt_next hA hk' hk ((tail_eq_head_iff hv _ _).1 he)
        exact ⟨k', hk'⟩
  · subst hq
    have hmono : ∀ {g g'}, MovePlacement.Precedes hv.drawing (roundDisc (toPlane c) r) g g' →
        SameArc hv.drawing (roundDisc (toPlane c) r) g g' := fun hp =>
      Relation.ReflTransGen.mono (fun _ _ hn => ⟨hn.1, hn.2.1, Or.inl hn.2.2⟩) _ _ hp
    have : Std.Symm (DiscNeighbours hv.drawing (roundDisc (toPlane c) r)) :=
      ⟨fun _ _ hn => ⟨hn.2.1, hn.1, hn.2.2.symm⟩⟩
    rcases le_total z z' with hle | hle
    · exact hmono (h.precedes_of_le hv hA hz hz' hle)
    · exact Relation.ReflTransGen.stdSymm.symm _ _ (hmono (h.precedes_of_le hv hA hz' hz hle))

/-- The first segment of the `q`-th arc: it starts at the beginning of the arc. -/
theorem exists_first (q : Fin a) : ∃ f z,
    LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z ∧ polygonAngle N z = lo q := by
  obtain ⟨⟨zα, hα⟩, -⟩ := h.node q
  obtain ⟨g, hg⟩ := (edgeAt (fun _ : Fin n => N)).surjective (edgeFrom N (I q) zα)
  exact ⟨g, zα, ⟨hα.ge, hα ▸ hA.pair.lt q, hg⟩, hα⟩

/-- The last segment of the `q`-th arc: it ends at the end of the arc. -/
theorem exists_last (q : Fin a) : ∃ f z,
    LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z ∧ polygonAngle N (z + 1 : ℤ) = hi q := by
  obtain ⟨⟨zα, hα⟩, zβ, hβ⟩ := h.node q
  obtain ⟨g, hg⟩ := (edgeAt (fun _ : Fin n => N)).surjective (edgeFrom N (I q) (zβ - 1))
  have hs := polygonAngle_succ N (zβ - 1)
  rw [sub_add_cancel] at hs
  have := step_le_of_lt (z := zα) (z' := zβ) (by rw [hα, hβ]; exact hA.pair.lt q)
  exact ⟨g, zβ - 1, ⟨by rw [hα] at this; linarith, by linarith [Picture.step_pos N], hg⟩,
    by rw [sub_add_cancel]; exact hβ⟩

/-- The entries are the first segments. -/
theorem isEntry_iff (hz : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z) :
    MovePlacement.IsEntry hv.drawing (roundDisc (toPlane c) r) f ↔ polygonAngle N z = lo q := by
  refine ⟨fun hf => ?_, fun he => ⟨h.inDisc_of_liesAt hv hA hz, fun g hg hgin => ?_⟩⟩
  · by_contra hne
    obtain ⟨⟨zα, hα⟩, -⟩ := h.node q
    obtain ⟨g, hg⟩ := (edgeAt (fun _ : Fin n => N)).surjective (edgeFrom N (I q) (z - 1))
    have hs := polygonAngle_succ N (z - 1)
    rw [sub_add_cancel] at hs
    have := step_le_of_lt (z := zα) (z' := z)
      (by rw [hα]; exact lt_of_le_of_ne hz.1 (Ne.symm hne))
    rw [hα] at this
    have hg' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) g) q (z - 1) :=
      ⟨by linarith, by linarith [Picture.step_pos N, hz.2.1], hg⟩
    refine hf.2 g ?_ (h.inDisc_of_liesAt hv hA hg')
    refine ((tail_eq_head_iff hv _ _).2 ?_).symm
    rw [hz.2.2, hg, nextEdge_edgeFrom, sub_add_cancel]
  · obtain ⟨q', k, hk⟩ := h.exists_liesAt ((h.inDisc_drawing_iff hA.pair.pos hv g).1 hgin)
    obtain ⟨rfl, rfl⟩ := h.liesAt_next hA hk hz ((tail_eq_head_iff hv _ _).1 hg.symm)
    rw [polygonAngle_succ] at he
    linarith [hk.1, Picture.step_pos N]

/-- The exits are the last segments. -/
theorem isExit_iff (hz : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z) :
    MovePlacement.IsExit hv.drawing (roundDisc (toPlane c) r) f ↔
      polygonAngle N (z + 1 : ℤ) = hi q := by
  refine ⟨fun hf => ?_, fun he => ⟨h.inDisc_of_liesAt hv hA hz, fun g hg hgin => ?_⟩⟩
  · by_contra hne
    obtain ⟨g, hg⟩ := (edgeAt (fun _ : Fin n => N)).surjective (edgeFrom N (I q) (z + 1))
    have hg' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) g) q (z + 1) :=
      ⟨hz.1.trans (by rw [polygonAngle_succ]; linarith [Picture.step_pos N]),
        lt_of_le_of_ne ((polygonAngle_succ N z).trans_le (h.succ_le hz)) hne, hg⟩
    refine hf.2 g ?_ (h.inDisc_of_liesAt hv hA hg')
    refine (tail_eq_head_iff hv _ _).2 ?_
    rw [hz.2.2, hg, nextEdge_edgeFrom]
  · obtain ⟨q', k, hk⟩ := h.exists_liesAt ((h.inDisc_drawing_iff hA.pair.pos hv g).1 hgin)
    obtain ⟨rfl, rfl⟩ := h.liesAt_next hA hz hk ((tail_eq_head_iff hv _ _).1 hg)
    linarith [hk.2.1]

end IsRimPolygon

end FloerLinks.MoveStep

end
