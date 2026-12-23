/-
Pushing a collared surface into a collar of the ambient space with a bend at its boundary.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Complex.Circle

/-!
# The bent push

In the half plane of the surface coordinate `Y` and the depth `D ≥ 0` the lines
`min (Y, ε - D) = v` run from `(v, 0)` straight down and then horizontally at the depth `ε - v`.
Parametrised by the length and rescaled near the boundary they give an open embedding of
`[0, 1) × (-ε/2, ε/2)` that is `(v, 0)` on the boundary and `(y, ε - v)` for `y ≥ 2ε`.  So a
surface `S` with a collar in an open surface `S'` gets an open embedding of `S × (-ε/2, ε/2)`
into `S' × [0, 1)` that moves the boundary along the second factor to the boundary.

## Main results

* `Knot.BentPush.isOpenEmbedding_model`: the model.
* `Knot.BentPush.Collared.exists_push`: the push of a collared surface.
-/

open Set Topology

noncomputable section

namespace Knot.BentPush

/-- The length along the bent line, from the collar coordinate. -/
def len (ε v y : ℝ) : ℝ := min (y * (1 + (ε - 2 * v) / (2 * ε))) (y + (ε - 2 * v))

/-- The collar coordinate, from the length along the bent line. -/
def unlen (ε v q : ℝ) : ℝ := max (q / (1 + (ε - 2 * v) / (2 * ε))) (q - (ε - 2 * v))

/-- The surface coordinate on the bent line. -/
def side (ε v y : ℝ) : ℝ := v + max (len ε v y - (ε - v)) 0

/-- The depth on the bent line. -/
def depth (ε v y : ℝ) : ℝ := min (len ε v y) (ε - v)

variable {ε v y : ℝ}

theorem slope_gt_one (hε : 0 < ε) (hv : |v| < ε / 2) : 1 < 1 + (ε - 2 * v) / (2 * ε) := by
  have := abs_lt.1 hv
  have : 0 < (ε - 2 * v) / (2 * ε) := div_pos (by linarith) (by linarith)
  linarith

theorem unlen_len (hε : 0 < ε) (hv : |v| < ε / 2) (y : ℝ) : unlen ε v (len ε v y) = y := by
  have hm := slope_gt_one hε hv
  have hm0 : 0 < 1 + (ε - 2 * v) / (2 * ε) := by linarith
  rw [unlen, len]
  rcases le_total (y * (1 + (ε - 2 * v) / (2 * ε))) (y + (ε - 2 * v)) with h | h
  · rw [min_eq_left h, mul_div_cancel_right₀ _ hm0.ne']
    exact max_eq_left (by linarith)
  · rw [min_eq_right h, add_sub_cancel_right]
    exact max_eq_right ((div_le_iff₀ hm0).2 h)

theorem len_unlen (hε : 0 < ε) (hv : |v| < ε / 2) (q : ℝ) : len ε v (unlen ε v q) = q := by
  have hm := slope_gt_one hε hv
  have hm0 : 0 < 1 + (ε - 2 * v) / (2 * ε) := by linarith
  rw [unlen, len]
  rcases le_total (q - (ε - 2 * v)) (q / (1 + (ε - 2 * v) / (2 * ε))) with h | h
  · rw [max_eq_left h, div_mul_cancel₀ _ hm0.ne']
    exact min_eq_left (by linarith)
  · rw [max_eq_right h, sub_add_cancel]
    exact min_eq_right ((div_le_iff₀ hm0).1 h)

theorem len_nonneg (hε : 0 < ε) (hv : |v| < ε / 2) (hy : 0 ≤ y) : 0 ≤ len ε v y := by
  have hm := slope_gt_one hε hv
  have := abs_lt.1 hv
  exact le_min (mul_nonneg hy (by linarith)) (by linarith)

theorem len_eq_zero_iff (hε : 0 < ε) (hv : |v| < ε / 2) : len ε v y = 0 ↔ y = 0 := by
  have h0 : len ε v 0 = 0 := by
    have := abs_lt.1 hv
    rw [len, zero_mul, zero_add]
    exact min_eq_left (by linarith)
  constructor
  · intro h
    have := congrArg (unlen ε v) (h.trans h0.symm)
    rwa [unlen_len hε hv, unlen_len hε hv] at this
  · rintro rfl; exact h0

theorem len_of_le (hε : 0 < ε) (hv : |v| < ε / 2) (hy : 2 * ε ≤ y) :
    len ε v y = y + (ε - 2 * v) := by
  have := abs_lt.1 hv
  refine min_eq_right ?_
  rw [mul_add, mul_one, add_le_add_iff_left, mul_div_assoc', le_div_iff₀ (by linarith)]
  nlinarith

theorem side_of_le (hε : 0 < ε) (hv : |v| < ε / 2) (hy : 2 * ε ≤ y) : side ε v y = y := by
  have := abs_lt.1 hv
  rw [side, len_of_le hε hv hy, max_eq_left (by linarith)]
  ring

theorem depth_of_le (hε : 0 < ε) (hv : |v| < ε / 2) (hy : 2 * ε ≤ y) : depth ε v y = ε - v := by
  have := abs_lt.1 hv
  rw [depth, len_of_le hε hv hy, min_eq_right (by linarith)]

theorem side_zero (hε : 0 < ε) (hv : |v| < ε / 2) : side ε v 0 = v := by
  have := abs_lt.1 hv
  rw [side, (len_eq_zero_iff hε hv).2 rfl, max_eq_right (by linarith), add_zero]

theorem depth_nonneg (hε : 0 < ε) (hv : |v| < ε / 2) (hy : 0 ≤ y) : 0 ≤ depth ε v y := by
  have := abs_lt.1 hv
  exact le_min (len_nonneg hε hv hy) (by linarith)

theorem depth_eq_zero_iff (hε : 0 < ε) (hv : |v| < ε / 2) : depth ε v y = 0 ↔ y = 0 := by
  have := abs_lt.1 hv
  rw [← len_eq_zero_iff (y := y) hε hv, depth]
  constructor
  · intro h
    rcases min_cases (len ε v y) (ε - v) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
    · exact h
    · linarith
  · intro h; rw [h]; exact min_eq_left (by linarith)

theorem depth_le (ε v y : ℝ) : depth ε v y ≤ ε - v := min_le_right _ _

theorem abs_side_le (hv : |v| < ε / 2) :
    |side ε v y| ≤ max |y| (ε / 2) := by
  have := abs_lt.1 hv
  have h1 : v ≤ side ε v y := le_add_of_nonneg_right (le_max_right _ _)
  have h2 : len ε v y ≤ y + (ε - 2 * v) := min_le_right _ _
  have h4 := le_max_left |y| (ε / 2)
  have h5 := le_max_right |y| (ε / 2)
  have h6 := le_abs_self y
  refine abs_le.2 ⟨by linarith, ?_⟩
  rw [side]
  rcases max_cases (len ε v y - (ε - v)) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- The bent line is recovered from a point. -/
theorem min_side_depth (ε v y : ℝ) : min (side ε v y) (ε - depth ε v y) = v := by
  rw [side, depth]
  rcases le_total (len ε v y) (ε - v) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
    exact min_eq_left (by linarith)
  · rw [min_eq_right h, max_eq_left (by linarith)]
    exact (min_eq_right (by linarith)).trans (by ring)

/-- The length is recovered from a point. -/
theorem side_add_depth (ε v y : ℝ) : side ε v y + depth ε v y - v = len ε v y := by
  rw [side, depth]
  rcases le_total (len ε v y) (ε - v) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- The source of the model. -/
def source (ε : ℝ) : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ioo (-(ε / 2)) (ε / 2)

/-- The model map. -/
def model (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (side ε p.2 p.1, depth ε p.2 p.1)

theorem mem_source {p : ℝ × ℝ} : p ∈ source ε ↔ (0 ≤ p.1 ∧ p.1 < 1) ∧ |p.2| < ε / 2 := by
  rw [source, mem_prod, mem_Ico, mem_Ioo, abs_lt]

theorem continuous_model (ε : ℝ) : Continuous (model ε) := by
  unfold model side depth len
  fun_prop

/-- Small depths. -/
theorem depth_lt_one (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hv : |v| < ε / 2) (y : ℝ) :
    depth ε v y < 1 := by
  have := abs_lt.1 hv
  exact (depth_le ε v y).trans_lt (by linarith)

/-- The surface coordinate stays in the collar. -/
theorem abs_side_lt_one (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hv : |v| < ε / 2) (hy : |y| < 1) :
    |side ε v y| < 1 :=
  (abs_side_le hv).trans_lt (max_lt hy (by linarith))

/-- The model as a map of the strips. -/
def stripMap (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (p : source ε) : Ioo (-1 : ℝ) 1 × Ico (0 : ℝ) 1 :=
  have h := mem_source.1 p.2
  (⟨side ε p.1.2 p.1.1, abs_lt.1 (abs_side_lt_one hε hε1 h.2 (abs_lt.2 ⟨by linarith, h.1.2⟩))⟩,
    ⟨depth ε p.1.2 p.1.1, depth_nonneg hε h.2 h.1.1, depth_lt_one hε hε1 h.2 _⟩)

/-- **The model is an open embedding.** -/
theorem isOpenEmbedding_model (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    IsOpenEmbedding (stripMap hε hε1) := by
  let line : Ioo (-1 : ℝ) 1 × Ico (0 : ℝ) 1 → ℝ := fun q => min (q.1 : ℝ) (ε - q.2)
  let back : Ioo (-1 : ℝ) 1 × Ico (0 : ℝ) 1 → ℝ := fun q =>
    unlen ε (line q) ((q.1 : ℝ) + (q.2 : ℝ) - line q)
  let U : Set (Ioo (-1 : ℝ) 1 × Ico (0 : ℝ) 1) := {q | |line q| < ε / 2 ∧ back q < 1}
  have hline : Continuous line := by fun_prop
  have hbackOn : ContinuousOn back {q | |line q| < ε / 2} := by
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_).sup (by fun_prop)
    have := slope_gt_one hε (Set.mem_ofPred.1 hq)
    linarith
  have hopen0 : IsOpen {q | |line q| < ε / 2} := isOpen_lt hline.abs continuous_const
  have hU : IsOpen U := hbackOn.isOpen_inter_preimage hopen0 isOpen_Iio
  have hmem : ∀ p, stripMap hε hε1 p ∈ U ∧ back (stripMap hε hε1 p) = p.1.1 ∧
      line (stripMap hε hε1 p) = p.1.2 := by
    intro p
    have h := mem_source.1 p.2
    have hl : line (stripMap hε hε1 p) = p.1.2 := min_side_depth ε p.1.2 p.1.1
    have hb : back (stripMap hε hε1 p) = p.1.1 := by
      simp only [back, hl]
      rw [show ((stripMap hε hε1 p).1 : ℝ) + ((stripMap hε hε1 p).2 : ℝ) - p.1.2 =
        len ε p.1.2 p.1.1 from side_add_depth ε p.1.2 p.1.1]
      exact unlen_len hε h.2 _
    exact ⟨⟨by rw [hl]; exact h.2, by rw [hb]; exact h.1.2⟩, hb, hl⟩
  have hsrc : ∀ q ∈ U, (back q, line q) ∈ source ε := by
    intro q hq
    refine mem_source.2 ⟨⟨?_, hq.2⟩, hq.1⟩
    have h1 := abs_lt.1 hq.1
    have hq2 := q.2.2.1
    have hl : line q ≤ (q.1 : ℝ) := min_le_left _ _
    refine le_max_of_le_left (div_nonneg (by linarith) ?_)
    have := slope_gt_one hε hq.1
    linarith
  let e : source ε ≃ₜ U :=
    { toFun := fun p => ⟨stripMap hε hε1 p, (hmem p).1⟩
      invFun := fun q => ⟨(back q.1, line q.1), hsrc q.1 q.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (hmem p).2.1 (hmem p).2.2)
      right_inv := fun q => by
        obtain ⟨q, hq⟩ := q
        have hlen := len_unlen hε hq.1 ((q.1 : ℝ) + (q.2 : ℝ) - line q)
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · change side ε (line q) (back q) = (q.1 : ℝ)
          simp only [side, back, hlen]
          rcases le_total (q.1 : ℝ) (ε - q.2) with h | h
          · simp only [line, min_eq_left h]
            rw [max_eq_right (by linarith), add_zero]
          · simp only [line, min_eq_right h]
            rw [max_eq_left (by linarith)]
            ring
        · change depth ε (line q) (back q) = (q.2 : ℝ)
          simp only [depth, back, hlen]
          rcases le_total (q.1 : ℝ) (ε - q.2) with h | h
          · simp only [line, min_eq_left h]
            exact (min_eq_left (by linarith)).trans (by ring)
          · simp only [line, min_eq_right h]
            exact (min_eq_right (by linarith)).trans (by ring)
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
          (Continuous.subtype_mk ?_ _)) _
        · exact ((continuous_model ε).comp continuous_subtype_val).fst
        · exact ((continuous_model ε).comp continuous_subtype_val).snd
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ (hline.comp continuous_subtype_val)) _
        exact (hbackOn.mono fun q hq => hq.1).domRestrict }
  exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- A compact surface `S` inside an open one with a collar of its boundary circle, the surface
lying on the side `y ≥ 0` of the collar. -/
structure Collared (S' : Type*) [TopologicalSpace S'] where
  /-- The surface. -/
  surface : Set S'
  /-- The collar. -/
  collar : C(Circle × Ioo (-1 : ℝ) 1, S')
  /-- The collar is an open embedding. -/
  isOpenEmbedding_collar : IsOpenEmbedding collar
  /-- The side of the surface in the collar. -/
  collar_mem_iff : ∀ z y, collar (z, y) ∈ surface ↔ 0 ≤ (y : ℝ)
  /-- Off its boundary circle the surface is open. -/
  mem_interior : ∀ p ∈ surface, p ∈ interior surface ∨ p ∈ collar '' {q | (q.2 : ℝ) = 0}
  /-- The surface is compact. -/
  isCompact_surface : IsCompact surface

namespace Collared

variable {S' : Type*} [TopologicalSpace S'] [T2Space S'] (C : Collared S')

/-- **The bent push.**  For small `ε` an open embedding of `S × (-ε/2, ε/2)` into `S' × [0, 1)`
that takes the boundary to depth zero along the collar, `(p, v)` to `(collar (z, v), 0)`; each of
its points lies in the collar at height at most `2ε`, or over its own surface point at depth
`ε - v`. -/
theorem exists_push {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : C.surface × Ioo (-(ε / 2)) (ε / 2) → S' × Ico (0 : ℝ) 1, IsOpenEmbedding K ∧
      (∀ q, (K q).2.1 = 0 ↔ (q.1 : S') ∈ C.collar '' {r | (r.2 : ℝ) = 0}) ∧
      (∀ q z y, (q.1 : S') = C.collar (z, y) → (y : ℝ) = 0 →
        ∀ w : Ioo (-1 : ℝ) 1, (w : ℝ) = q.2 → (K q).1 = C.collar (z, w)) ∧
      (∀ q, (K q).2.1 ≤ ε - q.2) ∧
      ∀ q, (∃ z y, (K q).1 = C.collar (z, y) ∧ |(y : ℝ)| ≤ 2 * ε) ∨
        ((K q).1 = q.1 ∧ (K q).2.1 = ε - q.2) := by
  classical
  let near : C.surface → Prop := fun p => (p : S') ∈ range C.collar
  let coord : ∀ p : C.surface, near p → Circle × Ioo (-1 : ℝ) 1 := fun _ h => h.choose
  have hcoord : ∀ (p : C.surface) (h : near p), C.collar (coord p h) = p :=
    fun _ h => h.choose_spec
  have hy : ∀ (p : C.surface) (h : near p), 0 ≤ ((coord p h).2 : ℝ) := fun p h =>
    (C.collar_mem_iff _ _).1 ((hcoord p h).symm ▸ p.2)
  have hsrc : ∀ (p : C.surface) (h : near p) (v : Ioo (-(ε / 2)) (ε / 2)),
      (((coord p h).2 : ℝ), (v : ℝ)) ∈ source ε := fun p h v =>
    ⟨⟨hy p h, (coord p h).2.2.2⟩, v.2⟩
  let far : C.surface × Ioo (-(ε / 2)) (ε / 2) → S' × Ico (0 : ℝ) 1 := fun q =>
    (q.1, ⟨ε - q.2, by linarith [q.2.2.2], by linarith [q.2.2.1]⟩)
  let close : ∀ q : C.surface × Ioo (-(ε / 2)) (ε / 2), near q.1 → S' × Ico (0 : ℝ) 1 :=
    fun q h => (C.collar ((coord q.1 h).1, (stripMap hε hε1 ⟨_, hsrc q.1 h q.2⟩).1),
      (stripMap hε hε1 ⟨_, hsrc q.1 h q.2⟩).2)
  let K : C.surface × Ioo (-(ε / 2)) (ε / 2) → S' × Ico (0 : ℝ) 1 := fun q =>
    if h : near q.1 then close q h else far q
  -- the collar part as a composite
  let ι : (Circle × source ε) → C.surface × Ioo (-(ε / 2)) (ε / 2) := fun r =>
    (⟨C.collar (r.1, ⟨r.2.1.1, by linarith [r.2.2.1.1], r.2.2.1.2⟩),
      (C.collar_mem_iff _ _).2 r.2.2.1.1⟩, ⟨r.2.1.2, r.2.2.2⟩)
  have hιopen : IsOpenEmbedding ι := by
    let T : Set (C.surface × Ioo (-(ε / 2)) (ε / 2)) := {q | near q.1}
    have hT : IsOpen T := (C.isOpenEmbedding_collar.isOpen_range.preimage
      (continuous_subtype_val.comp continuous_fst) : _)
    let e : (Circle × source ε) ≃ₜ T :=
      { toFun := fun r => ⟨ι r, mem_range_self _⟩
        invFun := fun q => ((coord q.1.1 q.2).1, ⟨_, hsrc q.1.1 q.2 q.1.2⟩)
        left_inv := fun r => by
          have h := C.isOpenEmbedding_collar.injective
            (hcoord (ι r).1 (mem_range_self _))
          exact Prod.ext (congrArg Prod.fst h :)
            (Subtype.ext (Prod.ext (congrArg (fun x => (x.2 : ℝ)) h :) rfl))
        right_inv := fun q => by
          refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
          exact hcoord q.1.1 q.2
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
          · exact C.collar.continuous.comp (by fun_prop)
          · fun_prop
        continuous_invFun := by
          have hc : Continuous fun q : T => coord q.1.1 q.2 := by
            rw [C.isOpenEmbedding_collar.isInducing.continuous_iff]
            rw [show C.collar ∘ (fun q : T => coord q.1.1 q.2) = fun q => (q.1.1 : S') from
              funext fun q => hcoord q.1.1 q.2]
            fun_prop
          refine Continuous.prodMk hc.fst (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
          · exact continuous_subtype_val.comp hc.snd
          · fun_prop }
    exact hT.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hKι : ∀ r, K (ι r) = (C.collar (r.1, (stripMap hε hε1 r.2).1),
      (stripMap hε hε1 r.2).2) := by
    intro r
    have hn : near (ι r).1 := mem_range_self _
    have hc := C.isOpenEmbedding_collar.injective (hcoord (ι r).1 hn)
    have hs : (⟨_, hsrc (ι r).1 hn (ι r).2⟩ : source ε) = r.2 :=
      Subtype.ext (Prod.ext (congrArg (fun x => (x.2 : ℝ)) hc) rfl)
    simp only [K, dif_pos hn, close, hs]
    rw [hc]
  have hKιopen : IsOpenEmbedding (K ∘ ι) := by
    have h1 : IsOpenEmbedding fun r : Circle × source ε =>
        ((r.1, (stripMap hε hε1 r.2).1), (stripMap hε hε1 r.2).2) :=
      (Homeomorph.prodAssoc Circle _ _).symm.isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap (isOpenEmbedding_model hε hε1))
    rw [show K ∘ ι = Prod.map C.collar id ∘ fun r : Circle × source ε =>
        ((r.1, (stripMap hε hε1 r.2).1), (stripMap hε hε1 r.2).2) from funext hKι]
    exact (C.isOpenEmbedding_collar.prodMap IsOpenEmbedding.id).comp h1
  -- the part away from the boundary
  let low : Set S' := C.collar '' {r | 0 ≤ (r.2 : ℝ) ∧ (r.2 : ℝ) ≤ 2 * ε}
  have hlow : IsClosed low := by
    have hc : IsCompact {r : Circle × Ioo (-1 : ℝ) 1 | 0 ≤ (r.2 : ℝ) ∧
        (r.2 : ℝ) ≤ 2 * ε} := by
      have h2 : IsCompact {y : Ioo (-1 : ℝ) 1 | 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * ε} := by
        rw [Subtype.isCompact_iff]
        convert isCompact_Icc (a := (0 : ℝ)) (b := 2 * ε)
        ext t
        refine ⟨?_, fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, ht, rfl⟩⟩
        rintro ⟨y, hy', rfl⟩
        exact hy'
      convert isCompact_univ (X := Circle) |>.prod h2
      ext r; simp
    exact (hc.image C.collar.continuous).isClosed
  let away : Set (C.surface × Ioo (-(ε / 2)) (ε / 2)) := {q | (q.1 : S') ∉ low}
  have haway : IsOpen away :=
    hlow.isOpen_compl.preimage (continuous_subtype_val.comp continuous_fst)
  have hKaway : ∀ q ∈ away, K q = far q := by
    intro q hq
    by_cases hn : near q.1
    · have h2 : 2 * ε < ((coord q.1 hn).2 : ℝ) := by
        by_contra hle
        push Not at hle
        exact hq ⟨_, ⟨hy q.1 hn, hle⟩, hcoord q.1 hn⟩
      have hv : |(q.2 : ℝ)| < ε / 2 := abs_lt.2 q.2.2
      simp only [K, dif_pos hn, close, far, stripMap]
      refine Prod.ext ?_ (Subtype.ext (depth_of_le hε hv h2.le))
      conv_rhs => rw [← hcoord q.1 hn]
      exact congrArg C.collar (Prod.ext rfl (Subtype.ext (side_of_le hε hv h2.le)))
    · simp only [K, dif_neg hn]
  have hfar : IsOpenMap (fun q : away => K q.1) := by
    have hint : ∀ q : away, (q.1.1 : S') ∈ interior C.surface := fun q =>
      (C.mem_interior _ q.1.1.2).resolve_right fun ⟨r, hr, hr'⟩ => q.2
        ⟨r, ⟨hr.ge, by linarith [show (r.2 : ℝ) = 0 from hr]⟩, hr'⟩
    intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨V', hV', rfl⟩ := hV
    have hW : IsOpen (interior C.surface ∩ lowᶜ) := isOpen_interior.inter hlow.isOpen_compl
    change (fun q : away => K q.1) '' _ ∈ 𝓝 (K q.1)
    rw [hKaway _ q.2]
    obtain ⟨A, B, hA, hB, hAmem, hBmem, hAB⟩ := isOpen_prod_iff.1 hV' q.1.1 q.1.2 hq
    obtain ⟨A', hA', rfl⟩ := hA
    have hB' : IsOpen (Subtype.val '' B) := isOpen_Ioo.isOpenMap_subtype_val B hB
    refine Filter.mem_of_superset (prod_mem_nhds
      ((hW.inter hA').mem_nhds ⟨⟨hint q, q.2⟩, hAmem⟩)
      ((isOpen_induced ((hB'.preimage (continuous_const.sub continuous_id) :
        IsOpen ((fun t => ε - t) ⁻¹' (Subtype.val '' B))))).mem_nhds
          ⟨q.1.2, hBmem, by simp⟩)) ?_
    rintro ⟨p, d⟩ ⟨⟨⟨hp, hpl⟩, hpA⟩, ⟨v, hvB, hv⟩⟩
    refine ⟨⟨(⟨p, interior_subset hp⟩, v), hpl⟩, hAB ⟨hpA, hvB⟩, ?_⟩
    change K _ = _
    rw [hKaway _ hpl]
    refine Prod.ext rfl (Subtype.ext ?_)
    change ε - (v : ℝ) = (d : ℝ)
    have hv' : (v : ℝ) = ε - (d : ℝ) := hv
    linarith
  have hcont : Continuous K := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hn : near q.1
    · obtain ⟨r, rfl⟩ : q ∈ range ι := by
        refine ⟨((coord q.1 hn).1, ⟨_, hsrc q.1 hn q.2⟩), ?_⟩
        exact Prod.ext (Subtype.ext (hcoord q.1 hn)) rfl
      exact hιopen.continuousAt_iff.1 hKιopen.continuous.continuousAt
    · have hq : q ∈ away := fun ⟨r, _, hr⟩ => hn ⟨r, hr⟩
      refine ContinuousAt.congr ?_ (Filter.eventually_of_mem (haway.mem_nhds hq)
        fun x hx => (hKaway x hx).symm)
      exact (by fun_prop : Continuous far).continuousAt
  have hinj : Function.Injective K := by
    intro a b h
    by_cases ha : near a.1 <;> by_cases hb : near b.1
    · have e : ∀ q : C.surface × Ioo (-(ε / 2)) (ε / 2), ∀ hq : near q.1,
          ι ((coord q.1 hq).1, ⟨_, hsrc q.1 hq q.2⟩) = q := fun q hq =>
        Prod.ext (Subtype.ext (hcoord q.1 hq)) rfl
      rw [← e a ha, ← e b hb] at h ⊢
      exact congrArg ι (hKιopen.injective h)
    · simp only [K, dif_pos ha, dif_neg hb] at h
      exact absurd ⟨_, congrArg Prod.fst h⟩ hb
    · simp only [K, dif_neg ha, dif_pos hb] at h
      exact absurd ⟨_, congrArg Prod.fst h.symm⟩ ha
    · simp only [K, dif_neg ha, dif_neg hb, far, Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext (by
        have h2 : ε - (a.2 : ℝ) = ε - (b.2 : ℝ) := congrArg Subtype.val h.2
        linarith))
  have hopenMap : IsOpenMap K := by
    intro V hV
    have hsplit : K '' V = (K ∘ ι) '' (ι ⁻¹' V) ∪ (fun q : away => K q.1) '' (Subtype.val ⁻¹' V) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        by_cases hn : near q.1
        · left
          have e : ι ((coord q.1 hn).1, ⟨_, hsrc q.1 hn q.2⟩) = q :=
            Prod.ext (Subtype.ext (hcoord q.1 hn)) rfl
          exact ⟨_, by rw [mem_preimage, e]; exact hq, congrArg K e⟩
        · exact .inr ⟨⟨q, fun ⟨r, _, hr⟩ => hn ⟨r, hr⟩⟩, hq, rfl⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ⟨_, hr, rfl⟩
        · exact ⟨_, hq, rfl⟩
    rw [hsplit]
    exact (hKιopen.isOpenMap _ (hV.preimage hιopen.continuous)).union
      (hfar _ (hV.preimage continuous_subtype_val))
  refine ⟨K, .of_continuous_injective_isOpenMap hcont hinj hopenMap, fun q => ?_, ?_, fun q => ?_,
    fun q => ?_⟩
  · by_cases hn : near q.1
    · simp only [K, dif_pos hn, close, stripMap]
      rw [depth_eq_zero_iff hε (abs_lt.2 q.2.2)]
      constructor
      · exact fun h => ⟨_, h, hcoord q.1 hn⟩
      · rintro ⟨r, hr, hrq⟩
        rw [← hcoord q.1 hn] at hrq
        rw [← C.isOpenEmbedding_collar.injective hrq]
        exact hr
    · simp only [K, dif_neg hn, far]
      exact ⟨fun h => by linarith [q.2.2.2], fun ⟨r, _, hr⟩ => absurd ⟨r, hr⟩ hn⟩
  · intro q z y hq hy0 w hw
    have hn : near q.1 := ⟨_, hq.symm⟩
    have hc : coord q.1 hn = (z, y) :=
      C.isOpenEmbedding_collar.injective ((hcoord q.1 hn).trans hq)
    simp only [K, dif_pos hn, close, stripMap, hc]
    refine congrArg C.collar (Prod.ext rfl (Subtype.ext ?_))
    change side ε q.2 y = w
    rw [hy0, side_zero hε (abs_lt.2 q.2.2), hw]
  · by_cases hn : near q.1
    · simp only [K, dif_pos hn, close, stripMap]; exact depth_le _ _ _
    · simp only [K, dif_neg hn, far]; exact le_rfl
  · by_cases hn : near q.1
    · have hv : |(q.2 : ℝ)| < ε / 2 := abs_lt.2 q.2.2
      rcases le_total (2 * ε) ((coord q.1 hn).2 : ℝ) with h | h
      · right
        simp only [K, dif_pos hn, close, stripMap]
        refine ⟨?_, depth_of_le hε hv h⟩
        conv_rhs => rw [← hcoord q.1 hn]
        exact congrArg C.collar (Prod.ext rfl (Subtype.ext (side_of_le hε hv h)))
      · left
        simp only [K, dif_pos hn, close, stripMap]
        refine ⟨_, _, rfl, (abs_side_le hv).trans (max_le ?_ (by linarith))⟩
        rw [abs_of_nonneg (hy q.1 hn)]
        exact h
    · right
      simp only [K, dif_neg hn, far, and_self]

end Collared

end Knot.BentPush
