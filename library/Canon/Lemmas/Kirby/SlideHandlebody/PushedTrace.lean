/-
Traces of tubes that differ by a push across one handle.
-/
import Canon.Lemmas.Kirby.SlideHandlebody.DiscPush
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# Traces of pushed tubes

Let a knot tube `S` agree on the solid torus of radius `6/5` with the `j`-th solid torus of two
tubes `T` and `T'`.  In the collar coordinates of `S` a push across the discs of the rounded
`j`-th handle acts on the other solid tori through its trace on the sphere.  When it carries those
of `T` to those of `T'`, the push on the handle with its collar, and the identity elsewhere, is a
bijection of the two traces.

## Main definitions

* `Kirby.SlideHandlebody.IsPushed I S j T T'`: the hypothesis.
* `Kirby.SlideHandlebody.cornerPoint`: a point of the `j`-th handle with collar, in the trace.
* `Kirby.SlideHandlebody.cornerMap`: the same in the rounded trace, smoothly.
* `Kirby.SlideHandlebody.traceEquiv`: the bijection of the traces.

## Main results

* `Kirby.SlideHandlebody.IsPushed.symm`: the hypothesis is symmetric.
* `Kirby.SlideHandlebody.roundedTraceMap_cornerPoint`: the two corner maps agree.
* `Kirby.SlideHandlebody.continuousOn_cornerMap`.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby.SlideHandlebody

open HandleRounding

/-- In the sector and near depth `0` the first radius is below `11/10`. -/
theorem norm_fst_lt_of_depth {q : ℂ × ℂ} (hd : |depth q| ≤ 1 / 10) (hx : ‖q.1‖ < 2) :
    ‖q.1‖ < 11 / 10 := by
  rw [depth_eq, abs_le] at hd
  rcases profile_cases (‖q.1‖ + ‖q.2‖ - 2) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h', e, e'⟩ <;>
    linarith [hd.1, hd.2]

/-- At depth `0` and outside the solid torus of radius `23/20` the first radius is one. -/
theorem norm_fst_eq_one_of_depth {q : ℂ × ℂ} (hd : depth q = 0) (hy : 23 / 20 ≤ ‖q.2‖) :
    ‖q.1‖ = 1 := by
  rw [depth_eq] at hd
  rcases profile_cases (‖q.1‖ + ‖q.2‖ - 2) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h', e, e'⟩ <;>
    linarith [norm_nonneg q.1]

/-- Far out on the attaching torus the depth is `0`. -/
theorem depth_of_norm_fst_eq_one {q : ℂ × ℂ} (hx : ‖q.1‖ = 1) (hy : 21 / 20 ≤ ‖q.2‖) :
    depth q = 0 := by
  rw [depth_eq, profile_of_ge (by linarith), hx]
  ring

namespace DiscIsotopy

variable (I : DiscIsotopy)

/-- The push of the support stays in the support. -/
theorem push_mem_pushSupport {q : ℂ × ℂ} (hq : q ∈ I.pushSupport) : I.push q ∈ I.pushSupport := by
  by_contra h
  have h' : I.symm.push (I.push q) = I.push q := I.symm.push_eq_self h
  rw [I.symm_push] at h'
  exact h (h' ▸ hq)

/-- Points of the support have depth at most `1/10` and first radius below `11/10`. -/
theorem bounds_of_mem_pushSupport {q : ℂ × ℂ} (hq : q ∈ I.pushSupport) :
    |depth q| ≤ 1 / 10 ∧ ‖q.1‖ < 11 / 10 := by
  obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hq
  have h4 : |x.2| < 1 / 4 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hs, hd⟩ := discPoint_mem_sector (p := (x.1.1, x.1.2, x.2)) h4
  have hd' : |depth (discPoint (x.1.1, x.1.2, x.2))| ≤ 1 / 10 := by
    rw [hd]
    exact abs_le.2 ⟨hx.1, hx.2⟩
  exact ⟨hd', norm_fst_lt_of_depth hd' hs.2.2⟩

/-- **The push keeps the rounded region.** -/
theorem push_mem_region {q : ℂ × ℂ} (hq : q ∈ region) : I.push q ∈ region := by
  by_cases h : q ∈ I.pushSupport
  · refine ⟨by linarith [(I.bounds_of_mem_pushSupport (I.push_mem_pushSupport h)).2], ?_⟩
    show 0 ≤ depth (I.push q)
    rw [I.depth_push]
    exact hq.2
  · rwa [I.push_eq_self h]

end DiscIsotopy

/-- A handle with its collar, before the corner is rounded. -/
def cornerSet : Set (ℂ × ℂ) := {q | ‖q.1‖ < 5 / 4 ∧ (1 ≤ ‖q.1‖ ∨ ‖q.2‖ ≤ 1)}

/-- The rounding carries the cornered set onto the rounded region. -/
theorem mem_cornerSet_iff {q : ℂ × ℂ} : q ∈ cornerSet ↔ roundCorner q ∈ region :=
  (roundCorner_mem_region_iff q).symm

/-- The inverse of the rounding. -/
def roundInv : ℂ × ℂ → ℂ × ℂ := surjInv surjective_roundCorner

/-- The inverse of the rounding is a right inverse. -/
theorem roundCorner_roundInv (q : ℂ × ℂ) : roundCorner (roundInv q) = q :=
  surjInv_eq surjective_roundCorner q

/-- The inverse of the rounding is a left inverse. -/
theorem roundInv_roundCorner (q : ℂ × ℂ) : roundInv (roundCorner q) = q :=
  injective_roundCorner (roundCorner_roundInv _)

/-- Outside the solid torus of radius `109/100` rounding does nothing. -/
theorem roundCorner_of_le {q : ℂ × ℂ} (h : 109 / 100 ≤ ‖q.2‖) : roundCorner q = q :=
  roundCorner_eq_self (push_eq_zero (Or.inr (Or.inr (Or.inr h))))

/-- Outside the solid torus of radius `109/100` unrounding does nothing. -/
theorem roundInv_of_le {q : ℂ × ℂ} (h : 109 / 100 ≤ ‖q.2‖) : roundInv q = q := by
  conv_lhs => rw [← roundCorner_of_le h]
  rw [roundInv_roundCorner]

/-- The push, before the corner is rounded. -/
def conjPush (I : DiscIsotopy) (q : cornerSet) : cornerSet :=
  ⟨roundInv (I.push (roundCorner q)), mem_cornerSet_iff.2 (by
    rw [roundCorner_roundInv]
    exact I.push_mem_region (mem_cornerSet_iff.1 q.2))⟩

/-- The rounded point of the conjugated push. -/
theorem roundCorner_conjPush (I : DiscIsotopy) (q : cornerSet) :
    roundCorner (conjPush I q) = I.push (roundCorner q) :=
  roundCorner_roundInv _

/-- The conjugated push is undone by that of the inverse isotopy. -/
theorem conjPush_symm (I : DiscIsotopy) (q : cornerSet) : conjPush I.symm (conjPush I q) = q :=
  Subtype.ext (injective_roundCorner (by
    rw [roundCorner_conjPush, roundCorner_conjPush, I.symm_push]))

variable {n : ℕ} {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The tube `T'` is the tube `T` pushed across the `j`-th handle by `I` in the coordinates of the
knot tube `S`: both agree with `S` on the solid torus of radius `6/5` at `j`, and each point of
another solid torus of `T` either is outside the image of `S` and is the same in `T'`, or is
pushed in the coordinates of `S`, staying outside that solid torus. -/
structure IsPushed (I : DiscIsotopy) (S : Knot.Tube C) (j : Fin n) (T : Knot.Tube K)
    (T' : Knot.Tube K') : Prop where
  eq_left : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 6 / 5 → T j (t, w) = S 0 (t, w)
  eq_right : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 6 / 5 → T' j (t, w) = S 0 (t, w)
  moved : ∀ k, k ≠ j → ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
    ((∀ q : ℂ × ℂ, ‖q.1‖ = 1 → collarMap S 0 q ≠ T k (t, w)) ∧ T' k (t, w) = T k (t, w)) ∨
    ∃ q : ℂ × ℂ, ‖q.1‖ = 1 ∧ 6 / 5 < ‖q.2‖ ∧ collarMap S 0 q = T k (t, w) ∧
      6 / 5 < ‖(I.push q).2‖ ∧
      (T' k (t, w) : EuclideanSpace ℝ (Fin 4)) = collarMap S 0 (I.push q)

/-- A point far out on the attaching torus is pushed to such a point, if it stays far out. -/
theorem norm_fst_push_eq_one (I : DiscIsotopy) {q : ℂ × ℂ} (hx : ‖q.1‖ = 1)
    (hy : 21 / 20 ≤ ‖q.2‖) (hy' : 23 / 20 ≤ ‖(I.push q).2‖) : ‖(I.push q).1‖ = 1 :=
  norm_fst_eq_one_of_depth (by rw [I.depth_push, depth_of_norm_fst_eq_one hx hy]) hy'

namespace IsPushed

variable {I : DiscIsotopy} {S : Knot.Tube C} {j : Fin n} {T : Knot.Tube K} {T' : Knot.Tube K'}
  (h : IsPushed I S j T T')

include h

/-- **The hypothesis is symmetric.** -/
theorem symm : IsPushed I.symm S j T' T where
  eq_left := h.eq_right
  eq_right := h.eq_left
  moved k hk t w hw := by
    rcases h.moved k hk t w hw with ⟨hq, e⟩ | ⟨q, hx, hy, e, hy', e'⟩
    · exact Or.inl ⟨fun q hx => by rw [e]; exact hq q hx, e.symm⟩
    · refine Or.inr ⟨I.push q, norm_fst_push_eq_one I hx (by linarith) (by linarith), hy',
        e'.symm, ?_, ?_⟩
      · rwa [I.symm_push]
      · rw [I.symm_push, e]

/-- In the solid torus of radius `6/5` the collar map of `S` is that of `T`. -/
theorem collarMap_left {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 6 / 5) : collarMap T j q = collarMap S 0 q := by
  simp only [collarMap, h.eq_left _ _ hq]

/-- In the solid torus of radius `6/5` the collar map of `S` is that of `T'`. -/
theorem collarMap_right {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 6 / 5) : collarMap T' j q = collarMap S 0 q :=
  h.symm.collarMap_left hq

end IsPushed

/-- A point of the `j`-th handle with its collar, read in the trace through the collar of `S`. -/
def cornerPoint (S : Knot.Tube C) (j : Fin n) (T : Knot.Tube K) (q : cornerSet) :
    Trace (attachingMap T) :=
  if h : ‖(q : ℂ × ℂ).1‖ < 1 then
    Trace.handle (attachingMap T) j (⟨(q : ℂ × ℂ).1, mem_closedBall_zero_iff.2 h.le⟩,
      ⟨(q : ℂ × ℂ).2, mem_closedBall_zero_iff.2 (q.2.2.resolve_left h.not_ge)⟩)
  else Trace.ball (attachingMap T) ⟨collarMap S 0 q, mem_closedBall_zero_iff.2 (by
    rw [norm_collarMap S 0 (by linarith [q.2.1])]
    linarith [not_lt.1 h])⟩

/-- Outside the handle the corner point is a point of the ball. -/
theorem cornerPoint_of_one_le (S : Knot.Tube C) (j : Fin n) (T : Knot.Tube K) {q : cornerSet}
    (hq : 1 ≤ ‖(q : ℂ × ℂ).1‖) {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : (p : EuclideanSpace ℝ (Fin 4)) = collarMap S 0 q) :
    cornerPoint S j T q = Trace.ball (attachingMap T) p := by
  rw [cornerPoint, dif_neg hq.not_gt]
  exact congrArg _ (Subtype.ext hp.symm)

/-- A point of the cornered set with `1 ≤ ‖a‖` lies in the shell. -/
theorem mem_shell_of_mem_cornerSet {q : ℂ × ℂ} (hq : q ∈ cornerSet) (h : 1 ≤ ‖q.1‖) :
    q ∈ shell :=
  ⟨by linarith, hq.1⟩

/-- The point of the cornered set given by a point of the bidisc. -/
def handleCorner (r : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : cornerSet :=
  ⟨((r.1 : ℂ), (r.2 : ℂ)), by linarith [mem_closedBall_zero_iff.1 r.1.2],
    Or.inr (mem_closedBall_zero_iff.1 r.2.2)⟩

/-- A point of the handle is the corner point of its coordinates. -/
theorem cornerPoint_handleCorner {I : DiscIsotopy} {S : Knot.Tube C} {j : Fin n} {T : Knot.Tube K}
    {T' : Knot.Tube K'} (h : IsPushed I S j T T')
    (r : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    cornerPoint S j T (handleCorner r) = Trace.handle (attachingMap T) j r := by
  rcases (mem_closedBall_zero_iff.1 r.1.2).lt_or_eq with hr | hr
  · rw [cornerPoint, dif_pos (show ‖((handleCorner r : cornerSet) : ℂ × ℂ).1‖ < 1 from hr)]
    rfl
  · set a : Circle := ⟨(r.1 : ℂ), mem_sphere_zero_iff_norm.2 hr⟩
    rw [cornerPoint_of_one_le S j T (q := handleCorner r) hr.ge
      (p := ⟨attachingMap T j (a, r.2), sphere_subset_closedBall (attachingMap T j _).2⟩)
      ((collarMap_of_norm_eq_one T j a r.2).symm.trans
        (h.collarMap_left (by linarith [mem_closedBall_zero_iff.1 r.2.2])))]
    exact Trace.ball_tube (attachingMap T) j a r.2

/-! ### The bijection of the traces -/

open Classical in
/-- The map on the ball. -/
def ballMove (I : DiscIsotopy) (S : Knot.Tube C) (j : Fin n) (T' : Knot.Tube K')
    (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : Trace (attachingMap T') :=
  if h : ∃ q : cornerSet, 1 ≤ ‖(q : ℂ × ℂ).1‖ ∧
      collarMap S 0 q = (p : EuclideanSpace ℝ (Fin 4)) then
    cornerPoint S j T' (conjPush I h.choose)
  else Trace.ball (attachingMap T') p

/-- The map on the handles. -/
def handleMove (I : DiscIsotopy) (S : Knot.Tube C) (j : Fin n) (T' : Knot.Tube K')
    (x : Fin n × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : Trace (attachingMap T') :=
  if x.1 = j then cornerPoint S j T' (conjPush I (handleCorner x.2))
  else Trace.handle (attachingMap T') x.1 x.2

/-- On the collar the map on the ball is the push. -/
theorem ballMove_of_eq (I : DiscIsotopy) (S : Knot.Tube C) (j : Fin n) (T' : Knot.Tube K')
    {q : cornerSet} (hq : 1 ≤ ‖(q : ℂ × ℂ).1‖) {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : collarMap S 0 q = (p : EuclideanSpace ℝ (Fin 4))) :
    ballMove I S j T' p = cornerPoint S j T' (conjPush I q) := by
  have he : ∃ q : cornerSet, 1 ≤ ‖(q : ℂ × ℂ).1‖ ∧
      collarMap S 0 q = (p : EuclideanSpace ℝ (Fin 4)) := ⟨q, hq, hp⟩
  rw [ballMove, dif_pos he]
  have e : he.choose = q := Subtype.ext (eq_of_collarMap_eq S
    (mem_shell_of_mem_cornerSet he.choose.2 he.choose_spec.1)
    (mem_shell_of_mem_cornerSet q.2 hq) (he.choose_spec.2.trans hp.symm)).2
  rw [e]

/-- The map on the glued pieces agrees on the attaching regions. -/
theorem sum_move_rel {I : DiscIsotopy} {S : Knot.Tube C} {j : Fin n} {T : Knot.Tube K}
    {T' : Knot.Tube K'} (h : IsPushed I S j T T')
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Fin n × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
    (hxy : traceRel (attachingMap T) x y) :
    Sum.elim (ballMove I S j T') (handleMove I S j T') x =
      Sum.elim (ballMove I S j T') (handleMove I S j T') y := by
  obtain ⟨k, a, b, rfl, rfl⟩ := hxy
  simp only [Sum.elim_inl, Sum.elim_inr, handleMove]
  have hb := mem_closedBall_zero_iff.1 b.2
  split_ifs with hk
  · subst hk
    exact ballMove_of_eq I S k T' (q := handleCorner (⟨a, _⟩, b)) a.norm_coe.ge
      ((h.collarMap_left (q := ((a : ℂ), (b : ℂ))) (show ‖(b : ℂ)‖ ≤ 6 / 5 by linarith)).symm.trans (collarMap_of_norm_eq_one T k a b))
  · rw [← Trace.ball_tube (attachingMap T') k a b]
    rcases h.moved k hk (Complex.arg a) b hb with ⟨hq, e⟩ | ⟨q, hx, hy, e, hy', e'⟩
    · rw [ballMove, dif_neg]
      · exact congrArg _ (Subtype.ext (congrArg Subtype.val e).symm)
      · rintro ⟨q, hq1, hq'⟩
        refine hq q ?_ hq'
        have h2 := congrArg norm hq'
        rw [norm_collarMap S 0 (by linarith [q.2.1]),
          mem_sphere_zero_iff_norm.1 (attachingMap T k (a, b)).2] at h2
        linarith
    · have hqC : q ∈ cornerSet := ⟨by linarith, Or.inl hx.ge⟩
      rw [ballMove_of_eq I S j T' (q := ⟨q, hqC⟩) hx.ge e]
      have hc : ((conjPush I ⟨q, hqC⟩ : cornerSet) : ℂ × ℂ) = I.push q := by
        show roundInv (I.push (roundCorner q)) = I.push q
        rw [roundCorner_of_le (by linarith), roundInv_of_le (by linarith)]
      refine cornerPoint_of_one_le S j T' ?_ ?_
      · rw [hc, norm_fst_push_eq_one I hx (by linarith) (by linarith)]
      · rw [hc]
        exact e'

variable {I : DiscIsotopy} {S : Knot.Tube C} {j : Fin n} {T : Knot.Tube K} {T' : Knot.Tube K'}

/-- The map of the traces. -/
def traceMove (h : IsPushed I S j T T') : Trace (attachingMap T) → Trace (attachingMap T') :=
  Quot.lift (Sum.elim (ballMove I S j T') (handleMove I S j T')) (sum_move_rel h)

/-- On the ball the map of the traces is `ballMove`. -/
theorem traceMove_ball (h : IsPushed I S j T T')
    (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    traceMove h (Trace.ball (attachingMap T) p) = ballMove I S j T' p := rfl

/-- On the handles the map of the traces is `handleMove`. -/
theorem traceMove_handle (h : IsPushed I S j T T') (k : Fin n)
    (r : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    traceMove h (Trace.handle (attachingMap T) k r) = handleMove I S j T' (k, r) := rfl

/-- The map of the traces is the push on corner points. -/
theorem traceMove_cornerPoint (h : IsPushed I S j T T') (q : cornerSet) :
    traceMove h (cornerPoint S j T q) = cornerPoint S j T' (conjPush I q) := by
  by_cases hq : ‖(q : ℂ × ℂ).1‖ < 1
  · conv_lhs => rw [cornerPoint, dif_pos hq]
    rw [traceMove_handle, handleMove, if_pos rfl]
    rfl
  · conv_lhs => rw [cornerPoint, dif_neg hq]
    exact ballMove_of_eq I S j T' (not_lt.1 hq) rfl

/-- The map of the inverse isotopy undoes the map of the traces. -/
theorem traceMove_symm (h : IsPushed I S j T T') (z : Trace (attachingMap T)) :
    traceMove h.symm (traceMove h z) = z := by
  rcases Trace.exists_ball_or_handle (attachingMap T) z with ⟨p, rfl⟩ | ⟨k, r, rfl⟩
  · rw [traceMove_ball]
    by_cases hp : ∃ q : cornerSet, 1 ≤ ‖(q : ℂ × ℂ).1‖ ∧
        collarMap S 0 q = (p : EuclideanSpace ℝ (Fin 4))
    · obtain ⟨q, hq, e⟩ := hp
      rw [ballMove_of_eq I S j T' hq e, traceMove_cornerPoint, conjPush_symm]
      exact cornerPoint_of_one_le S j T hq e.symm
    · rw [ballMove, dif_neg hp, traceMove_ball, ballMove, dif_neg hp]
  · rw [traceMove_handle, handleMove]
    split_ifs with hk
    · subst hk
      rw [traceMove_cornerPoint, conjPush_symm]
      exact cornerPoint_handleCorner h r
    · rw [traceMove_handle, handleMove, if_neg hk]

/-- **The bijection of the traces.** -/
def traceEquiv (h : IsPushed I S j T T') :
    Trace (attachingMap T) ≃ Trace (attachingMap T') where
  toFun := traceMove h
  invFun := traceMove h.symm
  left_inv := traceMove_symm h
  right_inv := traceMove_symm h.symm

/-! ### The corner map into the rounded trace -/

variable [NeZero n]

/-- A point of the rounded region of the `j`-th handle, read in the rounded trace: in the copy of
the region near the core, through the collar of `S` far out. -/
def cornerMap (S : Knot.Tube C) (j : Fin n) (T' : Knot.Tube K') (r : ℂ × ℂ) :
    (roundedGluing T').Space :=
  if ‖r.2‖ < 23 / 20 then (roundedGluing T').inl (j, toRegion r)
  else roundedBall T' (collarMap S 0 r)

/-- In the region, outside the solid torus of radius `11/10`, the corner map is the map of the
ball in the collar of `S`. -/
theorem cornerMap_of_lt (h : IsPushed I S j T T') {r : ℂ × ℂ} (hr : r ∈ region)
    (hy : 11 / 10 < ‖r.2‖) : cornerMap S j T' r = roundedBall T' (collarMap S 0 r) := by
  rw [cornerMap]
  split_ifs with h'
  · have hp : HandleRounding.push r = 0 := push_eq_zero (Or.inr (Or.inr (Or.inr (by linarith))))
    obtain ⟨h1, h2⟩ := (mem_region_iff_of_push_eq_zero hp).1 hr
    have hs : r ∈ shell := ⟨by linarith [h2.resolve_right (by linarith)], h1⟩
    rw [← h.collarMap_right (by linarith), roundedBall_collarMap T' j hs, roundedHandle,
      roundCorner_eq_self hp]
  · rfl

/-- **The corner maps agree.** -/
theorem roundedTraceMap_cornerPoint (h : IsPushed I S j T T') (q : cornerSet) :
    roundedTraceMap T' (cornerPoint S j T' q) = cornerMap S j T' (roundCorner q) := by
  have hy := norm_roundCorner_snd (q : ℂ × ℂ)
  have hp := push_nonneg (q : ℂ × ℂ)
  by_cases hq : ‖(q : ℂ × ℂ).1‖ < 1
  · rw [cornerPoint, dif_pos hq, cornerMap, if_pos (by linarith [q.2.2.resolve_left hq.not_ge])]
    rfl
  · rw [cornerPoint, dif_neg hq]
    show roundedBall T' (collarMap S 0 q) = _
    rw [cornerMap]
    split_ifs with h'
    · rw [← h.collarMap_right (by linarith [push_le (q : ℂ × ℂ)]), roundedBall_collarMap T' j
        (mem_shell_of_mem_cornerSet q.2 (not_lt.1 hq))]
      rfl
    · rw [roundCorner_of_le (by linarith)]

/-- The collar of `S` carries the part of the region outside the solid torus of radius `11/10`
into the closed ball. -/
theorem collarMap_mem_closedBall (S : Knot.Tube C) {r : ℂ × ℂ} (hr : r ∈ region)
    (hy : 11 / 10 < ‖r.2‖) :
    r ∈ shell ∧ collarMap S 0 r ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  obtain ⟨h1, h2⟩ := (mem_region_iff_of_push_eq_zero
    (push_eq_zero (Or.inr (Or.inr (Or.inr (by linarith)))))).1 hr
  have hx := h2.resolve_right (by linarith)
  refine ⟨⟨by linarith, h1⟩, mem_closedBall_zero_iff.2 ?_⟩
  rw [norm_collarMap S 0 (by linarith)]
  linarith

/-- The corner map is continuous on the region. -/
theorem continuousOn_cornerMap (h : IsPushed I S j T T') :
    ContinuousOn (cornerMap S j T') region := by
  intro r hr
  have hcy : Continuous fun p : ℂ × ℂ => ‖p.2‖ := continuous_snd.norm
  rcases lt_or_ge ‖r.2‖ (23 / 20) with hy | hy
  · refine ContinuousWithinAt.congr_of_eventuallyEq
      (f := fun x => (roundedGluing T').inl (j, toRegion x)) ?_ ?_ (if_pos hy)
    · refine (roundedGluing T').continuous_inl.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.prodMk ?_)
      refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 ?_
      exact continuousWithinAt_id.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun x hx => val_toRegion hx) (val_toRegion hr)
    · filter_upwards [nhdsWithin_le_nhds (hcy.continuousAt.eventually_lt continuousAt_const hy)]
        with x hx using if_pos hx
  · have hy' : 11 / 10 < ‖r.2‖ := by linarith
    obtain ⟨hs, hb⟩ := collarMap_mem_closedBall S hr hy'
    refine ContinuousWithinAt.congr_of_eventuallyEq
      (f := fun x => roundedBall T' (collarMap S 0 x)) ?_ ?_ (cornerMap_of_lt h hr hy')
    · refine ((continuousOn_roundedBall T') _ hb).comp_of_preimage_mem_nhdsWithin
        (contDiffAt_collarMap S 0 (ne_zero_of_mem_shell hs)).continuousAt.continuousWithinAt ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuousAt_const.eventually_lt hcy.continuousAt hy')] with x hx hx'
      exact (collarMap_mem_closedBall S hx hx').2
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuousAt_const.eventually_lt hcy.continuousAt hy')] with x hx hx'
      exact cornerMap_of_lt h hx hx'

end Kirby.SlideHandlebody

end
