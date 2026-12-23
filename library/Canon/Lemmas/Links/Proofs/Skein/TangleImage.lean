import Canon.Lemmas.Links.Proofs.Skein.StripSurface
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Topology.Knot.Tangle.Basic

/-!
# The set covered by a tangle, in a box and over a surface

A framed tangle is written in the library in two ways: as `FramedTangle`, in the box
`[0, w] × [-1, 1] × [0, h]`, with ends on the lines `y = 0` of the horizontal faces, and as
`Canon.Skein.Tangle F`, over a surface `F` with boundary, with ends at different heights over each
boundary edge.  The box is the product of a strip and an interval, so a tangle in the box is a
tangle over the strip, once its ends are moved to different heights.  This is done by an affine
map, for which the heights of the ends increase from left to right.

Arcs of a tangle in a box may be tangent to the horizontal faces at their ends, while those of a
tangle over a surface cross the boundary transversally; so the translation is made for the tangles
in a box that are transverse.

## Main definitions and results

* `Published.Links.BoxTangle.overStrip`: a transverse framed tangle in a box, as a tangle over the
  strip.
* `Published.Links.BoxTangle.image_overStrip`: the points that it covers are the same.
* `Published.Links.BoxTangle.isInBox_overStrip`, `Published.Links.BoxTangle.exists_image_eq`: up
  to the framing, the tangles over the strip that arise in this way are those that lie in the box.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

noncomputable section

namespace Published.Links.BoxTangle

/-! ### Tangles in a box -/

/-- Euclidean space of dimension three. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

open Strip Canon.Skein
open Canon (IsFramedLinkBand curveVelocity)
open scoped Real

/-- The linear part of the map `boxMap` of a box into the thickened strip. -/
def boxLin (w h : ℝ) : Space →L[ℝ] Plane × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun p := (!₂[p 0 / w, p 2 / h], (p 1 + p 0 / w) / 4)
      map_add' p q := by
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i <;> simp [add_div]
        · simp only [PiLp.add_apply, Prod.snd_add]; ring
      map_smul' c p := by
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i <;> simp [mul_div_assoc]
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]; ring }

/-- The affine map of the box `[0, w] × [-1, 1] × [0, h]` into the thickened strip that carries
`(x, y, z)` to the point `(x / w, z / h)` at height `(2 + y + x / w) / 4`. -/
def boxMap (w h : ℝ) (p : Space) : Plane × ℝ := boxLin w h p + (0, 1 / 2)

/-- The map of the box into space over the strip is injective. -/
theorem boxMap_injective {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) : Function.Injective (boxMap w h) := by
  intro p q hpq
  have h1 : boxLin w h p = boxLin w h q := add_right_cancel hpq
  have h2 := congrArg Prod.fst h1
  have e0 : p 0 / w = q 0 / w := congrArg (fun v : Plane => v 0) h2
  have e2 : p 2 / h = q 2 / h := congrArg (fun v : Plane => v 1) h2
  have e1 : (p 1 + p 0 / w) / 4 = (q 1 + q 0 / w) / 4 := congrArg Prod.snd h1
  ext i
  fin_cases i
  · exact (div_left_inj' hw).1 e0
  · show p 1 = q 1
    linarith
  · exact (div_left_inj' hh).1 e2

/-- The linear part of the map of the box is injective. -/
theorem boxLin_injective {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) : Function.Injective (boxLin w h) :=
  fun _ _ e => boxMap_injective hw hh (congrArg (· + (0, 1 / 2)) e)

/-- The map of the box is smooth. -/
theorem contDiff_boxMap (w h : ℝ) : ContDiff ℝ ∞ (boxMap w h) :=
  (boxLin w h).contDiff.add contDiff_const

variable {X : TangleSkeleton}

/-- The arcs of a tangle in a box cross the faces of the box transversally. -/
def IsTransverse (T : Tangle X) : Prop :=
  ∀ (j : Fin X.arcs) (b : Bool), deriv (T.arc j) (endTime b) 2 ≠ 0

/-- The parameter of an end of an arc, in both notations. -/
theorem endTime_eq (b : Bool) : endTime b = if b then 1 else 0 := by cases b <;> rfl

/-- The parameters of the ends lie in the unit interval. -/
theorem endTime_mem (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]

/-- The ends of a tangle in a box. -/
theorem arc_endTime (T : Tangle X) (j : Fin X.arcs) (b : Bool) : T.arc j (endTime b) =
    Sum.elim (fun k => !₂[T.topX k, 0, T.height]) (fun k => !₂[T.bottomX k, 0, 0])
      (X.ends (j, b)) := by
  rw [endTime_eq]
  exact T.arc_end j b

/-- The points of an arc of a tangle in a box lie in the box, off its vertical faces. -/
theorem arc_mem_box (T : Tangle X) (j : Fin X.arcs) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.arc j s 0 ∈ Ioo 0 T.width ∧ T.arc j s 1 ∈ Ioo (-1) 1 ∧ T.arc j s 2 ∈ Icc 0 T.height := by
  have hend : ∀ b, T.arc j (endTime b) 0 ∈ Ioo 0 T.width ∧ T.arc j (endTime b) 1 ∈ Ioo (-1) 1 ∧
      T.arc j (endTime b) 2 ∈ Icc 0 T.height := fun b => by
    rw [arc_endTime]
    rcases X.ends (j, b) with k | k
    · exact ⟨T.topX_mem k, ⟨neg_one_lt_zero, one_pos⟩, T.height_pos.le, le_rfl⟩
    · exact ⟨T.bottomX_mem k, ⟨neg_one_lt_zero, one_pos⟩, le_rfl, T.height_pos.le⟩
  rcases hs.1.eq_or_lt with rfl | h0
  · exact hend false
  rcases hs.2.eq_or_lt with rfl | h1
  · exact hend true
  obtain ⟨hx, hy, hz⟩ := T.arc_mem j s ⟨h0, h1⟩
  exact ⟨hx, hy, Ioo_subset_Icc_self hz⟩

/-- The heights of the points of the box. -/
theorem boxMap_snd_mem {w h : ℝ} {p : Space} (hx : p 0 ∈ Ioo 0 w) (hy : p 1 ∈ Ioo (-1) 1) :
    (boxMap w h p).2 ∈ Ioo (0 : ℝ) 1 := by
  have hw : 0 < w := hx.1.trans hx.2
  have h0 : 0 < p 0 / w := div_pos hx.1 hw
  have h1 : p 0 / w < 1 := (div_lt_one hw).2 hx.2
  show (p 1 + p 0 / w) / 4 + 1 / 2 ∈ Ioo (0 : ℝ) 1
  constructor <;> linarith [hy.1, hy.2]

/-- The points of the box are carried over the strip. -/
theorem boxMap_fst_mem {w h : ℝ} (hh : 0 < h) {p : Space} (hz : p 2 ∈ Icc 0 h) :
    (boxMap w h p).1 1 ∈ Icc (0 : ℝ) 1 := by
  show p 2 / h + 0 ∈ Icc (0 : ℝ) 1
  rw [add_zero]
  exact ⟨div_nonneg hz.1 hh.le, (div_le_one hh).2 hz.2⟩

/-- Independent vectors of the box are independent in the thickened strip. -/
theorem linearIndependent_frame {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) (p : Strip × ℝ) {a b : Space}
    (hab : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ
      ![(frame p).symm (boxLin w h a), (frame p).symm (boxLin w h b)] := by
  have e : ![(frame p).symm (boxLin w h a), (frame p).symm (boxLin w h b)] =
      (((frame p).symm : Plane × ℝ →L[ℝ] Plane × ℝ).comp (boxLin w h)).toLinearMap ∘ ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact hab.map' _
    (LinearMap.ker_eq_bot.2 ((frame p).symm.injective.comp (boxLin_injective hw hh)))

/-- The points of a circle of a tangle in a box. -/
theorem circ_mem_box (T : Tangle X) (i : Fin X.circles) (z : Circle) :
    T.circ i z 0 ∈ Ioo 0 T.width ∧ T.circ i z 1 ∈ Ioo (-1) 1 ∧ T.circ i z 2 ∈ Icc 0 T.height := by
  obtain ⟨hx, hy, hz⟩ := T.circ_mem i z
  exact ⟨hx, hy, Ioo_subset_Icc_self hz⟩

/-- Points of the box with the same place in the thickened strip are equal. -/
theorem eq_of_ofSpace_boxMap {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p q : Space} (hp : p 2 ∈ Icc 0 h)
    (hq : q 2 ∈ Icc 0 h) (e : ofSpace (boxMap w h p) = ofSpace (boxMap w h q)) : p = q := by
  refine boxMap_injective hw.ne' hh.ne' ?_
  rw [← incl_ofSpace (boxMap_fst_mem hh hp), e, incl_ofSpace (boxMap_fst_mem hh hq)]

/-- The velocity, in the thickened strip, of a curve of the box. -/
theorem mfderivWithin_boxMap {w h : ℝ} (hh : 0 < h) {c : ℝ → Space} (hc : ContDiff ℝ ∞ c)
    {s : Set ℝ} (hs : ∀ t ∈ s, c t 2 ∈ Icc 0 h) {t : ℝ} (ht : t ∈ s) (hu : UniqueDiffWithinAt ℝ s t) :
    mfderivWithin 𝓘(ℝ) thickeningModel (fun t => ofSpace (boxMap w h (c t))) s t (1 : ℝ) =
      (frame (ofSpace (boxMap w h (c t)))).symm (boxLin w h (deriv c t)) := by
  refine (mfderivWithin_ofSpace ((contDiff_boxMap w h).comp hc).contDiffOn
    (fun t ht => boxMap_fst_mem hh (hs t ht)) ht hu).trans (congrArg _ ?_)
  exact (((boxLin w h).hasFDerivAt.comp_hasDerivAt t
    (hc.differentiable (by simp) t).hasDerivAt).add_const _).hasDerivWithinAt.derivWithin hu

/-- The second coordinate, in the strip, of a point of the box. -/
theorem val_ofSpace_boxMap {w h : ℝ} (hh : 0 < h) {p : Space} (hp : p 2 ∈ Icc 0 h) :
    (ofSpace (boxMap w h p)).1.val 1 = p 2 / h :=
  (congrArg (fun q : Plane × ℝ => q.1 1) (incl_ofSpace (boxMap_fst_mem hh hp))).trans
    (add_zero (p 2 / h))

/-- The points of the box off its horizontal faces lie over the interior of the strip. -/
theorem isInteriorPoint_ofSpace_boxMap {w h : ℝ} (hh : 0 < h) {p : Space} (hp : p 2 ∈ Ioo 0 h) :
    (𝓡∂ 2).IsInteriorPoint (ofSpace (boxMap w h p)).1 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_iff,
    val_ofSpace_boxMap hh (Ioo_subset_Icc_self hp)]
  rintro (e | e)
  · exact (div_pos hp.1 hh).ne' e
  · exact ((div_lt_one hh).2 hp.2).ne e

section Band

variable (T : FramedTangle X)

/-- The points of the circles of a tangle in a box, as points of the thickened strip. -/
def loopBand (i : Fin X.circles) (t : ℝ) : FramedPoint Strip :=
  framedPoint (boxMap T.width T.height (T.circ i (Circle.exp (2 * π * t))))
    (boxLin T.width T.height (T.circFrame i (Circle.exp (2 * π * t))))

/-- The points of the arcs of a tangle in a box, as points of the thickened strip. -/
def arcBand (j : Fin X.arcs) (t : ℝ) : FramedPoint Strip :=
  framedPoint (boxMap T.width T.height (T.arc j t)) (boxLin T.width T.height (T.arcFrame j t))

/-- The circles of a tangle are smooth as curves of period one. -/
theorem contDiff_circ (i : Fin X.circles) :
    ContDiff ℝ ∞ fun t : ℝ => T.circ i (Circle.exp (2 * π * t)) :=
  (T.circ_contDiff i).comp (contDiff_const.mul contDiff_id)

/-- The framings of the circles are smooth as functions of period one. -/
theorem contDiff_circFrame (i : Fin X.circles) :
    ContDiff ℝ ∞ fun t : ℝ => T.circFrame i (Circle.exp (2 * π * t)) :=
  (T.circFrame_contDiff i).comp (contDiff_const.mul contDiff_id)

/-- The velocity of a circle as a curve of period one. -/
theorem deriv_circ (i : Fin X.circles) (t : ℝ) :
    deriv (fun t : ℝ => T.circ i (Circle.exp (2 * π * t))) t =
      (2 * π) • deriv (fun t => T.circ i (Circle.exp t)) (2 * π * t) :=
  deriv_comp_mul_left (2 * π) (fun t => T.circ i (Circle.exp t)) t

/-- The circles of a tangle in a box form a framed link of the thickened strip. -/
theorem isFramedLinkBand_loopBand : IsFramedLinkBand (loopBand T) where
  smooth i := contMDiffOn_univ.1 <| contMDiffOn_framedPoint
    ((contDiff_boxMap _ _).comp (contDiff_circ T i)).contDiffOn
    ((boxLin _ _).contDiff.comp (contDiff_circFrame T i)).contDiffOn
    fun t _ => boxMap_fst_mem T.height_pos (circ_mem_box _ i _).2.2
  periodic i t := by
    have e : Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := by
      rw [mul_add, mul_one, Circle.periodic_exp]
    simp only [loopBand, e]
  injective i j s t e := by
    have e1 := T.injective (a₁ := .inl (i, Circle.exp (2 * π * s)))
      (a₂ := .inl (j, Circle.exp (2 * π * t))) (eq_of_ofSpace_boxMap T.width_pos T.height_pos
        (circ_mem_box _ i _).2.2 (circ_mem_box _ j _).2.2 e)
    obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 (Sum.inl.inj e1)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e2.symm
    refine ⟨rfl, k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    rw [hk]
    ring
  independent i t := by
    have h1 : (curveVelocity thickeningModel (fun u => (loopBand T i u).proj) t : Plane × ℝ) =
        (frame (loopBand T i t).proj).symm (boxLin T.width T.height
          (deriv (fun t => T.circ i (Circle.exp (2 * π * t))) t)) := by
      rw [curveVelocity, ← mfderivWithin_univ]
      exact mfderivWithin_boxMap T.height_pos (contDiff_circ T i)
        (fun t _ => (circ_mem_box _ i _).2.2) (mem_univ t) uniqueDiffWithinAt_univ
    have h2 : LinearIndependent ℝ ![deriv (fun t => T.circ i (Circle.exp (2 * π * t))) t,
        T.circFrame i (Circle.exp (2 * π * t))] := by
      rw [deriv_circ]
      refine (LinearIndependent.pair_iff' (smul_ne_zero Real.two_pi_pos.ne'
        (T.circ_deriv_ne_zero i _))).2 fun a ha => ?_
      rw [smul_smul] at ha
      exact T.circFrame_ne i _ _ ha.symm
    have h3 := linearIndependent_frame T.width_pos.ne' T.height_pos.ne' (loopBand T i t).proj h2
    rw [← h1] at h3
    exact h3

/-- The velocity of an arc in the thickened strip. -/
theorem arcVelocity_arcBand (j : Fin X.arcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (arcVelocity (fun u => (arcBand T j u).proj) t : Plane × ℝ) =
      (frame (arcBand T j t).proj).symm (boxLin T.width T.height (deriv (T.arc j) t)) :=
  mfderivWithin_boxMap T.height_pos (T.arc_contDiff j) (fun _ h => (arc_mem_box _ j h).2.2) ht
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- The ends at the top of the box lie over the upper edge of the strip, and those at the bottom
over the lower edge. -/
theorem val_arcBand_end (j : Fin X.arcs) (b : Bool) :
    (arcBand T j (endTime b)).proj.1.val 1 =
      Sum.elim (fun _ => 1) (fun _ => 0) (X.ends (j, b)) := by
  refine (val_ofSpace_boxMap T.height_pos (arc_mem_box _ j (endTime_mem b)).2.2).trans ?_
  rw [arc_endTime]
  rcases X.ends (j, b) with k | k
  · exact div_self T.height_pos.ne'
  · exact zero_div _

/-- The heights of the ends increase from left to right. -/
theorem height_arcBand_end (j : Fin X.arcs) (b : Bool) : (arcBand T j (endTime b)).height =
    Sum.elim T.topX T.bottomX (X.ends (j, b)) / T.width / 4 + 1 / 2 := by
  show (T.arc j (endTime b) 1 + T.arc j (endTime b) 0 / T.width) / 4 + 1 / 2 = _
  rw [arc_endTime]
  rcases X.ends (j, b) with k | k
  · exact congrArg (fun r => r / 4 + 1 / 2) (zero_add (T.topX k / T.width))
  · exact congrArg (fun r => r / 4 + 1 / 2) (zero_add (T.bottomX k / T.width))

/-- The circles and arcs of a transverse framed tangle in a box form a tangle over the strip. -/
theorem isTangleBand_overStrip (hT : IsTransverse T.toTangle) :
    IsTangleBand (loopBand T) (arcBand T) where
  loops := isFramedLinkBand_loopBand T
  smooth j := contMDiffOn_framedPoint
    ((contDiff_boxMap _ _).comp (T.arc_contDiff j)).contDiffOn
    ((boxLin _ _).contDiff.comp (T.arcFrame_contDiff j)).contDiffOn
    fun t ht => boxMap_fst_mem T.height_pos (arc_mem_box _ j ht).2.2
  injective i j s hs t ht e := by
    have e1 := T.injective (a₁ := .inr (i, ⟨s, hs⟩)) (a₂ := .inr (j, ⟨t, ht⟩))
      (eq_of_ofSpace_boxMap T.width_pos T.height_pos (arc_mem_box _ i hs).2.2
        (arc_mem_box _ j ht).2.2 e)
    obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 (Sum.inr.inj e1)
    exact ⟨rfl, congrArg Subtype.val e2⟩
  disjoint i j s t ht e := by
    have e1 := T.injective (a₁ := .inl (i, _)) (a₂ := .inr (j, ⟨t, ht⟩))
      (eq_of_ofSpace_boxMap T.width_pos T.height_pos (circ_mem_box _ i _).2.2
        (arc_mem_box _ j ht).2.2 e)
    exact absurd e1 (by simp)
  loop_height i t := boxMap_snd_mem (circ_mem_box _ i _).1 (circ_mem_box _ i _).2.1
  arc_height j t ht := boxMap_snd_mem (arc_mem_box _ j ht).1 (arc_mem_box _ j ht).2.1
  loop_interior i t := isInteriorPoint_ofSpace_boxMap T.height_pos (T.circ_mem i _).2.2
  arc_interior j t ht := isInteriorPoint_ofSpace_boxMap T.height_pos (T.arc_mem j t ht).2.2
  end_boundary j b := by
    rw [isBoundaryPoint_iff, val_arcBand_end]
    rcases X.ends (j, b) with k | k
    exacts [.inr rfl, .inl rfl]
  transverse j b := by
    rw [arcVelocity_arcBand T j (endTime_mem b)]
    have h1 : deriv (T.arc j) (endTime b) 2 / T.height ≠ 0 := div_ne_zero (hT j b) T.height_pos.ne'
    show (bif side (arcBand T j (endTime b)).proj.1.val then
      -(deriv (T.arc j) (endTime b) 2 / T.height) else deriv (T.arc j) (endTime b) 2 / T.height) ≠ 0
    cases side (arcBand T j (endTime b)).proj.1.val
    exacts [h1, neg_ne_zero.2 h1]
  independent j t ht := by
    have h2 : LinearIndependent ℝ ![deriv (T.arc j) t, T.arcFrame j t] :=
      (LinearIndependent.pair_iff' (T.arc_deriv_ne_zero j t ht)).2 fun a ha =>
        T.arcFrame_ne j t ht a ha.symm
    have h3 := linearIndependent_frame T.width_pos.ne' T.height_pos.ne' (arcBand T j t).proj h2
    rw [← arcVelocity_arcBand T j ht] at h3
    exact h3
  vertical j b := by
    refine ⟨1 / 4, by norm_num, ?_⟩
    have h1 : boxLin T.width T.height (T.arcFrame j (endTime b)) = (0, 1 / 4) := by
      rw [endTime_eq, T.arcFrame_end]
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i
        exacts [zero_div _, zero_div _]
      · show ((1 : ℝ) + 0 / T.width) / 4 = 1 / 4
        rw [zero_div, add_zero]
    show (frame _).symm (boxLin T.width T.height (T.arcFrame j (endTime b))) = _
    rw [h1]
    exact Prod.ext (map_zero (edgeLin _).symm) rfl
  heights_ne p q hpq e he := by
    have h1 := val_eq_of_sameBoundaryEdge e
    rw [val_arcBand_end, val_arcBand_end] at h1
    rw [height_arcBand_end, height_arcBand_end] at he
    have h2 : Sum.elim T.topX T.bottomX (X.ends p) = Sum.elim T.topX T.bottomX (X.ends q) := by
      have := T.width_pos.ne'
      field_simp at he
      linarith
    refine hpq (X.ends.injective ?_)
    rcases hp : X.ends p with k | k <;> rcases hq : X.ends q with l | l <;>
      simp only [Prod.mk.eta, hp, hq, Sum.elim_inl, Sum.elim_inr, one_ne_zero, zero_ne_one] at h1 h2
    · rw [T.topX_strictMono.injective h2]
    · rw [T.bottomX_strictMono.injective h2]

/-- A framed tangle in a box that crosses the horizontal faces transversally, as a tangle over
the strip. -/
def overStrip (hT : IsTransverse T.toTangle) : Canon.Skein.Tangle Strip where
  numLoops := X.circles
  numArcs := X.arcs
  loop := loopBand T
  arc := arcBand T
  isTangleBand := isTangleBand_overStrip T hT

/-- **The set covered by a tangle.**  `Canon.Skein.Tangle.image`, the set of the points of a framed
tangle over a surface, agrees with `Tangle.image`, the set of the points of a tangle in a box: if
a framed tangle `T` of a box is read as a tangle over the strip, the points that it covers there
are the points of `T.image`, carried over by the affine map `(x, y, z) ↦ ((x / w, z / h), r)` of
the box into the thickened strip. -/
theorem image_overStrip (hT : IsTransverse T.toTangle) :
    (overStrip T hT).image = (fun p => ofSpace (boxMap T.width T.height p)) '' T.image := by
  ext p
  simp only [Canon.Skein.Tangle.image, Canon.Skein.Tangle.support, Tangle.image, mem_image,
    mem_union, mem_iUnion, mem_range]
  constructor
  · rintro ⟨_, ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩, rfl⟩
    · exact ⟨_, ⟨.inl (i, Circle.exp (2 * π * t)), rfl⟩, rfl⟩
    · exact ⟨_, ⟨.inr (j, ⟨t, ht⟩), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨i, z⟩ | ⟨j, t, ht⟩, rfl⟩, rfl⟩
    · refine ⟨_, .inl ⟨i, Complex.arg z / (2 * π), rfl⟩, ?_⟩
      have e : Circle.exp (2 * π * (Complex.arg z / (2 * π))) = z := by
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
      show ofSpace (boxMap _ _ (T.circ i (Circle.exp (2 * π * (Complex.arg z / (2 * π)))))) = _
      rw [e]
      rfl
    · exact ⟨_, .inr ⟨j, t, ht, rfl⟩, rfl⟩

end Band

/-! ### Tangles over the strip that lie in a box -/

/-- The inverse of the linear part of `boxMap 1 1`. -/
def boxLinInv : Plane × ℝ →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun q := !₂[q.1 0, 4 * q.2 - q.1 0, q.1 1]
      map_add' p q := by
        ext i
        fin_cases i
        exacts [rfl, by simp [mul_add, add_sub_add_comm], rfl]
      map_smul' c p := by
        ext i
        fin_cases i
        exacts [rfl, by simp [mul_sub, mul_left_comm], rfl] }

/-- The inverse of `boxMap 1 1`. -/
def boxInv (q : Plane × ℝ) : Space := boxLinInv (q - (0, 1 / 2))

/-- The maps `boxLin 1 1` and `boxLinInv` are inverse to each other. -/
theorem boxLin_boxLinInv (v : Plane × ℝ) : boxLin 1 1 (boxLinInv v) = v := by
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    exacts [div_one _, div_one _]
  · show (4 * v.2 - v.1 0 + v.1 0 / 1) / 4 = v.2
    ring

/-- The maps `boxMap 1 1` and `boxInv` are inverse to each other. -/
theorem boxMap_boxInv (q : Plane × ℝ) : boxMap 1 1 (boxInv q) = q := by
  rw [boxMap, boxInv, boxLin_boxLinInv, sub_add_cancel]

/-- The map `boxLinInv` is injective. -/
theorem boxLinInv_injective : Function.Injective boxLinInv := fun p q e => by
  rw [← boxLin_boxLinInv p, e, boxLin_boxLinInv]

/-- The map `boxInv` is injective. -/
theorem boxInv_injective : Function.Injective boxInv := fun p q e => by
  rw [← boxMap_boxInv p, e, boxMap_boxInv]

/-- The map `boxInv` is smooth. -/
theorem contDiff_boxInv : ContDiff ℝ ∞ boxInv :=
  boxLinInv.contDiff.comp (contDiff_id.sub contDiff_const)

/-- A tangle over the strip lies in the box of width and height one: in the coordinates of the box
its points are inside and its ends lie on the lines `y = 0` of the horizontal faces. -/
structure IsInBox (S : Canon.Skein.Tangle Strip) : Prop where
  mem : ∀ p ∈ S.image, boxInv (incl p) 0 ∈ Ioo 0 1 ∧ boxInv (incl p) 1 ∈ Ioo (-1) 1
  ends : ∀ e : S.End, boxInv (incl (S.endPoint e).proj) 1 = 0

/-- A finite set with distinct real labels is numbered in the order of the labels. -/
theorem exists_strictMono_numbering {A : Type*} [Finite A] (x : A → ℝ) (hx : Function.Injective x) :
    ∃ (n : ℕ) (σ : A ≃ Fin n), StrictMono fun k => x (σ.symm k) := by
  have := Fintype.ofFinite A
  let _ : LinearOrder A := LinearOrder.lift' x hx
  exact ⟨_, (monoEquivOfFin A rfl).symm.toEquiv, fun i j h => (monoEquivOfFin A rfl).strictMono h⟩

/-- A map of a segment into space that is smooth on the segment has a smooth extension. -/
theorem exists_contDiff_extension {f : ℝ → Space} (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) :
    ∃ g : ℝ → Space, ContDiff ℝ ∞ g ∧ ∀ t ∈ Icc (0 : ℝ) 1, g t = f t := by
  have h := fun i : Fin 3 => Skein.KRel.exists_contDiff_extension_Icc zero_lt_one
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hf)
  choose g hg hgf using h
  exact ⟨fun t => WithLp.toLp 2 fun i => g i t, contDiff_euclidean.2 hg,
    fun t ht => PiLp.ext fun i => hgf i t ht⟩

section Read

variable {G : ℝ → FramedPoint Strip} {s : Set ℝ}

/-- A framed point of the thickened strip, as a point of the box with a vector there. -/
def boxPoint (p : FramedPoint Strip) : Space := boxInv (incl p.proj)

/-- The vector of a framed point of the thickened strip, in the coordinates of the box. -/
def boxVec (p : Strip × ℝ) : Plane × ℝ →L[ℝ] Space :=
  boxLinInv.comp (frame p : Plane × ℝ →L[ℝ] Plane × ℝ)

/-- A vector is determined by its coordinates in the box. -/
theorem boxVec_injective (p : Strip × ℝ) : Function.Injective (boxVec p) :=
  boxLinInv_injective.comp (frame p).injective

/-- Vertical vectors of the thickened strip point in the second direction of the box. -/
theorem boxVec_vertical (p : Strip × ℝ) (r : ℝ) : boxVec p (0, r) = !₂[0, 4 * r, 0] := by
  have h : frame p (0, r) = (0, r) := Prod.ext (map_zero (edgeLin _)) rfl
  show boxLinInv (frame p (0, r)) = _
  rw [h]
  ext i
  fin_cases i
  exacts [rfl, sub_zero _, rfl]

/-- Vectors transverse to the edges of the strip are transverse to the faces of the box. -/
theorem boxVec_two_ne_zero (p : Strip × ℝ) {v : Plane × ℝ} (hv : v.1 0 ≠ 0) : boxVec p v 2 ≠ 0 := by
  show (bif side p.1.val then - v.1 0 else v.1 0) ≠ 0
  cases side p.1.val
  exacts [hv, neg_ne_zero.2 hv]

/-- A point is determined by its coordinates in the box. -/
theorem boxPoint_inj {p q : FramedPoint Strip} : boxPoint p = boxPoint q ↔ p.proj = q.proj :=
  ⟨fun h => by rw [← ofSpace_incl p.proj, boxInv_injective h, ofSpace_incl], fun h => by
    rw [boxPoint, h, boxPoint]⟩

/-- The third coordinate in the box is the second coordinate in the strip. -/
theorem boxPoint_two (p : FramedPoint Strip) : boxPoint p 2 = p.proj.1.val 1 := sub_zero _

/-- A point is recovered from its coordinates in the box. -/
theorem ofSpace_boxMap_boxPoint (p : FramedPoint Strip) :
    ofSpace (boxMap 1 1 (boxPoint p)) = p.proj := by
  rw [boxPoint, boxMap_boxInv, ofSpace_incl]

/-- Smooth curves are smooth in the coordinates of the box. -/
theorem contDiffOn_boxPoint (hG : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G s) :
    ContDiffOn ℝ ∞ (fun t => boxPoint (G t)) s :=
  contDiff_boxInv.comp_contDiffOn (contDiffOn_read hG).1

/-- Smooth fields along curves are smooth in the coordinates of the box. -/
theorem contDiffOn_boxVec (hG : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G s) :
    ContDiffOn ℝ ∞ (fun t => boxVec (G t).proj (G t).2) s :=
  boxLinInv.contDiff.comp_contDiffOn (contDiffOn_read hG).2

/-- The velocity of a curve, in the coordinates of the box. -/
theorem derivWithin_boxPoint (hG : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G s) {t : ℝ}
    (ht : t ∈ s) (hu : UniqueDiffWithinAt ℝ s t) :
    derivWithin (fun t => boxPoint (G t)) s t = boxVec (G t).proj
      (mfderivWithin 𝓘(ℝ) thickeningModel (fun t => (G t).proj) s t (1 : ℝ)) := by
  have hd : DifferentiableWithinAt ℝ (fun t => incl (G t).proj) s t :=
    ((contDiffOn_read hG).1 t ht).differentiableWithinAt (by simp)
  have hp : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => (G t).proj) s t :=
    (((Bundle.contMDiff_proj (TangentSpace thickeningModel : Strip × ℝ → Type _)).comp_contMDiffOn
      hG) t ht).mdifferentiableWithinAt (n := ∞) (by simp)
  refine (boxLinInv.hasFDerivAt.comp_hasDerivWithinAt t
    (hd.hasDerivWithinAt.sub_const _)).derivWithin hu |>.trans ?_
  rw [derivWithin_incl hp hu]
  rfl

end Read

section Converse

/-- A function of period one, read on the circle. -/
theorem apply_arg_exp {V : Type*} {f : ℝ → V} (hf : Function.Periodic f 1) (t : ℝ) :
    f ((2 * π)⁻¹ * Complex.arg (Circle.exp t)) = f ((2 * π)⁻¹ * t) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [hm, mul_add, mul_left_comm, inv_mul_cancel₀ Real.two_pi_pos.ne']
  exact hf.int_mul m _

/-- Independent vectors are independent in the coordinates of the box. -/
theorem linearIndependent_boxVec (p : Strip × ℝ) {a b : Plane × ℝ}
    (hab : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ ![boxVec p a, boxVec p b] := by
  have e : ![boxVec p a, boxVec p b] = (boxVec p).toLinearMap ∘ ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact hab.map' _ (LinearMap.ker_eq_bot.2 (boxVec_injective p))

variable {S : Canon.Skein.Tangle Strip}

/-- Different ends of a tangle over the strip are different points. -/
theorem endPoint_injective (S : Canon.Skein.Tangle Strip) {e e' : S.End}
    (h : (S.endPoint e).proj = (S.endPoint e').proj) : e = e' := by
  obtain ⟨h1, h2⟩ := S.isTangleBand.injective _ _ _ (endTime_mem e.2) _ (endTime_mem e'.2) h
  refine Prod.ext h1 ?_
  rcases e with ⟨_, _ | _⟩ <;> rcases e' with ⟨_, _ | _⟩ <;> simp [endTime] at h2 ⊢

/-- The numbers of the ends of a tangle in the box at the top and at the bottom, from left to
right. -/
theorem exists_ends (hS : IsInBox S) : ∃ (a b : ℕ) (ends : S.End ≃ Fin a ⊕ Fin b)
    (x : Fin a → ℝ) (y : Fin b → ℝ), StrictMono x ∧ StrictMono y ∧
      ∀ e, boxPoint (S.endPoint e) =
        Sum.elim (fun k => !₂[x k, 0, 1]) (fun k => !₂[y k, 0, 0]) (ends e) := by
  classical
  let P : S.End → Prop := fun e => boxPoint (S.endPoint e) 2 = 1
  have h1 : ∀ e, ¬ P e → boxPoint (S.endPoint e) 2 = 0 := fun e he => by
    have h := isBoundaryPoint_iff.1 (S.isTangleBand.end_boundary e.1 e.2)
    rw [boxPoint_two]
    exact h.resolve_right fun h' => he ((boxPoint_two _).trans h')
  have hinj : ∀ e e' : S.End, boxPoint (S.endPoint e) 2 = boxPoint (S.endPoint e') 2 →
      boxPoint (S.endPoint e) 0 = boxPoint (S.endPoint e') 0 → e = e' := fun e e' h2 h0 => by
    refine endPoint_injective S (boxPoint_inj.1 ?_)
    ext i
    fin_cases i
    exacts [h0, (hS.ends e).trans (hS.ends e').symm, h2]
  obtain ⟨a, σ, hσ⟩ := exists_strictMono_numbering
    (fun e : {e // P e} => boxPoint (S.endPoint e.1) 0)
    fun e e' h => Subtype.ext (hinj _ _ (e.2.trans e'.2.symm) h)
  obtain ⟨b, τ, hτ⟩ := exists_strictMono_numbering
    (fun e : {e // ¬ P e} => boxPoint (S.endPoint e.1) 0)
    fun e e' h => Subtype.ext (hinj _ _ ((h1 _ e.2).trans (h1 _ e'.2).symm) h)
  refine ⟨a, b, (Equiv.sumCompl P).symm.trans (Equiv.sumCongr σ τ), _, _, hσ, hτ, fun e => ?_⟩
  have key : ∀ r, boxPoint (S.endPoint e) 2 = r →
      boxPoint (S.endPoint e) = !₂[boxPoint (S.endPoint e) 0, 0, r] := fun r hr => by
    ext i
    fin_cases i
    exacts [rfl, hS.ends e, hr]
  by_cases he : P e
  · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos he]
    simpa using key 1 he
  · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg he]
    simpa using key 0 (h1 e he)

/-- The points of the loops of a tangle over the strip that lies in the box, in the coordinates of
the box. -/
theorem loop_mem_box (hS : IsInBox S) (i : Fin S.numLoops) (t : ℝ) :
    boxPoint (S.loop i t) ∈ tangleBoxInterior 1 1 := by
  obtain ⟨h0, h1⟩ := hS.mem _ ⟨_, .inl (mem_iUnion.2 ⟨i, t, rfl⟩), rfl⟩
  refine ⟨h0, h1, ?_⟩
  rw [boxPoint_two]
  exact val_mem_Ioo (S.isTangleBand.loop_interior i t)

/-- The inner points of the arcs, in the coordinates of the box. -/
theorem arc_mem_boxInterior (hS : IsInBox S) (j : Fin S.numArcs) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    boxPoint (S.arc j t) ∈ tangleBoxInterior 1 1 := by
  obtain ⟨h0, h1⟩ := hS.mem _ ⟨_, .inr (mem_iUnion.2 ⟨j, t, Ioo_subset_Icc_self ht, rfl⟩), rfl⟩
  refine ⟨h0, h1, ?_⟩
  rw [boxPoint_two]
  exact val_mem_Ioo (S.isTangleBand.arc_interior j t ht)

/-- The velocity of a loop, in the coordinates of the box. -/
theorem deriv_loop (S : Canon.Skein.Tangle Strip) (i : Fin S.numLoops) (t : ℝ) :
    deriv (fun t => boxPoint (S.loop i t)) t = boxVec (S.loop i t).proj
      (curveVelocity thickeningModel (fun t => (S.loop i t).proj) t) := by
  rw [← derivWithin_univ, curveVelocity, ← mfderivWithin_univ]
  exact derivWithin_boxPoint (S.isTangleBand.loops.smooth i).contMDiffOn (mem_univ t)
    uniqueDiffWithinAt_univ

/-- The velocity and the framing of a loop are independent in the coordinates of the box. -/
theorem linearIndependent_loop (S : Canon.Skein.Tangle Strip) (i : Fin S.numLoops) (t : ℝ) :
    LinearIndependent ℝ ![deriv (fun t => boxPoint (S.loop i t)) t,
      boxVec (S.loop i t).proj (S.loop i t).2] := by
  rw [deriv_loop]
  exact linearIndependent_boxVec _ (S.isTangleBand.loops.independent i t)

/-- The velocity of an arc, in the coordinates of the box. -/
theorem derivWithin_arc (S : Canon.Skein.Tangle Strip) (j : Fin S.numArcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : derivWithin (fun t => boxPoint (S.arc j t)) (Icc 0 1) t =
      boxVec (S.arc j t).proj (arcVelocity (fun t => (S.arc j t).proj) t) :=
  derivWithin_boxPoint (S.isTangleBand.smooth j) ht (uniqueDiffOn_Icc zero_lt_one t ht)

/-- The velocity and the framing of an arc are independent in the coordinates of the box. -/
theorem linearIndependent_arc (S : Canon.Skein.Tangle Strip) (j : Fin S.numArcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![derivWithin (fun t => boxPoint (S.arc j t)) (Icc 0 1) t,
      boxVec (S.arc j t).proj (S.arc j t).2] := by
  rw [derivWithin_arc S j ht]
  exact linearIndependent_boxVec _ (S.isTangleBand.independent j t ht)

/-- The factor by which the framing of an arc is scaled to have given length at the ends. -/
def endWeight (c : Bool → ℝ) (t : ℝ) : ℝ := (1 - t) / (4 * c false) + t / (4 * c true)

/-- The scaling factor is smooth. -/
theorem contDiff_endWeight (c : Bool → ℝ) : ContDiff ℝ ∞ (endWeight c) :=
  ((contDiff_const.sub contDiff_id).div_const _).add (contDiff_id.div_const _)

/-- The scaling factor at the ends. -/
theorem endWeight_endTime (c : Bool → ℝ) (b : Bool) : endWeight c (endTime b) = 1 / (4 * c b) := by
  cases b <;> simp [endWeight, endTime]

/-- The scaling factor is positive. -/
theorem endWeight_pos {c : Bool → ℝ} (hc : ∀ b, 0 < c b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < endWeight c t := by
  have h0 := hc false
  have h1 := hc true
  rcases ht.2.eq_or_lt with rfl | h
  · rw [endWeight, sub_self, zero_div, zero_add]
    positivity
  · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.2 h) (by positivity))
      (div_nonneg ht.1 (by positivity))

/-- **Tangles over the strip in a box.**  A tangle over the strip that lies in the box of width and
height one has the loops and arcs of a framed tangle in this box. -/
theorem exists_framedTangle (hS : IsInBox S) : ∃ (a b : ℕ) (ends : S.End ≃ Fin a ⊕ Fin b)
    (T : FramedTangle ⟨S.numLoops, S.numArcs, a, b, ends⟩),
      IsTransverse T.toTangle ∧ T.width = 1 ∧ T.height = 1 ∧
      (∀ i t, T.circ i (Circle.exp (2 * π * t)) = boxPoint (S.loop i t)) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, T.arc j t = boxPoint (S.arc j t) := by
  obtain ⟨a, b, ends, x, y, hx, hy, hends⟩ := exists_ends hS
  have harc := fun j => contDiffOn_boxPoint (S.isTangleBand.smooth j)
  choose g hg hgf using fun j => exists_contDiff_extension (harc j)
  choose c hc hcv using S.isTangleBand.vertical
  choose f hf hff using fun j => exists_contDiff_extension
    ((contDiff_endWeight (c j)).contDiffOn.smul (contDiffOn_boxVec (S.isTangleBand.smooth j)))
  have hend : ∀ e : S.End, boxPoint (S.endPoint e) 0 ∈ Ioo 0 1 ∧
      boxPoint (S.endPoint e) 1 ∈ Ioo (-1) 1 := fun e =>
    hS.mem _ ⟨_, .inr (mem_iUnion.2 ⟨e.1, endTime e.2, endTime_mem e.2, rfl⟩), rfl⟩
  have hcirc : ∀ i t, boxPoint (S.loop i ((2 * π)⁻¹ * Complex.arg (Circle.exp t))) =
      boxPoint (S.loop i ((2 * π)⁻¹ * t)) := fun i t =>
    apply_arg_exp (f := fun t => boxPoint (S.loop i t))
      (fun t => congrArg boxPoint (S.isTangleBand.loops.periodic i t)) t
  have hframe : ∀ i t, boxVec (S.loop i ((2 * π)⁻¹ * Complex.arg (Circle.exp t))).proj
      (S.loop i ((2 * π)⁻¹ * Complex.arg (Circle.exp t))).2 =
      boxVec (S.loop i ((2 * π)⁻¹ * t)).proj (S.loop i ((2 * π)⁻¹ * t)).2 := fun i t =>
    apply_arg_exp (f := fun t => boxVec (S.loop i t).proj (S.loop i t).2)
      (fun t => congrArg (fun p : FramedPoint Strip => boxVec p.proj p.2)
        (S.isTangleBand.loops.periodic i t)) t
  have hderiv : ∀ i t, deriv (fun t => boxPoint (S.loop i ((2 * π)⁻¹ * t))) t =
      (2 * π)⁻¹ • deriv (fun t => boxPoint (S.loop i t)) ((2 * π)⁻¹ * t) := fun i t =>
    deriv_comp_mul_left (2 * π)⁻¹ (fun t => boxPoint (S.loop i t)) t
  have hpi : (2 * π)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have hg' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (g j) t =
      derivWithin (fun t => boxPoint (S.arc j t)) (Icc 0 1) t := fun j t ht => by
    rw [← ((hg j).differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact derivWithin_congr (hgf j) (hgf j t ht)
  refine ⟨a, b, ends,
    { width := 1
      height := 1
      width_pos := one_pos
      height_pos := one_pos
      circ := fun i z => boxPoint (S.loop i ((2 * π)⁻¹ * Complex.arg z))
      arc := g
      circ_contDiff := fun i => by
        simp only [hcirc]
        exact (contDiffOn_univ.1 (contDiffOn_boxPoint
          (S.isTangleBand.loops.smooth i).contMDiffOn)).comp (contDiff_const.mul contDiff_id)
      arc_contDiff := hg
      circ_deriv_ne_zero := fun i t => by
        simp only [hcirc, hderiv]
        exact smul_ne_zero hpi ((linearIndependent_loop S i _).ne_zero 0)
      arc_deriv_ne_zero := fun j t ht => by
        rw [hg' j t ht]
        exact (linearIndependent_arc S j ht).ne_zero 0
      injective := by
        rintro (⟨i, z⟩ | ⟨j, t, ht⟩) (⟨i', z'⟩ | ⟨j', t', ht'⟩) h
        · obtain ⟨rfl, k, hk⟩ := S.isTangleBand.loops.injective _ _ _ _ (boxPoint_inj.1 h)
          refine congrArg (fun w => Sum.inl (i, w)) ?_
          rw [← Circle.exp_arg z, ← Circle.exp_arg z', Circle.exp_eq_exp]
          refine ⟨-k, ?_⟩
          have h2 : Complex.arg z' = Complex.arg z + k * (2 * π) := by
            refine mul_left_cancel₀ hpi (hk.trans ?_)
            rw [mul_add, mul_comm (k : ℝ), inv_mul_cancel_left₀ Real.two_pi_pos.ne']
          rw [h2]
          push_cast
          ring
        · exact absurd (boxPoint_inj.1 (h.trans (hgf j' t' ht')))
            (S.isTangleBand.disjoint i j' _ t' ht')
        · exact absurd (boxPoint_inj.1 (h.symm.trans (hgf j t ht)))
            (S.isTangleBand.disjoint i' j _ t ht)
        · obtain ⟨rfl, rfl⟩ := S.isTangleBand.injective j j' t ht t' ht'
            (boxPoint_inj.1 ((hgf j t ht).symm.trans (h.trans (hgf j' t' ht'))))
          rfl
      topX := x
      bottomX := y
      topX_strictMono := hx
      bottomX_strictMono := hy
      topX_mem := fun k => by
        have h := hends (ends.symm (.inl k))
        rw [Equiv.apply_symm_apply] at h
        have h' : boxPoint (S.endPoint (ends.symm (.inl k))) 0 = x k :=
          congrArg (fun p : Space => p 0) h
        exact h' ▸ (hend _).1
      bottomX_mem := fun k => by
        have h := hends (ends.symm (.inr k))
        rw [Equiv.apply_symm_apply] at h
        have h' : boxPoint (S.endPoint (ends.symm (.inr k))) 0 = y k :=
          congrArg (fun p : Space => p 0) h
        exact h' ▸ (hend _).1
      arc_end := fun j b => by
        rw [← endTime_eq, hgf j _ (endTime_mem b)]
        exact hends (j, b)
      circ_mem := fun i z => loop_mem_box hS i _
      arc_mem := fun j t ht => by
        rw [hgf j t (Ioo_subset_Icc_self ht)]
        exact arc_mem_boxInterior hS j ht
      circFrame := fun i z => boxVec (S.loop i ((2 * π)⁻¹ * Complex.arg z)).proj
        (S.loop i ((2 * π)⁻¹ * Complex.arg z)).2
      arcFrame := f
      circFrame_contDiff := fun i => by
        simp only [hframe]
        exact (contDiffOn_univ.1 (contDiffOn_boxVec
          (S.isTangleBand.loops.smooth i).contMDiffOn)).comp (contDiff_const.mul contDiff_id)
      arcFrame_contDiff := hf
      circFrame_ne := fun i t r => by
        simp only [hcirc, hframe, hderiv]
        rw [smul_smul]
        exact fun h => (LinearIndependent.pair_iff' ((linearIndependent_loop S i _).ne_zero 0)).1
          (linearIndependent_loop S i _) _ h.symm
      arcFrame_ne := fun j t ht r => by
        rw [hg' j t ht, hff j t ht]
        have hw := (endWeight_pos (hc j) ht).ne'
        refine fun h => (LinearIndependent.pair_iff' ((linearIndependent_arc S j ht).ne_zero 0)).1
          (linearIndependent_arc S j ht) ((endWeight (c j) t)⁻¹ * r) ?_
        rw [mul_smul]
        exact (inv_smul_eq_iff₀ hw).2 h.symm
      arcFrame_end := fun j b => by
        rw [← endTime_eq, hff j _ (endTime_mem b)]
        have h : (S.arc j (endTime b)).2 = ((0, c j b) : Plane × ℝ) := hcv j b
        show endWeight (c j) (endTime b) • boxVec _ (S.arc j (endTime b)).2 = _
        rw [h, boxVec_vertical, endWeight_endTime]
        have := (hc j b).ne'
        ext i
        fin_cases i <;> (simp; try field_simp) }, ?_, rfl, rfl, fun i t => ?_, hgf⟩
  · intro j b
    show deriv (g j) (endTime b) 2 ≠ 0
    rw [hg' j _ (endTime_mem b), derivWithin_arc S j (endTime_mem b)]
    exact boxVec_two_ne_zero _ (S.isTangleBand.transverse j b)
  · refine (hcirc i (2 * π * t)).trans ?_
    rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- The tangle over the strip made from a tangle in a box lies in the box of width and height
one. -/
theorem isInBox_overStrip {X : TangleSkeleton} (T : FramedTangle X)
    (hT : IsTransverse T.toTangle) : IsInBox (overStrip T hT) := by
  have key : ∀ p : Space, p 2 ∈ Icc 0 T.height →
      boxInv (incl (ofSpace (boxMap T.width T.height p))) 0 = p 0 / T.width ∧
      boxInv (incl (ofSpace (boxMap T.width T.height p))) 1 = p 1 := fun p hp => by
    rw [incl_ofSpace (boxMap_fst_mem T.height_pos hp)]
    refine ⟨?_, ?_⟩
    · show p 0 / T.width + 0 - 0 = _
      rw [add_zero, sub_zero]
    · show 4 * ((p 1 + p 0 / T.width) / 4 + 1 / 2 - 1 / 2) - (p 0 / T.width + 0 - 0) = _
      ring
  constructor
  · rw [image_overStrip]
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p 0 ∈ Ioo 0 T.width ∧ p 1 ∈ Ioo (-1) 1 ∧ p 2 ∈ Icc 0 T.height := by
      obtain ⟨⟨i, z⟩ | ⟨j, t, ht⟩, rfl⟩ := hp
      exacts [circ_mem_box _ i z, arc_mem_box _ j ht]
    obtain ⟨h0, h1⟩ := key p hp'.2.2
    rw [h0, h1]
    exact ⟨⟨div_pos hp'.1.1 T.width_pos, (div_lt_one T.width_pos).2 hp'.1.2⟩, hp'.2.1⟩
  · rintro ⟨j, b⟩
    change Fin X.arcs at j
    refine (key _ (arc_mem_box T.toTangle j (endTime_mem b)).2.2).2.trans ?_
    rw [arc_endTime]
    rcases X.ends (j, b) with k | k <;> rfl

/-- The agreement of `Canon.Skein.Tangle.image` with `Tangle.image`, seen from the other side: a
tangle `S` over the strip that lies in the box of width and height one has the loops and arcs of a
framed tangle `T` of this box, and the points of `S.image` are those of `T.image`. -/
theorem exists_image_eq (hS : IsInBox S) : ∃ (a b : ℕ) (ends : S.End ≃ Fin a ⊕ Fin b)
    (T : FramedTangle ⟨S.numLoops, S.numArcs, a, b, ends⟩), IsTransverse T.toTangle ∧
      (∀ i t, T.circ i (Circle.exp (2 * π * t)) = boxPoint (S.loop i t)) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, T.arc j t = boxPoint (S.arc j t)) ∧
      T.image = (fun p => boxInv (incl p)) '' S.image := by
  obtain ⟨a, b, ends, T, hT, -, -, hc, ha⟩ := exists_framedTangle hS
  refine ⟨a, b, ends, T, hT, hc, ha, ?_⟩
  ext p
  simp only [Canon.Skein.Tangle.image, Canon.Skein.Tangle.support, Tangle.image, mem_image,
    mem_union, mem_iUnion, mem_range]
  constructor
  · rintro ⟨⟨i, z⟩ | ⟨j, t, ht⟩, rfl⟩
    · refine ⟨_, ⟨_, .inl ⟨i, (2 * π)⁻¹ * Complex.arg z, rfl⟩, rfl⟩, ?_⟩
      refine (hc i _).symm.trans ?_
      rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne', Circle.exp_arg]
      rfl
    · exact ⟨_, ⟨_, .inr ⟨j, t, ht, rfl⟩, rfl⟩, (ha j t ht).symm⟩
  · rintro ⟨_, ⟨_, ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨.inl (i, _), hc i t⟩
    · exact ⟨.inr (j, ⟨t, ht⟩), ha j t ht⟩

end Converse

end Published.Links.BoxTangle
