/-
The cut surface of a reading through a frame and the surface of the diagram.
-/
import Canon.Lemmas.AlgebraicTopology.FibreIntervals
import Canon.Lemmas.Lasagna.GlTwo.Coned.StraightRays
import Canon.Lemmas.Lasagna.GlTwo.Coned.ToReading
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Degree

/-!
# The cut surface of a diagram

The map of a setup carries the surface up to a positive height, less the small cones at the places,
onto the surface of the diagram.  Its fibres are points and intervals: the heights above `0` over
the outer link, and over an inner link the radii round the place, continued along the ray of the
coordinates up to the sphere of the ball.  So it is a homotopy equivalence.

## Main definitions and results

* `ConeSetup.depth`: the position in the fibre over an inner sphere.
* `ConeSetup.nonempty_homotopyEquiv_cutSurface`, `ConeSetup.eulerCharacteristic_cutSurface`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem strictMonoOn_pushProfile {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (pushProfile δ) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun r hr => ?_
  · exact (continuous_const.add ((continuous_id.sub continuous_const).mul
      (Real.smoothTransition.continuous.comp
        ((continuous_id.sub continuous_const).div_const δ)))).continuousOn
  · rw [interior_Ici] at hr
    exact deriv_pushProfile_pos hδ hr

theorem exists_skyPoint_eq {x : S3} (hx : x ≠ Pole.pole) : ∃ y, skyPoint y = x := by
  obtain ⟨w, hw⟩ : x ∈ range Knot.stereoInv := by
    rw [Knot.range_stereoInv_eq_compl_pole]
    exact hx
  obtain ⟨y, hy⟩ := Knot.mirrorMap.surjective w
  exact ⟨y, by rw [skyPoint, hy, hw]⟩

theorem skyPoint_injective : Injective skyPoint :=
  Knot.stereoInv_injective.comp Knot.mirrorMap.injective

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace IsCollarWidth

variable {F : BallFrame P D} {w : P → ℝ} (hw : IsCollarWidth F w) {p : P} {y y' : E4}
include hw

/-- The collapse carries a point outside the open balls to one outside them. -/
theorem collapse_mem_collarDom {i : ι} (hy : (p, y) ∈ collarDom F w i)
    (h1 : 1 ≤ ‖F.coordInv i (p, y)‖) :
    (p, collapse F w (p, y)) ∈ collarDom F w i := by
  rw [hw.collapse_eq hy]
  exact hw.coord_mem (hw.norm_push_lt hy.2 fun h => by norm_num [h] at h1)

/-- The collapse is injective outside the open balls. -/
theorem collapse_injective_outside
    (hy : ∀ i, (p, y) ∈ collarDom F w i → 1 ≤ ‖F.coordInv i (p, y)‖)
    (hy' : ∀ i, (p, y') ∈ collarDom F w i → 1 ≤ ‖F.coordInv i (p, y')‖)
    (e : collapse F w (p, y) = collapse F w (p, y')) : y = y' := by
  have hout : ∀ z, (¬∃ i, (p, z) ∈ collarDom F w i) → collapse F w (p, z) = z := fun z hz =>
    dif_neg hz
  by_cases h : ∃ i, (p, y) ∈ collarDom F w i <;> by_cases h' : ∃ j, (p, y') ∈ collarDom F w j
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    obtain rfl : i = j := hw.eq_of_mem (hw.collapse_mem_collarDom hi (hy i hi))
      (e ▸ hw.collapse_mem_collarDom hj (hy' j hj))
    set q := F.coordInv i (p, y)
    set q' := F.coordInv i (p, y')
    have hq : q ≠ 0 := fun h => by have := hy i hi; norm_num [q, h] at this
    have hq' : q' ≠ 0 := fun h => by have := hy' i hj; norm_num [q', h] at this
    rw [hw.collapse_eq hi, hw.collapse_eq hj] at e
    have e' : radialPush w (p, q) = radialPush w (p, q') := by
      have h1 := congrArg (fun z => F.coordInv i (p, z)) e
      simpa [F.coordInv_coord i (hw.mem i p _ (hw.norm_push_lt hi.2 hq).le).1,
        F.coordInv_coord i (hw.mem i p _ (hw.norm_push_lt hj.2 hq').le).1, q, q'] using h1
    have hn : ‖q‖ = ‖q'‖ := by
      refine (strictMonoOn_pushProfile (hw.pos p)).injOn (hy i hi) (hy' i hj) ?_
      rw [← norm_radialPush (hw.pos p) hq, ← norm_radialPush (hw.pos p) hq', e']
    have hqq : q = q' := by
      simp only [radialPush, hn] at e'
      refine (smul_right_injective E4 ?_) e'
      exact mul_ne_zero (zero_lt_one.trans_le (one_le_pushProfile (hw.pos p) _)).ne'
        (inv_ne_zero (norm_ne_zero_iff.2 hq'))
    rw [← F.coord_coordInv i hi.1, ← F.coord_coordInv i hj.1]
    exact congrArg (fun z => F.coord i (p, z)) hqq
  · obtain ⟨i, hi⟩ := h
    rw [hout y' h'] at e
    exact absurd ⟨i, e ▸ hw.collapse_mem_collarDom hi (hy i hi)⟩ h'
  · obtain ⟨j, hj⟩ := h'
    rw [hout y h] at e
    exact absurd ⟨j, e ▸ hw.collapse_mem_collarDom hj (hy' j hj)⟩ h
  · rwa [hout y h, hout y' h'] at e

/-- Every point of the region in the open ball is the collapse of a point outside the open
balls. -/
theorem exists_collapse_eq (hy : y ∈ diagramRegion D) (h1 : ‖y‖ < 1) :
    ∃ x, ‖x‖ < 1 ∧ (∀ i, (p, x) ∈ collarDom F w i → 1 ≤ ‖F.coordInv i (p, x)‖) ∧
      collapse F w (p, x) = y := by
  by_cases h : ∃ i, (p, y) ∈ collarDom F w i
  · obtain ⟨i, hi⟩ := h
    set q := F.coordInv i (p, y)
    have hw0 := hw.pos p
    have hq1 : 1 ≤ ‖q‖ := not_lt.1 fun hlt => hy.2 <| by
      obtain ⟨b, hb, e⟩ := (F.image_ball' i p).subset
        ⟨q, mem_closedBall_zero_iff.2 hlt.le, F.coord_coordInv i hi.1⟩
      refine mem_iUnion.2 ⟨i, b, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hb).lt_of_ne ?_),
        e⟩
      intro hb1
      set u := (F.sphereCoord i p).symm ⟨b, mem_sphere_zero_iff_norm.2 hb1⟩
      have hu := mem_sphere_zero_iff_norm.1 u.2
      have hcu : F.coord i (p, (u : E4)) = y := by
        refine (F.chart_sphere' i p u).trans ?_
        simp [u, Ball.sphereMap, e]
      have h2 : q = (u : E4) :=
        (congrArg (fun z => F.coordInv i (p, z)) hcu.symm).trans
          (F.coordInv_coord i (F.mem_source' i p _ hu.le))
      rw [h2, hu] at hlt
      exact lt_irrefl _ hlt
    have hcont : ContinuousOn (pushProfile (w p)) (Icc 1 (1 + 2 * w p)) :=
      (continuous_const.add ((continuous_id.sub continuous_const).mul
        (Real.smoothTransition.continuous.comp
          ((continuous_id.sub continuous_const).div_const _)))).continuousOn
    obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc (by linarith) hcont
      (show ‖q‖ ∈ Icc _ _ from ⟨by rwa [pushProfile_of_le_one hw0 le_rfl],
        by rw [pushProfile_of_le hw0 (by linarith)]; exact hi.2.le⟩)
    have hr2 : r < 1 + 2 * w p := hr.2.lt_of_ne fun h => by
      rw [h, pushProfile_of_le hw0 (by linarith)] at hrq
      exact absurd hi.2 (by rw [show ‖F.coordInv i (p, y)‖ = ‖q‖ from rfl, ← hrq]; simp)
    have hn : ‖(r / ‖q‖) • q‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hr.1]) (norm_nonneg _)),
        div_mul_cancel₀ _ (by linarith)]
    have hx := hw.coord_mem (i := i) (p := p) (q := (r / ‖q‖) • q) (by rwa [hn])
    have hs := (hw.mem i p _ (hn.trans_le hr.2)).1
    refine ⟨F.coord i (p, (r / ‖q‖) • q), (hw.mem i p _ (hn.trans_le hr.2)).2,
      fun j hj => ?_, ?_⟩
    · obtain rfl := hw.eq_of_mem hx hj
      rw [F.coordInv_coord i hs, hn]
      exact hr.1
    · rw [hw.collapse_eq hx, F.coordInv_coord i hs, radialPush]
      simp only [hn, hrq, smul_smul]
      rw [show ‖q‖ * r⁻¹ * (r / ‖q‖) = 1 by
        field_simp [show r ≠ 0 by linarith [hr.1], show ‖q‖ ≠ 0 by linarith], one_smul]
      exact F.coord_coordInv i hi.1
  · exact ⟨y, h1, fun i hi => absurd ⟨i, hi⟩ h, dif_neg h⟩

end IsCollarWidth

namespace ConeSetup

variable {F : BallFrame P D} {Tw : ι → Twist P} (X : ConeSetup F Tw) {p : P} {i j : ι}
  {z : R3 × ℝ}

/-- The point is seen inside a ball. -/
def IsInner (i : ι) (q : P × (R3 × ℝ)) : Prop :=
  (q.1, F.view.toFun q) ∈ collarDom F X.width i ∧ ‖F.coordInv i (q.1, F.view.toFun q)‖ < 1

open Classical in
/-- The position in the fibre over an inner sphere: from `-2` at the place to `-1` at the rim of the
straightened part and to `0` on the sphere. -/
def depth (k : E4 → ℝ) (i : ι) (q : P × (R3 × ℝ)) : ℝ :=
  if X.IsNear i q then ‖offset F i q‖ / X.radius i q.1 - 2
  else if X.IsInner i q then
    (‖F.coordInv i (q.1, F.view.toFun q)‖ -
      k (‖F.coordInv i (q.1, F.view.toFun q)‖⁻¹ • F.coordInv i (q.1, F.view.toFun q))) /
      (1 - k (‖F.coordInv i (q.1, F.view.toFun q)‖⁻¹ • F.coordInv i (q.1, F.view.toFun q))) - 1
  else 0

theorem view_of_le {q : P × (R3 × ℝ)} (h : ‖offset F i q‖ ≤ X.radius i q.1) :
    (q.1, F.view.toFun q) ∈ collarDom F X.width i ∧
      ‖F.coordInv i (q.1, F.view.toFun q)‖ < 1 / 4 ∧
      F.coordInv i (q.1, F.view.toFun q) = F.chartMap i (q.1, offset F i q) := by
  have e : F.seen i (q.1, offset F i q) = (q.1, F.view.toFun q) := by
    rw [BallFrame.seen, place_add_offset]
  have h1 := ((X.isRadius' i).mem q.1 (offset F i q) h).1
  have h2 := ((X.isRadius' i).small q.1 (offset F i q) h).1
  rw [e] at h1
  rw [BallFrame.chartMap, e] at h2 ⊢
  exact ⟨⟨h1, by linarith [X.isWidth'.pos q.1]⟩, h2, rfl⟩

theorem isInner_of_le {q : P × (R3 × ℝ)} (h : ‖offset F i q‖ ≤ X.radius i q.1) : X.IsInner i q :=
  ⟨(X.view_of_le h).1, by linarith [(X.view_of_le h).2.1]⟩

theorem eq_of_isInner {q : P × (R3 × ℝ)} (h : X.IsInner i q) (h' : X.IsInner j q) : i = j :=
  X.isWidth'.eq_of_mem h.1 h'.1

theorem snd_neg_of_mem (h : (p, F.view.toFun (p, z)) ∈ collarDom F X.width i) : z.2 < 0 := by
  have h' := IsCollarWidth.norm_lt X.isWidth' h
  exact (F.view.norm_lt_one_iff p z).1 h'

theorem snd_neg_of_isInner (h : X.IsInner i (p, z)) : z.2 < 0 := X.snd_neg_of_mem h.1

theorem coordInv_ne_zero_of_isInner (h : X.IsInner i (p, z)) (hz : z ≠ F.place i p) :
    F.coordInv i (p, F.view.toFun (p, z)) ≠ 0 :=
  IsCollarWidth.coordInv_ne_zero h.1 fun e => hz (by
    rw [BallFrame.place, ← e]
    exact (F.view.place_apply' p z (X.snd_neg_of_isInner h)).symm)

/-- Inside a ball, out of the straightened part, the map is the direction of the view. -/
theorem coneMap_of_inner (hc : (p, F.view.toFun (p, z)) ∈ collarDom F X.width i)
    (h1 : ‖F.coordInv i (p, F.view.toFun (p, z))‖ ≤ 1) (hn : ¬X.IsNear i (p, z)) :
    X.coneMap (p, z) = F.coord i (p, ‖F.coordInv i (p, F.view.toFun (p, z))‖⁻¹ •
      F.coordInv i (p, F.view.toFun (p, z))) := by
  have hfar : ∀ j, ¬X.IsNear j (p, z) := fun j hj => by
    obtain rfl : i = j := X.isWidth'.eq_of_mem hc (X.view_of_near hj).1
    exact hn hj
  rw [X.coneMap_of_far hfar, X.isWidth'.collapse_eq hc, radialPush_of_le (X.isWidth'.pos p) h1]

/-- Below `0` the map stays in the open ball. -/
theorem norm_coneMap_lt (hz : IsOff F (p, z)) (ht : z.2 < 0) : ‖X.coneMap (p, z)‖ < 1 := by
  by_cases h : ∃ i, X.IsNear i (p, z)
  · obtain ⟨i, hi⟩ := h
    rw [X.coneMap_of_near hi]
    refine (X.isWidth'.mem i p _ ?_).2
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (X.straightMap_ne_zero hi (hz i)))]
    linarith [X.isWidth'.pos p]
  rw [X.coneMap_of_far (not_exists.1 h)]
  by_cases h' : ∃ i, (p, F.view.toFun (p, z)) ∈ collarDom F X.width i
  · obtain ⟨i, hi⟩ := h'
    rw [X.isWidth'.collapse_eq hi]
    refine (X.isWidth'.mem i p _ (X.isWidth'.norm_push_lt hi.2 (IsCollarWidth.coordInv_ne_zero hi
      fun e => hz i ?_)).le).2
    rw [BallFrame.place, ← e]
    exact (F.view.place_apply' p z ht).symm
  · rw [collapse, dif_neg h']
    exact F.view.norm_lt' p z ht

/-- Out of the straightened part the coordinates are outside its image. -/
theorem notMem_image_of_not_isNear (h : X.IsInner i (p, z)) (hn : ¬X.IsNear i (p, z)) :
    F.coordInv i (p, F.view.toFun (p, z)) ∉
      (fun v => F.chartMap i (p, v)) '' ball 0 (X.radius i p) := by
  rintro ⟨v, hv, e⟩
  rw [mem_ball_zero_iff] at hv
  set z₀ : R3 × ℝ := F.place i p + spaceTime v
  have ho : offset F i (p, z₀) = v := by simp [offset, z₀]
  obtain ⟨hc, -, he⟩ := X.view_of_le (i := i) (q := (p, z₀)) (by rw [ho]; exact hv.le)
  rw [ho] at he
  have hview : F.view.toFun (p, z₀) = F.view.toFun (p, z) := by
    rw [← F.coord_coordInv i hc.1, ← F.coord_coordInv i h.1.1, he, ← e]
  refine hn ?_
  have ht₀ : z₀.2 < 0 := X.snd_neg_of_mem hc
  have hz : z₀ = z := by
    rw [← F.view.place_apply' p z₀ ht₀, hview,
      F.view.place_apply' p z (X.snd_neg_of_isInner h)]
  show ‖offset F i (p, z)‖ < X.radius i p
  rwa [← hz, ho]

/-- Inside a ball the map takes its value on the sphere of the ball. -/
theorem exists_coneMap_eq (h : X.IsInner i (p, z)) (hz : IsOff F (p, z)) :
    ∃ d : E4, ‖d‖ = 1 ∧ X.coneMap (p, z) = F.coord i (p, d) := by
  by_cases hn : X.IsNear i (p, z)
  · refine ⟨_, ?_, X.coneMap_of_near hn⟩
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (X.straightMap_ne_zero hn (hz i)))]
  · refine ⟨_, ?_, X.coneMap_of_inner h.1 h.2.le hn⟩
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (X.coordInv_ne_zero_of_isInner h (hz i)))]

theorem coord_injOn (p : P) (i : ι) : InjOn (fun d => F.coord i (p, d)) (closedBall 0 1) :=
  fun d hd d' hd' e => by
    have h := congrArg (fun y => F.coordInv i (p, y)) e
    simpa [F.coordInv_coord i (F.mem_source' i p _ (mem_closedBall_zero_iff.1 hd)),
      F.coordInv_coord i (F.mem_source' i p _ (mem_closedBall_zero_iff.1 hd'))] using h

variable {k : E4 → ℝ}

/-- The rim of the straightened part, as a function of the direction. -/
def IsRim (k : E4 → ℝ) (i : ι) (p : P) : Prop :=
  ContinuousOn k (sphere 0 1) ∧
    (∀ d, ‖d‖ = 1 → 0 < k d ∧ k d < 1 / 4 ∧
      ∀ c, 0 ≤ c → (c • d ∈ (fun v => F.chartMap i (p, v)) '' ball 0 (X.radius i p) ↔ c < k d)) ∧
    ∀ v, ‖v‖ = X.radius i p →
      k (‖F.chartMap i (p, v)‖⁻¹ • F.chartMap i (p, v)) = ‖F.chartMap i (p, v)‖

theorem exists_isRim (i : ι) (p : P) : ∃ k, X.IsRim k i p :=
  (X.isRadius' i).exists_continuous_rim (F.isOpen_chartDom i) (F.contDiffOn_chartMap i)
    (F.chartMap_zero i) p

theorem depth_of_near (k : E4 → ℝ) (h : X.IsNear i (p, z)) :
    X.depth k i (p, z) = ‖offset F i (p, z)‖ / X.radius i p - 2 ∧ X.depth k i (p, z) < -1 := by
  rw [depth, if_pos h]
  refine ⟨rfl, ?_⟩
  have := (div_lt_one ((X.isRadius' i).pos p)).2 h
  linarith

/-- In the outer part of a ball the depth is between `-1` and `0`. -/
theorem depth_of_inner (hk : X.IsRim k i p) (h : X.IsInner i (p, z)) (hn : ¬X.IsNear i (p, z))
    (hz : z ≠ F.place i p) :
    ‖F.coordInv i (p, F.view.toFun (p, z))‖ =
      k (‖F.coordInv i (p, F.view.toFun (p, z))‖⁻¹ • F.coordInv i (p, F.view.toFun (p, z))) +
        (X.depth k i (p, z) + 1) * (1 -
          k (‖F.coordInv i (p, F.view.toFun (p, z))‖⁻¹ • F.coordInv i (p, F.view.toFun (p, z)))) ∧
      -1 ≤ X.depth k i (p, z) ∧ X.depth k i (p, z) < 0 := by
  have hu0 := X.coordInv_ne_zero_of_isInner h hz
  have hmem := X.notMem_image_of_not_isNear h hn
  rw [depth, if_neg hn, if_pos h]
  show ‖F.coordInv i (p, F.view.toFun (p, z))‖ = _ ∧ _
  set u := F.coordInv i (p, F.view.toFun (p, z))
  have hu1 : ‖u‖ < 1 := h.2
  obtain ⟨-, hk4, hiff⟩ := hk.2.1 (‖u‖⁻¹ • u)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)])
  have hge : k (‖u‖⁻¹ • u) ≤ ‖u‖ := not_lt.1 fun hlt =>
    hmem (by simpa [smul_inv_smul₀ (norm_ne_zero_iff.2 hu0)] using (hiff _ (norm_nonneg u)).2 hlt)
  have h1 : 0 < 1 - k (‖u‖⁻¹ • u) := by linarith
  refine ⟨by rw [sub_add_cancel, div_mul_cancel₀ _ h1.ne']; ring,
    by linarith [div_nonneg (sub_nonneg.2 hge) h1.le], ?_⟩
  rw [sub_neg, div_lt_one h1]
  linarith

theorem depth_of_not_isInner (k : E4 → ℝ) (h : ¬X.IsInner i (p, z)) : X.depth k i (p, z) = 0 := by
  rw [depth, if_neg (show ¬X.IsNear i (p, z) from fun hn => h (X.isInner_of_le (le_of_lt hn))),
    if_neg h]

/-- The depth is continuous off the place. -/
theorem continuousOn_depth (hk : X.IsRim k i p) {C : Set (R3 × ℝ)} (hC : IsCompact C)
    (hne : ∀ z ∈ C, z ≠ F.place i p) : ContinuousOn (fun z => X.depth k i (p, z)) C := by
  have hview : Continuous fun z : R3 × ℝ => F.view.toFun (p, z) :=
    F.view.contDiff'.continuous.comp (Continuous.prodMk_right p)
  have hoff : Continuous fun z : R3 × ℝ => ‖offset F i (p, z)‖ :=
    ((contDiff_offset i).continuous.comp (Continuous.prodMk_right p)).norm
  set Img := (fun q => F.coord i (p, q)) '' closedBall 0 1
  have hImg : IsClosed Img := ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn fun q hq =>
    (F.hasFDerivAt_coord i (F.mem_source' i p q
      (mem_closedBall_zero_iff.1 hq))).continuousAt.continuousWithinAt).isClosed
  set N := C ∩ {z | ‖offset F i (p, z)‖ ≤ X.radius i p}
  set B := C ∩ {z | F.view.toFun (p, z) ∈ Img ∧ X.radius i p ≤ ‖offset F i (p, z)‖}
  set R := C ∩ {z | ¬X.IsInner i (p, z)}
  have hRo : IsOpen {z : R3 × ℝ | X.IsInner i (p, z)} := by
    have h : IsOpen ({x | x ∈ collarDom F X.width i} ∩ (fun x => ‖F.coordInv i x‖) ⁻¹' Iio 1) :=
      ContinuousOn.isOpen_inter_preimage (fun x hx =>
        (F.contDiffAt_coordInv i hx.1).continuousAt.norm.continuousWithinAt)
        (X.isWidth'.isOpen_collarDom i) isOpen_Iio
    exact h.preimage ((Continuous.prodMk_right p).comp hview)
  have hcov : C = (N ∪ B) ∪ R := by
    refine Subset.antisymm (fun z hz => ?_)
      (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
    by_cases h : X.IsInner i (p, z)
    · rcases le_total ‖offset F i (p, z)‖ (X.radius i p) with h' | h'
      · exact Or.inl (Or.inl ⟨hz, h'⟩)
      · exact Or.inl (Or.inr ⟨hz, ⟨_, mem_closedBall_zero_iff.2 h.2.le,
          F.coord_coordInv i h.1.1⟩, h'⟩)
    · exact Or.inr ⟨hz, h⟩
  have hB : ∀ z ∈ B, (p, F.view.toFun (p, z)) ∈ collarDom F X.width i ∧
      ‖F.coordInv i (p, F.view.toFun (p, z))‖ ≤ 1 ∧
      F.coordInv i (p, F.view.toFun (p, z)) ≠ 0 := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.2.1
    rw [mem_closedBall_zero_iff] at hq
    have hc := X.isWidth'.coord_mem (i := i) (p := p) (q := q) (by linarith [X.isWidth'.pos p])
    rw [show F.coord i (p, q) = F.view.toFun (p, z) from e] at hc
    have hu : F.coordInv i (p, F.view.toFun (p, z)) = q := by
      rw [← show F.coord i (p, q) = F.view.toFun (p, z) from e,
        F.coordInv_coord i (F.mem_source' i p q hq)]
    refine ⟨hc, hu ▸ hq, IsCollarWidth.coordInv_ne_zero hc fun em => hne z hz.1 ?_⟩
    rw [BallFrame.place, ← em]
    exact (F.view.place_apply' p z (X.snd_neg_of_mem hc)).symm
  have hNc : IsClosed N := hC.isClosed.inter (isClosed_le hoff continuous_const)
  have hBc : IsClosed B :=
    hC.isClosed.inter ((hImg.preimage hview).inter (isClosed_le continuous_const hoff))
  rw [hcov]
  refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hNc hBc) ?_
    (hNc.union hBc) (hC.isClosed.inter hRo.isClosed_compl)
  · refine ((hoff.div_const (X.radius i p)).sub
      (continuous_const (y := (2 : ℝ)))).continuousOn.congr fun z hz => ?_
    rcases (show ‖offset F i (p, z)‖ ≤ X.radius i p from hz.2).lt_or_eq with h | h
    · exact (X.depth_of_near k h).1
    · have hn : ¬X.IsNear i (p, z) := fun hn => absurd h (ne_of_lt hn)
      obtain ⟨-, -, he⟩ := X.view_of_le (q := (p, z)) h.le
      show X.depth k i (p, z) = _
      rw [depth, if_neg hn, if_pos (X.isInner_of_le h.le)]
      show _ = ‖offset F i (p, z)‖ / X.radius i p - 2
      rw [he, hk.2.2 _ h, sub_self, zero_div, h, div_self ((X.isRadius' i).pos p).ne']
      ring
  · have hu : ContinuousOn (fun z => F.coordInv i (p, F.view.toFun (p, z))) B := fun z hz =>
      ((F.contDiffAt_coordInv i (hB z hz).1.1).continuousAt.comp
        (f := fun z : R3 × ℝ => (p, F.view.toFun (p, z)))
          ((Continuous.prodMk_right p).comp hview).continuousAt).continuousWithinAt
    have hd : ContinuousOn (fun z => k (‖F.coordInv i (p, F.view.toFun (p, z))‖⁻¹ •
        F.coordInv i (p, F.view.toFun (p, z)))) B :=
      hk.1.comp ((hu.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hB z hz).2.2).smul hu)
        fun z hz => mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hB z hz).2.2)])
    have hpos : ∀ z ∈ B, 0 < 1 - k (‖F.coordInv i (p, F.view.toFun (p, z))‖⁻¹ •
        F.coordInv i (p, F.view.toFun (p, z))) := fun z hz => by
      linarith [(hk.2.1 (‖F.coordInv i (p, F.view.toFun (p, z))‖⁻¹ •
        F.coordInv i (p, F.view.toFun (p, z))) (by
          rw [norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (hB z hz).2.2)])).2.1]
    refine (((hu.norm.sub hd).div (continuousOn_const.sub hd) fun z hz =>
      (hpos z hz).ne').sub (continuousOn_const (c := (1 : ℝ)))).congr fun z hz => ?_
    have hn : ¬X.IsNear i (p, z) := not_lt.2 hz.2.2
    show X.depth k i (p, z) = _
    rw [depth, if_neg hn]
    split_ifs with hin
    · rfl
    · have h1 := (hB z hz).2.1.eq_or_lt.resolve_right fun h => hin ⟨(hB z hz).1, h⟩
      show (0 : ℝ) = (‖F.coordInv i (p, F.view.toFun (p, z))‖ - _) / _ - _
      simp only [Pi.sub_apply]
      rw [h1, div_self]
      · ring
      · simpa [h1] using (hpos z hz).ne'
  · exact continuousOn_const.congr fun z hz => X.depth_of_not_isInner k hz.2

variable (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
  (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier) {a : ι → ℝ} {τ : ℝ}

theorem mem_cutSurface_iff :
    z ∈ (X.toReading hfit hpole).toConed.cutSurface p a τ ↔
      IsOff F (p, z) ∧ X.coneMap (p, z) ∈ D.surface.carrier ∧ z.2 ≤ τ ∧
        ∀ i, ¬(dist z (F.place i p) < X.ballRadius p ∧ z.2 < a i) := by
  refine ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- The cut surface is compact. -/
theorem isCompact_cutSurface (ha : ∀ i, (F.place i p).2 < a i) :
    IsCompact ((X.toReading hfit hpole).toConed.cutSurface p a τ) := by
  set Ψ := X.toReading hfit hpole
  have hcl : IsClosed (Ψ.toConed.cutSurface p a τ) := by
    have h1 := Ψ.isClosed'.preimage (Continuous.prodMk_right p)
    have h2 : IsClosed {z : R3 × ℝ | ∀ i, X.ballRadius p ≤ dist z (F.place i p) ∨ a i ≤ z.2} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (continuous_id.dist continuous_const)).union
          (isClosed_le continuous_const continuous_snd)
    convert (h1.inter (isClosed_le continuous_snd continuous_const (f := fun z : R3 × ℝ => z.2)
      (g := fun _ => τ))).inter h2 using 1
    ext z
    constructor
    · rintro ⟨hz, ht, hcut⟩
      exact ⟨⟨Or.inl hz, ht⟩, fun i => (not_and_or.1 (hcut i)).imp not_lt.1 not_lt.1⟩
    · rintro ⟨⟨hz | ⟨i, hi⟩, ht⟩, hcut⟩
      · exact ⟨hz, ht, fun i h => (hcut i).elim (not_le.2 h.1) (not_le.2 h.2)⟩
      · have hi' : z = F.place i p := hi
        rcases hcut i with h | h
        · rw [hi', dist_self] at h
          exact absurd h (not_le.2 (X.ballRadius_spec p).1)
        · rw [hi'] at h
          exact absurd h (not_le.2 (ha i))
  obtain ⟨U, hU, ⟨t₀, ht₀⟩, hR⟩ := Ψ.bounded' p
  obtain ⟨R, hR⟩ := hR τ
  refine IsCompact.of_isClosed_subset
    ((isCompact_closedBall (0 : R3) R).prod (isCompact_Icc (a := t₀) (b := τ))) hcl ?_
  rintro ⟨x, t⟩ ⟨hz, ht, -⟩
  exact ⟨mem_closedBall_zero_iff.2 (hR p (mem_of_mem_nhds hU) t ht x hz.1 hz.2),
    le_of_lt (not_le.1 fun hle => ht₀ p (mem_of_mem_nhds hU) t hle x hz.1 hz.2), ht⟩

/-- At nonnegative heights nothing is cut. -/
theorem mem_cutSurface_of_nonneg (hz : 0 ≤ z.2) (hzτ : z.2 ≤ τ)
    (hS : (F.view.output p (skyPoint z.1) : E4) ∈ D.surface.carrier) :
    z ∈ (X.toReading hfit hpole).toConed.cutSurface p a τ := by
  obtain ⟨hoff, hG⟩ := X.coneMap_of_nonneg (q := (p, z)) hz
  refine (X.mem_cutSurface_iff hfit hpole).2 ⟨hoff, hG ▸ hS, hzτ, fun i h => ?_⟩
  have h' : 2 * ‖offset F i (p, z)‖ ≤ X.radius i p := X.two_mul_offset_le (q := (p, z)) h.1
  exact not_lt.2 hz (X.snd_neg_of_isInner (X.isInner_of_le (i := i) (q := (p, z))
    (show ‖offset F i (p, z)‖ ≤ X.radius i p by linarith [norm_nonneg (offset F i (p, z))])))

/-- Every point of the surface of the diagram is the value at a point outside all balls, up to
height `0`. -/
theorem exists_cutSurface_eq (hτ : 0 ≤ τ) {y : E4} (hy : y ∈ D.surface.carrier) :
    ∃ z ∈ (X.toReading hfit hpole).toConed.cutSurface p a τ,
      z.2 ≤ 0 ∧ (∀ i, ¬X.IsInner i (p, z)) ∧ X.coneMap (p, z) = y := by
  rcases (mem_closedBall_zero_iff.1 (D.carrier_subset' hy)).eq_or_lt with h1 | h1
  · set x := (F.view.output p).symm ⟨y, mem_sphere_zero_iff_norm.2 h1⟩
    have hox : F.view.output p x = ⟨y, mem_sphere_zero_iff_norm.2 h1⟩ :=
      (F.view.output p).apply_symm_apply _
    obtain ⟨v, hv⟩ := exists_skyPoint_eq (x := x) fun e => hpole p (by
      rw [← e, hox]
      exact (coe_mem_carrier_iff D _).1 hy)
    have hG : (F.view.output p (skyPoint v) : E4) = y := by rw [hv, hox]
    exact ⟨(v, 0), X.mem_cutSurface_of_nonneg hfit hpole le_rfl hτ (hG.symm ▸ hy), le_rfl,
      fun i h => lt_irrefl (0 : ℝ) (X.snd_neg_of_isInner h),
      ((X.coneMap_of_nonneg (q := (p, (v, (0 : ℝ)))) le_rfl).2).trans hG⟩
  · obtain ⟨x, hx1, hxout, hxe⟩ :=
      X.isWidth'.exists_collapse_eq (p := p) (carrier_subset_diagramRegion D hy) h1
    obtain ⟨hneg, hview⟩ := F.view.place_spec' p x hx1
    set z := F.view.place (p, x)
    have hout : ∀ i, ¬X.IsInner i (p, z) := fun i hi => by
      have h := hxout i (hview ▸ hi.1)
      rw [← hview] at h
      exact not_lt.2 h hi.2
    have hfar : ∀ i, ¬X.IsNear i (p, z) := fun i hi => hout i (X.isInner_of_le (le_of_lt hi))
    have hoff : IsOff F (p, z) := fun i e => hfar i (by
      show ‖offset F i (p, z)‖ < X.radius i p
      simp only [offset, show z = F.place i p from e, sub_self, map_zero, norm_zero]
      exact (X.isRadius' i).pos p)
    have hG : X.coneMap (p, z) = y := by rw [X.coneMap_of_far hfar, hview, hxe]
    exact ⟨z, (X.mem_cutSurface_iff hfit hpole).2 ⟨hoff, hG.symm ▸ hy, hneg.le.trans hτ,
      fun i h => hfar i (X.isNear_of_dist_lt (q := (p, z)) h.1)⟩, hneg.le, hout, hG⟩

/-- Outside the balls and up to height `0` the map is injective. -/
theorem eq_of_coneMap_eq {z z' : R3 × ℝ} (hz : IsOff F (p, z)) (hz' : IsOff F (p, z'))
    (ht : z.2 ≤ 0) (ht' : z'.2 ≤ 0) (h : ∀ i, ¬X.IsInner i (p, z))
    (h' : ∀ i, ¬X.IsInner i (p, z')) (e : X.coneMap (p, z) = X.coneMap (p, z')) : z = z' := by
  have hone : ∀ {w : R3 × ℝ}, 0 ≤ w.2 → ‖X.coneMap (p, w)‖ = 1 := fun {w} hw => by
    rw [(X.coneMap_of_nonneg (q := (p, w)) hw).2]
    exact mem_sphere_zero_iff_norm.1 (F.view.output p (skyPoint w.1)).2
  rcases ht.eq_or_lt with h0 | h0 <;> rcases ht'.eq_or_lt with h0' | h0'
  · rw [(X.coneMap_of_nonneg (q := (p, z)) h0.ge).2,
      (X.coneMap_of_nonneg (q := (p, z')) h0'.ge).2] at e
    exact Prod.ext (skyPoint_injective ((F.view.output p).injective (Subtype.ext e)))
      (h0.trans h0'.symm)
  · exact absurd ((congrArg norm e).symm.trans (hone h0.ge)) (X.norm_coneMap_lt hz' h0').ne
  · exact absurd ((congrArg norm e).trans (hone h0'.ge)) (X.norm_coneMap_lt hz h0).ne
  · have hout : ∀ {w : R3 × ℝ}, (∀ i, ¬X.IsInner i (p, w)) →
        X.coneMap (p, w) = collapse F X.width (p, F.view.toFun (p, w)) ∧
        ∀ i, (p, F.view.toFun (p, w)) ∈ collarDom F X.width i →
          1 ≤ ‖F.coordInv i (p, F.view.toFun (p, w))‖ := fun {w} hw =>
      ⟨X.coneMap_of_far fun i hi => hw i (X.isInner_of_le (le_of_lt hi)),
        fun i hi => not_lt.1 fun hlt => hw i ⟨hi, hlt⟩⟩
    rw [(hout h).1, (hout h').1] at e
    rw [← F.view.place_apply' p z h0,
      X.isWidth'.collapse_injective_outside (hout h).2 (hout h').2 e,
      F.view.place_apply' p z' h0']

/-- The straightened part of a fibre over an inner sphere has one point at each radius. -/
theorem eq_of_coneMap_eq_near {z z' : R3 × ℝ} (hz : IsOff F (p, z)) (hz' : IsOff F (p, z'))
    (h : X.IsNear i (p, z)) (h' : X.IsNear i (p, z'))
    (hr : ‖offset F i (p, z)‖ = ‖offset F i (p, z')‖)
    (e : X.coneMap (p, z) = X.coneMap (p, z')) : z = z' := by
  have hd : ∀ {w : R3 × ℝ}, X.IsNear i (p, w) → IsOff F (p, w) →
      ‖X.straightMap i (p, w)‖⁻¹ • X.straightMap i (p, w) ∈ sphere (0 : E4) 1 :=
    fun {w} hw hw' => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (X.straightMap_ne_zero hw (hw' i)))]
  rw [X.coneMap_of_near h, X.coneMap_of_near h'] at e
  have e' := coord_injOn p i (sphere_subset_closedBall (hd h hz))
    (sphere_subset_closedBall (hd h' hz')) e
  obtain ⟨v, -, huniq⟩ := (X.isRadius' i).existsUnique_straight (F.isOpen_chartDom i)
    (F.contDiffOn_chartMap i) (F.chartMap_zero i) (p := p)
    (norm_pos_iff.2 (offset_ne_zero (hz i))) (le_of_lt h)
    (mem_sphere_zero_iff_norm.1 (hd h hz))
  have h1 := huniq (spin (Tw i) (X.radius i) (p, offset F i (p, z))) ⟨norm_spin _ _ _, rfl⟩
  have h2 := huniq (spin (Tw i) (X.radius i) (p, offset F i (p, z')))
    ⟨(norm_spin _ _ _).trans hr.symm, e'.symm⟩
  have h3 : offset F i (p, z) = offset F i (p, z') :=
    (bijective_sphereWise (spinStage (Tw i) (X.radius i) p)).1 (h1.trans h2.symm)
  have h4 := congrArg (fun v => F.place i p + spaceTime v) h3
  exact ((place_add_offset (F := F) i (p, z)).symm.trans h4).trans (place_add_offset i (p, z'))

include hfit in
/-- A point of a fibre that is farther from the place is no lower. -/
theorem exists_straight_point (hzC : z ∈ (X.toReading hfit hpole).toConed.cutSurface p a τ)
    (hτ : 0 ≤ τ) (hn : X.IsNear i (p, z)) {r : ℝ} (hr : ‖offset F i (p, z)‖ ≤ r)
    (hr' : r < X.radius i p) :
    ∃ z' ∈ (X.toReading hfit hpole).toConed.cutSurface p a τ, X.IsNear i (p, z') ∧
      ‖offset F i (p, z')‖ = r ∧ X.coneMap (p, z') = X.coneMap (p, z) := by
  obtain ⟨hoff, hS, -, hcut⟩ := (X.mem_cutSurface_iff hfit hpole).1 hzC
  have hz0 := offset_ne_zero (q := (p, z)) (hoff i)
  have hr0 : 0 < r := (norm_pos_iff.2 hz0).trans_le hr
  obtain ⟨v, ⟨hv, hvd⟩, -⟩ := (X.isRadius' i).existsUnique_straight (F.isOpen_chartDom i)
    (F.contDiffOn_chartMap i) (F.chartMap_zero i) (p := p) hr0 hr'.le
    (d := ‖X.straightMap i (p, z)‖⁻¹ • X.straightMap i (p, z))
    (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (X.straightMap_ne_zero hn (hoff i)))])
  set v₀ := sphereWise (fun s => (spinStage (Tw i) (X.radius i) p s).symm) v
  set z' := F.place i p + spaceTime v₀
  have ho : offset F i (p, z') = v₀ := by simp [offset, z']
  have hv₀ : ‖v₀‖ = r := (norm_sphereWise _ _).trans hv
  have hnear : X.IsNear i (p, z') := by
    show ‖offset F i (p, z')‖ < X.radius i p
    rw [ho, hv₀]
    exact hr'
  have hspin : spin (Tw i) (X.radius i) (p, offset F i (p, z')) = v := by
    rw [ho]
    exact sphereWise_apply_symm (spinStage (Tw i) (X.radius i) p) v
  have hG : X.coneMap (p, z') = X.coneMap (p, z) := by
    rw [X.coneMap_of_near hnear, X.coneMap_of_near hn, ← hvd]
    simp only [straightMap, hspin]
  have hne : z' ≠ F.place i p := fun e => by
    have h : ‖offset F i (p, z')‖ = r := by rw [ho, hv₀]
    simp only [offset, e, sub_self, map_zero, norm_zero] at h
    exact hr0.ne h
  have hoff' : IsOff F (p, z') := fun j e => by
    rcases eq_or_ne j i with rfl | hji
    · exact hne e
    · refine hji (X.eq_of_isNear (q := (p, z')) ?_ hnear)
      show ‖offset F j (p, z')‖ < X.radius j p
      simp only [offset, show z' = F.place j p from e, sub_self, map_zero, norm_zero]
      exact (X.isRadius' j).pos p
  refine ⟨z', (X.mem_cutSurface_iff hfit hpole).2 ⟨hoff', hG ▸ hS,
    ((X.snd_neg_of_isInner (X.isInner_of_le (le_of_lt hnear))).le).trans hτ, fun j hj => ?_⟩,
    hnear, by rw [ho, hv₀], hG⟩
  obtain rfl : j = i :=
    X.eq_of_isNear (q := (p, z')) (X.isNear_of_dist_lt (q := (p, z')) hj.1) hnear
  have ht' := ((X.mem_cone_iff hfit (q := (p, z')) hj.1).1.1 ⟨hoff', hG ▸ hS⟩).1
  set c := F.place j p
  set s := ‖offset F j (p, z)‖ / r
  have hs0 : 0 < s := div_pos (norm_pos_iff.2 hz0) hr0
  have hs1 : s ≤ 1 := (div_le_one hr0).2 hr
  set w := c + s • (z' - c)
  have how : offset F j (p, w) = s • offset F j (p, z') := by
    simp [offset, w, c, map_smul]
  have hrw : ‖offset F j (p, w)‖ = ‖offset F j (p, z)‖ := by
    rw [how, norm_smul, Real.norm_of_nonneg hs0.le, ho, hv₀, div_mul_cancel₀ _ hr0.ne']
  have h2 := X.two_mul_offset_le (q := (p, z')) hj.1
  have hwn : X.IsNear j (p, w) := show ‖offset F j (p, w)‖ < _ from hrw ▸ hn
  have hwne : w ≠ c := fun e => by
    simp only [offset, show w = F.place j p from e, sub_self, map_zero, norm_zero] at hrw
    exact hz0 (norm_eq_zero.1 hrw.symm)
  have hwoff : IsOff F (p, w) := X.isOff_of_dist_lt (i := j) (q := (p, w)) (lt_of_le_of_lt (by
    show dist (c + s • (z' - c)) c ≤ dist z' c
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs0.le, ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg hs1) hj.1) hwne
  have hwG : X.coneMap (p, w) = X.coneMap (p, z) := by
    have ho' : ‖offset F j (p, z')‖ ≠ 0 := by rw [ho, hv₀]; exact hr0.ne'
    set ξ : S3 := ⟨‖offset F j (p, z')‖⁻¹ • offset F j (p, z'), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ho'])⟩
    rw [← hG, X.coneMap_of_le h2 hne (ξ := ξ) rfl,
      X.coneMap_of_le (q := (p, w)) (i := j) ?_ hwne (ξ := ξ) ?_]
    · rw [how, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg (offset F j (p, z'))]
    · show _ = ‖offset F j (p, z')‖⁻¹ • offset F j (p, z')
      rw [how, norm_smul, Real.norm_of_nonneg hs0.le, smul_smul]
      congr 1
      field_simp
  have hwz : w = z := X.eq_of_coneMap_eq_near hwoff hoff hwn hn hrw hwG
  refine hcut j ⟨?_, ?_⟩ <;> rw [← hwz]
  · show dist (c + s • (z' - c)) c < X.ballRadius p
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs0.le, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hs1).trans_lt hj.1
  · show c.2 + s * (z'.2 - c.2) < a j
    nlinarith [hj.2, show c.2 < z'.2 from ht']

include hfit in
/-- The outer part of a fibre over an inner sphere is a segment of a ray of the coordinates. -/
theorem exists_ray_point (hzC : z ∈ (X.toReading hfit hpole).toConed.cutSurface p a τ)
    (hτ : 0 ≤ τ) (hk : X.IsRim k i p) (hin : X.IsInner i (p, z)) {φ : ℝ} (hφ : -1 ≤ φ)
    (hφ0 : φ < 0) :
    ∃ z' ∈ (X.toReading hfit hpole).toConed.cutSurface p a τ, X.IsInner i (p, z') ∧
      X.depth k i (p, z') = φ ∧ X.coneMap (p, z') = X.coneMap (p, z) := by
  obtain ⟨hoff, hS, -, -⟩ := (X.mem_cutSurface_iff hfit hpole).1 hzC
  obtain ⟨d, hd, hGd⟩ := X.exists_coneMap_eq hin hoff
  obtain ⟨hk0, hk4, hiff⟩ := hk.2.1 d hd
  set c := k d + (φ + 1) * (1 - k d)
  have hc0 : k d ≤ c := by nlinarith
  have hc1 : c < 1 := by nlinarith
  have hcd : ‖c • d‖ = c := by
    rw [norm_smul, hd, mul_one, Real.norm_of_nonneg (hk0.le.trans hc0)]
  have hcd1 : ‖c • d‖ ≤ 1 := hcd.trans_le hc1.le
  have hsrc := F.mem_source' i p (c • d) hcd1
  set y' := F.coord i (p, c • d)
  have hy' : ‖y'‖ < 1 :=
    (X.isWidth'.mem i p _ (by linarith [X.isWidth'.pos p] : ‖c • d‖ ≤ 1 + 2 * X.width p)).2
  obtain ⟨hneg, hview⟩ := F.view.place_spec' p y' hy'
  set z' := F.view.place (p, y')
  have hu : F.coordInv i (p, F.view.toFun (p, z')) = c • d := by
    rw [hview, F.coordInv_coord i hsrc]
  have hcol : (p, F.view.toFun (p, z')) ∈ collarDom F X.width i := by
    rw [hview]
    exact X.isWidth'.coord_mem (by linarith [X.isWidth'.pos p])
  have hin' : X.IsInner i (p, z') := ⟨hcol, by
    show ‖F.coordInv i (p, F.view.toFun (p, z'))‖ < 1
    rw [hu, hcd]
    exact hc1⟩
  have hn : ¬X.IsNear i (p, z') := fun hn => by
    obtain ⟨-, -, he⟩ := X.view_of_le (q := (p, z')) (le_of_lt hn)
    rw [hu] at he
    exact not_lt.2 hc0 ((hiff c (hk0.le.trans hc0)).1
      ⟨offset F i (p, z'), mem_ball_zero_iff.2 hn, he.symm⟩)
  have hnear : ∀ j, ¬X.IsNear j (p, z') := fun j hj => by
    obtain rfl := X.eq_of_isInner hin' (X.isInner_of_le (le_of_lt hj))
    exact hn hj
  have hoff' : IsOff F (p, z') := fun j e => hnear j (by
    show ‖offset F j (p, z')‖ < X.radius j p
    simp only [offset, show z' = F.place j p from e, sub_self, map_zero, norm_zero]
    exact (X.isRadius' j).pos p)
  have hdir : ‖c • d‖⁻¹ • c • d = d := by
    rw [hcd, inv_smul_smul₀ (hk0.trans_le hc0).ne']
  have hG : X.coneMap (p, z') = X.coneMap (p, z) := by
    rw [X.coneMap_of_inner hcol hin'.2.le hn, hu, hdir, hGd]
  refine ⟨z', (X.mem_cutSurface_iff hfit hpole).2 ⟨hoff', hG ▸ hS, hneg.le.trans hτ,
    fun j hj => hnear j (X.isNear_of_dist_lt (q := (p, z')) hj.1)⟩, hin', ?_, hG⟩
  obtain ⟨he, -, -⟩ := X.depth_of_inner hk hin' hn (hoff' i)
  rw [hu, hdir, hcd] at he
  have h1 : 0 < 1 - k d := by linarith
  nlinarith

/-- **The cut surface has the homotopy type of the surface of the diagram.** -/
theorem nonempty_homotopyEquiv_cutSurface (ha : ∀ i, (F.place i p).2 < a i) (hτ : 0 ≤ τ) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ((X.toReading hfit hpole).toConed.cutSurface p a τ) D.surface.carrier) := by
  classical
  let := Fintype.ofFinite ι
  choose k hk using fun i => X.exists_isRim i p
  set C := (X.toReading hfit hpole).toConed.cutSurface p a τ
  have hC : IsCompact C := X.isCompact_cutSurface hfit hpole ha
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hmem : ∀ z : C, IsOff F (p, z.1) ∧ X.coneMap (p, z.1) ∈ D.surface.carrier := fun z =>
    ⟨((X.mem_cutSurface_iff hfit hpole).1 z.2).1, ((X.mem_cutSurface_iff hfit hpole).1 z.2).2.1⟩
  set f : R3 × ℝ → ℝ := fun z => -max z.2 0 + ∑ i, X.depth (k i) i (p, z)
  have hf : ∀ z : C, (0 < z.1.2 ∧ f z.1 = -z.1.2 ∧ ∀ i, ¬X.IsInner i (p, z.1)) ∨
      (∃ i, X.IsInner i (p, z.1) ∧ f z.1 = X.depth (k i) i (p, z.1) ∧ f z.1 < 0) ∨
      (z.1.2 ≤ 0 ∧ (∀ i, ¬X.IsInner i (p, z.1)) ∧ f z.1 = 0) := fun z => by
    by_cases hin : ∃ i, X.IsInner i (p, z.1)
    · obtain ⟨i, hi⟩ := hin
      have e : f z.1 = X.depth (k i) i (p, z.1) := by
        simp only [f, max_eq_right (X.snd_neg_of_isInner hi).le, neg_zero, zero_add]
        exact Finset.sum_eq_single i (fun j _ hj => X.depth_of_not_isInner _ fun hj' =>
          hj (X.eq_of_isInner hj' hi)) (fun h => absurd (Finset.mem_univ i) h)
      refine Or.inr (Or.inl ⟨i, hi, e, e ▸ ?_⟩)
      by_cases hn : X.IsNear i (p, z.1)
      · linarith [(X.depth_of_near (k i) hn).2]
      · exact (X.depth_of_inner (hk i) hi hn ((hmem z).1 i)).2.2
    · have e : f z.1 = -max z.1.2 0 := by
        simp only [f, X.depth_of_not_isInner _ (not_exists.1 hin _), Finset.sum_const_zero,
          add_zero]
      rcases lt_or_ge 0 z.1.2 with ht | ht
      · exact Or.inl ⟨ht, by rw [e, max_eq_left ht.le], not_exists.1 hin⟩
      · exact Or.inr (Or.inr ⟨ht, not_exists.1 hin, by rw [e, max_eq_right ht, neg_zero]⟩)
  have hone : ∀ z : C, 0 ≤ z.1.2 → ‖X.coneMap (p, z.1)‖ = 1 := fun z hz => by
    rw [(X.coneMap_of_nonneg (q := (p, z.1)) hz).2]
    exact mem_sphere_zero_iff_norm.1 (F.view.output p (skyPoint z.1.1)).2
  let Φ : C(C, ℝ) := ⟨fun z => f z.1, continuousOn_iff_continuous_domRestrict.1
    ((continuous_snd.max continuous_const).neg.continuousOn.add
      (continuousOn_finsetSum _ fun i _ => X.continuousOn_depth (hk i) hC fun z hz e =>
        (hmem ⟨z, hz⟩).1 i e))⟩
  let g : C(C, D.surface.carrier) := ⟨fun z => ⟨X.coneMap (p, z.1), (hmem z).2⟩,
    (continuous_iff_continuousAt.2 fun z =>
      ((X.contDiffAt_coneMap (hmem z).1).continuousAt.comp (f := fun w : C => (p, w.1))
        ((Continuous.prodMk_right p).comp continuous_subtype_val).continuousAt)).subtype_mk _⟩
  refine AlgebraicTopology.nonempty_homotopyEquiv_of_fibre_intervals Φ g ?_ (fun z => ?_) ?_ ?_
  · intro z z' e
    have hΦ : f z.1 = f z'.1 := congrArg Prod.fst e
    have hG : X.coneMap (p, z.1) = X.coneMap (p, z'.1) :=
      congrArg (fun q : ℝ × D.surface.carrier => (q.2 : E4)) e
    rcases hf z with ⟨ht, e₁, -⟩ | ⟨i, hi, e₁, h₁⟩ | ⟨ht, hout, e₁⟩ <;>
      rcases hf z' with ⟨ht', e₂, -⟩ | ⟨j, hj, e₂, h₂⟩ | ⟨ht', hout', e₂⟩
    · rw [(X.coneMap_of_nonneg (q := (p, z.1)) ht.le).2,
        (X.coneMap_of_nonneg (q := (p, z'.1)) ht'.le).2] at hG
      exact Subtype.ext (Prod.ext (skyPoint_injective ((F.view.output p).injective
        (Subtype.ext hG))) (by linarith))
    · exact absurd ((congrArg norm hG).symm.trans (hone z ht.le))
        (X.norm_coneMap_lt (hmem z').1 (X.snd_neg_of_isInner hj)).ne
    · linarith
    · exact absurd ((congrArg norm hG).trans (hone z' ht'.le))
        (X.norm_coneMap_lt (hmem z).1 (X.snd_neg_of_isInner hi)).ne
    · obtain ⟨d, hd, hd'⟩ := X.exists_coneMap_eq hi (hmem z).1
      obtain ⟨d', hd₁, hd₁'⟩ := X.exists_coneMap_eq hj (hmem z').1
      obtain rfl : i = j := by_contra fun hne => X.isWidth'.apart i j p d d' hne
        (by linarith [X.isWidth'.pos p]) (by linarith [X.isWidth'.pos p])
        (hd'.symm.trans (hG.trans hd₁'))
      by_cases hn : X.IsNear i (p, z.1) <;> by_cases hn' : X.IsNear i (p, z'.1)
      · refine Subtype.ext (X.eq_of_coneMap_eq_near (hmem z).1 (hmem z').1 hn hn' ?_ hG)
        have h := (X.depth_of_near (k i) hn).1.symm.trans
          ((e₁.symm.trans hΦ).trans (e₂.trans (X.depth_of_near (k i) hn').1))
        exact (div_left_inj' ((X.isRadius' i).pos p).ne').1 (by linarith)
      · linarith [(X.depth_of_near (k i) hn).2,
          (X.depth_of_inner (hk i) hj hn' ((hmem z').1 i)).2.1]
      · linarith [(X.depth_of_near (k i) hn').2,
          (X.depth_of_inner (hk i) hi hn ((hmem z).1 i)).2.1]
      · obtain ⟨n₁, -, -⟩ := X.depth_of_inner (hk i) hi hn ((hmem z).1 i)
        obtain ⟨n₂, -, -⟩ := X.depth_of_inner (hk i) hj hn' ((hmem z').1 i)
        rw [X.coneMap_of_inner hi.1 hi.2.le hn, X.coneMap_of_inner hj.1 hj.2.le hn'] at hG
        set u := F.coordInv i (p, F.view.toFun (p, z.1))
        set u' := F.coordInv i (p, F.view.toFun (p, z'.1))
        have hu := X.coordInv_ne_zero_of_isInner hi ((hmem z).1 i)
        have hu' := X.coordInv_ne_zero_of_isInner hj ((hmem z').1 i)
        have hdir : ‖u‖⁻¹ • u = ‖u'‖⁻¹ • u' := coord_injOn p i
          (mem_closedBall_zero_iff.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]))
          (mem_closedBall_zero_iff.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu')])) hG
        have hnorm : ‖u‖ = ‖u'‖ := by
          rw [n₁, n₂, hdir, e₁.symm.trans (hΦ.trans e₂)]
        have huu : u = u' := by
          rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hu) u, hdir, hnorm,
            smul_inv_smul₀ (norm_ne_zero_iff.2 hu')]
        have hv : F.view.toFun (p, z.1) = F.view.toFun (p, z'.1) := by
          rw [← F.coord_coordInv i hi.1.1, ← F.coord_coordInv i hj.1.1]
          exact congrArg (fun w => F.coord i (p, w)) huu
        refine Subtype.ext ?_
        rw [← F.view.place_apply' p z.1 (X.snd_neg_of_isInner hi), hv,
          F.view.place_apply' p z'.1 (X.snd_neg_of_isInner hj)]
    · linarith
    · linarith
    · linarith
    · exact Subtype.ext
        (X.eq_of_coneMap_eq (hmem z).1 (hmem z').1 ht ht' hout hout' hG)
  · show f z.1 ≤ 0
    rcases hf z with ⟨ht, e, -⟩ | ⟨i, -, -, h⟩ | ⟨-, -, e⟩ <;> linarith
  · intro z φ (hφ : f z.1 ≤ φ) hφ0
    rcases hφ0.eq_or_lt with rfl | hφ0
    · obtain ⟨w, hw, ht, hout, e⟩ := X.exists_cutSurface_eq hfit hpole hτ (hmem z).2
      refine ⟨⟨w, hw⟩, Subtype.ext e, ?_⟩
      show f w = 0
      simp only [f, max_eq_right ht, X.depth_of_not_isInner _ (hout _), Finset.sum_const_zero,
        neg_zero, add_zero]
    rcases hf z with ⟨ht, e, -⟩ | ⟨i, hi, e, -⟩ | ⟨-, -, e⟩
    · have hφ' : (0 : ℝ) ≤ -φ := by linarith
      have hG := (X.coneMap_of_nonneg (q := (p, z.1)) ht.le).2
      set w : R3 × ℝ := (z.1.1, -φ)
      refine ⟨⟨w, X.mem_cutSurface_of_nonneg hfit hpole hφ'
        (by linarith [((X.mem_cutSurface_iff hfit hpole).1 z.2).2.2.1]) (hG ▸ (hmem z).2)⟩,
        Subtype.ext ((X.coneMap_of_nonneg (q := (p, w)) hφ').2.trans hG.symm), ?_⟩
      show f w = φ
      have hno : ∀ i, ¬X.IsInner i (p, w) := fun i h =>
        not_lt.2 hφ' (X.snd_neg_of_isInner h)
      simp only [f, X.depth_of_not_isInner _ (hno _), Finset.sum_const_zero, add_zero]
      simp only [w, max_eq_left hφ', neg_neg]
    · have hsum : ∀ w : C, X.IsInner i (p, w.1) → f w.1 = X.depth (k i) i (p, w.1) := fun w hw => by
        simp only [f, max_eq_right (X.snd_neg_of_isInner hw).le, neg_zero, zero_add]
        exact Finset.sum_eq_single i (fun j _ hj => X.depth_of_not_isInner _ fun hj' =>
          hj (X.eq_of_isInner hj' hw)) (fun h => absurd (Finset.mem_univ i) h)
      rcases le_or_gt (-1) φ with hφ1 | hφ1
      · obtain ⟨w, hw, hin, hd, hG⟩ := X.exists_ray_point hfit hpole z.2 hτ (hk i) hi hφ1 hφ0
        exact ⟨⟨w, hw⟩, Subtype.ext hG, (hsum ⟨w, hw⟩ hin).trans hd⟩
      · have hρ := (X.isRadius' i).pos p
        have hn : X.IsNear i (p, z.1) := by_contra fun hn => by
          linarith [(X.depth_of_inner (hk i) hi hn ((hmem z).1 i)).2.1]
        have hd₀ := (X.depth_of_near (k i) hn).1
        obtain ⟨w, hw, hnw, hr, hG⟩ := X.exists_straight_point hfit hpole z.2 hτ hn
          (r := (φ + 2) * X.radius i p) ((div_le_iff₀ hρ).1 (by linarith)) (by nlinarith)
        refine ⟨⟨w, hw⟩, Subtype.ext hG,
          (hsum ⟨w, hw⟩ (X.isInner_of_le (le_of_lt hnw))).trans ?_⟩
        rw [(X.depth_of_near (k i) hnw).1, hr, mul_div_cancel_right₀ _ hρ.ne']
        ring
    · linarith
  · intro y
    obtain ⟨w, hw, ht, hout, e⟩ := X.exists_cutSurface_eq hfit hpole hτ y.2
    refine ⟨⟨w, hw⟩, ?_, Subtype.ext e⟩
    show f w = 0
    simp only [f, max_eq_right ht, X.depth_of_not_isInner _ (hout _), Finset.sum_const_zero,
      neg_zero, add_zero]

/-- **The cut surface has the Euler characteristic of the surface of the diagram.** -/
theorem eulerCharacteristic_cutSurface (ha : ∀ i, (F.place i p).2 < a i) (hτ : 0 ≤ τ) :
    AlgebraicTopology.eulerCharacteristic ((X.toReading hfit hpole).toConed.cutSurface p a τ) =
      AlgebraicTopology.eulerCharacteristic D.surface.carrier :=
  let ⟨e⟩ := X.nonempty_homotopyEquiv_cutSurface hfit hpole ha hτ
  AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e

end ConeSetup

end Lasagna.GlTwo

end
