/-
The product of the line with a closed three-manifold as a bordism with both ends on one side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Action
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimeShift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste

/-!
# The bent cylinder

For a diffeomorphism of closed three-manifolds which reverses the orientation, the product of the
line with one of them is a bordism with two incoming ends, and also one with two outgoing ends.
When an end of one is joined to an end of the other, the result is a cylinder.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceIso.evaluation`,
  `FurtherProofs.InstantonKnot.SliceIso.coevaluation`: the bordisms with two incoming ends and
  with two outgoing ends.
* `FurtherProofs.InstantonKnot.SliceIso.middle`: the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.SliceIso.isComposite`: it is cut into these two.
* `FurtherProofs.InstantonKnot.SliceIso.isIsomorphism_middle`: it is isomorphic to a cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The line as the positive numbers, in such a way that changing the sign is taking the inverse. -/
def positiveLine : OpenPartialHomeomorph ℝ ℝ where
  toFun u := Real.exp (Real.arsinh (u / 2))
  invFun v := v - v⁻¹
  source := univ
  target := Ioi 0
  map_source' _ _ := Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' u _ := by
    have h := Real.sinh_eq (Real.arsinh (u / 2))
    rw [Real.sinh_arsinh] at h
    rw [← Real.exp_neg]
    linarith
  right_inv' v hv := by
    rw [← Real.sinh_log hv, Real.arsinh_sinh, Real.exp_log hv]
  open_source := isOpen_univ
  open_target := isOpen_Ioi
  continuousOn_toFun := (Real.continuous_exp.comp
    (Real.continuous_arsinh.comp (continuous_id.div_const 2))).continuousOn
  continuousOn_invFun := continuousOn_id.sub (continuousOn_id.inv₀ fun v (hv : 0 < v) => hv.ne')

theorem positiveLine_symm_apply (v : ℝ) : positiveLine.symm v = v - v⁻¹ := rfl

theorem positiveLine_pos (u : ℝ) : 0 < positiveLine u := Real.exp_pos _

theorem contDiff_positiveLine : ContDiff ℝ ∞ positiveLine :=
  Real.contDiff_exp.comp (Real.contDiff_arsinh.comp (contDiff_id.div_const 2))

theorem contDiffOn_positiveLine_symm : ContDiffOn ℝ ∞ positiveLine.symm (Ioi 0) :=
  contDiffOn_id.sub (contDiffOn_id.inv fun v (hv : 0 < v) => hv.ne')

theorem strictMono_positiveLine : StrictMono positiveLine := fun _ _ h =>
  Real.exp_lt_exp.2 (Real.arsinh_lt_arsinh.2 (div_lt_div_of_pos_right h two_pos))

theorem one_lt_positiveLine_iff {u : ℝ} : 1 < positiveLine u ↔ 0 < u := by
  have h : positiveLine 0 = 1 := by simp [positiveLine]
  rw [← h]
  exact strictMono_positiveLine.lt_iff_lt

theorem positiveLine_lt_one_iff {u : ℝ} : positiveLine u < 1 ↔ u < 0 := by
  have h : positiveLine 0 = 1 := by simp [positiveLine]
  rw [← h]
  exact strictMono_positiveLine.lt_iff_lt

theorem positiveLine_neg (u : ℝ) : positiveLine (-u) = (positiveLine u)⁻¹ := by
  show Real.exp _ = (Real.exp _)⁻¹
  rw [← Real.exp_neg, neg_div, Real.arsinh_neg]

/-- The line as the negative numbers. -/
def negativeLine : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.neg ℝ).transOpenPartialHomeomorph (positiveLine.transHomeomorph (Homeomorph.neg ℝ))

theorem negativeLine_apply (u : ℝ) : negativeLine u = -positiveLine (-u) := rfl

theorem target_negativeLine : negativeLine.target = Iio 0 := by
  ext v
  exact neg_pos (a := v)

namespace EndTime

/-- The time of the line from `a` on. -/
def shift (a : ℝ) (ha : 0 ≤ a) : EndTime where
  time := (Homeomorph.addLeft a).toOpenPartialHomeomorph.restrOpen (Ioi 0) isOpen_Ioi
  start := a
  start_nonneg := ha
  source_eq := univ_inter _
  target_eq := by
    ext u
    exact (and_iff_right (mem_univ _)).trans (lt_neg_add_iff_lt (a := u) (b := a))
  strictMonoOn _ _ _ _ h := add_lt_add_right h a
  contDiffOn := (contDiff_const.add contDiff_id).contDiffOn
  contDiffOn_symm := (contDiff_const.add contDiff_id).contDiffOn

/-- The time of the line as one of the positive numbers from one on. -/
def half : EndTime where
  time := (shift 1 zero_le_one).time.trans positiveLine.symm
  start := 0
  start_nonneg := le_rfl
  source_eq := by
    rw [OpenPartialHomeomorph.trans_source, (shift 1 zero_le_one).source_eq]
    exact inter_eq_left.2 fun t (ht : 0 < t) => show 0 < 1 + t by positivity
  target_eq := by
    rw [OpenPartialHomeomorph.trans_target, (shift 1 zero_le_one).target_eq]
    ext u
    exact (and_iff_right (mem_univ _)).trans one_lt_positiveLine_iff
  strictMonoOn s (hs : 0 < s) t _ h := by
    show (1 + s) - (1 + s)⁻¹ < (1 + t) - (1 + t)⁻¹
    have h1 : (1 + t)⁻¹ < (1 + s)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
    linarith
  contDiffOn := contDiffOn_positiveLine_symm.comp (contDiff_const.add contDiff_id).contDiffOn
    fun t (ht : 0 < t) => show 0 < 1 + t by positivity
  contDiffOn_symm := (contDiff_const.add contDiff_positiveLine).contDiffOn

theorem shift_apply {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : (shift a ha).time t = a + t := rfl

theorem positiveLine_half {t : ℝ} (ht : 0 < t) : positiveLine (half.time t) = 1 + t :=
  positiveLine.right_inv (show 0 < 1 + t by positivity)

theorem half_pos {t : ℝ} (ht : 0 < t) : 0 < half.time t := by
  rw [← one_lt_positiveLine_iff, positiveLine_half ht]
  linarith

end EndTime

namespace SliceIso

variable {K N : FloerSlice} (e : SliceIso K N) (s : Set ℝ)

open Classical in
/-- The fibres turned back by the isomorphism at the times in `s`. -/
def back (x : ℝ × N.Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  if x.1 ∈ s then (e.turn (e.map.symm x.2)).symm else .refl ℝ ℍ[ℝ]

theorem back_of_mem {x : ℝ × N.Space} (h : x.1 ∈ s) :
    e.back s x = (e.turn (e.map.symm x.2)).symm := if_pos h

theorem back_of_notMem {x : ℝ × N.Space} (h : x.1 ∉ s) : e.back s x = .refl ℝ ℍ[ℝ] := if_neg h

theorem back_mul (x : ℝ × N.Space) (p q : ℍ[ℝ]) :
    e.back s x (p * q) = e.back s x p * e.back s x q := by
  by_cases h : x.1 ∈ s
  · rw [back_of_mem _ _ h]
    exact (e.turn (e.map.symm x.2)).injective (by simp [e.turn_mul])
  · rw [back_of_notMem _ _ h]
    rfl

theorem back_symm_mul (x : ℝ × N.Space) (p q : ℍ[ℝ]) :
    (e.back s x).symm (p * q) = (e.back s x).symm p * (e.back s x).symm q :=
  (e.back s x).injective (by simp [e.back_mul])

theorem measurable_back (hs : MeasurableSet s) (p : ℍ[ℝ]) :
    @Measurable (ℝ × N.Space) ℍ[ℝ] (borel _) (borel _) fun x => (e.back s x).symm p := by
  classical
  obtain ⟨w, hw, hw'⟩ := MetricBundle.measurable_of_isCovered e.isCovered p
  borelize (ℝ × N.Space) ℍ[ℝ]
  have h1 : MeasurableSet (Prod.fst ⁻¹' s : Set (ℝ × N.Space)) :=
    (continuous_fst (X := ℝ) (Y := N.Space)).measurable hs
  have h2 : (fun x => (e.back s x).symm p) = fun x : ℝ × N.Space => if x.1 ∈ s then w x.2 else p :=
    funext fun x => by
      by_cases h : x.1 ∈ s
      · rw [back_of_mem _ _ h]
        exact ((if_pos h).trans (hw' _ trivial)).symm
      · rw [back_of_notMem _ _ h]
        exact (if_neg h).symm
  rw [h2]
  exact Measurable.ite h1 (hw.comp continuous_snd.borel_measurable) measurable_const


theorem back_congr {s' : Set ℝ} {t t' : ℝ} (h : t ∈ s ↔ t' ∈ s') (y : N.Space) :
    e.back s (t, y) = e.back s' (t', y) := by
  by_cases h' : t ∈ s
  · rw [back_of_mem _ _ h', back_of_mem _ _ (h.1 h')]
  · rw [back_of_notMem _ _ h', back_of_notMem _ _ (mt h.2 h')]

theorem back_turn {t : ℝ} (h : t ∈ s) (y : K.Space) (p : ℍ[ℝ]) :
    e.back s (t, e.map y) (e.turn y p) = p := by
  rw [back_of_mem _ _ h, LinearIsometryEquiv.symm_apply_eq]
  exact congrArg (fun z => e.turn z p) (e.map.symm_apply_apply y).symm

variable (he : e.HasSign false)

/-- The cylinder with both ends coming in. -/
def evaluation : LineData N (Sum.elim (fun _ : Unit => N) fun _ : Unit => K)
    (Sum.elim noSlice noSlice) where
  time := .half
  side :=
    { toFun := Sum.elim (Sum.elim (fun _ => false) fun _ => true) (Sum.elim Empty.elim Empty.elim)
      invFun b := .inl (bif b then .inr () else .inl ())
      left_inv := by rintro ((_ | _) | (k | k)) <;> first | rfl | exact k.elim
      right_inv := by rintro (_ | _) <;> rfl }
  incoming := Sum.rec (fun _ => refl N) fun _ => e
  outgoing := Sum.rec (fun k => k.elim) fun k => k.elim
  hasSign_incoming := Sum.rec (fun _ => hasSign_refl N) fun _ => he
  hasSign_outgoing := Sum.rec (fun k => k.elim) fun k => k.elim
  turn := e.back (Ioi 0)
  turn_mul := e.back_mul _
  measurable_turn := e.measurable_back _ measurableSet_Ioi
  turn_incoming := by
    rintro (_ | _) t y p ht
    · refine congrArg (fun f => f p) (e.back_of_notMem _ ?_)
      exact fun h : 0 < -EndTime.half.time (-t) =>
        (neg_pos.1 h).not_gt (EndTime.half_pos (neg_pos.2 ht))
    · exact e.back_turn _ (show 0 < EndTime.half.time (-t) from EndTime.half_pos (neg_pos.2 ht)) y p
  turn_outgoing := Sum.rec (fun k => k.elim) fun k => k.elim

/-- The cylinder with both ends going out. -/
def coevaluation : LineData N
    (Sum.elim noSlice noSlice)
    (Sum.elim (fun _ : Unit => N) fun _ : Unit => K) where
  time := .half
  side :=
    { toFun := Sum.elim (Sum.elim Empty.elim Empty.elim) (Sum.elim (fun _ => true) fun _ => false)
      invFun b := .inr (bif b then .inl () else .inr ())
      left_inv := by rintro ((k | k) | (_ | _)) <;> first | rfl | exact k.elim
      right_inv := by rintro (_ | _) <;> rfl }
  incoming := Sum.rec (fun k => k.elim) fun k => k.elim
  outgoing := Sum.rec (fun _ => refl N) fun _ => e
  hasSign_incoming := Sum.rec (fun k => k.elim) fun k => k.elim
  hasSign_outgoing := Sum.rec (fun _ => hasSign_refl N) fun _ => he
  turn := e.back (Iio 0)
  turn_mul := e.back_mul _
  measurable_turn := e.measurable_back _ measurableSet_Iio
  turn_incoming := Sum.rec (fun k => k.elim) fun k => k.elim
  turn_outgoing := by
    rintro (_ | _) t y p ht
    · refine congrArg (fun f => f p) (e.back_of_notMem _ ?_)
      exact fun h : EndTime.half.time t < 0 => h.not_gt (EndTime.half_pos ht)
    · refine e.back_turn _ ?_ y p
      exact neg_neg_iff_pos.2 (EndTime.half_pos ht)

/-- The cylinder in which the fibres are turned in the middle. -/
def middle : LineData N (Sum.elim noSlice fun _ : Unit => N)
    (Sum.elim (fun _ : Unit => N) noSlice) where
  time := .shift 1 zero_le_one
  side :=
    { toFun := Sum.elim (Sum.elim Empty.elim fun _ => false) (Sum.elim (fun _ => true) Empty.elim)
      invFun b := bif b then .inr (.inl ()) else .inl (.inr ())
      left_inv := by rintro ((k | _) | (_ | k)) <;> first | rfl | exact k.elim
      right_inv := by rintro (_ | _) <;> rfl }
  incoming := Sum.rec (fun k => k.elim) fun _ => refl N
  outgoing := Sum.rec (fun _ => refl N) fun k => k.elim
  hasSign_incoming := Sum.rec (fun k => k.elim) fun _ => hasSign_refl N
  hasSign_outgoing := Sum.rec (fun _ => hasSign_refl N) fun k => k.elim
  turn := e.back (Ioo (-1) 1)
  turn_mul := e.back_mul _
  measurable_turn := e.measurable_back _ measurableSet_Ioo
  turn_incoming := by
    rintro (k | _) t y p ht
    · exact k.elim
    · refine congrArg (fun f => f p) (e.back_of_notMem _ fun h => ?_)
      have h1 : -1 < -(1 + -t) := h.1
      linarith
  turn_outgoing := by
    rintro (_ | k) t y p ht
    · refine congrArg (fun f => f p) (e.back_of_notMem _ fun h => ?_)
      have h1 : 1 + t < 1 := h.2
      linarith
    · exact k.elim

theorem _root_.FurtherProofs.InstantonKnot.FloerSlice.isPositive_prod (N : FloerSlice)
    {τ : OpenPartialHomeomorph ℝ ℝ} (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) (hm : StrictMonoOn τ τ.source) :
    N.lineFrame.IsPositive N.lineFrame (τ.prod (.refl N.Space)) := by
  have h : N.frame.cylinder.IsPositive N.lineFrame (τ.prod (.refl N.Space)) :=
    (hasSign_refl N).isPositive_prod hτ hτ' fun t ht =>
      (one_mul (deriv τ t)).ge.trans_lt' (deriv_pos_of_strictMonoOn hm hτ hτ' ht)
  simpa using N.isPositive_lineFrame.symm.trans h

theorem _root_.FurtherProofs.InstantonKnot.LineData.isCovered {ι κ ι' κ' : Type}
    {A : ι → FloerSlice} {B : κ → FloerSlice} {A' : ι' → FloerSlice} {B' : κ' → FloerSlice}
    (X' : LineData N A' B') (X : LineData N A B) (τ : OpenPartialHomeomorph ℝ ℝ) :
    X'.toBordism.bundle.IsCovered X.toBordism.bundle.toMetricBundle (τ.prod (.refl N.Space))
      fun x => (X'.turn x).symm.trans (X.turn (τ x.1, x.2)) :=
  ((refl N).isCovered.prod τ).regauge_regauge _ _ _ _ _ _

theorem _root_.FurtherProofs.InstantonKnot.LineData.agreesAlong {ι κ ι' κ' : Type}
    {A : ι → FloerSlice} {B : κ → FloerSlice} {A' : ι' → FloerSlice} {B' : κ' → FloerSlice}
    (X' : LineData N A' B') (X : LineData N A B) {τ : OpenPartialHomeomorph ℝ ℝ}
    (hτ : ContDiffOn ℝ ∞ τ τ.source) (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target)
    (hm : StrictMonoOn τ τ.source) (h : ∀ t ∈ τ.source, ∀ y, X.turn (τ t, y) = X'.turn (t, y)) :
    X'.toBordism.bundle.AgreesAlong X.toBordism.bundle.toMetricBundle
      (τ.prod (.refl N.Space)) where
  isPositive := N.isPositive_prod hτ hτ' hm
  isCovered := (X'.isCovered X τ).congr fun x hx => by
    rw [h x.1 hx.1 x.2]
    exact (LinearIsometryEquiv.symm_trans_self _).symm

/-- The neck at which the cylinder is cut. -/
def neck : OpenPartialHomeomorph (ℝ × K.Space) (ℝ × N.Space) :=
  ((Homeomorph.neg ℝ).toOpenPartialHomeomorph.restrOpen (Ioo (-1) 1) isOpen_Ioo).prod
    e.map.toHomeomorph.toOpenPartialHomeomorph

/-- The cylinder is cut into the bordisms with two outgoing ends and with two incoming ends. -/
theorem isComposite : e.middle.toBordism.IsComposite (e.coevaluation he).toBordism
    (e.evaluation he).toBordism (positiveLine.prod (.refl N.Space))
      (negativeLine.prod (.refl N.Space)) (fun _ => e.neck) fun k => k.elim where
  source_left := univ_prod_univ
  source_right := univ_prod_univ
  agreesAlong_left := (e.coevaluation he).agreesAlong e.middle contDiff_positiveLine.contDiffOn
    contDiffOn_positiveLine_symm (strictMono_positiveLine.strictMonoOn _)
    fun t _ y => e.back_congr _ (by
      exact ⟨fun h => positiveLine_lt_one_iff.1 h.2, fun h =>
        ⟨neg_one_lt_zero.trans (positiveLine_pos t), positiveLine_lt_one_iff.2 h⟩⟩) y
  agreesAlong_right := (e.evaluation he).agreesAlong e.middle
    (contDiff_positiveLine.comp contDiff_neg).neg.contDiffOn (by
      rw [target_negativeLine]
      exact (contDiffOn_positiveLine_symm.comp contDiff_neg.contDiffOn fun v (hv : v < 0) =>
        show 0 < -v from neg_pos.2 hv).neg)
    (fun u _ v _ h => neg_lt_neg (strictMono_positiveLine (neg_lt_neg h)))
    fun t _ y => e.back_congr _ (by
      have h1 : positiveLine (-t) < 1 ↔ 0 < t := positiveLine_lt_one_iff.trans neg_lt_zero
      exact ⟨fun h => h1.1 (neg_lt_neg_iff.1 h.1), fun h => ⟨neg_lt_neg (h1.2 h),
        (neg_lt_zero.2 (positiveLine_pos _)).trans one_pos⟩⟩) y
  disjoint := by
    refine disjoint_left.2 fun q hq hq' => ?_
    have h1 : 0 < q.1 := hq.1
    have h2 : 0 < -q.1 := hq'.1
    linarith
  isNeck _ :=
    { source_eq := congrArg (fun s => s ×ˢ univ) (univ_inter (Ioo (-1 : ℝ) 1))
      agreesAlong := he.agreesAlong (hmul := e.middle.turn_mul) (hR := e.middle.measurable_turn)
        contDiff_neg.contDiffOn contDiff_neg.contDiffOn (fun t _ => by
          show 0 < -1 * deriv (fun t : ℝ => -t) t
          simp) fun t ht y p => e.back_turn (Ioo (-1) 1)
            (show -t ∈ Ioo (-1) 1 from ⟨neg_lt_neg ht.2.2, neg_lt.1 ht.2.1⟩) y p
      apply_neg t y ht ht' := Prod.ext (by
        show - -t = positiveLine (-EndTime.half.time (1 / t - 1))
        rw [positiveLine_neg, EndTime.positiveLine_half (sub_pos.2 (one_lt_one_div ht ht'))]
        simp) rfl
      apply_pos t y ht ht' := Prod.ext (by
        show -t = -positiveLine (-EndTime.half.time (-(1 - 1 / t)))
        rw [neg_sub, positiveLine_neg,
          EndTime.positiveLine_half (sub_pos.2 (one_lt_one_div ht ht'))]
        simp) rfl }
  isNeck' k := k.elim
  disjoint_neck := by
    rintro (_ | k) (_ | k') h
    exacts [(h rfl).elim, k'.elim, k.elim, k.elim]
  compl_eq := by
    ext q
    constructor
    · intro h
      have h1 : ¬0 < q.1 := fun h' => h (.inl ⟨h', trivial⟩)
      have h2 : ¬0 < -q.1 := fun h' => h (.inr ⟨h', trivial⟩)
      exact .inl (mem_iUnion.2 ⟨(), e.map.symm q.2, Prod.ext (show -0 = q.1 by linarith)
        (e.map.apply_symm_apply q.2)⟩)
    · rintro (h | h)
      · obtain ⟨-, y, rfl⟩ := mem_iUnion.1 h
        rintro (h | h)
        · exact lt_irrefl (0 : ℝ) (by simpa using show (0 : ℝ) < -0 from h.1)
        · exact lt_irrefl (0 : ℝ) (by simpa using show (0 : ℝ) < - -0 from h.1)
      · obtain ⟨k, -⟩ := mem_iUnion.1 h
        exact k.elim
  incoming_inl k := k.elim
  incoming_inr _ p hp := Prod.ext (by
    show -(1 + -p.1) = -positiveLine (- -EndTime.half.time (-p.1))
    rw [neg_neg, EndTime.positiveLine_half (neg_pos.2 hp)]) rfl
  outgoing_inl _ p hp := Prod.ext (EndTime.positiveLine_half hp).symm rfl
  outgoing_inr k := k.elim

/-- The cylinder over a slice. -/
def straight (N : FloerSlice) : LineData N (fun _ : Unit => N) fun _ : Unit => N where
  time := .shift 0 le_rfl
  side :=
    { toFun := Sum.elim (fun _ => false) fun _ => true
      invFun b := bif b then .inr () else .inl ()
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  incoming _ := refl N
  outgoing _ := refl N
  hasSign_incoming _ := hasSign_refl N
  hasSign_outgoing _ := hasSign_refl N
  turn _ := .refl ℝ ℍ[ℝ]
  turn_mul _ _ _ := rfl
  measurable_turn p := by
    borelize (ℝ × N.Space) ℍ[ℝ]
    exact measurable_const
  turn_incoming _ _ _ _ _ := rfl
  turn_outgoing _ _ _ _ _ := rfl

theorem isCylinder_straight (N : FloerSlice) : (straight N).toBordism.IsCylinder := by
  refine ⟨.refl (ℝ × N.Space), rfl, rfl, ?_, fun p _ => Prod.ext ?_ rfl, fun p _ =>
    Prod.ext (zero_add p.1) rfl⟩
  · rw [← OpenPartialHomeomorph.refl_prod_refl]
    exact (hasSign_refl N).agreesAlong (hmul := (straight N).turn_mul)
      (hR := (straight N).measurable_turn) contDiff_id.contDiffOn contDiff_id.contDiffOn
      (fun t _ => by
        show 0 < 1 * deriv id t
        simp) fun _ _ _ _ => rfl
  · show -(0 + -p.1) = p.1
    simp

theorem isIsomorphism_middle {τ : OpenPartialHomeomorph ℝ ℝ} (hs : τ.source = univ)
    (ht : τ.target = univ) (hm : StrictMono τ) (hτ : ContDiff ℝ ∞ τ) (hτ' : ContDiff ℝ ∞ τ.symm)
    (h : ∀ t ≤ -2, τ t = t + 1) (h' : ∀ t ≥ 2, τ t = t - 1) :
    (e.middle.toBordism.reindex (Equiv.emptySum Empty Unit).symm
      (Equiv.sumEmpty Unit Empty).symm).IsIsomorphism (straight N).toBordism
        (τ.prod (.refl N.Space)) fun x => (e.back (Ioo (-1) 1) x).symm where
  source_eq := by
    show τ.source ×ˢ univ = univ
    rw [hs, univ_prod_univ]
  target_eq := by
    show τ.target ×ˢ univ = univ
    rw [ht, univ_prod_univ]
  isPositive := N.isPositive_prod hτ.contDiffOn hτ'.contDiffOn (hm.strictMonoOn _)
  map_mul := e.back_symm_mul _
  isCovered := e.middle.isCovered (straight N) τ
  exists_incoming _ := ⟨1, fun p hp => by
    refine ⟨Prod.ext ?_ rfl, ?_⟩
    · show τ (-(1 + -p.1)) = -(0 + -p.1)
      rw [h _ (by linarith)]
      ring
    · refine congrArg LinearIsometryEquiv.symm (e.back_of_notMem (Ioo (-1) 1) (x := (_, _)) ?_)
      rintro ⟨h1 : -1 < -(1 + -p.1), -⟩
      linarith⟩
  exists_outgoing _ := ⟨1, fun p hp => by
    refine ⟨Prod.ext ?_ rfl, ?_⟩
    · show τ (1 + p.1) = 0 + p.1
      rw [h' _ (by linarith)]
      ring
    · refine congrArg LinearIsometryEquiv.symm (e.back_of_notMem (Ioo (-1) 1) (x := (_, _)) ?_)
      rintro ⟨-, h1 : 1 + p.1 < 1⟩
      linarith⟩

end SliceIso

end FurtherProofs.InstantonKnot
