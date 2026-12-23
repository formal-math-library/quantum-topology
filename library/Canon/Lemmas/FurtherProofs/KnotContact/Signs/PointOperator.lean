/-
The trivial operator of the closed disc with an end at a boundary point.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Kernel
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedEnd
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappingModel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GaugeFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star

/-!
# The operator of a boundary point

On the closed disc the solutions of the trivial problem are the constant real vectors, and near a
boundary point all sections are bounded.  Divide the last two coordinates by the square root of the
distance: then the sections tend to real multiples of one vector, and the problem has an end of the
kind of a chord.  So closed problems are problems with one end.

## Main definitions

* `KnotContact.pointFrame R`: the change of frame, the identity up to the radius `R`.
* `KnotContact.pointOperator R`: the trivial operator in this frame.

## Main results

* `KnotContact.isCap_pointOperator`: its end is slow and invariant under scaling, and it is framed
  by the coordinates of the value at `i`.
-/

open Set Filter Topology
open scoped ContDiff
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

open ScaledHalfPlane (IsInvertibleEnd consTerm consTerm_apply endIndex endIndex_const
  endIndex_consTerm isInvertibleEnd_const)

/-- Half the logarithm of the distance `√ t`, cut off up to the distance `R`. -/
def pointExponent (R t : ℝ) : ℝ :=
  Real.smoothTransition (t / R ^ 2 - 1) * Real.log t / 4

/-- Far out the last two coordinates are multiplied by the square root of the distance; up to the
distance `R` this is the identity. -/
def pointFrame (R : ℝ) (z : ℂ) : Vec →L[ℂ] Vec :=
  headProj + Real.exp (pointExponent R (‖z‖ ^ 2)) • (.id ℂ Vec - headProj)

/-- The trivial operator of the closed disc in the frame with an end at a boundary point, oriented
by the constant real vectors. -/
def pointOperator (R : ℝ) : EndOperator :=
  (fun _ => .pi fun i => Complex.ofRealCLM.comp (.proj i), gaugePotential (pointFrame R) 0,
    ⟨3, standardForms⟩)

variable {R : ℝ}

theorem pointExponent_of_le (hR : 0 < R) {t : ℝ} (ht : t ≤ R ^ 2) : pointExponent R t = 0 := by
  rw [pointExponent, Real.smoothTransition.zero_of_nonpos, zero_mul, zero_div]
  rwa [sub_nonpos, div_le_one (by positivity)]

theorem pointExponent_of_ge (hR : 0 < R) {t : ℝ} (ht : 2 * R ^ 2 ≤ t) :
    pointExponent R t = Real.log t / 4 := by
  rw [pointExponent, Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

theorem contDiff_pointExponent (hR : 0 < R) : ContDiff ℝ ∞ (pointExponent R) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge t (R ^ 2) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with s hs using pointExponent_of_le hR (le_of_lt hs)
  · have h0 : t ≠ 0 := ((sq_pos_of_pos hR).trans_le h).ne'
    exact ((Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub
      contDiff_const)).contDiffAt.mul (Real.contDiffAt_log.2 h0)).div_const _

theorem pointFrame_apply (z : ℂ) (v : Vec) (i : Fin 3) : pointFrame R z v i =
    (if i = 0 then 1 else (Real.exp (pointExponent R (‖z‖ ^ 2)) : ℂ)) * v i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [pointFrame, headProj]

theorem bijective_pointFrame (z : ℂ) : Function.Bijective (pointFrame R z) := by
  have h (i : Fin 3) : (if i = 0 then (1 : ℂ) else Real.exp (pointExponent R (‖z‖ ^ 2))) ≠ 0 := by
    split_ifs <;> simp
  refine ⟨fun v w hvw => funext fun i => mul_left_cancel₀ (h i) ?_, fun v => ⟨fun i =>
    (if i = 0 then (1 : ℂ) else Real.exp (pointExponent R (‖z‖ ^ 2)))⁻¹ * v i, funext fun i => ?_⟩⟩
  · rw [← pointFrame_apply, ← pointFrame_apply, hvw]
  · rw [pointFrame_apply, mul_inv_cancel_left₀ (h i)]

theorem contDiff_pointFrame (hR : 0 < R) : ContDiff ℝ ∞ (pointFrame R) :=
  contDiff_const.add (((contDiff_pointExponent hR).comp (contDiff_norm_sq ℝ)).exp.smul
    contDiff_const)

/-- Coordinates grow at most like the square root of the distance. -/
theorem norm_pointFrame_le (hR : 1 ≤ R) (z : ℂ) (v : Vec) (i : Fin 3) :
    ‖pointFrame R z v i‖ ≤ ‖v‖ * (1 + ‖z‖) ^ (1 / 2 : ℝ) := by
  have h1 : pointExponent R (‖z‖ ^ 2) ≤ Real.log (1 + ‖z‖) * (1 / 2) := by
    have h2 : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by simp)
    rcases le_or_gt (‖z‖ ^ 2) (R ^ 2) with h | h
    · rw [pointExponent_of_le (by positivity) h]
      positivity
    · have h3 : 1 < ‖z‖ := by nlinarith [norm_nonneg z]
      have h4 : Real.log ‖z‖ ≤ Real.log (1 + ‖z‖) := Real.log_le_log (by positivity) (by simp)
      have h5 := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (‖z‖ ^ 2 / R ^ 2 - 1))
        (Real.log_nonneg h3.le)
      rw [pointExponent, Real.log_pow]
      push_cast
      linarith
  have h2 : 1 ≤ (1 + ‖z‖) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by simp) (by norm_num)
  rw [pointFrame_apply, norm_mul, mul_comm]
  refine mul_le_mul (norm_le_pi_norm v i) ?_ (norm_nonneg _) (norm_nonneg _)
  split_ifs
  · simpa using h2
  · rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.2 h1

/-- The term of order zero of the operator. -/
theorem gaugePotential_pointFrame (hR : 0 < R) {z : ℂ} (hz : z ∈ upperHalf) (v : Vec) :
    gaugePotential (pointFrame R) 0 z v =
      (2 * deriv (pointExponent R) (‖z‖ ^ 2) * z : ℂ) • (v - headProj v) := by
  set N : Vec →L[ℝ] Vec := (.id ℂ Vec - headProj : Vec →L[ℂ] Vec).restrictScalars ℝ
  have h1 := (((contDiff_pointExponent hR).differentiable (by simp)
    (‖z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt).exp.smul_const N
  have h2 : HasFDerivAt (fun w => (pointFrame R w).restrictScalars ℝ) _ z :=
    h1.const_add (headProj.restrictScalars ℝ)
  refine ((isInvertible_of_bijective (bijective_pointFrame z)).inverse_apply_eq).2 ?_
  rw [h2.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalf z hz)]
  funext i
  rw [pointFrame_apply]
  simp only [N]
  rcases eq_or_ne i 0 with rfl | hi
  · simp [headProj]
  · simp [hi]
    linear_combination (2 * Complex.exp (pointExponent R (‖z‖ ^ 2)) *
      (deriv (pointExponent R) (‖z‖ ^ 2) : ℝ) * (v i - headProj v i)) * Complex.re_add_im z

theorem contDiffOn_gaugePotential_pointFrame (hR : 0 < R) :
    ContDiffOn ℝ ∞ (gaugePotential (pointFrame R) 0) upperHalf := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (2 * deriv (pointExponent R) (‖z‖ ^ 2) * z : ℂ) •
      (.id ℂ Vec - headProj : Vec →L[ℂ] Vec) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_pointExponent hR).deriv'.comp
      (contDiff_norm_sq ℝ)))).mul contDiff_id).smul contDiff_const
  exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp h1).contDiffOn.congr
    fun z hz => ContinuousLinearMap.ext fun v => gaugePotential_pointFrame hR hz v

/-- Far out the term of order zero is invariant under scaling. -/
theorem conj_smul_gaugePotential_pointFrame (hR : 0 < R) {z : ℂ} (hz : z ∈ upperHalf)
    (h : 2 * R < ‖z‖) : (starRingEnd ℂ) z • gaugePotential (pointFrame R) 0 z =
      consTerm 0 (fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 2 → ℂ)) z.arg := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < ‖z‖ by linarith).ne'
  have h1 : deriv (pointExponent R) (‖z‖ ^ 2) = (‖z‖ ^ 2)⁻¹ / 4 := by
    have h2 : pointExponent R =ᶠ[𝓝 (‖z‖ ^ 2)] fun t => Real.log t / 4 := by
      filter_upwards [lt_mem_nhds (show 2 * R ^ 2 < ‖z‖ ^ 2 by nlinarith)] with t ht using
        pointExponent_of_ge hR (le_of_lt ht)
    rw [h2.deriv_eq, deriv_div_const, Real.deriv_log]
  have h3 : (starRingEnd ℂ) z * (2 * ((‖z‖ ^ 2)⁻¹ / 4 : ℝ) * z) = 1 / 2 := by
    push_cast
    field_simp
    linear_combination 4 * Complex.conj_mul' z
  refine ContinuousLinearMap.ext fun v => ?_
  rw [smul_apply, gaugePotential_pointFrame hR hz, h1, consTerm_apply, smul_smul, h3]
  refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [headProj, Fin.tail]

/-- An end that is constant, half the identity on all coordinates but the first. -/
theorem isSlowEnd_half : IsSlowEnd (consTerm 0 fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 2 → ℂ)) 3 := by
  set T : ℝ → ℝ → Vec →L[ℝ] Vec := fun s => consTerm s fun _ => (1 / 2 + s) • .id ℝ (Fin 2 → ℂ)
  have h0 (s θ : ℝ) (v : Vec) :
      consTerm 0 (fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 2 → ℂ)) θ v + s • v = T s θ v := by
    rw [consTerm_apply, consTerm_apply]
    refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail, add_mul]
  have h1 {s : ℝ} (n : ℤ) (h : n < s) (h' : s < n + 1) : (∀ m : ℤ, s ≠ m) ∧ ⌊s⌋ = n := by
    refine ⟨fun m hm => ?_, Int.floor_eq_iff.2 ⟨h.le, h'⟩⟩
    rw [hm] at h h'
    norm_cast at h h'
    omega
  have h2 {s : ℝ} (n : ℤ) (h : n < s) (h' : s < n + 1) (hs : |s| < 1 / 2) :
      IsInvertibleEnd (T s) ∧ endIndex (T s) = n + 3 := by
    obtain ⟨h3, h4⟩ := h1 n h h'
    obtain ⟨h5, h6⟩ := h1 (s := 1 / 2 + s) 0 (by push_cast; linarith [(abs_lt.1 hs).1])
      (by push_cast; linarith [(abs_lt.1 hs).2])
    have h7 := endIndex_consTerm h5 (isInvertibleEnd_const h5)
    rw [← const_eq_consTerm, endIndex_const h5, h6] at h7
    obtain ⟨h8, h9⟩ := endIndex_consTerm h3 h7.1
    exact ⟨h8, by rw [h9, h7.2, h4]; ring⟩
  refine ⟨1 / 2, by norm_num, fun s ⟨hs, hs'⟩ => ?_⟩
  rw [show (fun θ => consTerm 0 (fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 2 → ℂ)) θ + s • .id ℝ Vec) = T s
      from funext fun θ => ContinuousLinearMap.ext (h0 s θ),
    show (fun θ => consTerm 0 (fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 2 → ℂ)) θ - s • .id ℝ Vec) = T (-s)
      from funext fun θ => ContinuousLinearMap.ext fun v => by
        simpa [sub_eq_add_neg] using h0 (-s) θ v]
  obtain ⟨h3, h4⟩ := h2 (s := s) 0 (by simpa) (by push_cast; linarith) (by rwa [abs_of_pos hs])
  obtain ⟨h5, h6⟩ := h2 (s := -s) (-1) (by push_cast; linarith) (by push_cast; linarith)
    (by rwa [abs_neg, abs_of_pos hs])
  exact ⟨h3, h4, h5, h6⟩

/-- The boundary condition is real. -/
theorem range_frame_pointOperator (s : ℝ) :
    range ((pointOperator R).frame s) = CR.realSubspace 3 := by
  refine Subset.antisymm ?_ fun v hv => ⟨fun i => (v i).re, funext fun i => ?_⟩
  · rintro _ ⟨v, rfl⟩ i
    exact Complex.ofReal_im _
  · exact Complex.ext rfl (hv i).symm

theorem frame_pointOperator_single (s : ℝ) (i : Fin 3) :
    (pointOperator R).frame s (Pi.single i 1) = Pi.single i 1 := by
  funext j
  change (((Pi.single i 1 : Fin 3 → ℝ) j : ℝ) : ℂ) = (Pi.single i 1 : Vec) j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

theorem hasIndex_pointOperator (hR : 0 < R) :
    ((pointOperator R).toProblem.problem (Pi.single 0 1)).HasIndex 3 := by
  have hB := contDiffOn_gaugePotential_pointFrame hR
  refine ⟨DiscProblem.hasRadial_of_const (R := 2 * R + 1) (by simp) hB (fun s =>
      ⟨Pi.single 0 1, frame_pointOperator_single (R := R) s 0⟩) fun z hz h => ?_, fun j => j.elim0,
    fun _ => .id ℂ Vec, fun _ => consTerm 0 fun _ => (1 / 2 : ℝ) • .id ℝ (Fin 2 → ℂ), fun _ => 3,
    DiscProblem.isGaugedBy_of_static (R := 2 * R + 1) (by positivity) hB contDiffOn_const
      (fun _ _ => Function.bijective_id) (fun s => ?_) contDiffOn_const (fun _ _ _ _ _ => rfl)
        fun z hz h => ?_,
    fun _ => isSlowEnd_half, rfl⟩
  · refine (gaugePotential_pointFrame hR hz _).trans ?_
    simp [headProj]
  · exact (range_frame_pointOperator (R := R) s).trans (image_id _).symm
  · rw [gaugePotential_of_eventuallyEq hz (Eventually.of_forall fun _ => rfl)]
    exact conj_smul_gaugePotential_pointFrame hR hz (by linarith)

/-- A solution whose value at `i` has no real part vanishes. -/
theorem eq_zero_of_standardForms (hR : 1 ≤ R) {ξ : ℂ → Vec}
    (hξ : ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) (pointOperator R).frame (Pi.single 0 1))
    (h : (pointOperator R).operator ξ = 0) (h0 : ∀ i, standardForms i ξ = 0) : ξ = 0 := by
  obtain ⟨hz, hs, hb, -, a, ha⟩ := hξ
  obtain ⟨C, hC⟩ := exists_norm_le_of_ends hs.continuousOn <| Option.rec
    (by
      obtain ⟨S, hS⟩ := ha.exists_norm_lt one_pos
      refine ⟨1 + ‖a • (Pi.single 0 1 : Vec)‖, S, fun w hw h => ?_⟩
      have h1 := (norm_add_le _ _).trans (add_le_add_left (hS w hw h).le
        ‖a • (Pi.single 0 1 : Vec)‖)
      rwa [sub_add_cancel, ← endPoint_none (x := Fin.elim0)] at h1) fun i => i.elim0
  rw [puncturedHalf_elim0] at hs hC hz
  have hΦ := contDiff_pointFrame (R := R) (by linarith)
  have hΦb (z : ℂ) : Function.Bijective (pointFrame R z) := bijective_pointFrame z
  -- in the constant frame the solution is holomorphic, real on the boundary and grows slowly
  set η : ℂ → Vec := fun z => pointFrame R z (ξ z)
  have hη : ContDiffOn ℝ ∞ η upperHalf :=
    ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp hΦ).contDiffOn.clm_apply hs
  have h1 {z : ℂ} (hz : z ∈ upperHalf) :
      fderivWithin ℝ η upperHalf z 1 + Complex.I • fderivWithin ℝ η upperHalf z Complex.I = 0 := by
    have h2 := (congrFun (dbarOperator_gaugePotential hΦ.contDiffOn (fun z _ => hΦb z) 0 hs)
      z).symm.trans (congrFun h z)
    have h3 := ((isInvertible_of_bijective (hΦb z)).inverse_apply_eq.1 h2).trans (map_zero _)
    rwa [dbarOperator, if_pos (puncturedHalf_elim0.symm ▸ hz), Pi.zero_apply, zero_apply,
      add_zero] at h3
  have hre (s : ℝ) (i : Fin 3) : (η s i).im = 0 := by
    obtain ⟨v, hv⟩ := hb s fun i => i.elim0
    have h2 : ξ s i = v i := (congrFun hv i).symm
    simp only [η]
    rw [pointFrame_apply, h2]
    split_ifs <;> simp
  have h2 {z : ℂ} (hz : z ∈ upperHalf) (i : Fin 3) : η z i = η 0 i := by
    refine eq_const_of_equation (η := fun z => η z i) (C := C) (γ := 1 / 2) ?_ (fun z hz => ?_)
      (fun s => hre s i) (fun z hz => ?_) (by norm_num) (by norm_num) hz
    · exact (continuous_apply i).comp_continuousOn hη.continuousOn
    · have hn : upperHalf ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
        Complex.continuous_im).mem_nhds hz) fun w hw => (le_of_lt hw : 0 ≤ w.im)
      have hd := (hη.contDiffAt hn).differentiableAt (by simp)
      have h3 := congrFun (h1 (mem_of_mem_nhds hn)) i
      rw [fderivWithin_of_mem_nhds hn] at h3
      have h4 := hasFDerivAt_pi'.1 hd.hasFDerivAt i
      exact ⟨h4.differentiableAt, by rw [h4.fderiv]; exact h3⟩
    · exact (norm_pointFrame_le hR z _ i).trans
        (mul_le_mul_of_nonneg_right (hC z hz) (by positivity))
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have h3 (i : Fin 3) : η 0 i = 0 := by
    have h4 : η Complex.I i = ξ Complex.I i := by
      simp only [η]
      rw [pointFrame_apply, pointExponent_of_le (by linarith)
        (by simpa using hR.trans (le_abs_self R))]
      simp
    refine Complex.ext ?_ (by simpa using hre 0 i)
    rw [← h2 hI, h4]
    exact h0 i
  funext z
  by_cases hz' : z ∈ upperHalf
  · exact (hΦb z).1 ((funext fun i => (h2 hz' i).trans (h3 i)).trans (map_zero _).symm)
  · exact hz z hz'

/-- **The operator of a boundary point** has one end, which is slow and invariant under scaling, and
it is framed by the coordinates of the value at `i`. -/
theorem isCap_pointOperator (hR : 1 ≤ R) : (pointOperator R).IsCap (Pi.single 0 1) where
  isFramed := by
    have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
    set f : Fin 3 → ℂ →₀ (Vec →L[ℝ] ℝ) := fun i =>
      Finsupp.single Complex.I (Complex.reCLM.comp (.proj i))
    have hf (i : Fin 3) (ξ : ℂ → Vec) : ((f i).sum fun z ℓ => ℓ (ξ z)) = standardForms i ξ :=
      Finsupp.sum_single_index rfl
    have h1 := (hasIndex_pointOperator (R := R) (by linarith)).isFramedBy (f := f)
      (fun i z hz => ?_) fun ξ hξ p h h' =>
        ⟨eq_zero_of_standardForms hR hξ ((add_zero _).symm.trans h) fun i => hf i ξ ▸ h' i,
          funext fun j => j.elim0⟩
    · simp only [hf] at h1
      refine ⟨contDiff_const, fun s => ?_, contDiffOn_gaugePotential_pointFrame (by linarith), h1⟩
      simp only [frame_pointOperator_single]
      exact Pi.linearIndependent_single_one (Fin 3) ℂ
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
      exact puncturedHalf_elim0.symm ▸ hI
  exists_isStatic := by
    refine ⟨2 * R + 1, by positivity, fun _ _ => rfl, fun _ _ => rfl, fun z hz h t ht => ?_⟩
    have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have h1 := conj_smul_gaugePotential_pointFrame (R := R) (z := t * z) (by linarith)
      (by simpa [upperHalf] using mul_nonneg (by linarith : (0 : ℝ) ≤ t) hz) (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        nlinarith)
    have h2 := h1.trans (conj_smul_gaugePotential_pointFrame (R := R) (by linarith) hz
      (by linarith)).symm
    rw [map_mul, Complex.conj_ofReal, mul_comm, mul_smul] at h2
    exact smul_right_injective (Vec →L[ℝ] Vec) (r := (starRingEnd ℂ) z) (by simpa using h0) h2
  hasIndex := hasIndex_pointOperator (by linarith)

end KnotContact

end
