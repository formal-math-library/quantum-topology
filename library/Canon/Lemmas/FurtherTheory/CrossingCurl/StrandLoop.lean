/-
The circle beside a strand with ends on the boundary, in the skein of the two relations.
-/
import Canon.Homfly.CrossingCurlSkein
import Canon.Lemmas.FurtherTheory.CrossingCurl.WalkFibres
import Canon.Lemmas.Skein.Curl.Mirror

/-!
# A circle beside a strand

Changing the crossing of a curl on a strand from `-6` to `6` gives the other curl, smoothing it
leaves a strand with a circle beside it, and each curl is a turn of the parallel. So in the skein
of the crossing and curl relations alone `z` times the strand with the circle is `v⁻¹ - v` times
the strand, over every ring.
-/

noncomputable section

namespace FurtherTheory.CrossingCurl

open Set Homfly Homfly.AxisStrands Skein Skein.StripSurgery Skein.Curl Knot.BallCurve
open scoped ContDiff

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {F : Set ℂ}

/-- The straight strand from `-6` to `6` with vertical parallel. -/
def straight : FramedCurves :=
  ⟨1, 0, fun _ => (fun τ => !₂[12 * τ - 6, 0, 0], fun _ => vertical), Fin.elim0⟩

/-- In the cube of the crossing a tangle shows the strands `S`, and outside it lies on the walk of
the curl, if those are its framed points. -/
theorem shows_and_diff {L : FramedCurves} (S : Strands 2) (hf : ∀ i t, S.field i t = vertical)
    (h : ∀ q, q ∈ L.points ↔ ((∃ u ∈ Icc (-3 : ℝ) 3, q ∈ cubeFibre (S.curve 0) u) ∨
      ∃ u ∈ Icc (-3 : ℝ) 3, q ∈ cubeFibre (S.curve 1) u) ∨
      ∃ Λ, Outer Λ ∧ q ∈ planarFibre cellK Λ) :
    ShowsPicture crossChart (⋃ i, framedPointsOn (S.curve i) (S.field i) univ) L ∧
      L.points \ Prod.fst ⁻¹' (crossChart '' standardBall) =
        {q | ∃ Λ, Outer Λ ∧ q ∈ planarFibre cellK Λ} := by
  have hd : ∀ p w, fderiv ℝ crossChart p w = (1 / 32 : ℝ) • w := fun p w => by
    have h : HasFDerivAt crossChart ((1 / 32 : ℝ) • ContinuousLinearMap.id ℝ E3) p :=
      ((hasFDerivAt_id p).const_smul (1 / 32 : ℝ)).const_add _
    rw [h.fderiv]
    rfl
  have hin : ∀ (i : Fin 2), ∀ q, ∀ u ∈ Icc (-3 : ℝ) 3, q ∈ cubeFibre (S.curve i) u →
      q.1 ∈ crossChart '' standardBall := fun i q u hu hq => by
    rw [fst_of_mem_fibre hq]
    exact mem_image_of_mem _ ((S.curve_mem_cube_iff i u).2 (abs_le.2 hu))
  have hout : ∀ q Λ, Outer Λ → q ∈ planarFibre cellK Λ → q.1 ∉ crossChart '' standardBall :=
    fun q Λ hΛ hq => by rw [fst_of_mem_fibre hq]; exact walkPoint_notMem hΛ
  have himg : ∀ (i : Fin 2) (u : ℝ), (fun q : E3 × E3 × E3 => (crossChart q.1,
      fderiv ℝ crossChart q.1 q.2.1, fderiv ℝ crossChart q.1 q.2.2)) ''
        fibre (S.curve i u) (deriv (S.curve i) u) (S.field i u) = cubeFibre (S.curve i) u := by
    intro i u
    simp only [hd]
    rw [image_fibre (φ := crossChart) (L := fun w => (1 / 32 : ℝ) • w) (fun p q => smul_add _ p q)
      (fun r p => smul_comm _ r p), hf]
    simpa [cubeFibre] using fibre_congr (crossChart (S.curve i u)) (deriv (S.curve i) u) vertical 0
      (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num : (0 : ℝ) < 1 / 32)
  constructor
  · ext q
    simp only [mem_inter_iff, mem_preimage, h]
    constructor
    · rintro ⟨(⟨u, hu, hq⟩ | ⟨u, hu, hq⟩) | ⟨Λ, hΛ, hq⟩, hc⟩
      · obtain ⟨p, hp, rfl⟩ := (himg 0 u).symm.subset hq
        exact ⟨p, ⟨mem_iUnion.2 ⟨0, mem_framedPointsOn.2 ⟨u, mem_univ _, hp⟩⟩, by
          rw [mem_preimage, fst_of_mem_fibre hp]
          exact (S.curve_mem_cube_iff 0 u).2 (abs_le.2 hu)⟩, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := (himg 1 u).symm.subset hq
        exact ⟨p, ⟨mem_iUnion.2 ⟨1, mem_framedPointsOn.2 ⟨u, mem_univ _, hp⟩⟩, by
          rw [mem_preimage, fst_of_mem_fibre hp]
          exact (S.curve_mem_cube_iff 1 u).2 (abs_le.2 hu)⟩, rfl⟩
      · exact absurd hc (hout q Λ hΛ hq)
    · rintro ⟨p, ⟨hp, hpc⟩, rfl⟩
      obtain ⟨i, hp⟩ := mem_iUnion.1 hp
      obtain ⟨u, -, hp⟩ := mem_framedPointsOn.1 hp
      rw [mem_preimage, fst_of_mem_fibre hp, S.curve_mem_cube_iff, abs_le] at hpc
      have hq := (himg i u).subset (mem_image_of_mem _ hp)
      refine ⟨Or.inl ?_, hin i _ u hpc hq⟩
      fin_cases i
      exacts [Or.inl ⟨u, hpc, hq⟩, Or.inr ⟨u, hpc, hq⟩]
  · ext q
    simp only [mem_sdiff, mem_preimage, h, mem_ofPred_eq]
    refine ⟨?_, fun ⟨Λ, hΛ, hq⟩ => ⟨Or.inr ⟨Λ, hΛ, hq⟩, hout q Λ hΛ hq⟩⟩
    rintro ⟨(⟨u, hu, hq⟩ | ⟨u, hu, hq⟩) | hq, hc⟩
    exacts [absurd (hin 0 q u hu hq) hc, absurd (hin 1 q u hu hq) hc, hq]

/-- In the cube of its crossing the strand with a curl shows the positive crossing. -/
theorem showsPicture_curl_pos : ShowsPicture crossChart positiveCrossing
    (ofStrips (curlStrip 1) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) := by
  convert (shows_and_diff (crossStrands 1 (Or.inl rfl)) (fun _ _ => rfl)
    fun q => mem_points_curlStrip 1 (q := q)).1 using 1
  ext q
  simp [crossStrands, positiveCrossing, overCurve_one, underCurve_one, Fin.exists_fin_two]

/-- In the cube of its crossing the strand with the mirror curl shows the negative crossing. -/
theorem showsPicture_curl_neg : ShowsPicture crossChart negativeCrossing
    (ofStrips (curlStrip (-1)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) := by
  convert (shows_and_diff (crossStrands (-1) (Or.inr rfl)) (fun _ _ => rfl)
    fun q => mem_points_curlStrip (-1) (q := q)).1 using 1
  ext q
  simp [crossStrands, negativeCrossing, overCurve_neg_one, underCurve_neg_one,
    Fin.exists_fin_two]

/-- In that cube the strand with a loop beside it shows the smoothed crossing. -/
theorem showsPicture_smoothing : ShowsPicture crossChart orientedSmoothing
    (ofStrips bump fun _ : Fin 1 => squareLoop 1 0 0) := by
  convert (shows_and_diff smoothStrands (fun _ _ => rfl)
    fun q => mem_points_bumpLoop (q := q)).1 using 1
  ext q
  simp [smoothStrands, orientedSmoothing, Fin.exists_fin_two]

/-- The two curls differ in the cube of the crossing alone. -/
theorem agreeOff_curl : AgreeOff crossChart
    (ofStrips (curlStrip 1) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
    (ofStrips (curlStrip (-1)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) :=
  (shows_and_diff (crossStrands 1 (Or.inl rfl)) (fun _ _ => rfl)
    fun q => mem_points_curlStrip 1 (q := q)).2.trans
  (shows_and_diff (crossStrands (-1) (Or.inr rfl)) (fun _ _ => rfl)
    fun q => mem_points_curlStrip (-1) (q := q)).2.symm

/-- The curl and the strand with the loop differ in the cube of the crossing alone. -/
theorem agreeOff_smoothing : AgreeOff crossChart
    (ofStrips (curlStrip 1) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
    (ofStrips bump fun _ : Fin 1 => squareLoop 1 0 0) :=
  (shows_and_diff (crossStrands 1 (Or.inl rfl)) (fun _ _ => rfl)
    fun q => mem_points_curlStrip 1 (q := q)).2.trans
  (shows_and_diff smoothStrands (fun _ _ => rfl) fun q => mem_points_bumpLoop (q := q)).2.symm

/-- The strip of a strand with a curl of either handedness is a strip of the disc. -/
theorem isStripOn_curlStrip (ε : ℝ) (h : ε = 1 ∨ ε = -1) :
    IsStripOn 0 (curlStrip ε) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3) := by
  rcases h with rfl | rfl
  · convert (isStripOn_curl Fin.elim0).mono zero_le_one using 1
    simp [curlStrip, curl]
  · convert (isStripOn_curlMirror Fin.elim0).mono zero_le_one using 1
    simp [curlStrip, curlMirror]

/-- Tangles with the same framed points have one class. -/
theorem mk_eq_of_points {Qin Qout : Set ℂ} {L L' : {L // IsSurfaceTangle F Qin Qout L}}
    (h : L.1.points = L'.1.points) :
    CrossingCurlSkein.mk x v z L = CrossingCurlSkein.mk x v z L' := by
  refine congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R))) (Quot.sound ?_)
  obtain ⟨⟨m, n, A, C⟩, hL⟩ := L
  exact ⟨m, n, fun _ i => (A i).1, fun _ i => (A i).2, fun _ j => (C j).1, fun _ j => (C j).2,
    fun i => ⟨(hL.1 i).1.comp contDiff_snd, (hL.1 i).2.1.comp contDiff_snd⟩,
    fun j => ⟨(hL.2.1 j).1.comp contDiff_snd, (hL.2.1 j).2.1.comp contDiff_snd⟩,
    fun _ _ => hL, rfl, h⟩

/-- Let `f` be a value of strips that is the same for isotopic strips and is multiplied by the unit
`a` by one more turn of the parallel. Then the two curls have the values of the flat strip times
`a` and times its inverse. -/
theorem _root_.RefinedNotions.CrossingCurl.curl_values_of_turn {V : Type*} [AddCommGroup V]
    [Module R V] {a : Rˣ}
    {f : ∀ {S : ℝ × ℝ → E3}, IsStripOn 0 S (Fin.elim0 : Fin 0 → ℝ × ℝ → E3) → V}
    (hf : ∀ {S₀ S₁ : ℝ × ℝ → E3}, StripIsotopic S₀ (Fin.elim0 : Fin 0 → ℝ × ℝ → E3) S₁ Fin.elim0 →
      ∀ h₀ h₁, f (S := S₀) h₀ = f (S := S₁) h₁)
    (hturn : ∀ k : ℤ, f ((isStripOn_turnAngleSucc k Fin.elim0).mono zero_le_one) =
      (a : R) • f ((isStripOn_turnAngle k Fin.elim0).mono zero_le_one)) :
    f (isStripOn_curlStrip 1 (Or.inl rfl)) =
        (a : R) • f ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) ∧
      f (isStripOn_curlStrip (-1) (Or.inr rfl)) =
        ((a⁻¹ : Rˣ) : R) • f ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) := by
  have hK : StripIsotopic (curlStrip 1) Fin.elim0 (angleStrip twistAngle) Fin.elim0 := by
    have e : curlStrip 1 = curl := by simp [curlStrip, curl]
    rw [e]
    exact stripIsotopic_curl Fin.elim0
  have hKm : StripIsotopic (curlStrip (-1)) Fin.elim0 (angleStrip fun t => -twistAngle t)
      Fin.elim0 := by
    have e : curlStrip (-1) = curlMirror := by simp [curlStrip, curlMirror]
    rw [e]
    exact stripIsotopic_curlMirror Fin.elim0
  have hA := stripIsotopic_angleStrip (k := 1) contDiff_twistAngle (contDiff_turnAngleSucc 0)
    (fun t ht => twistAngle_of_le (by linarith))
    (fun t ht => by rw [twistAngle_of_ge (by linarith)]; push_cast; ring)
    (fun t ht => by rw [turnAngleSucc_of_le 0 (by linarith), turnAngle_of_le 0 ht])
    (fun t ht => turnAngleSucc_of_ge 0 (by linarith)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)
  have hB := stripIsotopic_angleStrip (k := -1) contDiff_twistAngle.neg (contDiff_turnAngle (-1))
    (fun t ht => by rw [twistAngle_of_le (by linarith), neg_zero])
    (fun t ht => by rw [twistAngle_of_ge (by linarith)]; push_cast; ring)
    (fun t ht => turnAngle_of_le (-1) ht)
    (fun t ht => turnAngle_of_nonneg (-1) (by linarith)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)
  have hC := stripIsotopic_angleStrip (k := 0) (contDiff_turnAngleSucc (-1)) (contDiff_turnAngle 0)
    (fun t ht => by rw [turnAngleSucc_of_le (-1) (by linarith), turnAngle_of_le (-1) ht])
    (fun t ht => by rw [turnAngleSucc_of_ge (-1) (by linarith)]; push_cast; ring)
    (fun t ht => turnAngle_of_le 0 ht)
    (fun t ht => turnAngle_of_nonneg 0 (by linarith)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)
  constructor
  · rw [hf (hK.trans hA) _ ((isStripOn_turnAngleSucc 0 Fin.elim0).mono zero_le_one), hturn]
  · rw [hf (hKm.trans hB) _ ((isStripOn_turnAngle (-1) Fin.elim0).mono zero_le_one),
      ← hf hC ((isStripOn_turnAngleSucc (-1) Fin.elim0).mono zero_le_one) _,
      hturn, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The standard cube lies over the open disc of radius `6`. -/
private theorem norm_shadow_lt {p : E3} (h : p ∈ Skein.standardBall) : ‖shadow p‖ < 6 := by
  rw [Complex.norm_def, Real.sqrt_lt' (by norm_num), Complex.normSq_apply]
  have b : ∀ k, p k * p k ≤ 9 := fun k => by
    nlinarith [abs_le.1 (h k)]
  simp only [shadow]
  linarith [b 0, b 1]

/-- The disc of radius `6` lies in the interior of the surface. -/
private theorem isSurfaceTangle_ofStrips (hF : Metric.ball 0 6 ⊆ interior F) {m : ℕ}
    {S : ℝ × ℝ → E3} {ℓ : Fin m → ℝ × ℝ → E3} (h : IsStripOn 0 S ℓ) :
    IsSurfaceTangle F {-6} {6} (ofStrips S ℓ) := by
  have hfar : ∀ t, 3 < |t| → S (t, 0) = !₂[t, 0, 0] := fun t ht => by
    simpa using h.flat t 0 (by linarith)
  have hend : ∀ t : ℝ, 3 < |t| → S (t, 0) = onPlane (t : ℂ) := fun t ht => by
    rw [hfar t ht]
    ext k
    fin_cases k <;> simp [onPlane]
  have himm : ∀ t, Function.Injective (fderiv ℝ S (t, 0)) ∨ 2 < |t| := fun t => by
    by_cases ht : |t| ≤ 2
    · exact Or.inl (h.injective_fderiv t (abs_le.1 (ht.trans (by norm_num))) 0 (by simp))
    · exact Or.inr (not_le.1 ht)
  have hne : ∀ t r, coreVel S t ≠ 0 ∧ coreField S t ≠ r • coreVel S t := fun t r => by
    rcases himm t with hi | hi
    · exact coreField_ne_smul hi r
    · obtain ⟨hv, hf⟩ := core_flat h.flat hi
      rw [hv, hf]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · simpa using congrArg (fun p : E3 => p 0) e
      · have e0 := congrArg (fun p : E3 => p 0) e
        have e2 := congrArg (fun p : E3 => p 2) e
        simp [vertical] at e0 e2
  have hS := h.contDiff
  have hcube : ∀ t, |t| ≤ 3 → S (t, 0) ∈ Skein.standardBall := fun t ht =>
    h.mem t (abs_le.1 ht) 0 (by simp)
  have hout : ∀ t, 3 < |t| → S (t, 0) ∉ Skein.standardBall := fun t ht hm => by
    rw [hfar t ht] at hm
    have := hm 0
    simp at this
    linarith
  refine ⟨fun i => ⟨hS.comp (by fun_prop), ?_, fun τ _ => ?_⟩, fun j => ⟨?_, ?_, ?_, ?_, fun τ =>
    ?_⟩, fun i i' τ _ τ' _ he => ⟨Subsingleton.elim (α := Fin 1) i i', ?_⟩,
    fun j j' τ hτ τ' hτ' he => ?_, fun i j τ _ τ' he => ?_, fun i τ hτ => ?_, fun j τ => ?_,
    ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · exact contDiff_coreField hS |>.comp (by fun_prop)
  · show deriv (fun x => S (12 * x - 6, 0)) τ ≠ 0 ∧
      ∀ a : ℝ, coreField S (12 * τ - 6) ≠ a • deriv (fun x => S (12 * x - 6, 0)) τ
    rw [(hasDerivAt_scaled hS τ).deriv]
    exact ⟨smul_ne_zero (by norm_num) (hne _ 0).1, fun a => by
      rw [smul_smul]; exact (hne _ _).2⟩
  · exact (h.contDiff_loop j).comp (by fun_prop)
  · exact contDiff_coreField (h.contDiff_loop j)
  · exact fun τ => h.loop_add_one j τ 0
  · intro τ
    obtain ⟨h₁, h₂⟩ := coreVel_add_one (h.loop_add_one j) τ
    show coreField (ℓ j) (τ + 1) = coreField (ℓ j) τ
    simp only [coreField, h₁, h₂]
  · show deriv (fun x => ℓ j (x, 0)) τ ≠ 0 ∧
      ∀ a : ℝ, coreField (ℓ j) τ ≠ a • deriv (fun x => ℓ j (x, 0)) τ
    rw [(hasDerivAt_core (h.contDiff_loop j) τ).deriv]
    have := coreField_ne_smul (h.loop_injective_fderiv j τ 0 (by simp))
    exact ⟨(this 0).1, fun a => (this a).2⟩
  · have he' : S (12 * τ - 6, 0) = S (12 * τ' - 6, 0) := he
    suffices 12 * τ - 6 = 12 * τ' - 6 by linarith
    generalize 12 * τ - 6 = a, 12 * τ' - 6 = b at he'
    rcases le_or_gt |a| 3 with ha | ha <;> rcases le_or_gt |b| 3 with hb | hb
    · exact (h.inj a (abs_le.1 ha) b (abs_le.1 hb) 0 0 (by simp) (by simp) he').1
    · exact absurd (he' ▸ hcube a ha) (hout b hb)
    · exact absurd (he'.symm ▸ hcube b hb) (hout a ha)
    · rw [hfar a ha, hfar b hb] at he'
      simpa using congrArg (fun p : E3 => p 0) he'
  · obtain ⟨hj, -, k, hk⟩ := h.loop_inj j j' τ 0 τ' 0 (by simp) (by simp) he
    refine ⟨hj, ?_⟩
    have h1 : (k : ℝ) < 1 := by linarith [hτ.1, hτ'.2]
    have h2 : (-1 : ℝ) < k := by linarith [hτ.2, hτ'.1]
    obtain rfl : k = 0 := by
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      omega
    simpa using hk.symm
  · have he' : S (12 * τ - 6, 0) = ℓ j (τ', 0) := he
    rcases le_or_gt |12 * τ - 6| 3 with ha | ha
    · exact h.loop_ne j τ' 0 _ (abs_le.1 ha) 0 (by simp) (by simp) he'.symm
    · exact hout _ ha (he' ▸ h.loop_mem j τ' 0 (by simp))
  · refine hF ?_
    rw [mem_ball_zero_iff]
    show ‖shadow (S (12 * τ - 6, 0))‖ < 6
    rcases le_or_gt |12 * τ - 6| 3 with ha | ha
    · exact norm_shadow_lt (hcube _ ha)
    · have e0 : S (12 * τ - 6, 0) 0 = 12 * τ - 6 := by simp [hfar _ ha]
      have e1 : S (12 * τ - 6, 0) 1 = 0 := by simp [hfar _ ha]
      rw [Complex.norm_def, Real.sqrt_lt' (by norm_num), Complex.normSq_apply]
      simp only [shadow]
      rw [e0, e1]
      nlinarith [mul_pos hτ.1 (sub_pos.2 hτ.2)]
  · refine hF ?_
    rw [mem_ball_zero_iff]
    exact norm_shadow_lt (h.loop_mem j τ 0 (by simp))
  · have e : S (12 * 0 - 6, 0) = onPlane (-6) := by
      rw [show (12 * 0 - 6 : ℝ) = -6 by norm_num, hend (-6) (by norm_num)]
      simp
    show range (fun _ : Fin 1 => S (12 * 0 - 6, 0)) = _
    rw [range_const, image_singleton, e]
  · have e : S (12 * 1 - 6, 0) = onPlane 6 := by
      rw [show (12 * 1 - 6 : ℝ) = 6 by norm_num, hend 6 (by norm_num)]
      simp
    show range (fun _ : Fin 1 => S (12 * 1 - 6, 0)) = _
    rw [range_const, image_singleton, e]
  · exact (core_flat h.flat (by norm_num : (2 : ℝ) < |12 * 0 - 6|)).2
  · exact (core_flat h.flat (by norm_num : (2 : ℝ) < |12 * 1 - 6|)).2

/-- The normals along the cores of a smooth family of strips form a smooth family. -/
private theorem contDiff_coreField_family {H : ℝ → ℝ × ℝ → E3}
    (hH : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => H q.1 q.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => coreField (H p.1) p.2 := by
  have key : ∀ a b : ℝ × ℝ → E3, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun p => normal (a p) (b p) := by
    intro a b ha hb
    have ha' := contDiff_euclidean.1 ha
    have hb' := contDiff_euclidean.1 hb
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [normal] <;>
    first
      | fun_prop
      | (repeat' first
          | exact ha' _
          | exact hb' _
          | exact contDiff_const
          | apply ContDiff.sub
          | apply ContDiff.add
          | apply ContDiff.mul
          | apply ContDiff.neg)
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (H p.1) (p.2, (0 : ℝ)) :=
    ContDiff.fderiv (f := fun p : ℝ × ℝ => H p.1) (g := fun p : ℝ × ℝ => (p.2, (0 : ℝ)))
      (hH.comp (by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.1, q.2)))
      (by fun_prop) (by first | exact_mod_cast le_top | simp)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => coreVel (H p.1) p.2 := hd.clm_apply contDiff_const
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => acrossVel (H p.1) p.2 := hd.clm_apply contDiff_const
  have hn := key _ _ hc ha
  have hn' := key _ _ ha hc
  simp only [coreField]
  first
    | exact hn
    | exact hn.const_smul _
    | exact hn.const_smul (4 : ℝ)
    | exact contDiff_const.smul hn
    | exact hn'
    | exact hn'.const_smul _
    | exact hn.neg
    | exact hn'.neg
    | exact key _ _ hc (ha.const_smul _)
    | exact key _ _ (hc.const_smul _) ha
    | (have hc' := contDiff_euclidean.1 hc
       have ha' := contDiff_euclidean.1 ha
       refine contDiff_euclidean.2 fun k => ?_
       fin_cases k <;> simp [normal] <;>
       (repeat' first
          | exact hc' _
          | exact ha' _
          | exact contDiff_const
          | apply ContDiff.sub
          | apply ContDiff.add
          | apply ContDiff.mul
          | apply ContDiff.neg
          | apply ContDiff.div_const))

/-- Isotopic strips give isotopic tangles. -/
private theorem isotopic_ofStrips (hF : Metric.ball 0 6 ⊆ interior F) {m : ℕ}
    {S₀ S₁ : ℝ × ℝ → E3} {ℓ₀ ℓ₁ : Fin m → ℝ × ℝ → E3} (h : StripIsotopic S₀ ℓ₀ S₁ ℓ₁)
    (h₀ : IsStripOn 0 S₀ ℓ₀) (h₁ : IsStripOn 0 S₁ ℓ₁) :
    FramedCurves.Isotopic (IsSurfaceTangle F {-6} {6})
      ⟨ofStrips S₀ ℓ₀, isSurfaceTangle_ofStrips hF h₀⟩
      ⟨ofStrips S₁ ℓ₁, isSurfaceTangle_ofStrips hF h₁⟩ := by
  obtain ⟨H, Λ, hH, -, hΛ, hs, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨1, m, fun s _ t => H s (12 * t - 6, 0), fun s _ t => coreField (H s) (12 * t - 6),
    fun s j t => Λ s j (t, 0), fun s j => coreField (Λ s j), fun _ => ⟨?_, ?_⟩,
    fun j => ⟨?_, ?_⟩, fun s hs' => isSurfaceTangle_ofStrips (S := H s) (ℓ := Λ s) hF
      (by first | exact hs s hs' | exact hs s), rfl, rfl⟩
  · exact hH.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 12 * p.2 - 6, (0 : ℝ)))
  · exact ((contDiff_coreField_family hH).comp
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 12 * p.2 - 6)) :)
  · exact (hΛ j).comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ)))
  · exact contDiff_coreField_family (H := fun s => Λ s j) (hΛ j)

section Classes

variable (hF : Metric.ball 0 6 ⊆ interior F)

/-- The class of the tangle of a strip with loops. -/
abbrev cls {m : ℕ} {S : ℝ × ℝ → E3} {ℓ : Fin m → ℝ × ℝ → E3} (h : IsStripOn 0 S ℓ) :
    CrossingCurlSkein F x v z {-6} {6} :=
  CrossingCurlSkein.mk x v z ⟨_, isSurfaceTangle_ofStrips hF h⟩

/-- Isotopic strips have one class in the skein. -/
theorem cls_eq {m : ℕ} {S₀ S₁ : ℝ × ℝ → E3} {ℓ₀ ℓ₁ : Fin m → ℝ × ℝ → E3}
    (h : StripIsotopic S₀ ℓ₀ S₁ ℓ₁) (h₀ : IsStripOn 0 S₀ ℓ₀) (h₁ : IsStripOn 0 S₁ ℓ₁) :
    cls x v z hF h₀ = cls x v z hF h₁ :=
  congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
    (Quot.sound (isotopic_ofStrips hF h h₀ h₁))

/-- The crossing relation at the crossing of the curl. -/
theorem crossing_curl :
    (↑x⁻¹ : R) • cls x v z hF (isStripOn_curlStrip 1 (Or.inl rfl)) -
        (x : R) • cls x v z hF (isStripOn_curlStrip (-1) (Or.inr rfl)) =
      z • cls x v z hF (isStripOn_bump_squareLoop_first.mono zero_le_one) := by
  have hchart : IsChartIn (thickening F) crossChart := ⟨isOrientedBall_crossChart,
    crossChart_image_subset.trans fun p hp => hF (mem_ball_zero_iff.2 (norm_shadow_lt hp))⟩
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Or.inl ⟨crossChart, _, _, _, hchart, showsPicture_curl_pos, showsPicture_curl_neg,
    showsPicture_smoothing, agreeOff_curl, agreeOff_smoothing, rfl⟩

/-- The framed points of the straight strip turned by the angle `θ`. -/
theorem coreFibre_angleStrip {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (t : ℝ) :
    coreFibre (angleStrip θ) t =
      fibre (vec t 0 0) (vec 1 0 0) (vec 0 (-Real.sin (θ t)) (Real.cos (θ t))) := by
  have hS := contDiff_angleStrip hθ
  have hd := (hS.differentiable (by simp)).differentiableAt (x := (t, (0 : ℝ)))
  have hv : coreVel (angleStrip θ) t = vec 1 0 0 := by
    refine (hasDerivAt_core hS t).unique ?_
    have e : (fun y => angleStrip θ (y, 0)) = fun y => vec y 0 0 := funext fun y => by
      simp [angleStrip, toLp_eq_vec]
    rw [e]
    exact hasDerivAt_vec (hasDerivAt_id t) (hasDerivAt_const t 0) (hasDerivAt_const t 0)
  have hb : acrossVel (angleStrip θ) t =
      vec 0 (1 / 4 * Real.cos (θ t)) (1 / 4 * Real.sin (θ t)) := by
    ext k
    refine (Skein.StripSlide.hasDerivAt_snd_coord hd k).unique ?_
    fin_cases k
    · simpa [angleStrip] using hasDerivAt_const (0 : ℝ) t
    · simpa [angleStrip] using (((hasDerivAt_id (0 : ℝ)).div_const 4).mul_const (Real.cos (θ t)))
    · simpa [angleStrip] using (((hasDerivAt_id (0 : ℝ)).div_const 4).mul_const (Real.sin (θ t)))
  rw [coreFibre, coreField, hv, hb]
  congr 1
  · simp [angleStrip, toLp_eq_vec]
  · ext k
    fin_cases k <;> simp [normal]

/-- The framed points of the straight strand turned by the angle `θ`. -/
theorem points_turn {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (q : E3 × E3 × E3) :
    q ∈ (ofStrips (angleStrip θ) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)).points ↔
      ∃ t ∈ Icc (-6 : ℝ) 6, q ∈
        fibre (vec t 0 0) (vec 1 0 0) (vec 0 (-Real.sin (θ t)) (Real.cos (θ t))) := by
  rw [mem_points_ofStrips (contDiff_angleStrip hθ) fun j => j.elim0]
  simp only [coreFibre_angleStrip hθ, IsEmpty.exists_iff, or_false]

/-- The points of the axis in the cube about `(1, 0, 0)`. -/
theorem axis_mem_turnChart (t : ℝ) :
    vec t 0 0 ∈ turnChart '' standardBall ↔ t ∈ Icc (0 : ℝ) 2 := by
  rw [mem_turnChart_image]
  simp

/-- In the cube about `(1, 0, 0)` a strand whose field turns `j` times shows the twisted strand. -/
theorem showsPicture_angleStrip {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (j : ℤ)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 2, vec 0 (-Real.sin (θ t)) (Real.cos (θ t)) =
      twistFrame j (3 * (t - 1))) :
    ShowsPicture turnChart (twistedStrand j)
      (ofStrips (angleStrip θ) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) := by
  have himg : ∀ u : ℝ, (fun q : E3 × E3 × E3 => (turnChart q.1,
      fderiv ℝ turnChart q.1 q.2.1, fderiv ℝ turnChart q.1 q.2.2)) ''
        fibre (!₂[u, 0, 0]) (vec 1 0 0) (twistFrame j u) =
      fibre (vec (1 + u / 3) 0 0) (vec 1 0 0) (twistFrame j u) := by
    intro u
    have hd : ∀ p w : E3, fderiv ℝ turnChart p w = !₂[w 0 / 3, w 1, w 2] := fun p w => by
      ext k
      rw [fderiv_turnChart_apply]
      fin_cases k <;> simp
      ring
    simp only [hd]
    rw [image_fibre (φ := turnChart) (L := fun w : E3 => (!₂[w 0 / 3, w 1, w 2] : E3))]
    · have e1 : (!₂[vec 1 0 0 0 / 3, vec 1 0 0 1, vec 1 0 0 2] : E3) =
          (1 / 3 : ℝ) • vec 1 0 0 := by
        ext k; fin_cases k <;> simp
      have e2 : (!₂[twistFrame j u 0 / 3, twistFrame j u 1, twistFrame j u 2] : E3) =
          twistFrame j u := by
        ext k; fin_cases k <;> simp [twistFrame]
      have e3 : turnChart !₂[u, 0, 0] = vec (1 + u / 3) 0 0 := by
        ext k; fin_cases k <;> simp [turnChart]
      rw [e1, e2, e3]
      simpa using fibre_congr (vec (1 + u / 3) 0 0) (vec 1 0 0) (twistFrame j u) 0
        (by norm_num : (0 : ℝ) < 1 / 3) one_pos
    · intro p q; ext k; fin_cases k <;> simp [add_div]
    · intro r p; ext k; fin_cases k <;> simp [mul_div_assoc]
  ext q
  simp only [mem_inter_iff, mem_preimage, points_turn hθ]
  constructor
  · rintro ⟨⟨t, -, hq⟩, hc⟩
    have ht : t ∈ Icc (0 : ℝ) 2 := (axis_mem_turnChart t).1 (fst_of_mem_fibre hq ▸ hc)
    rw [hfr t ht] at hq
    obtain ⟨p, hp, rfl⟩ := (himg (3 * (t - 1))).symm.subset (by
      rw [show 1 + 3 * (t - 1) / 3 = t by ring]; exact hq)
    refine ⟨p, ⟨?_, ?_⟩, rfl⟩
    · refine mem_framedPointsOn.2 ⟨3 * (t - 1), mem_univ _, ?_⟩
      rw [deriv_lineCurve]
      exact hp
    · rw [mem_preimage, fst_of_mem_fibre hp]
      intro i
      fin_cases i <;> simp [abs_le]
      constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨p, ⟨hp, hpc⟩, rfl⟩
    obtain ⟨u, -, hp⟩ := mem_framedPointsOn.1 hp
    rw [deriv_lineCurve] at hp
    have hq := (himg u).subset (mem_image_of_mem _ hp)
    rw [mem_preimage, fst_of_mem_fibre hp] at hpc
    have hu := abs_le.1 (hpc 0)
    simp at hu
    refine ⟨⟨1 + u / 3, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩, mem_image_of_mem _ ?_⟩
    · rw [hfr _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, show 3 * (1 + u / 3 - 1) = u by ring]
      exact hq
    · rw [fst_of_mem_fibre hp]
      exact hpc

/-- With one more turn the strand shows the strand with one full twist. -/
theorem showsPicture_turnSucc (k : ℤ) : ShowsPicture turnChart (twistedStrand 1)
    (ofStrips (angleStrip (turnAngleSucc k)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) := by
  refine showsPicture_angleStrip (contDiff_turnAngleSucc k) 1 fun t ht => ?_
  rw [turnAngleSucc, turnAngle_of_nonneg k ht.1, twistFrame, toLp_eq_vec, add_comm,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  simp [twistAngle, mul_comm, mul_left_comm]

/-- Without it the strand shows the strand with the constant field. -/
theorem showsPicture_turn (k : ℤ) : ShowsPicture turnChart (twistedStrand 0)
    (ofStrips (angleStrip (turnAngle k)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) := by
  refine showsPicture_angleStrip (contDiff_turnAngle k) 0 fun t ht => ?_
  rw [turnAngle_of_nonneg k ht.1, twistFrame, toLp_eq_vec, Real.cos_int_mul_two_pi]
  rw [Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩]
  simp

/-- The additional turn lies in the cube. -/
theorem agreeOff_turn (k : ℤ) : AgreeOff turnChart
    (ofStrips (angleStrip (turnAngleSucc k)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
    (ofStrips (angleStrip (turnAngle k)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) := by
  have hag : ∀ t, t ∉ Icc (0 : ℝ) 2 → Real.sin (turnAngleSucc k t) = Real.sin (turnAngle k t) ∧
      Real.cos (turnAngleSucc k t) = Real.cos (turnAngle k t) := fun t ht => by
    rcases le_or_gt t (2 / 3) with h | h
    · rw [turnAngleSucc_of_le k h]
      exact ⟨rfl, rfl⟩
    · have h2 : 4 / 3 ≤ t := by
        by_contra h3
        exact ht ⟨by linarith, by linarith⟩
      rw [turnAngleSucc_of_ge k h2, turnAngle_of_nonneg k (by linarith),
        Real.cos_int_mul_two_pi, Real.cos_int_mul_two_pi]
      refine ⟨?_, rfl⟩
      rw [Real.sin_eq_zero_iff.2 ⟨2 * (k + 1), by push_cast; ring⟩,
        Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩]
  show _ \ _ = _ \ _
  ext q
  simp only [mem_sdiff, mem_preimage, points_turn (contDiff_turnAngleSucc k),
    points_turn (contDiff_turnAngle k)]
  refine ⟨?_, ?_⟩ <;>
  · rintro ⟨⟨t, ht, hq⟩, hc⟩
    have htc : t ∉ Icc (0 : ℝ) 2 := fun h =>
      hc (fst_of_mem_fibre hq ▸ (axis_mem_turnChart t).2 h)
    obtain ⟨hs, hcs⟩ := hag t htc
    refine ⟨⟨t, ht, ?_⟩, hc⟩
    first
      | (rw [hs, hcs] at hq; exact hq)
      | (rw [hs, hcs]; exact hq)

/-- One more turn of the parallel is the curl relation in the cube about `(1, 0, 0)`. -/
theorem turn_curl (k : ℤ) :
    cls x v z hF ((isStripOn_turnAngleSucc k Fin.elim0).mono zero_le_one) =
      ((x : R) * ↑v⁻¹) • cls x v z hF ((isStripOn_turnAngle k Fin.elim0).mono zero_le_one) := by
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Or.inr ⟨turnChart, _, _, ⟨isOrientedBall_turnChart, fun p hp =>
      hF (mem_ball_zero_iff.2 (norm_shadow_lt (turnChart_image_subset hp)))⟩,
    showsPicture_turnSucc k, showsPicture_turn k, agreeOff_turn k, rfl⟩

/-- Without a turn these are the framed points of the straight strand. -/
theorem points_turn_zero :
    (ofStrips (angleStrip (turnAngle 0)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)).points =
      straight.points := by
  have e : ∀ τ : ℝ, deriv (fun y => (!₂[12 * y - 6, 0, 0] : E3)) τ = (12 : ℝ) • vec 1 0 0 := by
    intro τ
    have h : HasDerivAt (fun y : ℝ => 12 * y - 6) 12 τ := by
      simpa using ((hasDerivAt_id τ).const_mul (12 : ℝ)).sub_const 6
    rw [funext fun y => toLp_eq_vec (12 * y - 6) 0 0,
      (hasDerivAt_vec h (hasDerivAt_const τ 0) (hasDerivAt_const τ 0)).deriv, smul_vec]
    norm_num
  have hfib : ∀ τ : ℝ, fibre !₂[12 * τ - 6, 0, 0] ((12 : ℝ) • vec 1 0 0) vertical =
      fibre (vec (12 * τ - 6) 0 0) (vec 1 0 0) (vec 0 (-Real.sin 0) (Real.cos 0)) := by
    intro τ
    rw [show vec 0 (-Real.sin 0) (Real.cos 0) = vertical by simp [vertical, toLp_eq_vec],
      toLp_eq_vec]
    simpa using fibre_congr (vec (12 * τ - 6) 0 0) (vec 1 0 0) vertical 0
      (by norm_num : (0 : ℝ) < 12) one_pos
  ext q
  rw [points_turn (contDiff_turnAngle 0)]
  simp only [turnAngle, Int.cast_zero, zero_mul, FramedCurves.points, straight, mem_union,
    mem_iUnion, mem_framedPointsOn, e, hfib, IsEmpty.exists_iff, or_false]
  constructor
  · rintro ⟨t, ht, hq⟩
    refine ⟨0, (t + 6) / 12, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rwa [show 12 * ((t + 6) / 12) - 6 = t by ring]
  · rintro ⟨-, τ, hτ, hq⟩
    exact ⟨12 * τ - 6, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hq⟩

/-- The two curls are the strand times `x v⁻¹` and times its inverse. -/
theorem curl_values :
    cls x v z hF (isStripOn_curlStrip 1 (Or.inl rfl)) = ((x * v⁻¹ : Rˣ) : R) •
        cls x v z hF ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) ∧
      cls x v z hF (isStripOn_curlStrip (-1) (Or.inr rfl)) = (((x * v⁻¹)⁻¹ : Rˣ) : R) •
        cls x v z hF ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) :=
  RefinedNotions.CrossingCurl.curl_values_of_turn (f := fun h => cls x v z hF h)
    (fun h h₀ h₁ => cls_eq x v z hF h h₀ h₁) fun k => by rw [turn_curl, Units.val_mul]

end Classes

/-- The flat fields of plane curves can be replaced by the vertical one. -/
theorem isSurfaceTangle_vertical {Qin Qout : Set ℂ} {m n : ℕ}
    {A : Fin m → (ℝ → E3) × (ℝ → E3)} {C : Fin n → (ℝ → E3) × (ℝ → E3)}
    (h : IsSurfaceTangle F Qin Qout ⟨m, n, A, C⟩) (hA : ∀ i t, (A i).1 t 2 = 0)
    (hC : ∀ j t, (C j).1 t 2 = 0) :
    IsSurfaceTangle F Qin Qout
      ⟨m, n, fun i => ((A i).1, fun _ => vertical), fun j => ((C j).1, fun _ => vertical)⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  have flat : ∀ γ : ℝ → E3, ContDiff ℝ ∞ γ → (∀ t, γ t 2 = 0) →
      ∀ t (a : ℝ), vertical ≠ a • deriv γ t := fun γ hγ h0 t a e => by
    have hd := (hγ.differentiable (by simp)).differentiableAt.hasDerivAt (x := t)
    have h' := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    have e2 : deriv γ t 2 = 0 := h'.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall h0))
    simpa [vertical, e2] using congrArg (fun p : E3 => p 2) e
  exact ⟨fun i => ⟨(h1 i).1, contDiff_const, fun t ht =>
      ⟨((h1 i).2.2 t ht).1, flat _ (h1 i).1 (hA i) t⟩⟩,
    fun j => ⟨(h2 j).1, contDiff_const, (h2 j).2.2.1, fun _ => rfl, fun t =>
      ⟨((h2 j).2.2.2.2 t).1, flat _ (h2 j).1 (hC j) t⟩⟩,
    h3, h4, h5, h6, h7, h8, h9, fun _ => ⟨rfl, rfl⟩⟩

/-- Along the bumped strand the parallel gives the framed points of the vertical one. -/
theorem coreField_bump (t : ℝ) :
    fibre (bump (t, 0)) (coreVel bump t) (coreField bump t) =
      fibre (bump (t, 0)) (coreVel bump t) vertical := by
  have hH : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ) := contDiff_const
  obtain ⟨hb, hd⟩ := acrossVel_strip isCurlWalk_cellZ hH t
  refine fibre_of_planar _ ?_ hb hd
  rw [bump, coreVel_strip isCurlWalk_cellZ hH]
  simp [walkVel]

/-- The core of the small square loop is the small flat circle. -/
theorem circle_core (τ : ℝ) : squareLoop 0 0 1 (τ, 0) =
    !₂[-(1 / 4) + 3 / 32 * Real.cos (2 * Real.pi * τ),
      -(1 / 4) - 3 / 32 * Real.sin (2 * Real.pi * τ), 0] := by
  rw [squareLoop_last]
  ext k
  fin_cases k <;> simp [circleChart, flatRing] <;> ring

/-- Along the small circle the parallel gives the framed points of the vertical one. -/
theorem coreField_circle (τ : ℝ) :
    fibre (squareLoop 0 0 1 (τ, 0)) (coreVel (squareLoop 0 0 1) τ)
        (coreField (squareLoop 0 0 1) τ) =
      fibre (squareLoop 0 0 1 (τ, 0)) (coreVel (squareLoop 0 0 1) τ) vertical := by
  have hS : ContDiff ℝ ∞ (squareLoop 0 0 1) := isStripOn_bump_squareLoop_last.contDiff_loop 0
  have hd := (hS.differentiable (by simp)).differentiableAt (x := (τ, (0 : ℝ)))
  have h0 : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
  have hv : coreVel (squareLoop 0 0 1) τ = vec (3 / 32 * (-Real.sin (2 * Real.pi * τ) *
      (2 * Real.pi))) (-(3 / 32 * (Real.cos (2 * Real.pi * τ) * (2 * Real.pi)))) 0 := by
    refine (hasDerivAt_core hS τ).unique ?_
    rw [funext circle_core, funext fun y => toLp_eq_vec (-(1 / 4) + 3 / 32 *
      Real.cos (2 * Real.pi * y)) (-(1 / 4) - 3 / 32 * Real.sin (2 * Real.pi * y)) 0]
    exact hasDerivAt_vec ((h0.cos.const_mul _).const_add _) ((h0.sin.const_mul _).const_sub _)
      (hasDerivAt_const τ 0)
  have hb : acrossVel (squareLoop 0 0 1) τ =
      vec (1 / 32 * Real.cos (2 * Real.pi * τ)) (-(1 / 32 * Real.sin (2 * Real.pi * τ))) 0 := by
    ext k
    refine (Skein.StripSlide.hasDerivAt_snd_coord hd k).unique ?_
    simp only [squareLoop_last]
    have hr : HasDerivAt (fun s : ℝ => (3 / 2 + s / 2 : ℝ)) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add (3 / 2)
    fin_cases k
    · have := ((hr.mul_const (Real.cos (2 * Real.pi * τ))).div_const 16).const_add (-(1 / 4) : ℝ)
      convert this using 1
      · funext s; simp [circleChart, flatRing]
      · simp; ring
    · have := ((hr.mul_const (Real.sin (2 * Real.pi * τ))).div_const 16).const_sub (-(1 / 4) : ℝ)
      convert this using 1
      · funext s; simp [circleChart, flatRing]
      · simp; ring
    · simpa [circleChart, flatRing] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  refine fibre_of_planar _ (by rw [hv]; simp) (by rw [hb]; simp) ?_
  rw [hv, hb]
  simp
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * τ), Real.pi_pos]

/-- A small round circle beside a strand with its ends on the boundary, both plane diagrams
without crossings: the two relations give it the value `(v⁻¹ - v) / z`, over every ring. -/
theorem exists_circle_beside_strand (hF : Metric.ball 0 6 ⊆ interior F) :
    ∃ (γ C : ℝ → E3)
      (h : IsSurfaceTangle F {-6} {6} ⟨1, 0, fun _ => (γ, fun _ => vertical), Fin.elim0⟩)
      (h' : IsSurfaceTangle F {-6} {6}
        ⟨1, 1, fun _ => (γ, fun _ => vertical), fun _ => (C, fun _ => vertical)⟩)
      (h₀ : IsSurfaceTangle F {-6} {6} straight),
      (∀ t, γ t 2 = 0) ∧
      (∀ t, C t = !₂[-(1 / 4) + 3 / 32 * Real.cos (2 * Real.pi * t),
        -(1 / 4) - 3 / 32 * Real.sin (2 * Real.pi * t), 0]) ∧
      CrossingCurlSkein.mk x v z ⟨_, h⟩ = CrossingCurlSkein.mk x v z ⟨_, h₀⟩ ∧
      z • CrossingCurlSkein.mk x v z ⟨_, h'⟩ =
        ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z ⟨_, h⟩ := by
  have hb0 := (isStripOn_bump Fin.elim0).mono (zero_le_one (α := ℝ))
  have hb1 := isStripOn_bump_squareLoop_last.mono (zero_le_one (α := ℝ))
  have hγ : ∀ t, bump (12 * t - 6, 0) 2 = 0 := fun t => by
    rw [bump, strip_apply_two, zero_div]
  have hC : ∀ t, squareLoop 0 0 1 (t, 0) 2 = 0 := fun t => by simp [circle_core]
  have hT0 : IsSurfaceTangle F {-6} {6} straight := by
    have := isSurfaceTangle_vertical (isSurfaceTangle_ofStrips hF
      ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one)) (fun _ t => by
        show angleStrip (turnAngle 0) (12 * t - 6, 0) 2 = 0
        simp [angleStrip]) fun j => j.elim0
    convert this using 1
    simp only [straight, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
    exact ⟨funext fun _ => Prod.ext (funext fun t => by simp [angleStrip]) rfl,
      funext fun j => j.elim0⟩
  have hT : IsSurfaceTangle F {-6} {6} ⟨1, 0,
      fun _ => (fun t => bump (12 * t - 6, 0), fun _ => vertical), Fin.elim0⟩ := by
    have := isSurfaceTangle_vertical (isSurfaceTangle_ofStrips hF hb0) (fun _ => hγ)
      fun j => j.elim0
    convert this using 1
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
    exact funext fun j => j.elim0
  have hT' : IsSurfaceTangle F {-6} {6} ⟨1, 1,
      fun _ => (fun t => bump (12 * t - 6, 0), fun _ => vertical),
      fun _ => (fun t => squareLoop 0 0 1 (t, 0), fun _ => vertical)⟩ :=
    isSurfaceTangle_vertical (isSurfaceTangle_ofStrips hF hb1) (fun _ => hγ) fun _ => hC
  have hpb : ∀ t, deriv (fun y => bump (12 * y - 6, 0)) t = (12 : ℝ) • coreVel bump (12 * t - 6) :=
    fun t => (hasDerivAt_scaled hb0.contDiff t).deriv
  have hfib : ∀ t, fibre (bump (12 * t - 6, 0)) ((12 : ℝ) • coreVel bump (12 * t - 6))
      (coreField bump (12 * t - 6)) =
        fibre (bump (12 * t - 6, 0)) ((12 : ℝ) • coreVel bump (12 * t - 6)) vertical := fun t => by
    have h12 : (0 : ℝ) < 12 := by norm_num
    have a := fibre_congr (bump (12 * t - 6, 0)) (coreVel bump (12 * t - 6))
      (coreField bump (12 * t - 6)) 0 h12 one_pos
    have b := fibre_congr (bump (12 * t - 6, 0)) (coreVel bump (12 * t - 6)) vertical 0 h12 one_pos
    simp only [one_smul, zero_smul, add_zero] at a b
    rw [a, b, coreField_bump]
  have hcirc : ∀ t, fibre (squareLoop 0 0 1 (t, 0)) (deriv (fun y => squareLoop 0 0 1 (y, 0)) t)
      (coreField (squareLoop 0 0 1) t) =
      fibre (squareLoop 0 0 1 (t, 0)) (deriv (fun y => squareLoop 0 0 1 (y, 0)) t) vertical := by
    intro t
    rw [(hasDerivAt_core (hb1.contDiff_loop 0) t).deriv, coreField_circle]
  have eT : cls x v z hF hb0 = CrossingCurlSkein.mk x v z ⟨_, hT⟩ := by
    refine mk_eq_of_points x v z ?_
    ext q
    simp only [FramedCurves.points, ofStrips, mem_union, mem_iUnion, mem_framedPointsOn, hpb, hfib,
      IsEmpty.exists_iff]
  have eT' : cls x v z hF hb1 = CrossingCurlSkein.mk x v z ⟨_, hT'⟩ := by
    refine mk_eq_of_points x v z ?_
    ext q
    simp only [FramedCurves.points, ofStrips, mem_union, mem_iUnion, mem_framedPointsOn, hpb, hfib,
      hcirc]
  have e0 : cls x v z hF ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) =
      CrossingCurlSkein.mk x v z ⟨_, hT0⟩ := mk_eq_of_points x v z points_turn_zero
  have hbump : cls x v z hF hb0 =
      cls x v z hF ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) := by
    refine cls_eq x v z hF ?_ _ _
    have e : angleStrip (turnAngle 0) =
        fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : E3) := by
      funext q
      simp [angleStrip, turnAngle]
    rw [e]
    exact stripIsotopic_bump Fin.elim0
  refine ⟨_, _, hT, hT', hT0, hγ, circle_core, eT ▸ hbump.trans e0, ?_⟩
  obtain ⟨hp, hm⟩ := curl_values x v z hF
  have hrel := crossing_curl x v z hF
  rw [hp, hm, smul_smul, smul_smul, ← sub_smul, cls_eq x v z hF stripIsotopic_squareLoop _ hb1,
    eT', ← hbump, eT] at hrel
  rw [← hrel]
  congr 1
  rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, Units.inv_mul_cancel_left,
    mul_left_comm, Units.mul_inv, mul_one]

end FurtherTheory.CrossingCurl
