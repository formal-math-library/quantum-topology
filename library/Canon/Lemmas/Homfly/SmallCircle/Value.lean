/-
The value of a small circle beside a strand, in the skein of the crossing and curl relations.
-/
import Canon.Homfly.CrossingCurlSkein
import Canon.Lemmas.Homfly.SmallCircle.Pictures
import Canon.Lemmas.Links2.TangentHalfSpace
import Canon.Lemmas.Skein.SqrtSign

/-!
# A small circle beside a strand

Changing the crossing of a curl in a strand gives the other curl and smoothing it leaves a small
circle beside the strand, while each curl is a turn of the parallel.  So the crossing and curl
relations give the circle the value `(v⁻¹ - v) / z`, in every tangle with a strand.

## Main results

* `Homfly.SmallCircle.exists_circle_beside`: the circle in a cube about a piece of the strand.
-/

noncomputable section

namespace Homfly.SmallCircle

open Set Skein Skein.StripSurgery Skein.Curl FurtherTheory.CrossingCurl
open scoped ContDiff

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {F Qin Qout : Set ℂ} {ψ : E3 → E3}
  {L : FramedCurves}

section Classes

variable (hL : IsSurfaceTangle F Qin Qout L) (hψ : IsStraightIn F ψ L)

/-- The class of the tangle with a strip and loops in place of the strand. -/
abbrev cls {m : ℕ} {S : ℝ × ℝ → E3} {ℓ : Fin m → ℝ × ℝ → E3} (h : IsStripOn 0 S ℓ) :
    CrossingCurlSkein F x v z Qin Qout :=
  CrossingCurlSkein.mk x v z ⟨_, isSurfaceTangle_insert hL hψ h⟩

/-- Isotopic strips have one class in the skein. -/
theorem cls_eq {m : ℕ} {S₀ S₁ : ℝ × ℝ → E3} {ℓ₀ ℓ₁ : Fin m → ℝ × ℝ → E3}
    (h : StripIsotopic S₀ ℓ₀ S₁ ℓ₁) (h₀ : IsStripOn 0 S₀ ℓ₀) (h₁ : IsStripOn 0 S₁ ℓ₁) :
    cls x v z hL hψ h₀ = cls x v z hL hψ h₁ :=
  congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
    (Quot.sound (isotopic_insert hL hψ h h₀ h₁))

/-- A smaller cube in the cube of the strand is a chart of the surface. -/
theorem IsStraightIn.isChartIn (hψ : IsStraightIn F ψ L) {φ : E3 → E3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hsub : φ '' standardBall ⊆ standardBall) : IsChartIn (thickening F) fun p => ψ (φ p) := by
  refine ⟨hψ.ball.comp_euclidean hφ hsub, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hψ.subset (mem_image_of_mem _ (hsub (mem_image_of_mem _ hp)))

/-- The crossing relation at the crossing of the curl. -/
theorem crossing_curl :
    (↑x⁻¹ : R) • cls x v z hL hψ (isStripOn_curlStrip 1 (Or.inl rfl)) -
        (x : R) • cls x v z hL hψ (isStripOn_curlStrip (-1) (Or.inr rfl)) =
      z • cls x v z hL hψ (isStripOn_bump_squareLoop_first.mono zero_le_one) := by
  obtain ⟨hp, hm, hz, hpm, hpz⟩ := curl_pictures
  have hP := isStripOn_curlStrip 1 (Or.inl rfl)
  have hM := isStripOn_curlStrip (-1) (Or.inr rfl)
  have hZ := isStripOn_bump_squareLoop_first.mono (zero_le_one (α := ℝ))
  have hd : Differentiable ℝ crossChart :=
    isOrientedBall_crossChart.1.contDiff.differentiable (by simp)
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Or.inl ⟨fun p => ψ (crossChart p), _, _, _,
    hψ.isChartIn isOrientedBall_crossChart crossChart_image_subset,
    showsPicture_insert hL hψ hP hd crossChart_image_subset hp,
    showsPicture_insert hL hψ hM hd crossChart_image_subset hm,
    showsPicture_insert hL hψ hZ hd crossChart_image_subset hz,
    agreeOff_insert hL hψ hP hM hpm, agreeOff_insert hL hψ hP hZ hpz, rfl⟩

/-- The cube of a turn lies in the standard cube. -/
theorem turnChart_image_subset : turnChart '' standardBall ⊆ standardBall := by
  intro p hp
  obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := mem_turnChart_image.1 hp
  intro i
  fin_cases i
  exacts [abs_le.2 ⟨(by linarith : (-3 : ℝ) ≤ p 0), (by linarith : p 0 ≤ 3)⟩, h1, h2]

/-- One more turn of the parallel is the curl relation. -/
theorem turn_curl (k : ℤ) :
    cls x v z hL hψ ((isStripOn_turnAngleSucc k Fin.elim0).mono zero_le_one) =
      ((x : R) * ↑v⁻¹) • cls x v z hL hψ ((isStripOn_turnAngle k Fin.elim0).mono zero_le_one) := by
  obtain ⟨h1, h0, h⟩ := turn_pictures k
  have hT := (isStripOn_turnAngleSucc k Fin.elim0).mono (zero_le_one (α := ℝ))
  have hT' := (isStripOn_turnAngle k Fin.elim0).mono (zero_le_one (α := ℝ))
  have hd : Differentiable ℝ turnChart :=
    isOrientedBall_turnChart.1.contDiff.differentiable (by simp)
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Or.inr ⟨fun p => ψ (turnChart p), _, _,
    hψ.isChartIn isOrientedBall_turnChart turnChart_image_subset,
    showsPicture_insert hL hψ hT hd turnChart_image_subset h1,
    showsPicture_insert hL hψ hT' hd turnChart_image_subset h0, agreeOff_insert hL hψ hT hT' h, rfl⟩

/-- The two curls are the strand times `x v⁻¹` and times its inverse. -/
theorem curl_values :
    cls x v z hL hψ (isStripOn_curlStrip 1 (Or.inl rfl)) = ((x * v⁻¹ : Rˣ) : R) •
        cls x v z hL hψ ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) ∧
      cls x v z hL hψ (isStripOn_curlStrip (-1) (Or.inr rfl)) = (((x * v⁻¹)⁻¹ : Rˣ) : R) •
        cls x v z hL hψ ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) := by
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
  have hB := stripIsotopic_angleStrip (k := -1) contDiff_angle_neg (contDiff_turnAngle (-1))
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
  · rw [cls_eq x v z hL hψ (hK.trans hA) _
      ((isStripOn_turnAngleSucc 0 Fin.elim0).mono zero_le_one), turn_curl, Units.val_mul]
  · rw [cls_eq x v z hL hψ (hKm.trans hB) _ ((isStripOn_turnAngle (-1) Fin.elim0).mono zero_le_one),
      ← cls_eq x v z hL hψ hC ((isStripOn_turnAngleSucc (-1) Fin.elim0).mono zero_le_one) _,
      turn_curl, smul_smul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]

/-- The value of the ring beside the straight strand. -/
theorem ring_value : ∃ h : IsStripOn 0 flatStrip fun _ : Fin 1 => ring (-(1 / 4)) (1 / 16) Real.pi,
    z • cls x v z hL hψ h = ((↑v⁻¹ : R) - v) •
      cls x v z hL hψ isStripOn_flatStrip := by
  obtain ⟨S, ℓ, -, -, -, hu, -, -, h1, h1'⟩ := stripIsotopic_ring
  have hR : IsStripOn 0 flatStrip fun _ : Fin 1 => ring (-(1 / 4)) (1 / 16) Real.pi := by
    have := hu 1 (by norm_num)
    rwa [h1, h1'] at this
  refine ⟨hR, ?_⟩
  obtain ⟨hp, hm⟩ := curl_values x v z hL hψ
  have hrel := crossing_curl x v z hL hψ
  have e : angleStrip (turnAngle 0) = flatStrip := by
    funext q
    simp [angleStrip, turnAngle, flatStrip]
  rw [hp, hm, smul_smul, smul_smul, ← sub_smul,
    cls_eq x v z hL hψ (stripIsotopic_squareLoop.trans stripIsotopic_ring) _ hR] at hrel
  rw [← hrel]
  simp only [e]
  congr 1
  rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, Units.inv_mul_cancel_left,
    mul_left_comm, Units.mul_inv, mul_one]

end Classes

/-- With the straight strip in place of the strand the tangle has the same framed points. -/
theorem points_insert_flatStrip (hL : IsSurfaceTangle F Qin Qout L) (hψ : IsStraightIn F ψ L) :
    (insert ψ L flatStrip (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)).points = L.points := by
  have hf : ∀ t, coreFibre flatStrip t =
      fibre !₂[t, 0, 0] (deriv (fun t : ℝ => (!₂[t, 0, 0] : E3)) t) (twistFrame 0 t) := fun t => by
    have e : angleStrip (fun _ => 0) = flatStrip := by
      funext q
      simp [angleStrip, flatStrip]
    rw [← e, coreFibre_angleStrip contDiff_const, AxisStrands.deriv_lineCurve,
      AxisStrands.toLp_eq_vec]
    simp [twistFrame, AxisStrands.toLp_eq_vec]
  have hpts : (ofStrips flatStrip (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)).points ∩
      Prod.fst ⁻¹' standardBall = twistedStrand 0 ∩ Prod.fst ⁻¹' standardBall := by
    ext q
    rw [mem_points_inter isStripOn_flatStrip]
    simp only [hf, IsEmpty.exists_iff, or_false]
    constructor
    · rintro ⟨t, ht, hq⟩
      refine ⟨mem_framedPointsOn.2 ⟨t, mem_univ t, hq⟩, ?_⟩
      rw [mem_preimage, fst_of_mem_fibre hq]
      intro k
      fin_cases k <;> simp [ht]
    · rintro ⟨hq, hm⟩
      obtain ⟨t, -, hq⟩ := mem_framedPointsOn.1 hq
      rw [mem_preimage, fst_of_mem_fibre hq] at hm
      exact ⟨t, by simpa using hm 0, hq⟩
  rw [points_insert hL hψ isStripOn_flatStrip, hpts]
  exact (congrArg _ hψ.shows.symm).trans (sdiff_union_inter _ _)

/-- The cube of the ring lies in the interior of the standard cube. -/
theorem circleChart_image_subset : circleChart '' standardBall ⊆ interior standardBall := by
  rintro _ ⟨p, hp, rfl⟩
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have h2 := abs_le.1 (hp 2)
  refine Published2.mem_interior_standardBall fun k => abs_lt.2 ?_
  fin_cases k <;> constructor <;> simp [circleChart] <;> linarith

/-- Maps of space that agree on the cube have the same differentials there. -/
theorem fderiv_eq_of_eqOn {φ φ' : E3 → E3} (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ φ')
    (h : EqOn φ φ' standardBall) {p : E3} (hp : p ∈ standardBall) :
    fderiv ℝ φ p = fderiv ℝ φ' p := by
  have hu : UniqueDiffWithinAt ℝ standardBall p := uniqueDiffOn_convex convex_standardBall
    ⟨0, Published2.mem_interior_standardBall fun _ => by simp⟩ p hp
  rw [← (hφ p).fderivWithin hu, ← (hφ' p).fderivWithin hu, fderivWithin_congr h (h hp)]

/-- **A small circle beside a strand.** In every tangle that shows a straight strand in a cube over
the surface there is room for a trivial circle beside it in the cube, and the crossing and curl
relations give the circle the value `(v⁻¹ - v) / z`. -/
theorem exists_circle_beside (T : {L // IsSurfaceTangle F Qin Qout L})
    (hψ : IsChartIn (thickening F) ψ) (hT : ShowsPicture ψ (twistedStrand 0) T)
    (hend : Disjoint T.1.ends (ψ '' standardBall)) :
    ∃ (φ : E3 → E3) (T' : {L // IsSurfaceTangle F Qin Qout L}),
      IsChartIn (ψ '' interior standardBall) φ ∧ ShowsPicture φ ∅ T ∧
      ShowsPicture φ trivialCircle T' ∧ AgreeOff φ T T' ∧
      z • CrossingCurlSkein.mk x v z T' = ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z T := by
  obtain ⟨ψ', hb, hinj, he⟩ := hψ.1.exists_injective
  have him : ∀ s ⊆ standardBall, ψ' '' s = ψ '' s := fun s hs =>
    image_congr fun p hp => he p (hs hp)
  have hs : IsStraightIn F ψ' T := by
    refine ⟨hb, hinj, him _ subset_rfl ▸ hψ.2, ?_, him _ subset_rfl ▸ hend⟩
    rw [ShowsPicture, him _ subset_rfl]
    refine hT.trans (image_congr fun q hq => ?_)
    rw [he _ hq.2, fderiv_eq_of_eqOn (hb.1.contDiff.differentiable (by simp))
      (hψ.1.1.contDiff.differentiable (by simp)) he hq.2]
  obtain ⟨hR, hv⟩ := ring_value x v z T.2 hs
  obtain ⟨h0, h1, h2⟩ := ring_pictures
  have hd : Differentiable ℝ circleChart :=
    isOrientedBall_circleChart.1.contDiff.differentiable (by simp)
  have hsub := circleChart_image_subset.trans interior_subset
  have hp := points_insert_flatStrip T.2 hs
  have e : CrossingCurlSkein.mk x v z ⟨_, isSurfaceTangle_insert T.2 hs isStripOn_flatStrip⟩ =
      CrossingCurlSkein.mk x v z T :=
    congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
      (IsSurfaceTangle.mk_eq_of_points_eq _ _ hp)
  refine ⟨fun p => ψ' (circleChart p), ⟨_, isSurfaceTangle_insert T.2 hs hR⟩,
    ⟨hb.comp_euclidean isOrientedBall_circleChart hsub, ?_⟩, ?_,
    showsPicture_insert T.2 hs hR hd hsub h1, ?_, e ▸ hv⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [← him _ interior_subset]
    exact mem_image_of_mem _ (circleChart_image_subset (mem_image_of_mem _ hp))
  · have h := showsPicture_insert T.2 hs isStripOn_flatStrip hd hsub h0
    rwa [ShowsPicture, hp] at h
  · have h := agreeOff_insert T.2 hs isStripOn_flatStrip hR h2
    rwa [AgreeOff, hp] at h

end Homfly.SmallCircle
