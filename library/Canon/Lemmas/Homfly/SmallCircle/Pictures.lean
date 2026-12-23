/-
The pictures of the crossing and curl relations on strips with loops.
-/
import Canon.Lemmas.FurtherTheory.CrossingCurl.WalkFibres
import Canon.Lemmas.Homfly.SmallCircle.Points
import Canon.Lemmas.Homfly.SmallCircle.Ring
import Canon.Lemmas.Skein.Curl.Mirror

/-!
# The pictures of a curl, of its smoothing and of a turn

The strips of the two curls and of the smoothed curl show the crossings and the smoothing in one
small cube and agree outside it. A straight strip with one more turn and one with one turn less
show the two sides of the curl relation. The straight strip with a ring shows a circle beside it.

## Main results

* `Homfly.SmallCircle.curl_pictures`, `turn_pictures`, `ring_pictures`.
-/

noncomputable section

namespace Homfly.SmallCircle

open Set Homfly.AxisStrands Skein Skein.StripSurgery Skein.Curl Knot.BallCurve
  FurtherTheory.CrossingCurl
open scoped ContDiff

/-! ### The curl and its smoothing -/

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

/-- The strip of a strand with a curl of either handedness is a strip of the disc. -/
theorem isStripOn_curlStrip (ε : ℝ) (h : ε = 1 ∨ ε = -1) :
    IsStripOn 0 (curlStrip ε) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3) := by
  rcases h with rfl | rfl
  · convert (isStripOn_curl Fin.elim0).mono zero_le_one using 1
    simp [curlStrip, curl]
  · convert (isStripOn_curlMirror Fin.elim0).mono zero_le_one using 1
    simp [curlStrip, curlMirror]

/-- The two curls and the smoothed curl are the three terms of the crossing relation. -/
theorem curl_pictures :
    ShowsPicture crossChart positiveCrossing
        (ofStrips (curlStrip 1) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) ∧
      ShowsPicture crossChart negativeCrossing
        (ofStrips (curlStrip (-1)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) ∧
      ShowsPicture crossChart orientedSmoothing
        (ofStrips bump fun _ : Fin 1 => squareLoop 1 0 0) ∧
      AgreeOff crossChart (ofStrips (curlStrip 1) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
        (ofStrips (curlStrip (-1)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) ∧
      AgreeOff crossChart (ofStrips (curlStrip 1) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
        (ofStrips bump fun _ : Fin 1 => squareLoop 1 0 0) := by
  obtain ⟨hp, hp'⟩ := shows_and_diff (crossStrands 1 (Or.inl rfl)) (fun _ _ => rfl)
    (fun q => mem_points_curlStrip 1 (q := q))
  obtain ⟨hm, hm'⟩ := shows_and_diff (crossStrands (-1) (Or.inr rfl)) (fun _ _ => rfl)
    (fun q => mem_points_curlStrip (-1) (q := q))
  obtain ⟨hz, hz'⟩ := shows_and_diff smoothStrands (fun _ _ => rfl)
    (fun q => mem_points_bumpLoop (q := q))
  refine ⟨?_, ?_, ?_, hp'.trans hm'.symm, hp'.trans hz'.symm⟩
  · convert hp using 1
    ext q
    simp [crossStrands, positiveCrossing, overCurve_one, underCurve_one, Fin.exists_fin_two]
  · convert hm using 1
    ext q
    simp [crossStrands, negativeCrossing, overCurve_neg_one, underCurve_neg_one,
      Fin.exists_fin_two]
  · convert hz using 1
    ext q
    simp [smoothStrands, orientedSmoothing, Fin.exists_fin_two]

/-! ### Turns of the parallel -/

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

/-- The negated angle of a full twist is smooth. -/
theorem contDiff_angle_neg : ContDiff ℝ ∞ fun t => -twistAngle t :=
  contDiff_twistAngle.neg

/-- The framed points of the straight strand turned by the angle `θ`. -/
theorem points_turn {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (q : E3 × E3 × E3) :
    q ∈ (ofStrips (angleStrip θ) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)).points ↔
      ∃ t ∈ Icc (-6 : ℝ) 6, q ∈
        fibre (vec t 0 0) (vec 1 0 0) (vec 0 (-Real.sin (θ t)) (Real.cos (θ t))) := by
  rw [mem_points_ofStrips (contDiff_angleStrip hθ) fun j => j.elim0]
  simp only [coreFibre_angleStrip hθ, IsEmpty.exists_iff, or_false]

/-- A straight strip with one more turn and one with one turn less are the two terms of the curl
relation. -/
theorem turn_pictures (k : ℤ) :
    ShowsPicture turnChart (twistedStrand 1)
        (ofStrips (angleStrip (turnAngleSucc k)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) ∧
      ShowsPicture turnChart (twistedStrand 0)
        (ofStrips (angleStrip (turnAngle k)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) ∧
      AgreeOff turnChart
        (ofStrips (angleStrip (turnAngleSucc k)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
        (ofStrips (angleStrip (turnAngle k)) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) := by
  have hT := points_turn (contDiff_turnAngleSucc k)
  have hT' := points_turn (contDiff_turnAngle k)
  have hball : ∀ t : ℝ, vec t 0 0 ∈ turnChart '' standardBall ↔ t ∈ Icc (0 : ℝ) 2 := fun t => by
    rw [mem_turnChart_image]
    simp
  -- inside the cube: the twisted strands
  have himg : ∀ (j : ℤ) (u : ℝ), (fun q : E3 × E3 × E3 => (turnChart q.1,
      fderiv ℝ turnChart q.1 q.2.1, fderiv ℝ turnChart q.1 q.2.2)) ''
        fibre (!₂[u, 0, 0]) (vec 1 0 0) (twistFrame j u) =
      fibre (vec (1 + u / 3) 0 0) (vec 1 0 0) (twistFrame j u) := by
    intro j u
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
  have key : ∀ (j : ℤ) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ →
      (∀ t ∈ Icc (0 : ℝ) 2, vec 0 (-Real.sin (θ t)) (Real.cos (θ t)) =
        twistFrame j (3 * (t - 1))) →
      ShowsPicture turnChart (twistedStrand j)
        (ofStrips (angleStrip θ) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) := by
    intro j θ hθ hfr
    ext q
    simp only [mem_inter_iff, mem_preimage, points_turn hθ]
    constructor
    · rintro ⟨⟨t, -, hq⟩, hc⟩
      have ht : t ∈ Icc (0 : ℝ) 2 := (hball t).1 (fst_of_mem_fibre hq ▸ hc)
      rw [hfr t ht] at hq
      obtain ⟨p, hp, rfl⟩ := (himg j (3 * (t - 1))).symm.subset (by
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
      have hq := (himg j u).subset (mem_image_of_mem _ hp)
      rw [mem_preimage, fst_of_mem_fibre hp] at hpc
      have hu := abs_le.1 (hpc 0)
      simp at hu
      refine ⟨⟨1 + u / 3, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩, mem_image_of_mem _ ?_⟩
      · rw [hfr _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, show 3 * (1 + u / 3 - 1) = u by ring]
        exact hq
      · rw [fst_of_mem_fibre hp]
        exact hpc
  -- outside the cube: the same frames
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
  refine ⟨key 1 _ (contDiff_turnAngleSucc k) ?_, key 0 _ (contDiff_turnAngle k) ?_, ?_⟩
  · intro t ht
    rw [turnAngleSucc, turnAngle_of_nonneg k ht.1, twistFrame, toLp_eq_vec, add_comm,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    simp [twistAngle, mul_comm, mul_left_comm]
  · intro t ht
    rw [turnAngle_of_nonneg k ht.1, twistFrame, toLp_eq_vec, Real.cos_int_mul_two_pi]
    rw [Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩]
    simp
  · show _ \ _ = _ \ _
    ext q
    simp only [mem_sdiff, mem_preimage, hT, hT']
    refine ⟨?_, ?_⟩ <;>
    · rintro ⟨⟨t, ht, hq⟩, hc⟩
      have htc : t ∉ Icc (0 : ℝ) 2 := fun h => hc (fst_of_mem_fibre hq ▸ (hball t).2 h)
      obtain ⟨hs, hcs⟩ := hag t htc
      refine ⟨⟨t, ht, ?_⟩, hc⟩
      first
        | (rw [hs, hcs] at hq; exact hq)
        | (rw [hs, hcs]; exact hq)

/-! ### The ring -/

/-- The framed points of the ring are those of the trivial circle in its cube. -/
theorem coreFibre_ring (τ : ℝ) : coreFibre (ring (-(1 / 4)) (1 / 16) Real.pi) τ =
    pushPoints circleChart '' fibre (Knot.unknot 0 (2 * Real.pi * τ))
      (deriv (Knot.unknot 0) (2 * Real.pi * τ)) vertical := by
  have hd : ∀ p w, fderiv ℝ circleChart p w = !₂[w 0 / 16, -(w 1 / 16), -(w 2 / 16)] := by
    intro p w
    rw [circleChart_eq, (circleLin.hasFDerivAt.const_add _).fderiv]
    ext k
    fin_cases k <;>
      simp [circleLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] <;> ring
  have hv : deriv (Knot.unknot 0) (2 * Real.pi * τ) =
      !₂[-Real.sin (2 * Real.pi * τ), Real.cos (2 * Real.pi * τ), 0] :=
    (Knot.hasDerivAt_unknotCurve _).deriv
  rw [image_pushPoints_fibre, hd, hd, hv, coreFibre, coreField, (ring_vel _ _ _ _).1,
    (ring_vel _ _ _ _).2]
  refine Eq.trans ?_ (fibre_congr _ _ _ 0 Real.two_pi_pos (by positivity : 0 < Real.pi / 4))
  congr 1
  · rw [ring_core]
    show _ = circleChart (Knot.unknotCurve _)
    ext k
    fin_cases k <;> simp [circleChart, Knot.unknotCurve] <;> ring
  · ext k
    fin_cases k <;> simp <;> ring
  · have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * τ)
    ext k
    fin_cases k <;> simp [normal, vertical]
    linear_combination -(Real.pi / 64) * h1

/-- A straight strip with the ring shows a trivial circle, the strip alone shows nothing there. -/
theorem ring_pictures :
    ShowsPicture circleChart ∅ (ofStrips flatStrip (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) ∧
      ShowsPicture circleChart trivialCircle
        (ofStrips flatStrip fun _ : Fin 1 => ring (-(1 / 4)) (1 / 16) Real.pi) ∧
      AgreeOff circleChart (ofStrips flatStrip (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
        (ofStrips flatStrip fun _ : Fin 1 => ring (-(1 / 4)) (1 / 16) Real.pi) := by
  have hF := isStripOn_flatStrip.contDiff
  have h0 : ∀ q, q ∈ (ofStrips flatStrip (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)).points ↔
      ∃ t ∈ Icc (-6 : ℝ) 6, q ∈ coreFibre flatStrip t := fun q => by
    rw [mem_points_ofStrips hF fun j => j.elim0]
    simp
  have h1 : ∀ q, q ∈ (ofStrips flatStrip fun _ : Fin 1 =>
      ring (-(1 / 4)) (1 / 16) Real.pi).points ↔ (∃ t ∈ Icc (-6 : ℝ) 6, q ∈ coreFibre flatStrip t) ∨
        ∃ τ, q ∈ coreFibre (ring (-(1 / 4)) (1 / 16) Real.pi) τ := fun q => by
    rw [mem_points_ofStrips hF fun _ => contDiff_ring_const _ _ _]
    simp
  have hout : ∀ t q, q ∈ coreFibre flatStrip t → q.1 ∉ circleChart '' standardBall := by
    rintro t q hq ⟨c, hc, he⟩
    have h2 := congrArg (fun p : E3 => p 1) (he.trans (fst_of_mem_fibre hq))
    simp [circleChart, flatStrip] at h2
    linarith [(abs_le.1 (hc 1)).1]
  have hcube : ∀ θ, Knot.unknot 0 θ ∈ standardBall := fun θ => by
    show Knot.unknotCurve θ ∈ _
    have hc := Real.abs_cos_le_one θ
    have hs := Real.abs_sin_le_one θ
    intro k
    fin_cases k <;> simp [Knot.unknotCurve] <;> linarith
  have hin : ∀ τ q, q ∈ coreFibre (ring (-(1 / 4)) (1 / 16) Real.pi) τ →
      q.1 ∈ circleChart '' standardBall := by
    intro τ q hq
    rw [coreFibre_ring] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact mem_image_of_mem _ (fst_of_mem_fibre hp ▸ hcube _)
  refine ⟨?_, ?_, ?_⟩
  · ext q
    simp only [mem_inter_iff, h0, mem_preimage, empty_inter, image_empty, mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨t, -, hq⟩
    exact hout t q hq
  · ext q
    constructor
    · rintro ⟨hq, hm⟩
      rcases (h1 q).1 hq with ⟨t, -, hq⟩ | ⟨τ, hq⟩
      · exact absurd hm (hout t q hq)
      · rw [coreFibre_ring] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        refine ⟨p, ⟨mem_framedPointsOn.2 ⟨_, mem_univ _, hp⟩, ?_⟩, rfl⟩
        rw [mem_preimage, fst_of_mem_fibre hp]
        exact hcube _
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      obtain ⟨θ, -, hp⟩ := mem_framedPointsOn.1 hp
      have hq := mem_image_of_mem (pushPoints circleChart) hp
      rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp, ← coreFibre_ring] at hq
      exact ⟨(h1 _).2 (Or.inr ⟨_, hq⟩), hin _ _ hq⟩
  · ext q
    simp only [mem_sdiff, mem_preimage, h0, h1]
    refine ⟨fun ⟨hq, hm⟩ => ⟨Or.inl hq, hm⟩, ?_⟩
    rintro ⟨hq | ⟨τ, hq⟩, hm⟩
    exacts [⟨hq, hm⟩, absurd (hin τ q hq) hm]

end Homfly.SmallCircle
