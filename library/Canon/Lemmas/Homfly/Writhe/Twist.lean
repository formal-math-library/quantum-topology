/-
The writhe of a framed link with one positive twist.
-/
import Canon.Lemmas.Homfly.Writhe.StandardPicture
import Canon.Lemmas.Homfly.Writhe.Reparam
import Canon.Lemmas.Homfly.Writhe.TwistAngle
import Canon.Lemmas.Homfly.Writhe.TwistFormula
import Canon.Lemmas.Homfly.AxisStrands

/-!
# The writhe at a twist

A framed link that shows one positive full twist has writhe one more than the framed link with
the straight field.

## Main results

* `Homfly.writhe_sub_of_twistedStrand`: the difference.
-/

noncomputable section

namespace Homfly

open Set Function Skein Knot.BallCurve
open scoped ContDiff InnerProductSpace

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace Writhe

/-- The strand along the first axis. -/
def axisStrand (x : ℝ) : R3 := vec x 0 0

/-- The velocity of the strand along the first axis. -/
theorem deriv_axisStrand (x : ℝ) : deriv axisStrand x = vec 1 0 0 :=
  (hasDerivAt_vec (hasDerivAt_id' x) (hasDerivAt_const x 0) (hasDerivAt_const x 0)).deriv

/-- The strand along the first axis meets the cube in its middle part. -/
theorem axisStrand_mem_iff (x : ℝ) : axisStrand x ∈ standardBall ↔ x ∈ Icc (-3 : ℝ) 3 := by
  simp [axisStrand, Skein.mem_standardBall_iff, abs_le]

/-- The angle of the twist. -/
def twistTurn (k : ℤ) (x : ℝ) : ℝ :=
  2 * Real.pi * k * Real.smoothTransition ((x + 1) / 2)

/-- The unit normal of the field of a twist. -/
theorem unitNormal_twistFrame (k : ℤ) (x : ℝ) :
    unitNormal (vec 1 0 0) (twistFrame k x) =
      vec 0 (-Real.cos (twistTurn k x)) (-Real.sin (twistTurn k x)) := by
  have h : Knot.cross (vec 1 0 0) (twistFrame k x) =
      vec 0 (-Real.cos (twistTurn k x)) (-Real.sin (twistTurn k x)) := by
    ext i
    fin_cases i <;> simp [Knot.cross, twistFrame, twistTurn]
  have hn : ‖vec 0 (-Real.cos (twistTurn k x)) (-Real.sin (twistTurn k x))‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec, neg_sq, neg_sq, zero_pow two_ne_zero,
      zero_add, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  rw [unitNormal, h, hn, inv_one, one_smul]

/-- The normal of a twist is the normal of the straight field turned by the angle of the twist. -/
theorem normalRot_twistFrame {p : ℝ} (hp : 0 < p) (x θ : ℝ) (k : ℤ)
    (hθ : θ = twistTurn 1 x + k * (2 * Real.pi)) :
    Knot.normalRot (p • vec 1 0 0) (Knot.normalPart (p • vec 1 0 0)
        (unitNormal (vec 1 0 0) (twistFrame 0 x))) θ =
      unitNormal (vec 1 0 0) (twistFrame 1 x) := by
  have h0 : twistTurn 0 x = 0 := by simp [twistTurn]
  rw [normalPart_smul hp.ne', unitNormal_twistFrame, unitNormal_twistFrame, h0, hθ,
    Knot.normalRot_add_int_mul, Knot.normalRot, normalQuarter_smul hp,
    Knot.normalPart_of_inner_eq_zero (by simp [inner_vec]), Knot.normalQuarter]
  have hn : ‖vec 1 0 0‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec]; simp
  have hc : Knot.cross (vec 1 0 0) (vec 0 (-Real.cos 0) (-Real.sin 0)) = vec 0 0 (-1) := by
    ext i; fin_cases i <;> simp [Knot.cross]
  rw [hc, hn, inv_one, one_smul]
  ext i
  fin_cases i <;> simp

end Writhe

variable {F : Set ℂ} {L : FramedCurves}

/-- A framed link that shows a twist, read off at one of its points in the cube. -/
theorem exists_eq_axis_of_showsPicture (hL : IsSurfaceTangle F ∅ ∅ L) {k : ℤ}
    (h : ShowsPicture id (twistedStrand k) L) :
    (∀ j u, (L.2.2.2 j).1 u ∈ standardBall → ∃ x ∈ Icc (-3 : ℝ) 3,
      (L.2.2.2 j).1 u = Writhe.axisStrand x ∧
      (∃ p > (0 : ℝ), deriv (L.2.2.2 j).1 u = p • vec 1 0 0) ∧
      Writhe.sideNormal (fun j => (L.2.2.2 j).1) (fun j => (L.2.2.2 j).2) j u =
        Writhe.unitNormal (vec 1 0 0) (twistFrame k x)) ∧
    ∀ x ∈ Icc (-3 : ℝ) 3, ∃ j u, (L.2.2.2 j).1 u = Writhe.axisStrand x := by
  have hP : L.points ∩ Prod.fst ⁻¹' standardBall =
      framedPointsOn Writhe.axisStrand (twistFrame k) univ ∩ Prod.fst ⁻¹' standardBall := by
    have e : (fun t : ℝ => (!₂[t, 0, 0] : R3)) = Writhe.axisStrand :=
      funext fun t => AxisStrands.toLp_eq_vec t 0 0
    simpa [ShowsPicture, twistedStrand, e] using h
  refine ⟨fun j u hu => ?_, fun x hx => ?_⟩
  · have hq : ((L.2.2.2 j).1 u, deriv (L.2.2.2 j).1 u, (L.2.2.2 j).2 u) ∈
        L.points ∩ Prod.fst ⁻¹' standardBall :=
      ⟨hL.mem_points_iff.2 ⟨j, u, 1, 1, 0, one_pos, one_pos, by simp⟩, hu⟩
    rw [hP] at hq
    obtain ⟨x, -, a, e, b, ha, he, hx⟩ := hq.1
    simp only [Prod.mk.injEq, Writhe.deriv_axisStrand] at hx
    refine ⟨x, (Writhe.axisStrand_mem_iff x).1 (hx.1 ▸ hu), hx.1, ⟨a, ha, hx.2.1⟩, ?_⟩
    rw [Writhe.sideNormal, hx.2.1, hx.2.2, Writhe.unitNormal_smul _ _ ha he]
  · have hq : (Writhe.axisStrand x, deriv Writhe.axisStrand x, twistFrame k x) ∈
        L.points ∩ Prod.fst ⁻¹' standardBall := by
      rw [hP]
      exact ⟨⟨x, mem_univ x, 1, 1, 0, one_pos, one_pos, by simp⟩,
        (Writhe.axisStrand_mem_iff x).2 hx⟩
    obtain ⟨j, u, a, e, b, -, -, hju⟩ := hL.mem_points_iff.1 hq.1
    exact ⟨j, u, (congrArg Prod.fst hju).symm⟩

/-- Framed curves that show straight twisted strands and agree outside the cube run through the
same points in the same directions. -/
theorem exists_dir_of_showsPicture_twistedStrand {T T' : FramedCurves} {k k' : ℤ}
    (hT : IsSurfaceTangle F ∅ ∅ T) (hT' : IsSurfaceTangle F ∅ ∅ T')
    (h : ShowsPicture id (twistedStrand k) T) (h' : ShowsPicture id (twistedStrand k') T')
    (ha : AgreeOff id T T') (i : Fin T.2.1) (t : ℝ) :
    ∃ j s, (T.2.2.2 i).1 t = (T'.2.2.2 j).1 s ∧
      ∃ p > (0 : ℝ), deriv (T.2.2.2 i).1 t = p • deriv (T'.2.2.2 j).1 s := by
  by_cases hb : (T.2.2.2 i).1 t ∈ standardBall
  · obtain ⟨x, hx, e, ⟨p, hp, hd⟩, -⟩ := (exists_eq_axis_of_showsPicture hT h).1 i t hb
    obtain ⟨hin', hex'⟩ := exists_eq_axis_of_showsPicture hT' h'
    obtain ⟨j, s, e'⟩ := hex' x hx
    obtain ⟨x', -, e'', ⟨q, hq, hd'⟩, -⟩ :=
      hin' j s (e'.symm ▸ (Writhe.axisStrand_mem_iff x).2 hx)
    exact ⟨j, s, e.trans e'.symm, p / q, div_pos hp hq,
      by rw [hd, hd', smul_smul, div_mul_cancel₀ p hq.ne']⟩
  · obtain ⟨j, s, e, e', -⟩ := agree_of_agreeOff hT hT' ha i t hb
    exact ⟨j, s, e, e'⟩

/-- A framed link showing a twist in the standard cube, compared with the straight one. -/
theorem writhe_sub_twist_id {T T' : FramedCurves} (hT : IsSurfaceTangle F ∅ ∅ T)
    (hT' : IsSurfaceTangle F ∅ ∅ T') (h : ShowsPicture id (twistedStrand 1) T)
    (h' : ShowsPicture id (twistedStrand 0) T') (ha : AgreeOff id T T') :
    T.writhe - T'.writhe = 1 := by
  set c := fun j => (T.2.2.2 j).1
  set c' := fun j => (T'.2.2.2 j).1
  set N := Writhe.sideNormal c fun j => (T.2.2.2 j).2
  set N' := Writhe.sideNormal c' fun j => (T'.2.2.2 j).2
  have f : Writhe.IsFramed c N := hT.isFramed.sideNormal
  have f' : Writhe.IsFramed c' N' := hT'.isFramed.sideNormal
  have hag : Writhe.Agree c N c' N' := agree_of_agreeOff hT hT' ha
  have hag' : Writhe.Agree c' N' c N := agree_of_agreeOff hT' hT ha.symm
  obtain ⟨hin, hex⟩ := exists_eq_axis_of_showsPicture hT h
  obtain ⟨hin', hex'⟩ := exists_eq_axis_of_showsPicture hT' h'
  obtain ⟨σ, θ, hθ, hθpos, hθ1, hc⟩ := f.exists_reparam f'
    (exists_dir_of_showsPicture_twistedStrand hT hT' h h' ha) fun j s => by
      obtain ⟨i, t, e, -⟩ := exists_dir_of_showsPicture_twistedStrand hT' hT h' h ha.symm j s
      exact ⟨i, t, e⟩
  set N₀ : Fin T.2.1 → ℝ → R3 := fun i t => N' (σ i) (θ i t) with hN₀
  have f₀ : Writhe.IsFramed c N₀ := by
    refine ⟨f.contDiff, fun i => (f'.contDiff_field _).comp (hθ i), f.periodic,
      fun i t => by simp [hN₀, hθ1, f'.periodic_field (σ i) _], f.inj, fun i t => ?_⟩
    rw [f'.deriv_lift (hθ i) (hc i) t, LinearIndependent.pair_iff]
    intro a b hab
    rw [smul_smul] at hab
    obtain ⟨ha', hb'⟩ := LinearIndependent.pair_iff.1 (f'.indep (σ i) (θ i t)) _ b hab
    exact ⟨(mul_eq_zero.1 ha').resolve_right (hθpos i t).ne', hb'⟩
  have hW' : T'.writhe = Writhe.writhe c N₀ := by
    rw [FramedCurves.writhe, ← Writhe.writhe_sideNormal hT'.isFramed,
      ← Writhe.writhe_comp f' σ hθ hθ1]
    congr 1
    funext i t
    exact (hc i t).symm
  have hout : ∀ i t, c i t ∉ standardBall → N i t = N₀ i t := fun i t hb => by
    obtain ⟨j, s, e, -, e'⟩ := hag i t hb
    exact e'.trans (f'.eq_of_eq (e.symm.trans (hc i t))).2.2.1
  -- the passage through the cube
  obtain ⟨i₀, η, hη, hηl⟩ := f.exists_lift
    (γ := fun v => Writhe.axisStrand (-3 + 6 * Real.smoothTransition v))
    (contDiff_vec (contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff))
      contDiff_const contDiff_const) fun v => by
      obtain ⟨j, u, e⟩ := hex (-3 + 6 * Real.smoothTransition v)
        ⟨by linarith [Real.smoothTransition.nonneg v], by linarith [Real.smoothTransition.le_one v]⟩
      exact ⟨j, u, e.symm⟩
  set X : ℝ → ℝ := fun u => c i₀ u 0 with hX
  have hXη : ∀ v, X (η v) = -3 + 6 * Real.smoothTransition v := fun v => by
    simp [hX, ← hηl v, Writhe.axisStrand]
  have hball : ∀ v, c i₀ (η v) ∈ standardBall := fun v => by
    rw [← hηl v]
    exact (Writhe.axisStrand_mem_iff _).2
      ⟨by linarith [Real.smoothTransition.nonneg v], by linarith [Real.smoothTransition.le_one v]⟩
  have hηm : Monotone η := monotone_of_deriv_nonneg (hη.differentiable (by simp)) fun v => by
    obtain ⟨x, -, -, ⟨p, hp, hd⟩, -⟩ := hin i₀ (η v) (hball v)
    have h1 := f.deriv_lift hη hηl v
    have h2 : deriv (fun v => Writhe.axisStrand (-3 + 6 * Real.smoothTransition v)) v =
        (6 * deriv Real.smoothTransition v) • vec 1 0 0 := by
      have := ((Real.smoothTransition.contDiff.differentiable one_ne_zero v).hasDerivAt.const_mul
        6).const_add (-3 : ℝ)
      exact ((hasDerivAt_vec this (hasDerivAt_const v 0) (hasDerivAt_const v 0)).congr_deriv
        (by simp [smul_vec])).deriv
    change deriv (c i₀) (η v) = _ at hd
    rw [h2, hd, smul_smul] at h1
    have h3 := smul_left_injective ℝ
      (show vec 1 0 0 ≠ 0 by rw [← vec_zero, Ne, vec_eq_iff]; simp) h1
    have := Real.smoothTransition.monotone.deriv_nonneg (x := v)
    by_contra hc'
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hc') hp]
  have hX0 : X (η 0) = -3 := by rw [hXη, Real.smoothTransition.zero]; norm_num
  have hX1 : X (η 1) = 3 := by rw [hXη, Real.smoothTransition.one]; norm_num
  have hlt : η 0 < η 1 := lt_of_le_of_ne (hηm zero_le_one) fun e => by
    rw [e, hX1] at hX0; norm_num at hX0
  have hlt1 : η 1 < η 0 + 1 := by
    by_contra hc'
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc zero_le_one hη.continuous.continuousOn
      (show η 0 + 1 ∈ Icc (η 0) (η 1) from ⟨by linarith, not_lt.1 hc'⟩)
    have e : Real.smoothTransition v = 0 := by
      have h1 := hXη v
      have h2 : X (η 0 + 1) = X (η 0) := by simp [hX, f.periodic i₀ (η 0)]
      rw [hve, h2, hX0] at h1
      linarith
    have hv0 : v = 0 := by
      by_contra hne
      exact (Real.smoothTransition.pos_of_pos (lt_of_le_of_ne hv.1 (Ne.symm hne))).ne' e
    rw [hv0] at hve
    linarith
  have hXc : ContDiff ℝ ∞ X :=
    (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp (f.contDiff i₀)
  obtain ⟨A₀, hA₀, hA₁, hA⟩ := Writhe.exists_twistAngle hXc hlt hlt1 hX0 hX1
  classical
  set A : Fin T.2.1 → ℝ → ℝ := fun i => if i = i₀ then A₀ else fun _ => 0 with hAdef
  set κ : Fin T.2.1 → ℤ := fun i => if i = i₀ then 1 else 0 with hκ
  have hAc : ∀ i, ContDiff ℝ ∞ (A i) := fun i => by
    by_cases hi : i = i₀ <;> simp [hAdef, hi, hA₀, contDiff_const]
  have hAk : ∀ i t, A i (t + 1) = A i t + κ i * (2 * Real.pi) := fun i t => by
    by_cases hi : i = i₀ <;> simp [hAdef, hκ, hi, hA₁]
  -- where the curves meet the cube
  have hmem : ∀ i t, c i t ∈ standardBall →
      i = i₀ ∧ ∃ m : ℤ, t + m ∈ Icc (η 0) (η 1) := fun i t hb => by
    obtain ⟨x, hx, e, -⟩ := hin i t hb
    obtain ⟨v, hv, hvx⟩ := intermediate_value_Icc zero_le_one
      Real.smoothTransition.continuous.continuousOn
      (show (x + 3) / 6 ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
        rw [Real.smoothTransition.zero, Real.smoothTransition.one]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have e' : Writhe.axisStrand (-3 + 6 * Real.smoothTransition v) = c i t := by
      rw [hvx]
      exact (congrArg Writhe.axisStrand (by ring)).trans e.symm
    obtain ⟨hi, -, -, k, hk⟩ := f.eq_of_eq (e'.symm.trans (hηl v))
    refine ⟨hi, -k, ?_⟩
    rw [show t + ((-k : ℤ) : ℝ) = η v by push_cast; linarith]
    exact ⟨hηm hv.1, hηm hv.2⟩
  have hturn : Writhe.turn c N₀ A = N := by
    funext i t
    have hnorm : Knot.normalPart (deriv (c i) t) (N₀ i t) = N₀ i t := by
      refine Knot.normalPart_of_inner_eq_zero ?_
      rw [f'.deriv_lift (hθ i) (hc i) t, inner_smul_right, hN₀]
      show _ * ⟪Writhe.unitNormal _ _, deriv (c' (σ i)) (θ i t)⟫_ℝ = 0
      rw [Writhe.unitNormal, real_inner_smul_left, Knot.inner_cross_left, mul_zero, mul_zero]
    by_cases hb : c i t ∈ standardBall
    · obtain ⟨rfl, m, hm⟩ := hmem i t hb
      obtain ⟨m₁, ⟨hm₁, k, hk⟩ | ⟨hm₁, -⟩⟩ := hA t
      · obtain ⟨x, -, e, ⟨p, hp, hd⟩, hN⟩ := hin i t hb
        have hx : X (t + m₁) = x := by
          have := (f.periodic i).int_mul m₁ t
          simp only [mul_one] at this
          simp [hX, this, show c i t = Writhe.axisStrand x from e, Writhe.axisStrand]
        rw [hx] at hk
        obtain ⟨x', -, e', -, hN'⟩ := hin' (σ i) (θ i t) (by
          show c' (σ i) (θ i t) ∈ standardBall
          rw [← hc]; exact hb)
        have hxx : x' = x := by
          have := congrArg (fun q : R3 => q 0) (e'.symm.trans ((hc i t).symm.trans e))
          simpa [Writhe.axisStrand] using this
        rw [hxx] at hN'
        show Knot.normalRot (deriv (c i) t) (Knot.normalPart (deriv (c i) t) (N₀ i t)) (A i t) =
          N i t
        rw [show N i t = _ from hN, show N₀ i t = _ from hN',
          show deriv (c i) t = _ from hd, show A i t = A₀ t by simp [hAdef]]
        exact Writhe.normalRot_twistFrame hp x (A₀ t) k (by rw [hk, Writhe.twistTurn]; simp)
      · exact absurd hm (hm₁ m)
    · have hA0 : ∃ k : ℤ, A i t = k * (2 * Real.pi) := by
        by_cases hi : i = i₀
        · subst hi
          obtain ⟨m₁, ⟨hm₁, -⟩ | ⟨-, k, hk⟩⟩ := hA t
          · refine absurd ?_ hb
            obtain ⟨v, -, hv⟩ := intermediate_value_Icc zero_le_one hη.continuous.continuousOn hm₁
            have := (f.periodic i).int_mul m₁ t
            simp only [mul_one] at this
            rw [← this, ← hv]
            exact hball v
          · exact ⟨k, by simp [hAdef, hk]⟩
        · exact ⟨0, by simp [hAdef, hi]⟩
      obtain ⟨k, hk⟩ := hA0
      show Knot.normalRot _ (Knot.normalPart (deriv (c i) t) (N₀ i t)) (A i t) = N i t
      rw [hnorm, hk, ← zero_add ((k : ℝ) * _), Knot.normalRot_add_int_mul, Knot.normalRot_zero,
        hout i t hb]
  have key := Writhe.writhe_turn f₀ hAc hAk
  rw [hturn, ← hW'] at key
  rw [FramedCurves.writhe, ← Writhe.writhe_sideNormal hT.isFramed]
  show Writhe.writhe c N - T'.writhe = 1
  rw [key]
  simp [hκ]

/-- **A positive twist** raises the writhe by one. -/
theorem writhe_sub_of_twistedStrand {φ : R3 → R3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {T T' : FramedCurves}
    (hT : IsSurfaceTangle F ∅ ∅ T) (hT' : IsSurfaceTangle F ∅ ∅ T')
    (h : ShowsPicture φ (twistedStrand 1) T) (h' : ShowsPicture φ (twistedStrand 0) T')
    (ha : AgreeOff φ T T') : T.writhe - T'.writhe = 1 := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  rw [← writhe_mapCurves hT hJ, ← writhe_mapCurves hT' hJ]
  exact writhe_sub_twist_id (isSurfaceTangle_mapCurves hT hJ) (isSurfaceTangle_mapCurves hT' hJ)
    (showsPicture_mapCurves hJ he hT hd h) (showsPicture_mapCurves hJ he hT' hd h')
    (agreeOff_mapCurves hJ he hT hT' ha)

end Homfly
