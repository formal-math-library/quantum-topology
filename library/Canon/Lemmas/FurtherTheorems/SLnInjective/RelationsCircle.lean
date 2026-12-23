/-
A framed circle that shows the picture of the circle relation.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Circle
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsStrands
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# A circle that shows the picture of the circle relation

A round circle in a vertical plane has one minimum and one maximum, so it is a member of the
composite of a cup and a cap.

## Main results

* `FurtherTheorems.SLnInjective.exists_circle_pictures`: the circle of the circle relation.
-/

open scoped Manifold ContDiff
open Set Skein TangleB CategoryTheory MonoidalCategory Real Autonomous.WordCat

noncomputable section

namespace FurtherTheorems.SLnInjective

section Word

variable {w h x z r : ℝ} (hr : 0 < r) (hx : r < x) (hxw : x + r < w) (hz : r < z) (hzh : z + r < h)

/-- The sine is `1` or `-1` only where the cosine is zero. -/
theorem cos_eq_zero_of_sin_eq {e θ : ℝ} (he : e ^ 2 = 1) (h : sin θ = e) : cos θ = 0 := by
  have := sin_sq_add_cos_sq θ
  rw [h, he] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- The points of a round circle. -/
theorem jets_roundCircle {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (roundCircle w h x z r hr hx hxw hz hzh).jets) :
    ∃ t, j = (Curve.circle x z r t, deriv (Curve.circle x z r) t) := by
  obtain ⟨i, -⟩ | ⟨-, t, -, rfl⟩ := hj
  · exact i.elim0
  · exact ⟨t, rfl⟩

/-- The second derivative of the height of a round circle. -/
theorem iteratedDeriv_circle (t : ℝ) : iteratedDeriv 2 (fun τ => (Curve.circle x z r τ).2.2) t =
    -(4 * π ^ 2 * r * sin (2 * π * t)) := by
  have hl (s : ℝ) : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have h1 : deriv (fun τ => (Curve.circle x z r τ).2.2) =
      fun s => r * (cos (2 * π * s) * (2 * π)) :=
    funext fun s => (((hl s).sin.const_mul r).const_add z).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
    (((hl t).cos.mul_const (2 * π)).const_mul r).deriv]
  ring

/-- A round circle has one turning point of each kind. -/
theorem isTurn_roundCircle {e t : ℝ} (he : e ^ 2 = 1) (ht : sin (2 * π * t) = e) :
    (roundCircle w h x z r hr hx hxw hz hzh).IsTurn (x, z + r * e) (decide (0 < e))
      (decide (e < 0)) := by
  have hc := cos_eq_zero_of_sin_eq he ht
  have hp : 0 < 2 * π * r := by positivity
  have hd : deriv (Curve.circle x z r) t = (-(2 * π * r * e), 0, 0) := by
    rw [Curve.deriv_circle, ht, hc, mul_zero]
  have hq : Curve.circle x z r t = (x, 0, z + r * e) := by
    rw [Curve.circle, ht, hc, mul_zero, add_zero]
  have he0 : e ≠ 0 := by
    rintro rfl
    norm_num at he
  have hp' : 0 < 4 * π ^ 2 * r := by positivity
  refine ⟨Sum.inr 0, t, mem_univ _, congrArg proj hq,
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hd, ?_, ?_, ?_, fun j hj hj' => ?_⟩
  · have h2 := iteratedDeriv_circle (x := x) (z := z) (r := r) t
    rw [ht] at h2
    split_ifs with h0
    · refine h2.trans_lt (neg_neg_of_pos (mul_pos hp' (of_decide_eq_true h0)))
    · refine (neg_pos.2 (mul_neg_of_pos_of_neg hp' ?_)).trans_eq h2.symm
      exact lt_of_le_of_ne (not_lt.1 fun h' => h0 (decide_eq_true h')) he0
  · exact fun h' => he0 ((mul_eq_zero.1 (neg_eq_zero.1
      ((congrArg Prod.fst hd).symm.trans h'))).resolve_left hp.ne')
  · refine (decide_eq_true_iff).trans ?_
    refine Iff.trans ?_ (Eq.to_iff (congrArg (0 < ·) (congrArg Prod.fst hd).symm))
    simp [mul_neg_iff, hp, hp.not_gt]
  · obtain ⟨τ, rfl⟩ := jets_roundCircle _ _ _ _ _ hj
    obtain ⟨h1, h2⟩ := Prod.mk.inj hj'
    exact (Prod.ext h1 (Prod.ext rfl h2) : Curve.circle x z r τ = (x, 0, z + r * e)).trans hq.symm

/-- At the height of a turning point a round circle has only this point. -/
theorem isItemAt_roundCircle {e : ℝ} (he : e ^ 2 = 1) {g : Gen RibbonCat.sig}
    (hg : (roundCircle w h x z r hr hx hxw hz hzh).IsNode (x, z + r * e) g) :
    (roundCircle w h x z r hr hx hxw hz hzh).IsItemAt 0
      (roundCircle w h x z r hr hx hxw hz hzh).width [] (z + r * e) [⟨[], g, []⟩] := by
  have key {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
      (hj : j ∈ (roundCircle w h x z r hr hx hxw hz hzh).jets) (hjz : j.1.2.2 = z + r * e) :
      j.1.1 = x := by
    obtain ⟨τ, rfl⟩ := jets_roundCircle _ _ _ _ _ hj
    have h1 : sin (2 * π * τ) = e := mul_left_cancel₀ hr.ne' (add_left_cancel hjz)
    refine (Curve.circle_fst x z r τ).trans ?_
    rw [cos_eq_zero_of_sin_eq he h1, mul_zero, add_zero]
  refine isItemAt_nil_iff.2 ⟨_, ⟨isClearLevel_zero_width _ _, x, hr.trans hx, ?_, hg, ?_, ?_⟩, rfl⟩
  · show x < w
    linarith
  · exact ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil,
      fun hj => absurd (key hj.1 hj.2.1) hj.2.2.2.ne⟩, List.Pairwise.nil,
      fun _ hj => absurd hj List.not_mem_nil, rfl⟩
  · exact ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil,
      fun hj => absurd (key hj.1 hj.2.1) hj.2.2.1.ne'⟩, List.Pairwise.nil,
      fun _ hj => absurd hj List.not_mem_nil, rfl⟩

/-- **The word of a round circle.**  A round circle that is run upwards on the right is a cup
followed by a cap. -/
theorem isMorseWord_roundCircle : (roundCircle w h x z r hr hx hxw hz hzh).IsMorseWord
    [⟨[], .cup true, []⟩, ⟨[], .cap false, []⟩] := by
  have h1 : sin (2 * π * (3 / 4)) = -1 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  have h2 : sin (2 * π * (1 / 4)) = 1 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]
  have h3 := isTurn_roundCircle hr hx hxw hz hzh (by norm_num) h1
  have h4 := isTurn_roundCircle hr hx hxw hz hzh (by norm_num) h2
  refine ⟨[z + r * -1, z + r * 1], [[⟨[], .cup true, []⟩], [⟨[], .cap false, []⟩]], ?_, ?_,
    .cons (isItemAt_roundCircle hr hx hxw hz hzh (by norm_num) ?_)
      (.cons (isItemAt_roundCircle hr hx hxw hz hzh (by norm_num) ?_) .nil), rfl,
    fun ζ _ hζ => ⟨exists_isLevelWord_of_alone _ fun j hj hj' => ?_,
      fun _ hm => absurd hm List.not_mem_nil⟩⟩
  · simp only [List.pairwise_pair]
    linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    change (0 < z + r * -1 ∧ z + r * -1 < h) ∧ 0 < z + r * 1 ∧ z + r * 1 < h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · change IsTurn _ _ false true
    convert h3 using 1 <;> norm_num
  · change IsTurn _ _ true false
    convert h4 using 1 <;> norm_num
  · obtain ⟨t, rfl⟩ := jets_roundCircle _ _ _ _ _ hj
    refine ⟨fun h0 => hζ ?_, fun j'' hj'' hp => ?_⟩
    · have hc : cos (2 * π * t) = 0 := by
        refine (mul_eq_zero.1 ((congrArg (fun p : ℝ × ℝ × ℝ => p.2.2)
          (Curve.deriv_circle x z r t)).symm.trans h0)).resolve_left ?_
        positivity
      have hs := sin_sq_add_cos_sq (2 * π * t)
      rw [hc, zero_pow two_ne_zero, add_zero, sq, mul_self_eq_one_iff] at hs
      rw [← hj', List.mem_cons, List.mem_singleton, Curve.circle_snd_snd]
      exact hs.symm.imp (fun h => by rw [h]) fun h => by rw [h]
    · obtain ⟨t', rfl⟩ := jets_roundCircle _ _ _ _ _ hj''
      exact eq_of_proj_eq_of_depth_eq hp rfl

end Word

/-- The circle is the dimension of a strand, up or down. -/
theorem cup_comp_cap (s : Bool) :
    (FT.strandPairing s).coevaluation' ≫ (FT.strandPairing' s).evaluation' = Homfly.circle := by
  have key : (FT.strandPairing s).coevaluation' ≫ (FT.strandPairing' s).evaluation' =
      TensorCat.ribbonDim FT.twist (FT.of [s]) := by
    let _ : ExactPairing (FT.of [s]) (FT.of [!s]) := FT.strandPairing s
    have h := congrArg FT.classFunctor.map (RibbonCat.cap'_eq s)
    rw [Functor.map_comp, Functor.map_comp] at h
    erw [FT.classFunctor_map_cap', FT.classFunctor_map_whiskerRight, FT.classFunctor_map_twistPt,
      FT.classFunctor_map_braiding_hom [s] [!s], FT.classFunctor_map_cap] at h
    rw [TensorCat.ribbonDim,
      TensorCat.ribbonTrace_eq_of_exactPairing FT.twist (FT.of [s]) (FT.of [!s]),
      Category.id_comp, FT.twist_hom_app, FT.twistHom_singleton]
    exact congrArg (fun g => (FT.strandPairing s).coevaluation' ≫ g) h
  cases s
  · rfl
  · let _ : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
    rw [key, Homfly.circle_eq_ribbonDim,
      TensorCat.ribbonDim_eq_of_exactPairing FT.isRibbon_twist (FT.of [false])]

/-- The round circle in the middle of the box, run upwards on the right. -/
def middleRing : FramedTangleB 0 1 :=
  FramedTangleB.blackboard
    (roundCircle 1 1 (1 / 2) (1 / 2) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun i => i.elim0) fun _ t => fst_ne_zero_or_snd_snd_ne_zero
      (Curve.deriv_circle_ne_zero _ _ (by norm_num) t)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Curve.deriv_circle _ _ _ t))

/-- The round circle is a member of the circle. -/
theorem isMember_middleRing : FT.IsMember Homfly.circle middleRing := by
  have hp : IsPath [] [⟨[], Gen.cup (S := RibbonCat.sig) true, []⟩, ⟨[], .cap false, []⟩] [] :=
    ⟨rfl, rfl, rfl⟩
  have h := FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ middleRing
    ⟨fun i => i.elim0, fun _ _ => rfl⟩ (fun i => i.elim0)
    (isMorseWord_roundCircle (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    hp (faceWord_of_no_arcs _ false)
  rw [← FramedHom.stacking.real_ofWord] at h
  have e : FramedHom.stacking.real (RibbonCat.ofWord _ hp) = Homfly.circle :=
    (FT.classFunctor.map_comp (RibbonCat.cup true) (RibbonCat.cap' true)).trans
      ((congrArg₂ _ (FT.classFunctor_map_cup true) (FT.classFunctor_map_cap' true)).trans
        (cup_comp_cap true))
  exact e ▸ h

/-- The oriented framed points of the standard circle. -/
theorem mem_unknot_iff {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} :
    x ∈ WebPicture.unknot ↔ ∃ t a b c : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨!₂[sin (2 * π * t),
      -cos (2 * π * t), 0], a • !₂[cos (2 * π * t), sin (2 * π * t), 0],
      b • !₂[0, 0, 1] + c • !₂[cos (2 * π * t), sin (2 * π * t), 0]⟩ := by
  have hγ (t : ℝ) : (!₂[cos (2 * π * t), sin (2 * π * t), 0] : EuclideanSpace ℝ (Fin 3)) =
      boxCoord (Curve.circle 0 0 1 (t + 1 / 4)) := by
    rw [boxCoord_apply, Curve.circle, show 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 by ring,
      cos_add_pi_div_two, sin_add_pi_div_two]
    simp
  have hb (t : ℝ) : boxCoord (-(2 * π * 1 * sin (2 * π * t)), 0, 2 * π * 1 * cos (2 * π * t)) =
      (2 * π) • !₂[cos (2 * π * t), sin (2 * π * t), 0] := by
    ext i
    fin_cases i <;> simp [boxCoord_apply]
  have hv (t : ℝ) : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3)
      (fun t => (!₂[cos (2 * π * t), sin (2 * π * t), 0] : EuclideanSpace ℝ (Fin 3))) univ t
        (1 : ℝ) = (2 * π) • !₂[cos (2 * π * (t + 1 / 4)), sin (2 * π * (t + 1 / 4)), 0] := by
    have h : HasDerivAt (fun t => boxCoord (Curve.circle 0 0 1 (t + 1 / 4))) _ t :=
      boxCoord.hasFDerivAt.comp_hasDerivAt t
        ((Curve.hasDerivAt_circle 0 0 1 (t + 1 / 4)).comp_add_const t (1 / 4))
    rw [funext hγ, mfderivWithin_univ, mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
    exact (one_smul ℝ _).trans (hb (t + 1 / 4))
  have hp (t : ℝ) : (!₂[cos (2 * π * t), sin (2 * π * t), 0] : EuclideanSpace ℝ (Fin 3)) =
      !₂[sin (2 * π * (t + 1 / 4)), -cos (2 * π * (t + 1 / 4)), 0] := by
    rw [hγ, boxCoord_apply]
    simp
  have hs (a t : ℝ) : a • (2 * π) • (!₂[cos (2 * π * t), sin (2 * π * t), 0] :
      EuclideanSpace ℝ (Fin 3)) = (a * (2 * π)) • !₂[cos (2 * π * t), sin (2 * π * t), 0] :=
    smul_smul _ _ _
  have h3 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      !₂[0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  constructor
  · rintro ⟨t, -, a, b, c, ha, hb, rfl⟩
    refine ⟨t + 1 / 4, a * (2 * π), b, c * (2 * π), by positivity, hb, tangentPair_ext (hp t) ?_ ?_⟩
    · exact (congrArg (a • ·) (hv t)).trans (hs _ _)
    · exact congrArg₂ (b • · + ·) h3 ((congrArg (c • ·) (hv t)).trans (hs _ _))
  · rintro ⟨t, a, b, c, ha, hb, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 / 4 := ⟨t - 1 / 4, by ring⟩
    have hπ : 2 * π ≠ 0 := by positivity
    refine ⟨t, mem_univ t, a / (2 * π), b, c / (2 * π), by positivity, hb,
      tangentPair_ext (hp t).symm ?_ ?_⟩
    · refine ((congrArg (_ • ·) (hv t)).trans ((hs _ _).trans ?_)).symm
      rw [div_mul_cancel₀ _ hπ]
    · refine congrArg₂ (b • · + ·) h3.symm
        ((congrArg (_ • ·) (hv t)).trans ((hs _ _).trans ?_)).symm
      rw [div_mul_cancel₀ _ hπ]

/-- A point of the circle in the middle of the box. -/
theorem boxCoord_circle (t : ℝ) : boxCoord (Curve.circle (1 / 2) (1 / 2) (1 / 8) t) =
    middleBall !₂[sin (2 * π * t), -cos (2 * π * t), 0] := by
  rw [← boxCoord_eq_middleBall]
  refine congrArg boxCoord (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring

/-- The circle in the middle of the box is the standard picture of the circle. -/
theorem tanglePicture_middleRing :
    tanglePicture middleRing = tangentPairMap middleBall '' WebPicture.unknot := by
  have h2 (t : ℝ) : boxCoord (deriv (Curve.circle (1 / 2) (1 / 2) (1 / 8)) t) =
      (π / 4) • !₂[cos (2 * π * t), sin (2 * π * t), 0] := by
    rw [Curve.deriv_circle, boxCoord_apply]
    ext i
    fin_cases i <;> simp [-mul_eq_mul_right_iff] <;> ring
  have h3 : boxCoord (0, -1, 0) = !₂[0, 0, 1] := by
    rw [boxCoord_apply]
    simp
  have h4 (κ t : ℝ) : boxCoord (κ • deriv (Curve.circle (1 / 2) (1 / 2) (1 / 8)) t) =
      (κ * (π / 4)) • !₂[cos (2 * π * t), sin (2 * π * t), 0] := by
    rw [map_smul, h2, smul_smul]
  have h5 (a b t : ℝ) : a • b • (!₂[cos (2 * π * t), sin (2 * π * t), 0] :
      EuclideanSpace ℝ (Fin 3)) = (a * b) • !₂[cos (2 * π * t), sin (2 * π * t), 0] :=
    smul_smul _ _ _
  have h6 (b : ℝ) : (1 / 8 : ℝ) • (8 * b) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) =
      b • !₂[0, 0, 1] := by
    rw [smul_smul]
    congr 1
    ring
  ext x
  constructor
  · rintro ⟨p, v, f, hpv | ⟨j, t, κ, hκ, e⟩, hpf | ⟨j', t', e'⟩, b, r, hb, rfl⟩
    · exact hpv.choose.elim0
    · exact hpv.choose.elim0
    · exact hpf.choose.elim0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    refine ⟨_, mem_unknot_iff.2 ⟨t, 2 * π * κ, 8 * b, 2 * π * (r * κ), by positivity,
      by positivity, rfl⟩, ?_⟩
    rw [tangentPairMap_middleBall]
    refine tangentPair_ext (boxCoord_circle t).symm ?_ ?_
    · refine (h5 _ _ t).trans (Eq.trans ?_ (h4 κ t).symm)
      congr 1
      ring
    · refine (smul_add _ _ _).trans (congrArg₂ (· + ·) ((h6 b).trans (congrArg (b • ·) h3.symm)) ?_)
      refine (h5 _ _ t).trans (Eq.trans ?_ (congrArg (r • ·) (h4 κ t)).symm)
      refine Eq.trans ?_ (h5 _ _ t).symm
      congr 1
      ring
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨t, a, b, c, ha, hb, rfl⟩ := mem_unknot_iff.1 hx
    refine ⟨_, _, _, Or.inr ⟨0, t, a / (2 * π), by positivity, rfl⟩, Or.inr ⟨0, t, rfl⟩, b / 8,
      c / a, by positivity, ?_⟩
    rw [tangentPairMap_middleBall]
    have hπ : π ≠ 0 := pi_ne_zero
    refine tangentPair_ext (boxCoord_circle t).symm ?_ ?_
    · refine (h5 _ _ t).trans (Eq.trans ?_ (h4 _ t).symm)
      congr 1
      field_simp
      norm_num
    · refine (smul_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · refine Eq.trans ?_ (congrArg (_ • ·) h3.symm)
        refine (smul_smul _ _ _).trans (congrArg (· • _) ?_)
        ring
      · refine (h5 _ _ t).trans (Eq.trans ?_ (congrArg (_ • ·) (h4 _ t)).symm)
        refine Eq.trans ?_ (h5 _ _ t).symm
        congr 1
        field_simp
        ring

/-- The standard circle is in the standard ball. -/
theorem unknot_point_mem (t : ℝ) :
    (!₂[sin (2 * π * t), -cos (2 * π * t), 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  intro i
  have h1 := abs_sin_le_one (2 * π * t)
  have h2 := abs_cos_le_one (2 * π * t)
  fin_cases i
  · exact h1.trans (by norm_num)
  · simpa using h2.trans (by norm_num)
  · simp

/-- **Framed tangles that show the pictures of the circle relation.**  They are members of the
circle and of the empty tangle. -/
theorem exists_circle_pictures : ∃ (M : Fin 2 → ℕ) (T : ∀ i, FramedTangleB 0 (M i)),
    ShowsPictures middleBall T ![WebPicture.unknot, ∅] ∧
    (∀ i, (T i).width = 1 ∧ (T i).height = 1 ∧ IsPlain (T i)) ∧
    ∀ i, FT.IsMember ((![Homfly.circle, 𝟙 (FT.of [])] : Fin 2 → (FT.of [] ⟶ FT.of [])) i)
      (T i) := by
  let T : ∀ i : Fin 2, FramedTangleB 0 ((![1, 0] : Fin 2 → ℕ) i)
    | 0 => middleRing
    | 1 => FramedTangleB.strands []
  have hT (i : Fin 2) : (T i).width = 1 ∧ (T i).height = 1 := by
    fin_cases i
    · exact ⟨rfl, rfl⟩
    · exact ⟨max_eq_left (by simp), rfl⟩
  have hc (i : Fin 2) (q) (hq : q ∈ (T i).orientedCarrier ∨ q ∈ (T i).framing) :
      boxCoord q.1 ∈ middleBall '' standardBall := by
    fin_cases i
    · obtain (⟨k, -⟩ | ⟨-, t, κ, -, rfl⟩) | ⟨k, -⟩ | ⟨-, t, rfl⟩ := hq
      · exact k.elim0
      · exact ⟨_, unknot_point_mem t, (boxCoord_circle t).symm⟩
      · exact k.elim0
      · exact ⟨_, unknot_point_mem t, (boxCoord_circle t).symm⟩
    · obtain (⟨k, -⟩ | ⟨k, -⟩) | ⟨k, -⟩ | ⟨k, -⟩ := hq <;> exact k.elim0
  have hu : WebPicture.unknot ⊆ pairsOver standardBall := fun x hx => by
    obtain ⟨t, a, b, c, -, -, rfl⟩ := mem_unknot_iff.1 hx
    exact unknot_point_mem t
  refine ⟨_, T, ⟨contDiff_middleBall, preserves_middleBall, injective_middleBall.injOn,
    fun i p hp => ?_, fun i => ?_, fun i j q hq => ?_, fun i j q hq => ?_⟩,
    fun i => ⟨(hT i).1, (hT i).2, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩,
    fun i => ?_⟩
  · rw [(hT i).1, (hT i).2]
    exact boxCoord_symm_middleBall_mem hp
  · fin_cases i
    · change tanglePicture middleRing ∩ _ = _ '' (WebPicture.unknot ∩ _)
      rw [tanglePicture_middleRing, inter_eq_left.2, inter_eq_left.2 hu]
      rintro _ ⟨x, hx, rfl⟩
      exact mem_image_of_mem _ (hu hx)
    · change tanglePicture (FramedTangleB.strands []) ∩ _ = _ '' (∅ ∩ _)
      rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨_, _, _, ⟨k, -⟩ | ⟨k, -⟩, -⟩, -⟩ <;> exact k.elim0
  · exact ⟨fun h => absurd (hc i q (Or.inl h)) hq, fun h => absurd (hc j q (Or.inl h)) hq⟩
  · exact ⟨fun h => absurd (hc i q (Or.inr h)) hq, fun h => absurd (hc j q (Or.inr h)) hq⟩
  · fin_cases i
    · exact isMember_middleRing
    · exact FramedHom.isClassOf_mk _ _

end FurtherTheorems.SLnInjective
