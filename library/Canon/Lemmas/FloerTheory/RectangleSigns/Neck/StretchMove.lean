/-
Moves that stretch the middle of a long neck.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.GluedPotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedChart
import Canon.Lemmas.FloerAnalysis.GLUA.Spliced

/-!
# Stretching the middle of a neck

The move from the height `2 T` to `2 T'`, for `T ≤ T'`, that is the identity below `3 T / 4` and
the translation above `5 T / 4` has a speed within `O((T' - T) / T)` of one.  It carries glued
potentials to glued potentials times the speed and the inserted vectors and forms of the windows of
the pieces to those at the other length.

## Main definitions

* `FloerTheory.RectangleSigns.neckMove`: the move.

## Main results

* `FloerTheory.RectangleSigns.exists_norm_moveOperator_glued_sub_le`: close conjugates.
* `FloerTheory.RectangleSigns.moveBorder_pushBorder`: borders in the windows are carried to borders.
-/

open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation
open FarFloer.Signs (rep_shiftSections IsTriangleStaticPotential IsTrianglePotential TriangleW
  TriangleE)
open scoped Real ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {T T' R : ℝ} {a b m c e : Fin d → ℝ}
  {S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The change of the time from a neck of length `T` to one of length `T'`. -/
def neckMove (T T' t : ℝ) : ℝ :=
  t + 2 * (T' - T) * Real.smoothTransition (2 * t / T - 3 / 2)

/-- Below `3 T / 4` the move does nothing. -/
theorem neckMove_of_le (hT : 0 < T) {t : ℝ} (ht : t ≤ 3 * T / 4) : neckMove T T' t = t := by
  rw [neckMove, Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.2 ((div_le_iff₀ hT).2 (by linarith)))]
  ring

/-- Above `5 T / 4` the move is the translation. -/
theorem neckMove_of_ge (hT : 0 < T) {t : ℝ} (ht : 5 * T / 4 ≤ t) :
    neckMove T T' t = t + 2 * (T' - T) := by
  rw [neckMove, Real.smoothTransition.one_of_one_le
    (le_sub_iff_add_le.2 ((le_div_iff₀ hT).2 (by linarith)))]
  ring

/-- The move lies between the identity and the translation. -/
theorem neckMove_mem (hTT : T ≤ T') (t : ℝ) :
    neckMove T T' t ∈ Icc t (t + 2 * (T' - T)) := by
  have h₀ := Real.smoothTransition.nonneg (2 * t / T - 3 / 2)
  have h₁ := Real.smoothTransition.le_one (2 * t / T - 3 / 2)
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) h₀),
    add_le_add le_rfl (mul_le_of_le_one_right (by linarith) h₁)⟩

/-- The speed of the move. -/
theorem hasDerivAt_neckMove (T T' t : ℝ) : HasDerivAt (neckMove T T')
    (1 + 2 * (T' - T) * (deriv Real.smoothTransition (2 * t / T - 3 / 2) * (2 / T))) t := by
  have hu : HasDerivAt (fun s : ℝ => 2 * s / T - 3 / 2) (2 / T) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).div_const T).sub_const (3 / 2)
  exact (hasDerivAt_id t).add ((((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    _).hasDerivAt.comp t hu).const_mul _)

/-- Without stretching the move is the identity. -/
theorem neckMove_self (T t : ℝ) : neckMove T T t = t := by
  simp [neckMove]

/-- **The stretch is a move.** -/
theorem isHeightMove_neckMove (hT : 4 < T) (hTT : T ≤ T') :
    IsHeightMove (2 * T) (2 * T') (neckMove T T') := by
  have hT0 : 0 < T := by linarith
  refine ⟨contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const))),
    ⟨1, one_pos, fun t => ?_⟩, fun t ht => neckMove_of_le hT0 (by linarith), fun t ht => ?_,
    5 * T / 4, 2 * (T' - T), fun t ht => neckMove_of_ge hT0 ht⟩
  · rw [(hasDerivAt_neckMove T T' t).deriv]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith)
      (mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) (by positivity)))
  · rw [neckMove_of_ge hT0 (by linarith [(abs_le.1 ht).1])]
    ring

/-- Outside the middle of the neck the speed is one. -/
theorem deriv_neckMove_eq_one (hT : 0 < T) {t : ℝ} (ht : t < 3 * T / 4 ∨ 5 * T / 4 < t) :
    deriv (neckMove T T') t = 1 := by
  rcases ht with ht | ht
  · rw [EventuallyEq.deriv_eq (f₁ := neckMove T T') (f := id)
      ((eventually_lt_nhds ht).mono fun s hs => neckMove_of_le hT hs.le), deriv_id]
  · rw [EventuallyEq.deriv_eq (f₁ := neckMove T T') (f := fun s => s + 2 * (T' - T))
      ((eventually_gt_nhds ht).mono fun s hs => neckMove_of_ge hT hs.le), deriv_add_const,
      deriv_id'']

/-- The speeds of two stretches differ by `O(|T' - T''| / T)`. -/
theorem exists_deriv_neckMove_sub_le : ∃ K, 0 ≤ K ∧ ∀ T T' T'' t : ℝ, 0 < T →
    |deriv (neckMove T T') t - deriv (neckMove T T'') t| ≤ K / T * |T' - T''| := by
  obtain ⟨K, hK⟩ := GLUA.exists_bound_deriv_smoothTransition
  refine ⟨4 * |K|, by positivity, fun T T' T'' t hT => ?_⟩
  rw [(hasDerivAt_neckMove T T' t).deriv, (hasDerivAt_neckMove T T'' t).deriv,
    show ∀ u, (1 + 2 * (T' - T) * (u * (2 / T))) - (1 + 2 * (T'' - T) * (u * (2 / T))) =
      4 / T * u * (T' - T'') from fun u => by ring,
    abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / T)]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ((hK _).trans (le_abs_self K))
    (by positivity)).trans_eq (by ring)) (abs_nonneg _)

/-- **The windows of the pieces are carried to each other.** -/
theorem neckMove_window (hT : 0 < T) (hTT : T ≤ T') {r : ℝ} (hr : 4 * r ≤ T) (k : Bool) (t : ℝ) :
    (|t - glueShift T k| ≤ r → neckMove T T' t - glueShift T' k = t - glueShift T k ∧
        deriv (neckMove T T') t = 1) ∧
      (r < |t - glueShift T k| → r < |neckMove T T' t - glueShift T' k|) := by
  obtain ⟨lo, hi⟩ := neckMove_mem hTT t
  cases k
  · simp only [glueShift, cond_false, sub_zero]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have ht : t ≤ T / 4 := by linarith [le_abs_self t]
      exact ⟨neckMove_of_le hT (by linarith), deriv_neckMove_eq_one hT (Or.inl (by linarith))⟩
    · rcases lt_abs.1 h with h' | h'
      · exact h'.trans_le (lo.trans (le_abs_self _))
      · rcases le_total t 0 with h0 | h0
        · rwa [neckMove_of_le hT (by linarith)]
        · exact lt_of_lt_of_le (by linarith) ((h0.trans lo).trans (le_abs_self _))
  · simp only [glueShift, cond_true]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have ht : 7 * T / 4 ≤ t := by linarith [neg_abs_le (t - 2 * T)]
      exact ⟨by rw [neckMove_of_ge hT (by linarith)]; ring,
        deriv_neckMove_eq_one hT (Or.inr (by linarith))⟩
    · rcases lt_abs.1 h with h' | h'
      · rcases le_total (5 * T / 4) t with h0 | h0
        · rwa [neckMove_of_ge hT h0, show t + 2 * (T' - T) - 2 * T' = t - 2 * T by ring]
        · exact lt_of_lt_of_le (by linarith) (abs_nonneg _)
      · exact lt_of_lt_of_le (show r < -(neckMove T T' t - 2 * T') by linarith) (neg_le_abs _)

/-- In the middle of the neck a glued potential is the end that the pieces share. -/
theorem gluedPotential_eq_middle (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) {x : ℝ × ℝ} (hx : x.2 ∈ Icc R (2 * T - R)) :
    gluedPotential T S₁ S₂ x = diagI m := by
  unfold gluedPotential
  split_ifs with h
  · exact (h₁.2 x.1 x.2).2.1 hx.1
  · exact (h₂.2 _ _).1 (by linarith [hx.2])

/-- **A stretched glued potential** is the glued one times the speed. -/
theorem moveTerm_neckMove_gluedPotential (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) (hR : 2 * R + 2 ≤ T) (hTT : T ≤ T') (x : ℝ × ℝ) :
    moveTerm (neckMove T T') (gluedPotential T' S₁ S₂) x =
      deriv (neckMove T T') x.2 • gluedPotential T S₁ S₂ x := by
  have hR1 := h₁.1
  have hT : 0 < T := by linarith
  rw [moveTerm]
  congr 1
  rcases le_total x.2 (3 * T / 4) with h | h
  · rw [show movePoint (neckMove T T') x = x from Prod.ext rfl (neckMove_of_le hT h),
      gluedPotential_eq_first h₁ h₂ hR (by linarith),
      gluedPotential_eq_first h₁ h₂ (by linarith) (by linarith)]
  rcases le_total (5 * T / 4) x.2 with h' | h'
  · rw [show movePoint (neckMove T T') x = (x.1, x.2 + 2 * (T' - T)) from
        Prod.ext rfl (neckMove_of_ge hT h'),
      gluedPotential_eq_second h₁ h₂ hR (by linarith),
      gluedPotential_eq_second h₁ h₂ (by linarith)
        (show T' / 2 ≤ x.2 + 2 * (T' - T) by linarith)]
    exact congrArg S₂ (Prod.ext rfl (by ring))
  obtain ⟨lo, hi⟩ := neckMove_mem hTT x.2
  rw [gluedPotential_eq_middle (T := T) (x := x) h₁ h₂ ⟨by linarith, by linarith⟩,
    gluedPotential_eq_middle h₁ h₂
    (show (movePoint (neckMove T T') x).2 ∈ Icc R (2 * T' - R) from
      ⟨by simp only [movePoint]; linarith, by simp only [movePoint]; linarith⟩)]

/-- A move without displacement keeps every operator. -/
theorem moveOperator_eq_self {h : ℝ} {g : ℝ → ℝ} {hh : 1 / 5 ≤ h} (hg : IsHeightMove h h g)
    (hid : ∀ t, g t = t) (D : RectangleW d hh →L[ℝ] RectangleE d h) :
    moveOperator hg hh hh D = D := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  have e : moveSections hg hh hh ξ = ξ := Subtype.ext (moveJets_eq_self (hh := hh) hg hid _)
  rw [moveOperator_apply, coe_moveFields, moveTarget_eq_self (hh := hh) hg hid]
  exact congrArg D ((moveSections hg hh hh).symm_apply_eq.2 e.symm)

section Lengths

variable {T T' T'' : NeckLength}

/-- The stretch between two lengths. -/
theorem isHeightMove_neckLength (hTT : T ≤ T') :
    IsHeightMove (2 * (T : ℝ)) (2 * (T' : ℝ)) (neckMove T T') :=
  isHeightMove_neckMove T.2 hTT

/-- **Conjugated glued operators are close.** -/
theorem exists_norm_moveOperator_glued_sub_le {φ : Fin 4 → Fin d → ℝ}
    (h₁ : IsTriangleStaticPotential a b m R S₁) (h₂ : IsTriangleStaticPotential m c e R S₂)
    (hpot : ∀ T : NeckLength, 2 * R + 2 ≤ (T : ℝ) →
      IsRectanglePotential (2 * (T : ℝ)) φ (gluedPotential T S₁ S₂)) :
    ∃ K, 0 ≤ K ∧ ∀ (T T' T'' : NeckLength) (hT' : T ≤ T') (hT'' : T ≤ T''),
      2 * R + 2 ≤ (T : ℝ) →
      ‖moveOperator (isHeightMove_neckLength hT') (neckHeight_le T) (neckHeight_le T')
          (rectangleModelMap (neckHeight_le T') (gluedPotential T' S₁ S₂)) -
        moveOperator (isHeightMove_neckLength hT'') (neckHeight_le T) (neckHeight_le T'')
          (rectangleModelMap (neckHeight_le T'') (gluedPotential T'' S₁ S₂))‖ ≤
        K / T * |(T' : ℝ) - T''| := by
  obtain ⟨K, hK₀, hK⟩ := exists_deriv_neckMove_sub_le
  refine ⟨3 * (K * (1 + ‖diagI m‖)), by positivity, fun T T' T'' hT' hT'' hR => ?_⟩
  have hT0 : (0 : ℝ) < T := (isLongNeck_neckLength T).pos
  have hR1 := h₁.1
  have hA : IsPuncturedTerm (d := d) fun _ : ℝ × ℝ => Gauge.mulI d - Gauge.mulI d :=
    ⟨continuousOn_const, ‖Gauge.mulI d - Gauge.mulI d‖, fun _ _ => le_rfl⟩
  have hB' := (hpot T' (hR.trans hT')).isPuncturedTerm (neckHeight_le T')
  have hB'' := (hpot T'' (hR.trans hT'')).isPuncturedTerm (neckHeight_le T'')
  rw [← rectangleFieldMap_mulI _ _ hB', ← rectangleFieldMap_mulI _ _ hB'']
  refine (norm_moveOperator_fieldMap_sub_le _ _ _ (isHeightMove_neckLength hT'') _ hA hA hB' hB''
    (ε := K * (1 + ‖diagI m‖) / T * |(T' : ℝ) - T''|) (by positivity) fun x _ => ?_).trans_eq
      (by ring)
  have hd := hK T T' T'' x.2 hT0
  have hle : K / T * |(T' : ℝ) - T''| ≤ K * (1 + ‖diagI m‖) / T * |(T' : ℝ) - T''| := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hT0.le) (abs_nonneg _)
    exact le_mul_of_one_le_right hK₀ (le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨hd.trans hle, by rw [sub_self, norm_zero]; positivity, ?_⟩
  rw [moveTerm_neckMove_gluedPotential h₁ h₂ hR hT',
    moveTerm_neckMove_gluedPotential h₁ h₂ hR hT'', 
    show ∀ (u v : ℝ) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ‖u • A - v • A‖ = |u - v| * ‖A‖ from
      fun u v A => (congrArg norm (sub_smul u v A).symm).trans (norm_smul (u - v) A)]
  refine (mul_le_of_le_one_left (by positivity) (scale_spec _ x).2.1).trans ?_
  by_cases hx : x.2 < 3 * T / 4 ∨ 5 * T / 4 < x.2
  · rw [deriv_neckMove_eq_one hT0 hx, deriv_neckMove_eq_one hT0 hx, sub_self, abs_zero, zero_mul]
    positivity
  simp only [not_or, not_lt] at hx
  rw [gluedPotential_eq_middle h₁ h₂ ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  exact (mul_le_mul hd (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- **A vector in the window of a piece is carried to itself.** -/
theorem moveFields_shiftValue (hTT : T ≤ T') (k : Bool) {r : ℝ} (hr : 4 * r ≤ T) {v : TriangleE d}
    (hv : ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), r < |y.2| → v y = 0) :
    moveFields (isHeightMove_neckLength hTT) (neckHeight_le T) (neckHeight_le T')
        ((shiftValue (isShiftCut_neckIns (C := fun _ => ({0} : Finset ℝ))
          (isLongNeck_neckLength T') (gluePunctures_triangles (T' : ℝ)) k) :
            TriangleE d →L[ℝ] RectangleE d (2 * (T' : ℝ))) v) =
      (shiftValue (isShiftCut_neckIns (C := fun _ => ({0} : Finset ℝ))
          (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ)) k) :
            TriangleE d →L[ℝ] RectangleE d (2 * (T : ℝ))) v := by
  have hg := isHeightMove_neckLength hTT
  have hr' : 4 * r ≤ (T' : ℝ) := hr.trans hTT
  have hwin := neckMove_window (isLongNeck_neckLength T).pos hTT hr k
  rw [coe_moveFields]
  refine Lp.ext ?_
  filter_upwards [coeFn_moveTarget hg (neckHeight_le T) (neckHeight_le T') _,
    ae_movePoint hg (neckHeight_le T) (neckHeight_le T') (coeFn_shiftValue_smul
      (isShiftCut_neckIns (C := fun _ => ({0} : Finset ℝ)) (isLongNeck_neckLength T')
        (gluePunctures_triangles (T' : ℝ)) k) v),
    coeFn_shiftValue_smul (isShiftCut_neckIns (C := fun _ => ({0} : Finset ℝ))
      (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ)) k) v,
    ae_movePoint hg (neckHeight_le T) (neckHeight_le T')
      (ae_moveTime hv ({0, 2 * (T' : ℝ)} : Finset ℝ) (glueShift T' k)),
    ae_moveTime hv ({0, 2 * (T : ℝ)} : Finset ℝ) (glueShift T k)] with x e₁ e₂ e₃ z' z
  rw [e₁, e₂, e₃]
  by_cases hx : |x.2 - glueShift T k| ≤ r
  · obtain ⟨hp, hd⟩ := (hwin x.2).1 hx
    have hpt : moveTime (glueShift T' k) (movePoint (neckMove (T : ℝ) T') x) = moveTime (glueShift T k) x :=
      Prod.ext rfl hp
    have hs := (scale_spec ({0, 2 * (T' : ℝ)} : Finset ℝ) (movePoint (neckMove (T : ℝ) T') x)).2.2
    rw [show (movePoint (neckMove (T : ℝ) T') x).2 = neckMove (T : ℝ) T' x.2 from rfl,
      (cuts_eq_of_abs_le T.2.le hr hx k).1,
      (cuts_eq_of_abs_le (t := (neckMove (T : ℝ) T') x.2) T'.2.le hr' (hp.symm ▸ hx) k).1, if_pos rfl, one_smul,
      one_smul, hd, mul_one, smul_smul]
    simp only [moveRatio, scaleRatio, hpt]
    refine congrArg (· • _) ?_
    linear_combination scale ({0, 2 * (T : ℝ)} : Finset ℝ) x *
      unscale ({0} : Finset ℝ) (moveTime (glueShift T k) x) * hs
  · rw [z (not_le.1 hx), z' ((hwin x.2).2 (not_le.1 hx))]
    simp

/-- **A form that sees the window of a piece is carried to itself.** -/
theorem apply_shiftSections_moveSections_symm (hTT : T ≤ T') (k : Bool) {r : ℝ} (hr : 4 * r ≤ T)
    {ℓ : TriangleW d →L[ℝ] ℝ} (hℓ : IsSeenWithin r ℓ) (u : RectangleW d (neckHeight_le T)) :
    ℓ ((shiftSections (isShiftCut_neckRes (C := fun _ => ({0} : Finset ℝ))
        (isLongNeck_neckLength T') (gluePunctures_triangles (T' : ℝ)) k) :
          RectangleW d (neckHeight_le T') →L[ℝ] TriangleW d)
        ((moveSections (isHeightMove_neckLength hTT) (neckHeight_le T) (neckHeight_le T')).symm u)) =
      ℓ ((shiftSections (isShiftCut_neckRes (C := fun _ => ({0} : Finset ℝ))
        (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ)) k) :
          RectangleW d (neckHeight_le T) →L[ℝ] TriangleW d) u) := by
  have hg := isHeightMove_neckLength hTT
  refine sub_eq_zero.1 ((map_sub ℓ _ _).symm.trans (hℓ _ fun y hy hyr => ?_))
  have hx : |y.2 + glueShift T k - glueShift T k| ≤ r := by simpa using hyr
  have hx' : |y.2 + glueShift T' k - glueShift T' k| ≤ r := by simpa using hyr
  have hinv : Function.invFun (neckMove (T : ℝ) T') (y.2 + glueShift T' k) = y.2 + glueShift T k := by
    have := ((neckMove_window (isLongNeck_neckLength T).pos hTT hr k
      (y.2 + glueShift T k)).1 hx).1
    rw [show y.2 + glueShift T' k = (neckMove (T : ℝ) T') (y.2 + glueShift T k) by linarith, hg.invFun_apply]
  rw [map_sub, Pi.sub_apply, rep_shiftSections _ _ hy, rep_shiftSections _ _ hy,
    (cuts_eq_of_abs_le T.2.le hr hx k).2.2.1,
    (cuts_eq_of_abs_le T'.2.le (hr.trans hTT) hx' k).2.2.1,
    if_pos rfl, one_smul, one_smul, rep_moveSections_symm, sub_eq_zero]
  exact congrArg (rep u) (Prod.ext rfl (by simpa [movePoint, moveTime] using hinv))

/-- **Borders in the windows of the pieces are carried to borders.** -/
theorem moveBorder_pushBorder (hTT : T ≤ T') {r : ℝ} (hr : 4 * r ≤ T) {mv nv : ℕ}
    {v : Fin mv → TriangleE d}
    (hv : ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), r < |y.2| → v j y = 0)
    {ℓ : Fin nv → TriangleW d →L[ℝ] ℝ} (hℓ : ∀ i, IsSeenWithin r (ℓ i))
    (M : Matrix (Fin nv) (Fin mv) ℝ) :
    moveBorder (isHeightMove_neckLength hTT) (neckHeight_le T) (neckHeight_le T')
        (pushBorder (trianglePatching d T').cutE (trianglePatching d T').resW v ℓ M) =
      pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW v ℓ M ∧
    moveBorder (isHeightMove_neckLength hTT) (neckHeight_le T) (neckHeight_le T')
        (pushBorder (trianglePatching d T').cutE' (trianglePatching d T').resW' v ℓ M) =
      pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW' v ℓ M := by
  refine ⟨?_, ?_⟩ <;>
    refine (show ∀ {ψ ψ' : Fin mv → RectangleE d (2 * (T : ℝ))}
        {Q Q' : RectangleW d (neckHeight_le T) → Fin nv → ℝ}, ψ = ψ' → Q = Q' →
          (⟨mv, nv, ψ, Q, M⟩ : RectangleBorder d (neckHeight_le T)) = ⟨mv, nv, ψ', Q', M⟩ by
      rintro _ _ _ _ rfl rfl; rfl) ?_ ?_
  · exact funext fun j => moveFields_shiftValue hTT false hr (hv j)
  · exact funext fun u => funext fun i =>
      apply_shiftSections_moveSections_symm hTT false hr (hℓ i) u
  · exact funext fun j => moveFields_shiftValue hTT true hr (hv j)
  · exact funext fun u => funext fun i =>
      apply_shiftSections_moveSections_symm hTT true hr (hℓ i) u

end Lengths

end FloerTheory.RectangleSigns

end
