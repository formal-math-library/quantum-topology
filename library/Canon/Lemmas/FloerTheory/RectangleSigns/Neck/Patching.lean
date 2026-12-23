/-
The patching of two punctured strips along a long neck, with its estimates.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Patch
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceCuts
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse

/-!
# Patching along a long neck

Two punctured strips and the strip glued from them at the neck length `T` have spaces of their own
for every `T`.  The cut-offs of the neck patch them: the patching is bounded and makes a vector
and a form seen in a window of one piece a block that the other piece does not see.

## Main definitions

* `FloerTheory.RectangleSigns.neckPatching`: the patching.
* `FloerTheory.RectangleSigns.IsSeenWithin`: forms that see a window of heights.

## Main results

* `FloerTheory.RectangleSigns.exists_isBlock_neckPatching`: the blocks of both pieces.
-/

open MeasureTheory Set Filter Topology FloerAnalysis FloerAnalysis.Punctured
open FarFloer.Signs (Patching rep_shiftSections mem_puncturedStrip_iff)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {C' : Finset ℝ}
  {hC : ∀ k, IsSpaced (C k)} {hC' : IsSpaced C'} {T : ℝ}

/-- Insertion of a piece into a strip with the punctures of the glued one. -/
theorem isShiftCut_neckIns (hN : IsLongNeck C T) (hG : gluePunctures C T = C') (k : Bool) :
    IsShiftCut (C k) C' (insCut T k) (glueShift T k) :=
  hG ▸ hN.isShiftCut_ins k

/-- Restriction to a piece from a strip with the punctures of the glued one. -/
theorem isShiftCut_neckRes (hN : IsLongNeck C T) (hG : gluePunctures C T = C') (k : Bool) :
    IsShiftCut C' (C k) (fun t => partCut T k (t + glueShift T k)) (-glueShift T k) :=
  hG ▸ hN.isShiftCut_res k

variable (d p hC hC') in
/-- **The patching along the neck** of the spaces of two pieces and of the glued strip. -/
def neckPatching (hN : IsLongNeck C T) (hG : gluePunctures C T = C') :
    Patching (PuncturedSections d (hC false) p) (PuncturedSections d (hC true) p)
      (PuncturedSections d hC' p) (Lp (Fin d → ℂ) p (puncturedMeasure (C false)))
      (Lp (Fin d → ℂ) p (puncturedMeasure (C true))) (Lp (Fin d → ℂ) p (puncturedMeasure C')) where
  cutW := shiftSections (isShiftCut_neckIns hN hG false)
  cutW' := shiftSections (isShiftCut_neckIns hN hG true)
  resW := shiftSections (isShiftCut_neckRes hN hG false)
  resW' := shiftSections (isShiftCut_neckRes hN hG true)
  cutE := shiftValue (isShiftCut_neckIns hN hG false)
  cutE' := shiftValue (isShiftCut_neckIns hN hG true)
  resE := shiftValue (isShiftCut_neckRes hN hG false)
  resE' := shiftValue (isShiftCut_neckRes hN hG true)
  sum_W w := by
    subst hG
    have h := sum_shiftSections_ins_res (hC := hC) hN w
    rw [Fintype.sum_bool, add_comm] at h
    exact h
  sum_E f := by
    subst hG
    have h := sum_shiftValue_ins_res hN f
    rw [Fintype.sum_bool, add_comm] at h
    exact h

variable (d p hC) in
/-- The shifts of the neck have one bound for all lengths. -/
theorem exists_norm_neck_le : ∃ c : ℝ, 1 ≤ c ∧ ∀ T : ℝ, ∀ (hN : IsLongNeck C T) {C' : Finset ℝ}
    (hC' : IsSpaced C') (hG : gluePunctures C T = C') (k : Bool),
    ‖(shiftSections (isShiftCut_neckIns hN hG k) :
      PuncturedSections d (hC k) p →L[ℝ] PuncturedSections d hC' p)‖ ≤ c ∧
    ‖(shiftSections (isShiftCut_neckRes hN hG k) :
      PuncturedSections d hC' p →L[ℝ] PuncturedSections d (hC k) p)‖ ≤ c ∧
    ‖(shiftValue (isShiftCut_neckIns hN hG k) :
      Lp (Fin d → ℂ) p (puncturedMeasure (C k)) →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure C'))‖ ≤ c ∧
    ‖(shiftValue (isShiftCut_neckRes hN hG k) :
      Lp (Fin d → ℂ) p (puncturedMeasure C') →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure (C k)))‖ ≤ c := by
  obtain ⟨K, hK₀, hK⟩ := exists_slope_insCut
  set N := (C false).card + (C true).card
  refine ⟨(3 + K + 18 * N) * (1 + 9 * N), one_le_mul_of_one_le_of_one_le
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith [Nat.cast_nonneg (α := ℝ) N]),
    fun T hN C' hC' hG k => ?_⟩
  have hk : (C k).card ≤ N := by cases k <;> simp [N]
  have hcard : C'.card ≤ N := hG ▸ card_gluePunctures_le C T
  have hT' : K / |T| ≤ K := div_le_self hK₀ (le_trans (by linarith [hN.four_le]) (le_abs_self T))
  have hins : ∀ t, |deriv (insCut T k) t| ≤ K := fun t => (hK T k t).1.trans hT'
  have hres : ∀ t, |deriv (fun t => partCut T k (t + glueShift T k)) t| ≤ K := fun t => by
    rw [deriv_comp_add_const]
    exact (hK T k _).2.trans hT'
  exact ⟨(norm_shiftSections_le _ hk hcard hins).1, (norm_shiftSections_le _ hcard hk hres).1,
    (norm_shiftSections_le (R := CR.realSubspace d) (hC := hC k) (hC' := hC') _ hk hcard hins).2,
    (norm_shiftSections_le (R := CR.realSubspace d) (hC := hC') (hC' := hC k) _ hcard hk hres).2⟩

/-- A form that sees only the heights `|t| ≤ w`. -/
def IsSeenWithin {C₀ : Finset ℝ} {hC₀ : IsSpaced C₀} (w : ℝ)
    (ℓ : PuncturedSections d hC₀ p →L[ℝ] ℝ) : Prop :=
  ∀ ξ : PuncturedSections d hC₀ p,
    (∀ x ∈ puncturedStrip C₀, |x.2| ≤ w → rep ξ x = 0) → ℓ ξ = 0

/-- An evaluation sees the window that holds its point. -/
theorem isSeenWithin_of_eq {C₀ : Finset ℝ} {hC₀ : IsSpaced C₀} {w : ℝ}
    {ℓ : PuncturedSections d hC₀ p →L[ℝ] ℝ} {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C₀)
    (hw : |x.2| ≤ w) (l : (Fin d → ℂ) →L[ℝ] ℝ) (h : ∀ ξ, ℓ ξ = l (rep ξ x)) :
    IsSeenWithin w ℓ := fun ξ hξ => by
  rw [h, hξ x hx hw, map_zero]

/-- A point in the window of a piece is off the glued punctures. -/
theorem mem_puncturedStrip_neck (hN : IsLongNeck C T) (hG : gluePunctures C T = C') {k : Bool}
    {w : ℝ} (hw : 4 * w ≤ T) {y : ℝ × ℝ} (hy : y ∈ puncturedStrip (C k)) (hyw : |y.2| ≤ w) :
    moveTime (-glueShift T k) y ∈ puncturedStrip C' := by
  obtain ⟨hys, hyc⟩ := mem_puncturedStrip_iff.1 hy
  refine mem_puncturedStrip_iff.2 ⟨⟨hys.1, mem_univ _⟩, fun c hc e => ?_⟩
  obtain ⟨j, hj⟩ := exists_of_mem_gluePunctures (hG ▸ hc)
  simp only [moveTime, Prod.ext_iff] at e
  have ey : y.2 = c - glueShift T k := by linarith [e.2]
  rcases eq_or_ne j k with rfl | hne
  · exact hyc _ hj (Prod.ext e.1 ey)
  · have := hN.bound j _ hj
    have := hN.four_le
    obtain ⟨h₁, h₂⟩ := abs_le.1 hyw
    have := le_abs_self (c - glueShift T j)
    have := neg_abs_le (c - glueShift T j)
    cases j <;> cases k <;> simp_all [glueShift] <;> linarith

/-- In its window a piece is restored by restriction, and the other piece is not seen. -/
theorem rep_neckRes_neckIns (hN : IsLongNeck C T) (hG : gluePunctures C T = C') {k j : Bool}
    {w : ℝ} (hw : 4 * w ≤ T) (ξ : PuncturedSections d (hC j) p) {y : ℝ × ℝ}
    (hy : y ∈ puncturedStrip (C k)) (hyw : |y.2| ≤ w) :
    rep (shiftSections (hC := hC') (hC' := hC k) (isShiftCut_neckRes hN hG k)
        (shiftSections (hC := hC j) (hC' := hC') (isShiftCut_neckIns hN hG j) ξ)) y =
      if j = k then rep ξ (moveTime (glueShift T j) (moveTime (-glueShift T k) y)) else 0 := by
  have hsee := cuts_eq_of_abs_le (j := k) hN.four_le hw
    (show |y.2 + glueShift T k - glueShift T k| ≤ w by simpa using hyw)
  rw [rep_shiftSections _ _ hy, rep_shiftSections _ _ (mem_puncturedStrip_neck hN hG hw hy hyw),
    (hsee k).2.2.1, if_pos rfl, one_smul,
    show (moveTime (-glueShift T k) y).2 = y.2 + glueShift T k by simp [moveTime], (hsee j).1]
  split_ifs <;> simp

/-- Inserting and restricting the values that live in a window gives them back, and none of them
on the other piece. -/
theorem shiftValue_neckRes_neckIns (hN : IsLongNeck C T) (hG : gluePunctures C T = C')
    {k j : Bool} {w : ℝ} (hw : 4 * w ≤ T) {v : Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hv : ∀ᵐ y ∂puncturedMeasure (C j), w < |y.2| → v y = 0) :
    shiftValue (isShiftCut_neckRes hN hG k) (shiftValue (isShiftCut_neckIns hN hG j) v) =ᵐ[
        puncturedMeasure (C k)]
      fun y => if j = k then v (moveTime (glueShift T j) (moveTime (-glueShift T k) y)) else 0 := by
  filter_upwards [coeFn_shiftValue_smul (isShiftCut_neckRes hN hG k)
      (shiftValue (isShiftCut_neckIns hN hG j) v),
    ae_moveTime (coeFn_shiftValue_smul (isShiftCut_neckIns hN hG j) v) (C k) (-glueShift T k),
    ae_moveTime (ae_moveTime hv C' (glueShift T j)) (C k) (-glueShift T k)] with y e₁ e₂ e₃
  rw [e₁, e₂]
  set z := moveTime (glueShift T j) (moveTime (-glueShift T k) y) with hz
  have hz2 : z.2 = y.2 + glueShift T k - glueShift T j := by simp [hz, moveTime]
  by_cases hzw : w < |z.2|
  · simp [e₃ hzw]
  have hsee := cuts_eq_of_abs_le (j := j) hN.four_le hw
    (show |y.2 + glueShift T k - glueShift T j| ≤ w by rw [← hz2]; exact not_lt.1 hzw)
  rw [show (moveTime (-glueShift T k) y).2 = y.2 + glueShift T k by simp [moveTime],
    (hsee k).2.2.1, (hsee j).1, if_pos rfl, one_smul]
  rcases eq_or_ne j k with rfl | hne
  · have hr := scaleRatio_mul_scaleRatio (C j) C' (glueShift T j) (moveTime (-glueShift T j) y)
    rw [moveTime_moveTime_neg] at hr
    rw [if_pos rfl, one_smul, smul_smul, hr, one_smul, if_pos rfl]
  · rw [if_neg hne.symm, zero_smul, if_neg hne]

/-- The two pieces back in a window, for forms. -/
theorem IsSeenWithin.apply_neck (hN : IsLongNeck C T) (hG : gluePunctures C T = C') {k : Bool}
    {w : ℝ} (hw : 4 * w ≤ T) {ℓ : PuncturedSections d (hC k) p →L[ℝ] ℝ} (hℓ : IsSeenWithin w ℓ) :
    (∀ ξ : PuncturedSections d (hC k) p,
      ℓ (shiftSections (hC := hC') (isShiftCut_neckRes hN hG k)
        (shiftSections (hC' := hC') (isShiftCut_neckIns hN hG k) ξ)) = ℓ ξ) ∧
    ∀ ξ : PuncturedSections d (hC !k) p,
      ℓ (shiftSections (hC := hC') (isShiftCut_neckRes hN hG k)
        (shiftSections (hC' := hC') (isShiftCut_neckIns hN hG !k) ξ)) = 0 := by
  refine ⟨fun ξ => sub_eq_zero.1 ((map_sub ℓ _ _).symm.trans (hℓ _ fun x hx hxw => ?_)),
    fun ξ => hℓ _ fun x hx hxw => ?_⟩
  · rw [map_sub, Pi.sub_apply, rep_neckRes_neckIns hN hG hw ξ hx hxw, if_pos rfl,
      moveTime_moveTime_neg, sub_self]
  · rw [rep_neckRes_neckIns hN hG hw ξ hx hxw, if_neg (by cases k <;> decide)]

variable (hC) in
/-- **Vectors and forms of a piece are blocks** once the neck is long. -/
theorem exists_isBlock_neckPatching (hp' : p ≠ ⊤) {m n m' n' : ℕ}
    (e : Fin m → Lp (Fin d → ℂ) p (puncturedMeasure (C false)))
    (e' : Fin m' → Lp (Fin d → ℂ) p (puncturedMeasure (C true)))
    {ℓ : Fin n → PuncturedSections d (hC false) p →L[ℝ] ℝ}
    {ℓ' : Fin n' → PuncturedSections d (hC true) p →L[ℝ] ℝ} {w : ℝ}
    (hℓ : ∀ i, IsSeenWithin w (ℓ i)) (hℓ' : ∀ i, IsSeenWithin w (ℓ' i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ T ≥ L, ∀ (hN : IsLongNeck C T) {C' : Finset ℝ} (hC' : IsSpaced C')
      (hG : gluePunctures C T = C'),
      (neckPatching d p hC hC' hN hG).IsBlock e ℓ
          (fun i => (neckPatching d p hC hC' hN hG).cutE (e i))
          (fun i => (ℓ i).comp (neckPatching d p hC hC' hN hG).resW) δ ∧
        (neckPatching d p hC hC' hN hG).swap.IsBlock e' ℓ'
          (fun i => (neckPatching d p hC hC' hN hG).cutE' (e' i))
          (fun i => (ℓ' i).comp (neckPatching d p hC hC' hN hG).resW') δ := by
  obtain ⟨c, hc, hb⟩ := exists_norm_neck_le d p hC
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have htail : ∀ (k : Bool) (f : Lp (Fin d → ℂ) p (puncturedMeasure (C k))), ∃ L, ∀ T ≥ L,
      ∀ (hN : IsLongNeck C T) {C' : Finset ℝ} (hC' : IsSpaced C')
        (hG : gluePunctures C T = C'),
      ‖shiftValue (isShiftCut_neckRes hN hG k) (shiftValue (isShiftCut_neckIns hN hG k) f) - f‖ ≤
          δ ∧
        ‖shiftValue (isShiftCut_neckRes hN hG !k) (shiftValue (isShiftCut_neckIns hN hG k) f)‖ ≤
          δ := by
    intro k f
    obtain ⟨u, hu, hue⟩ := GLUA.exists_tail hp' f (A := fun r => {t : ℝ | r < |t|})
      (fun r => measurableSet_lt measurable_const measurable_abs)
      fun t => (eventually_gt_atTop |t|).mono fun r hr => by simpa using hr.le
    obtain ⟨r, hr⟩ := eventually_atTop.1
      ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const
        (show 0 < δ / (c * c + 1) by positivity))
    refine ⟨4 * r, fun T hT hN C' hC' hG => ?_⟩
    have hv : ∀ᵐ y ∂puncturedMeasure (C k), r < |y.2| → (f - u r) y = 0 := by
      filter_upwards [Lp.coeFn_sub f (u r), hue r] with y h₁ h₂ h
      rw [h₁, Pi.sub_apply, h₂ h, sub_self]
    have e₁ : shiftValue (isShiftCut_neckRes hN hG k)
        (shiftValue (isShiftCut_neckIns hN hG k) (f - u r)) = f - u r :=
      Lp.ext ((shiftValue_neckRes_neckIns hN hG hT hv).trans (Eventually.of_forall fun y => by
        simp [moveTime_moveTime_neg]))
    have e₂ : shiftValue (isShiftCut_neckRes hN hG !k)
        (shiftValue (isShiftCut_neckIns hN hG k) (f - u r)) = 0 :=
      Lp.ext (((shiftValue_neckRes_neckIns hN hG hT hv).trans (Eventually.of_forall fun y => by
        simp only [if_neg (show k ≠ !k by cases k <;> decide), Pi.zero_apply])).trans
        (Lp.coeFn_zero _ _ _).symm)
    have hu' : ‖u r‖ ≤ δ / (c * c + 1) := hr r le_rfl
    rw [le_div_iff₀ (by positivity)] at hu'
    have hres : ∀ j, ‖shiftValue (isShiftCut_neckRes hN hG j)
        (shiftValue (isShiftCut_neckIns hN hG k) (u r))‖ ≤ c * (c * ‖u r‖) := fun j =>
      (ContinuousLinearMap.le_of_opNorm_le _ (hb T hN hC' hG j).2.2.2 _).trans
        (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_of_opNorm_le _ (hb T hN hC' hG k).2.2.1 _) hc0.le)
    rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub] at e₁
    rw [map_sub, map_sub, sub_eq_zero] at e₂
    refine ⟨?_, ?_⟩
    · rw [e₁]
      exact (norm_sub_le _ _).trans (by linarith [hres k])
    · rw [e₂]
      exact (hres _).trans (by nlinarith [norm_nonneg (u r)])
  choose L hL using htail
  refine ⟨(∑ i, |L false (e i)|) + (∑ i, |L true (e' i)|) + 4 * |w|,
    fun T hT hN C' hC' hG => ?_⟩
  have h0 : 0 ≤ ∑ i, |L false (e i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h0' : 0 ≤ ∑ i, |L true (e' i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hwT : 4 * w ≤ T := by linarith [le_abs_self w]
  have hLT : ∀ i, L false (e i) ≤ T := fun i => by
    linarith [le_abs_self (L false (e i)), abs_nonneg w, Finset.single_le_sum
      (f := fun i => |L false (e i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)]
  have hLT' : ∀ i, L true (e' i) ≤ T := fun i => by
    linarith [le_abs_self (L true (e' i)), abs_nonneg w, Finset.single_le_sum
      (f := fun i => |L true (e' i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)]
  refine ⟨⟨fun i => ?_, fun i => (hL false (e i) T (hLT i) hN hC' hG).1,
      fun i => (hL false (e i) T (hLT i) hN hC' hG).2,
      fun i ξ => ((hℓ i).apply_neck hN hG hwT).1 ξ, fun i ξ => ((hℓ i).apply_neck hN hG hwT).2 ξ,
      fun i η => rfl⟩,
    ⟨fun i => ?_, fun i => (hL true (e' i) T (hLT' i) hN hC' hG).1,
      fun i => (hL true (e' i) T (hLT' i) hN hC' hG).2,
      fun i ξ => ((hℓ' i).apply_neck hN hG hwT).1 ξ,
      fun i ξ => ((hℓ' i).apply_neck hN hG hwT).2 ξ, fun i η => rfl⟩⟩ <;>
    simp [Patching.swap, hδ.le]

end FloerTheory.RectangleSigns
