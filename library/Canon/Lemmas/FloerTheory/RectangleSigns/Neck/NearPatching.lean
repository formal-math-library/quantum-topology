/-
The neck almost commutes with lead maps whose fields are near those of the pieces.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.Patching

/-!
# Patching with fields near those of the pieces

A shift commutes up to its slope with operators whose fields agree where it is seen, and, when
these fields only agree up to `ε` there, up to the slope and a multiple of `ε`.  So the cut-offs
of a long neck patch the operator of a glued strip from those of two pieces as soon as its fields
are near those of each piece at the heights where this piece is seen.

## Main results

* `FloerTheory.RectangleSigns.norm_shift_comm_near_le`: the commutation.
* `FloerTheory.RectangleSigns.exists_isPatched_neckPatching_near`: the commutators of the neck.
* `FloerTheory.RectangleSigns.exists_isPatched_neckPatching`: for fields that agree, up to `K / T`.
-/

open MeasureTheory Set Filter Topology FloerAnalysis FloerAnalysis.Punctured
open FarFloer.Signs (IsLeadMap isSubstitution_cutSlope shiftField_apply)
open scoped ENNReal NNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The commutation at one point of a cut-off `t` of slope `l` with two equations of ratio `r`,
whose fields are within `ε` of each other where the cut-off is seen. -/
theorem norm_cut_comm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A A' B B' : E →L[ℝ] E} {t r s s' l a ε : ℝ} (hε : 0 ≤ ε) (hs' : 0 ≤ s') (hr : s' = r * s)
    (ha : ‖A'‖ ≤ a) (hnear : t ≠ 0 → ‖A' - A‖ ≤ ε ∧ s' * ‖B' - B‖ ≤ ε) (w : E × E × E) :
    ‖t • r • w.2.1 + A' (t • r • w.2.2 + (s' * l) • w.1) + s' • B' (t • w.1) -
        t • r • (w.2.1 + A w.2.2 + s • B w.1)‖ ≤
      (a + ε) * ‖(s' * l) • w.1‖ +
        2 * ε * ‖(t • w.1, t • r • w.2.1, t • r • w.2.2 + (s' * l) • w.1)‖ := by
  set u := (s' * l) • w.1
  set J₁ := t • w.1 with hJ₁
  set J₃ := t • r • w.2.2 + u with hJ₃
  set J := (J₁, t • r • w.2.1, J₃)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have h₁ : ‖A' u‖ ≤ a * ‖u‖ := A'.le_of_opNorm_le ha u
  rcases eq_or_ne t 0 with h0 | h0
  · have e : J₃ = u ∧ J₁ = 0 := by simp [hJ₁, hJ₃, h0]
    simp only [e.1, e.2, h0, zero_smul, smul_zero, map_zero, zero_add, add_zero, sub_zero]
    nlinarith [norm_nonneg u, norm_nonneg J]
  obtain ⟨hdA, hdB⟩ := hnear h0
  have n₁ : ‖J₁‖ ≤ ‖J‖ := norm_fst_le J
  have n₃ : ‖J₃‖ ≤ ‖J‖ := (norm_snd_le J.2).trans (norm_snd_le J)
  have e : t • r • w.2.1 + A' J₃ + s' • B' J₁ - t • r • (w.2.1 + A w.2.2 + s • B w.1) =
      A' u + (A' - A) (J₃ - u) + s' • (B' - B) J₁ := by
    simp only [hJ₁, hJ₃, hr, sub_apply, add_sub_cancel_right, map_add, map_smul]
    module
  rw [e]
  refine (norm_add₃_le).trans ?_
  have h₂ := ((A' - A).le_of_opNorm_le hdA (J₃ - u)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le J₃ u).trans (add_le_add n₃ le_rfl)) hε)
  have h₃ : ‖s' • (B' - B) J₁‖ ≤ ε * ‖J‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs']
    refine (mul_le_mul_of_nonneg_left ((B' - B).le_opNorm J₁) hs').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hdB n₁ (norm_nonneg _) hε
  linarith

/-- **A shift almost commutes with operators** whose fields are near where it is seen, with the
bound `a` of the lead field, the bound `c` of the shift and the distance `ε` of the fields. -/
theorem norm_shift_comm_near_le {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'}
    {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut C C' χ τ) {K : ℝ} (hK : ∀ t, |deriv χ t| ≤ K)
    {A A' B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    {L' : PuncturedSections d hC' p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C')}
    (hL : IsLeadMap A B L) (hL' : IsLeadMap A' B' L') {a ε c : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hc : ‖(shiftSections h : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC' p)‖ ≤ c)
    (hA' : ∀ᵐ x ∂puncturedMeasure C', ‖A' x‖ ≤ a)
    (hnear : ∀ᵐ x ∂puncturedMeasure C', χ x.2 ≠ 0 →
      ‖A' x - A (moveTime τ x)‖ ≤ ε ∧ scale C' x * ‖B' x - B (moveTime τ x)‖ ≤ ε)
    (ξ : PuncturedSections d hC p) :
    ‖L' (shiftSections h ξ) - shiftValue h (L ξ)‖ ≤
      ((a + ε) * (K * (1 + 9 * C'.card)) + 2 * ε * c) * ‖ξ‖ := by
  set j : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C) :=
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  set v := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).compLp j
  have hs := isSubstitution_cutSlope (d := d) h hK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have haε : 0 ≤ a + ε := by linarith
  -- the norms of the slope times the values and of the jets of the shift, in one space
  set S := substitution hs v
  set J := shiftJets h j
  set S₀ := (Lp.memLp S).norm.toLp
  set J₀ := (Lp.memLp J).norm.toLp
  have hf : ‖L' (shiftSections h ξ) - shiftValue h (L ξ)‖ ≤ ‖(a + ε) • S₀ + (2 * ε) • J₀‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (L' (shiftSections h ξ)) (shiftValue h (L ξ)),
      hL' (shiftSections h ξ), coeFn_shiftJets h j, coeFn_shiftValue_smul h (L ξ),
      ae_moveTime (hL ξ) C' τ, coeFn_substitution hs v,
      ae_moveTime (ContinuousLinearMap.coeFn_compLp
        (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) j) C' τ,
      ae_cut_eq_zero C' χ, hA', hnear, Lp.coeFn_add ((a + ε) • S₀) ((2 * ε) • J₀),
      Lp.coeFn_smul (a + ε) S₀, Lp.coeFn_smul (2 * ε) J₀, (Lp.memLp S).norm.coeFn_toLp,
      (Lp.memLp J).norm.coeFn_toLp]
      with x e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ hAx hnx g₁ g₂ g₃ g₄ g₅
    rw [g₁, Pi.add_apply, g₂, g₃, Pi.smul_apply, Pi.smul_apply, g₄, g₅, e₁, Pi.sub_apply, e₂, e₄,
      coe_shiftSections, e₃, e₅, e₆, smul_eq_mul, smul_eq_mul]
    refine le_trans ?_ (le_abs_self _)
    by_cases hχ : x ∈ shiftRegion χ
    swap
    · obtain ⟨h0, h1⟩ := e₈ hχ
      simp [shiftField, jetPull_apply, h0, h1, substitutionFun, hχ]
    rw [substitutionFun, indicator_of_mem hχ, smul_apply, ContinuousLinearMap.id_apply,
      show v (moveTime τ x) = (j (moveTime τ x)).1 from e₇, shiftField_apply]
    exact norm_cut_comm_le hε (scale_spec C' x).1.le (by
      rw [scaleRatio, mul_assoc, mul_comm (unscale C _), (scale_spec C (moveTime τ x)).2.2,
        mul_one]) hAx hnx (j (moveTime τ x))
  refine hf.trans ((norm_add_le _ _).trans (le_trans ?_ (le_of_eq (add_mul _ _ _).symm)))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg haε, Real.norm_of_nonneg (by positivity),
    Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm, eLpNorm_norm, ← Lp.norm_def, ← Lp.norm_def,
    mul_assoc (a + ε), mul_assoc (2 * ε)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ haε)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · refine (ContinuousLinearMap.le_of_opNorm_le _
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) v).trans ?_
    rw [Real.coe_toNNReal _ hK0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by simpa using natCast_rpow_le (p := p) (9 * C'.card)) hK0)
      ((ContinuousLinearMap.norm_compLp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _)))
      (norm_nonneg _) (by positivity)
  · refine le_trans (le_of_eq ?_) (ContinuousLinearMap.le_of_opNorm_le _ hc ξ)
    rw [Submodule.coe_norm, coe_shiftSections]

variable {C : Bool → Finset ℝ}

variable (d p) in
/-- **The neck almost commutes with lead maps with fields near those of the pieces.**  The fields
of the glued strip need to be near those of a piece only where this piece is seen. -/
theorem exists_isPatched_neckPatching_near (hC : ∀ k, IsSpaced (C k)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ T : ℝ, ∀ (hN : IsLongNeck C T) {C' : Finset ℝ}
      (hC' : IsSpaced C') (hG : gluePunctures C T = C')
      (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (Ak Bk : Bool → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (L : PuncturedSections d hC' p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C'))
      (Lk : ∀ k, PuncturedSections d (hC k) p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure (C k)))
      (ε : ℝ), IsLeadMap A B L → (∀ k, IsLeadMap (Ak k) (Bk k) (Lk k)) → 0 ≤ ε → ε ≤ 1 →
      (∀ k, ∀ᵐ x ∂puncturedMeasure (C k), ‖Ak k x‖ ≤ a) →
      (∀ k, ∀ᵐ x ∂puncturedMeasure C', x.2 ∈ neckSide T k →
        ‖A x - Ak k (moveTime (glueShift T k) x)‖ ≤ ε ∧
          scale C' x * ‖B x - Bk k (moveTime (glueShift T k) x)‖ ≤ ε) →
      (neckPatching d p hC hC' hN hG).IsPatched L (Lk false) (Lk true) c (K / T + K * ε) := by
  obtain ⟨c, hc, hb⟩ := exists_norm_neck_le d p hC
  obtain ⟨K, hK₀, hK⟩ := exists_slope_insCut
  set N := (C false).card + (C true).card
  set M : ℝ := 1 + 9 * N
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  set Q := (a + 1 + M) * (K * M) + 2 * M * c
  refine ⟨c, Q, hc, by positivity,
    fun T hN C' hC' hG A B Ak Bk L Lk ε hL hLk hε hε1 hAk hag => ?_⟩
  have hT0 : 0 < T := hN.pos
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hN' : ∀ k, ((C k).card : ℝ) ≤ N := fun k => by cases k <;> simp [N]
  have hcard : (C'.card : ℝ) ≤ N := by exact_mod_cast hG ▸ card_gluePunctures_le C T
  have hside : ∀ k t, insCut T k t ≠ 0 → t ∈ neckSide T k := fun k t ht => by
    have := le_of_insCut_ne_zero hT0 ht
    cases k <;> simpa [neckSide] using this
  have hbound : ∀ᵐ x ∂puncturedMeasure C', ‖A x‖ ≤ a + 1 := by
    filter_upwards [hag false, hag true, ae_moveTime (hAk false) C' (glueShift T false),
      ae_moveTime (hAk true) C' (glueShift T true)] with x h₀ h₁ b₀ b₁
    rcases le_or_gt x.2 T with ht | ht
    · exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add b₀
        ((h₀ (show x.2 ≤ _ by linarith)).1.trans hε1))
    · exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add b₁
        ((h₁ (show _ ≤ x.2 by linarith)).1.trans hε1))
  -- both bounds, `b` of the lead field and `δ` of the distance, give one error
  have hle : ∀ (m : ℕ) (b δ : ℝ), (m : ℝ) ≤ N → 0 ≤ δ → δ ≤ M * ε → b ≤ a + 1 → 0 ≤ b →
      (b + δ) * (K / |T| * (1 + 9 * m)) + 2 * δ * c ≤ Q / T + Q * ε := by
    intro m b δ hm hδ hδε hb hb0
    have hδM : δ ≤ M := hδε.trans (mul_le_of_le_one_right hM0 hε1)
    have e₁ : K / |T| * (1 + 9 * (m : ℝ)) ≤ K * M / T := by
      rw [abs_of_pos hT0, div_mul_eq_mul_div]
      gcongr
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num))
    have e₂ : (b + δ) * (K / |T| * (1 + 9 * (m : ℝ))) ≤ Q / T := by
      refine (mul_le_mul (add_le_add hb hδM) e₁ (by positivity) (by positivity)).trans ?_
      rw [← mul_div_assoc]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    have e₃ : 2 * δ * c ≤ Q * ε :=
      calc 2 * δ * c ≤ 2 * (M * ε) * c := by gcongr
        _ = 2 * M * c * ε := by ring
        _ ≤ Q * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hε
    linarith
  have hins : ∀ k ξ, ‖L (shiftSections (isShiftCut_neckIns hN hG k) ξ) -
      shiftValue (isShiftCut_neckIns hN hG k) (Lk k ξ)‖ ≤ (Q / T + Q * ε) * ‖ξ‖ := fun k ξ =>
    (norm_shift_comm_near_le (isShiftCut_neckIns hN hG k) (fun t => (hK T k t).1) (hLk k) hL
      (by linarith) hε (hb T hN hC' hG k).1 hbound
      ((hag k).mono fun x hx h0 => hx (hside k _ h0)) ξ).trans
      (mul_le_mul_of_nonneg_right (hle _ _ _ hcard hε (le_mul_of_one_le_left hε hM) le_rfl
        (by linarith)) (norm_nonneg _))
  have hres : ∀ k w, ‖shiftValue (isShiftCut_neckRes hN hG k) (L w) -
      Lk k (shiftSections (isShiftCut_neckRes hN hG k) w)‖ ≤ (Q / T + Q * ε) * ‖w‖ := fun k w => by
    have hseen : ∀ᵐ y ∂puncturedMeasure (C k), partCut T k (y.2 + glueShift T k) ≠ 0 →
        ‖Ak k y - A (moveTime (-glueShift T k) y)‖ ≤ M * ε ∧
          scale (C k) y * ‖Bk k y - B (moveTime (-glueShift T k) y)‖ ≤ M * ε := by
      filter_upwards [ae_moveTime (hag k) (C k) (-glueShift T k)] with y hy h0
      obtain ⟨e₁, e₂⟩ := hy (hside k _ fun h1 => h0 (by
        rw [← insCut_mul_partCut,
          show insCut T k (y.2 + glueShift T k) = 0 by simpa [moveTime] using h1, zero_mul]))
      rw [moveTime_moveTime_neg] at e₁ e₂
      rw [norm_sub_rev, norm_sub_rev (Bk k y)]
      refine ⟨e₁.trans (le_mul_of_one_le_left hε hM), ?_⟩
      set x := moveTime (-glueShift T k) y
      have hsc : scale (C k) y ≤ M * scale C' x := by
        have h := mul_le_mul_of_nonneg_right ((isShiftCut_neckRes hN hG k).scale_mul_unscale_le
          (subset_tsupport _ h0)) (scale_spec C' x).1.le
        rw [mul_assoc, mul_comm (unscale C' x), (scale_spec C' x).2.2, mul_one] at h
        refine h.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).2 ⟨hM0, ?_⟩)
          (scale_spec C' x).1.le)
        nlinarith
      refine (mul_le_mul_of_nonneg_right hsc (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left e₂ hM0
    rw [norm_sub_rev]
    exact (norm_shift_comm_near_le (isShiftCut_neckRes hN hG k) (fun t => by
      rw [deriv_comp_add_const]
      exact (hK T k _).2) hL (hLk k) ha (by positivity) (hb T hN hC' hG k).2.1 (hAk k) hseen
      w).trans (mul_le_mul_of_nonneg_right (hle _ _ _ (hN' k) (by positivity) le_rfl
        (by linarith) ha) (norm_nonneg _))
  exact ⟨hc, ⟨(hb T hN hC' hG false).1, (hb T hN hC' hG true).1⟩,
    ⟨(hb T hN hC' hG false).2.1, (hb T hN hC' hG true).2.1⟩,
    ⟨(hb T hN hC' hG false).2.2.2, (hb T hN hC' hG true).2.2.2⟩,
    hins false, hins true, hres false, hres true⟩

variable (d p) in
/-- **The neck almost commutes with lead maps.**  The fields of the glued strip need to be those of
a piece only at the heights where this piece is seen. -/
theorem exists_isPatched_neckPatching (hC : ∀ k, IsSpaced (C k)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ T : ℝ, ∀ (hN : IsLongNeck C T) {C' : Finset ℝ}
      (hC' : IsSpaced C') (hG : gluePunctures C T = C')
      (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (Ak Bk : Bool → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (L : PuncturedSections d hC' p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C'))
      (Lk : ∀ k, PuncturedSections d (hC k) p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure (C k))),
      IsLeadMap A B L → (∀ k, IsLeadMap (Ak k) (Bk k) (Lk k)) →
      (∀ x ∈ interior HeegaardFloer.strip, ∀ v,
        ‖A x v‖ ≤ a * ‖v‖ ∧ ∀ k, ‖Ak k x v‖ ≤ a * ‖v‖) →
      (∀ k, ∀ x ∈ interior HeegaardFloer.strip, x.2 ∈ neckSide T k →
        A x = Ak k (moveTime (glueShift T k) x) ∧ B x = Bk k (moveTime (glueShift T k) x)) →
      (neckPatching d p hC hC' hN hG).IsPatched L (Lk false) (Lk true) c (K / T) := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_isPatched_neckPatching_near d p hC ha
  refine ⟨c, K, hc, hK, fun T hN C' hC' hG A B Ak Bk L Lk hL hLk hA hag => ?_⟩
  have h0 := h T hN hC' hG A B Ak Bk L Lk 0 hL hLk le_rfl zero_le_one
    (fun k => (ae_mem_interior (C k)).mono fun x hx =>
      ContinuousLinearMap.opNorm_le_bound _ ha fun v => (hA x hx v).2 k)
    fun k => (ae_mem_interior C').mono fun x hx hk => by
      obtain ⟨e₁, e₂⟩ := hag k x hx hk
      simp [e₁, e₂]
  simpa using h0

end FloerTheory.RectangleSigns

end
