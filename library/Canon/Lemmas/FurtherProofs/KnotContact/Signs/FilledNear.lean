/-
Problems with inserted operators are near the problem and the operators.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Coefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Filled

/-!
# Inserted operators at small scales

When operators are put in at the punctures of a problem at a small scale `ε`, the result is that of
the operators inside circles of the radius `ε * √ε` about the punctures, and it is near the problem
outside.

## Main results

* `KnotContact.DiscProblem.exists_isNearBy_filled`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open ScaledHalfPlane (scale exists_norm_sub_le)

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator} {n : ℕ}

private theorem exists_isMarkedBy (P : DiscProblem) :
    ∃ X, P.IsMarkedBy X ∧ ∀ x ∈ X, x = -Complex.I ∨ ∃ i, x = P.puncture i := by
  classical
  refine ⟨insert (-Complex.I) (Finset.univ.image fun i => (P.puncture i : ℂ)),
    ⟨⟨Finset.insert_nonempty _ _, fun x hx => ?_⟩, fun a => ⟨fun ha => ?_, ?_⟩⟩, fun x hx => ?_⟩
  · obtain rfl | hx := Finset.mem_insert.1 hx
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (Complex.ofReal_im _).le
  · obtain h | h := Finset.mem_insert.1 ha
    · simpa using congrArg Complex.im h
    · obtain ⟨i, -, h⟩ := Finset.mem_image.1 h
      exact ⟨i, (Complex.ofReal_injective h).symm⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact (Finset.mem_insert.1 hx).imp_right fun h =>
      (Finset.mem_image.1 h).imp fun i hi => hi.2.symm

/-- Where the punctures are far away, up to the point `x₀`, the distance to it is at most a multiple
of the scale. -/
private theorem exists_norm_sub_le_scale {X : Finset ℂ} (hX : X.Nonempty)
    (hX' : ∀ x ∈ X, x = -Complex.I ∨ ∃ i, x = P.puncture i) {b : ℝ} (hb : 0 < b) (D : ℝ) :
    ∃ c ≥ 1, ∀ x₀ : ℂ, ‖x₀‖ ≤ D → ∀ z ∈ upperHalf, z ∉ X →
      (∀ i, (P.puncture i : ℂ) = x₀ ∨ b ≤ ‖z - P.puncture i‖) → ‖z - x₀‖ ≤ c * scale X z := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : X => ‖(x : ℂ)‖
  have hb1 : 0 < min b 1 := lt_min hb one_pos
  have hs : 1 ≤ √X.card := Real.one_le_sqrt.2 (by exact_mod_cast hX.card_pos)
  have h1 : 1 ≤ 1 + (|B| + |D|) / min b 1 := le_add_of_nonneg_right (by positivity)
  refine ⟨(1 + (|B| + |D|) / min b 1) * √X.card, one_le_mul_of_one_le_of_one_le h1 hs,
    fun x₀ hx₀ z hz hzX h => ?_⟩
  obtain ⟨x, hx, h2⟩ := exists_norm_sub_le hX hzX
  rw [mul_assoc]
  by_cases h3 : x = x₀
  · rw [← h3]
    exact h2.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h2) h1)
  have h4 : min b 1 ≤ ‖z - x‖ := by
    obtain rfl | ⟨i, rfl⟩ := hX' x hx
    · refine (min_le_right _ _).trans (le_trans ?_ (Complex.im_le_norm _))
      have : 0 ≤ z.im := hz
      simpa using this
    · exact (min_le_left _ _).trans ((h i).resolve_left h3)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1))
  have h5 : |B| + |D| ≤ (|B| + |D|) / min b 1 * ‖z - x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb1]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 := norm_sub_le_norm_sub_add_norm_sub z x x₀
  have h7 := norm_sub_le x x₀
  linarith [hB ⟨x, hx⟩, le_abs_self B, le_abs_self D]

/-- **Problems with inserted operators** are near the operators at the punctures, up to the distance
`κ`, if the problem is, and they are near the problem elsewhere. -/
theorem exists_isNearBy_filled (hP : P.HasIndex k) (hends : P.HasEnds top C)
    (htop : top.IsFramed P.radial) {r : Fin P.arity → Vec} (hC : ∀ i, (C i).IsFramed (r i))
    (Q : Fin n → (ℂ → Vec) → ℝ) {b η : ℝ} (hb : 0 < b) (hη : 0 < η) (D L : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, let R := P.filled top Q (fun i => (C i).toProblem) ε
      R.IsOver top ∧ (∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) ∧
        (∀ x₀ : ℂ, ‖x₀‖ ≤ D → IsNearBy (‖· - x₀‖) {z | ∀ i, b ≤ ‖z - P.puncture i‖} η
          (P.frame, P.potential) (R.frame, R.potential)) ∧
        ∀ i κ, (∀ j, j ≠ i → 2 * κ + b ≤ |P.puncture i - P.puncture j|) →
          IsNearBy (‖·‖) {z | L ≤ ‖z‖ ∧ ε ^ 2 * ‖z‖ ≤ 2 * κ} η ((C i).frame, (C i).potential)
            (Coefficients.zoom (P.frame, P.potential) (P.puncture i) (ε ^ 2)) →
          IsNearBy (scale {-Complex.I}) {z | ε ^ 2 * ‖z‖ ≤ 2 * κ} (4 * η)
            ((C i).frame, (C i).potential)
            (Coefficients.zoom (R.frame, R.potential) (P.puncture i) (ε ^ 2)) := by
  obtain ⟨X, hX, hX'⟩ := P.exists_isMarkedBy
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => |P.puncture i|
  obtain ⟨c, hc, hscale⟩ := exists_norm_sub_le_scale hX.1.1 hX' hb (max D B)
  have hc0 : 0 < c := one_pos.trans_le hc
  obtain ⟨ε₀, hε₀, hstar⟩ := exists_isStar_filled hP hends htop hC hX Q 0 1 (div_pos hη hc0)
  refine ⟨min ε₀ (min (min b 1) ((|L| + 1) ^ 2)⁻¹), by positivity, fun ε hε => ?_⟩
  obtain ⟨hε0, hε⟩ := hε
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hε
  obtain ⟨hε1, ⟨hεb, hε2⟩, hεL⟩ := hε
  have hs0 : 0 < √ε := Real.sqrt_pos.2 hε0
  have hs1 : √ε * (|L| + 1) ≤ 1 := by
    refine ((sq_lt_one_iff₀ (by positivity)).1 ?_).le
    rwa [mul_pow, Real.sq_sqrt hε0.le, ← lt_div_iff₀ (by positivity), one_div]
  have hs2 : √ε ≤ 1 := (le_mul_of_one_le_right hs0.le (by linarith [abs_nonneg L])).trans hs1
  have hs3 : |L| + 1 ≤ (√ε)⁻¹ := by
    rwa [← one_div, le_div_iff₀' hs0]
  have hsq : ε ^ 2 * (√ε)⁻¹ = ε * √ε := by
    rw [mul_inv_eq_iff_eq_mul₀ hs0.ne', mul_assoc, Real.mul_self_sqrt hε0.le, sq]
  have hε3 : (ε ^ 2 : ℝ) ≠ 0 := by positivity
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hρ : Real.exp (-1) * (ε * √ε) < b := by
    have h1 := mul_le_mul_of_nonneg_left hs2 hε0.le
    have h2 := mul_le_mul_of_nonneg_right he1.le (mul_pos hε0 hs0).le
    linarith
  intro R
  obtain ⟨hover, himage, eU, eQ, hs⟩ := hstar ε ⟨hε0, hε1⟩ (fun i => (C i).toProblem) fun i =>
    ⟨⟨(hC i).1, (hC i).2.1, (hC i).2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun j => j.elim0,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  -- far from the punctures, one point excepted
  have hfar (x₀ : ℂ) (hx₀ : ‖x₀‖ ≤ max D B) : IsNearBy (‖· - x₀‖) {z | ∀ i,
      Real.exp (-1) * (ε * √ε) < ‖z - P.puncture i‖ ∧
        ((P.puncture i : ℂ) = x₀ ∨ b ≤ ‖z - P.puncture i‖)} η (P.frame, P.potential)
      (R.frame, R.potential) := by
    have h1 {z : ℂ} (hz : z ∈ upperHalf) (h : ∀ i, Real.exp (-1) * (ε * √ε) < ‖z - P.puncture i‖) :
        z ∉ X := fun hzX => by
      obtain rfl | ⟨i, rfl⟩ := hX' z hzX
      · have : 0 ≤ (-Complex.I).im := hz
        norm_num at this
      · refine (h i).not_ge ?_
        rw [sub_self, norm_zero]
        positivity
    refine (isClose_iff.1 hs.isClose).mono_inter
      (fun z hz => ⟨fun i => (hz.1 i).1, h1 hz.2 fun i => (hz.1 i).1⟩) hc (div_pos hη hc0).le
      (mul_div_cancel₀ _ hc0.ne').le fun z hz => ?_
    exact hscale x₀ hx₀ z hz.2 (h1 hz.2 fun i => (hz.1 i).1) fun i => (hz.1 i).2
  refine ⟨hover, himage, fun x₀ hx₀ => ?_, fun i κ hκ hnear => ?_⟩
  · exact (hfar x₀ (hx₀.trans (le_max_left _ _))).mono
      (fun z hz i => ⟨hρ.trans_le (hz i), .inr (hz i)⟩) le_rfl hη.le (one_mul _).le
      fun z _ => (one_mul _).ge
  · have h1 := (hfar (P.puncture i) (by
      rw [Complex.norm_real]
      exact (hB i).trans (le_max_right _ _))).zoom (P.puncture i) (pow_pos hε0 2)
    have h2 : IsNearBy (scale {-Complex.I}) {z | (√ε)⁻¹ ≤ ‖z‖ ∧ ε ^ 2 * ‖z‖ ≤ 2 * κ} (4 * η)
        ((C i).frame, (C i).potential)
        (Coefficients.zoom (R.frame, R.potential) (P.puncture i) (ε ^ 2)) := by
      refine ((hnear.mono (fun z hz => ⟨?_, hz.2⟩) le_rfl hη.le (one_mul _).le
        fun z _ => (one_mul _).ge).trans (h1.mono (fun z hz j => ?_) le_rfl hη.le (one_mul _).le
          fun z hz => ?_) fun z _ => norm_nonneg z).mono subset_rfl one_le_two (by positivity)
        (by linarith) fun z hz => ?_
      · linarith [hz.1, le_abs_self L]
      · have h3 : ‖((ε ^ 2 : ℝ) : ℂ) * z‖ = ε ^ 2 * ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        by_cases hj : j = i
        · subst hj
          refine ⟨?_, .inl rfl⟩
          rw [add_sub_cancel_left, h3]
          refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hz.1 (by positivity))
          rw [hsq]
          exact mul_lt_of_lt_one_left (by positivity) he1
        · have h4 := hκ j hj
          have h5 := norm_sub_le_norm_sub_add_norm_sub (P.puncture i : ℂ)
            (P.puncture i + (ε ^ 2 : ℝ) * z) (P.puncture j)
          rw [sub_add_cancel_left, norm_neg, h3, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at h5
          have h6 : b ≤ ‖P.puncture i + (ε ^ 2 : ℝ) * z - P.puncture j‖ := by linarith [hz.2]
          exact ⟨hρ.trans_le h6, .inr h6⟩
      · rw [one_mul, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), inv_mul_cancel_left₀ hε3]
      · rw [scale_singleton]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, Complex.norm_I]
        linarith [hz.1, abs_nonneg L]
    have h3 : IsNearBy (scale {-Complex.I}) {z | ‖z‖ < Real.exp 1 * (√ε)⁻¹} (4 * η)
        ((C i).frame, (C i).potential)
        (Coefficients.zoom (R.frame, R.potential) (P.puncture i) (ε ^ 2)) := by
      refine (IsNearBy.refl (by positivity)).congr_ball (fun z hz => hz) (fun s hs' => ?_)
        fun z hz hz' => ?_
      · have h4 := hs.frame_eq i (P.puncture i + ε ^ 2 * s) (by
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity), ← hsq, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hs'.le (by positivity))
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε3] at h4
        exact h4
      · have h4 := hs.potential_eq i (P.puncture i + (ε ^ 2 : ℝ) * z) (by
          show 0 ≤ (P.puncture i + (ε ^ 2 : ℝ) * z : ℂ).im
          rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
          exact mul_nonneg (by positivity) hz) (by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ← hsq, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hz'.le (by positivity))
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hε3)] at h4
        exact (congrArg (ε ^ 2 • ·) h4).trans (smul_inv_smul₀ hε3 _)
    refine (h2.union h3).mono (fun z hz => ?_) le_rfl (by positivity) (one_mul _).le
      fun z _ => (one_mul _).ge
    refine (le_or_gt (√ε)⁻¹ ‖z‖).imp (fun h => ⟨h, hz⟩) fun h => h.trans_le ?_
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp one_pos.le)

end KnotContact.DiscProblem

end
