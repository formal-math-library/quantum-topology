/-
Square roots of a plane function along the edges of a square.
-/
import Canon.Lemmas.ContinuousLog.PeriodicZeros
import Canon.Lemmas.ContinuousLog.SignedZeros

/-!
# Square roots along the edges of a square

A function without zeros on the boundary of the unit square has continuous square roots along the
four edges.  They fit together up to a sign which tells whether the number of zeros in the square is
odd.

## Main results

* `FurtherProofs.InstantonKnot.mul_eq_of_edges`: if the function changes by squares from each edge
  to the opposite one, then so do the factors at the corners.
-/

open Set Complex ContinuousLog
open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The edges of the unit square: below, right, above and left. -/
private def edge (i : Fin 4) (t : ℝ) : ℂ := ![0, 1, I, 0] i + t * ![1, I, 1, I] i

/-- Continuous square roots along the edges fit together up to the factor `ε`. -/
private def HasCornerSign (f : ℂ → ℂ) (ε : ℂ) : Prop :=
  ∃ r : Fin 4 → ℝ → ℂ, (∀ i, ContinuousOn (r i) (Icc 0 1)) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, r i t ^ 2 = f (edge i t)) ∧
      r 0 1 * r 1 1 * r 2 0 * r 3 0 = ε * (r 1 0 * r 2 1 * r 3 1 * r 0 0)

private theorem continuous_edge (i : Fin 4) : Continuous (edge i) := by
  unfold edge
  fun_prop

variable {f g : ℂ → ℂ} {ε δ : ℂ}

private theorem HasCornerSign.mul (hf : HasCornerSign f ε) (hg : HasCornerSign g δ) :
    HasCornerSign (fun z => f z * g z) (ε * δ) := by
  obtain ⟨r, hr, hr2, hrc⟩ := hf
  obtain ⟨s, hs, hs2, hsc⟩ := hg
  refine ⟨fun i t => r i t * s i t, fun i => (hr i).mul (hs i), fun i t ht => ?_, ?_⟩
  · rw [mul_pow, hr2 i t ht, hs2 i t ht]
  · linear_combination r 0 1 * r 1 1 * r 2 0 * r 3 0 * hsc +
      δ * (s 1 0 * s 2 1 * s 3 1 * s 0 0) * hrc

private theorem HasCornerSign.congr (hf : HasCornerSign f ε)
    (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, f (edge i t) = g (edge i t)) : HasCornerSign g ε := by
  obtain ⟨r, hr, hr2, hrc⟩ := hf
  exact ⟨r, hr, fun i t ht => (hr2 i t ht).trans (h i t ht), hrc⟩

private theorem HasCornerSign.conj_comp (hf : HasCornerSign f ε) :
    HasCornerSign (fun z => conj (f z)) (conj ε) := by
  obtain ⟨r, hr, hr2, hrc⟩ := hf
  refine ⟨fun i t => conj (r i t), fun i => continuous_conj.comp_continuousOn (hr i),
    fun i t ht => ?_, ?_⟩
  · rw [← map_pow, hr2 i t ht]
  · simp only [← map_mul, hrc]

private theorem hasCornerSign_of_hasLogOn {s : Set ℂ} (hf : HasLogOn f s)
    (hs : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge i t ∈ s) : HasCornerSign f 1 := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  refine ⟨fun i t => exp (φ (edge i t) / 2), fun i => continuous_exp.comp_continuousOn
    ((hφ.comp (continuous_edge i).continuousOn (hs i)).div_const 2), fun i t ht => ?_, ?_⟩
  · rw [← exp_nat_mul, hfφ _ (hs i t ht)]
    congr 1
    push_cast
    ring
  · simp [edge, ← exp_add]
    ring_nf

/-- The roots of the distance from an inner point. -/
private theorem hasCornerSign_sub {w : ℂ} (hw : w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) :
    HasCornerSign (fun z => z - w) (-1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  have hs (i : Fin 4) (t : ℝ) : ![1, 1, 1, -1] i * (edge i t - w) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    fin_cases i
    · exact .inr (by simpa [edge] using h3.ne')
    · exact .inl (by simpa [edge] using h2)
    · exact .inr (by simpa [edge] using (sub_pos.2 h4).ne')
    · exact .inl (by simpa [edge] using h1)
  refine ⟨fun i t => ![1, 1, 1, I] i * exp (log (![1, 1, 1, -1] i * (edge i t - w)) / 2),
    fun i => ?_, fun i t _ => ?_, ?_⟩
  · have := continuous_edge i
    exact (continuous_const.mul (continuous_exp.comp
      ((Continuous.clog (by fun_prop) (hs i)).div_const 2))).continuousOn
  · rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      exp_log (slitPlane_ne_zero (hs i t))]
    fin_cases i <;> simp
  · have e1 : log (-w) = log w - Real.pi * I := log_neg_of_im_pos h3
    have e2 : log (w - I) = log (I - w) - Real.pi * I := by
      rw [← log_neg_of_im_pos (by simpa using h4), neg_sub]
    have e3 : exp ((log (I - w) - Real.pi * I) / 2) * exp ((log w - Real.pi * I) / 2) =
        -(exp (log (I - w) / 2) * exp (log w / 2)) := by
      rw [← exp_add, ← exp_add, ← add_div, sub_add_sub_comm, ← two_mul, sub_div, add_div,
        mul_div_cancel_left₀ _ two_ne_zero, exp_sub, exp_pi_mul_I, div_neg, div_one]
    simp [edge, add_comm I 1, e1, e2]
    linear_combination exp (log (1 - w) / 2) * exp (log (1 + I - w) / 2) * I * e3

private theorem edge_ne {w : ℂ} (hw : w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) (i : Fin 4) (t : ℝ) :
    edge i t ≠ w := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  rintro rfl
  fin_cases i <;> simp [edge] at h1 h2 h3 h4

private theorem hasCornerSign_of_norm_lt {a b w : ℂ} (hab : ‖b‖ < ‖a‖)
    (hw : w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) :
    HasCornerSign (fun z => a * (z - w) + b * conj (z - w)) (-1) := by
  have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt hab)
  have h1 : HasLogOn (fun z => a * (1 + b / a * (conj (z - w) / (z - w)))) {w}ᶜ :=
    (hasLogOn_const ha _).mul (hasLogOn_one_add (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => sub_ne_zero.2 hz)) fun z hz => by
        rw [norm_mul, norm_div, norm_div, norm_conj, div_self (norm_ne_zero_iff.2
          (sub_ne_zero.2 hz)), mul_one, div_lt_one (norm_pos_iff.2 ha)]
        exact hab)
  refine one_mul (-1 : ℂ) ▸ ((hasCornerSign_of_hasLogOn h1 fun i t _ => edge_ne hw i t).mul
    (hasCornerSign_sub hw)).congr fun i t _ => ?_
  have h2 := sub_ne_zero.2 (edge_ne hw i t)
  field_simp

/-- The roots of a linear map. -/
private theorem hasCornerSign_apply_sub {L : ℂ →L[ℝ] ℂ} (hL : planeDet L ≠ 0) {w : ℂ}
    (hw : w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) : HasCornerSign (fun z => L (z - w)) (-1) := by
  rw [planeDet_eq, sub_ne_zero, Ne, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hL
  rcases lt_or_gt_of_ne hL with h | h
  · have h1 := (hasCornerSign_of_norm_lt (a := conj (antiPart L)) (b := conj (linearPart L))
      (by simpa using h) hw).conj_comp
    rw [map_neg, map_one] at h1
    refine h1.congr fun i t _ => ?_
    simp only [apply_eq, map_add, map_mul, conj_conj]
    ring
  · exact (hasCornerSign_of_norm_lt h hw).congr fun i t _ => (apply_eq L _).symm

private theorem hasCornerSign_prod {L : ℂ → ℂ →L[ℝ] ℂ} (Z : Finset ℂ)
    (hL : ∀ w ∈ Z, planeDet (L w) ≠ 0 ∧ w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) :
    HasCornerSign (fun z => ∏ w ∈ Z, L w (z - w)) ((-1) ^ Z.card) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa using hasCornerSign_of_hasLogOn (hasLogOn_const one_ne_zero univ) (by simp)
  | insert w Z hw ih =>
    simp only [Finset.prod_insert hw, Finset.card_insert_of_notMem hw, pow_succ']
    have h := hL w (Finset.mem_insert_self w Z)
    exact (hasCornerSign_apply_sub h.1 h.2).mul (ih fun w hw => hL w (Finset.mem_insert_of_mem hw))

/-- **The sign at the corners**: a plane function changes by the squares of `p` and of `q` from the
left edge of the unit square to the right one and from the lower edge to the upper one. -/
theorem mul_eq_of_edges (hf : ContinuousOn f (Icc 0 1 ×ℂ Icc 0 1)) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, f z = 0 → z ∈ Z) {L : ℂ → ℂ →L[ℝ] ℂ}
    (hL : ∀ w ∈ Z, f w = 0 ∧ HasFDerivAt f (L w) w ∧ planeDet (L w) ≠ 0)
    (hZ' : ∀ w ∈ Z, w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) {p q : ℝ → ℂ}
    (hp : ContinuousOn p (Icc 0 1)) (hq : ContinuousOn q (Icc 0 1))
    (hpf : ∀ t ∈ Icc (0 : ℝ) 1, f (1 + t * I) = p t ^ 2 * f (t * I))
    (hqf : ∀ t ∈ Icc (0 : ℝ) 1, f (t + I) = q t ^ 2 * f t) :
    q 0 * p 1 = (-1) ^ Z.card * (p 0 * q 1) := by
  have hK (i : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      edge i t ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
    fin_cases i <;> simpa [edge, mem_reProdIm] using ht
  obtain ⟨g, hg, hg0, hfg⟩ := exists_eq_prod_mul hf Z hZ L hL
  obtain ⟨r, hr, hr2, hrc⟩ := ((hasCornerSign_prod Z fun w hw => ⟨(hL w hw).2.2, hZ' w hw⟩).mul
    (hasCornerSign_of_hasLogOn (hasLogOn_of_isCompact_convex (isCompact_Icc.reProdIm isCompact_Icc)
      (((convex_Icc 0 1).linear_preimage reLm).inter ((convex_Icc 0 1).linear_preimage imLm))
        hg hg0) hK)).congr (g := f) fun i t ht => (hfg _ (hK i t ht)).symm
  have hr0 (i : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : r i t ≠ 0 := fun h =>
    edge_ne (hZ' _ (hZ _ (hK i t ht) (by rw [← hr2 i t ht, h, zero_pow two_ne_zero]))) i t rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the roots along opposite edges
  have key {i j : Fin 4} {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1))
      (h : ∀ t ∈ Icc (0 : ℝ) 1, f (edge i t) = p t ^ 2 * f (edge j t)) :
      p 0 * r j 0 * r i 1 = p 1 * r j 1 * r i 0 := by
    rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq (hp.mul (hr j)) (hr i) (fun t ht => by
      simp only [Pi.pow_apply, Pi.mul_apply, mul_pow, hr2 _ t ht, h t ht]) (hr0 i _) with h | h
    · rw [show p 0 * r j 0 = r i 0 from h h0, show p 1 * r j 1 = r i 1 from h h1, mul_comm]
    · rw [show p 0 * r j 0 = -r i 0 from h h0, show p 1 * r j 1 = -r i 1 from h h1, neg_mul_comm,
        mul_comm]
  have h2 := key (i := 1) (j := 3) hp (by simpa [edge] using hpf)
  have h3 := key (i := 2) (j := 0) hq (by simpa [edge, add_comm I] using hqf)
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (hr0 1 0 h0) (hr0 2 1 h1))
    (hr0 3 1 h1)) (hr0 0 0 h0)) ?_
  linear_combination p 0 * q 1 * hrc - q 0 * r 0 0 * r 2 1 * h2 + p 0 * r 3 0 * r 1 1 * h3

end FurtherProofs.InstantonKnot
