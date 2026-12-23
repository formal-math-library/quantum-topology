/-
The algebra behind the refined Kato inequality for anti-self-dual curvature in dimension four.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The refined Kato inequality, pointwise

Let `d k p q` stand for the derivative in the direction `k` of a two-form on `ℝ⁴` with values in
an inner product space, subject to the Bianchi identity, and let `E` measure how far the `d k`
are from anti-self-duality.  The three components `d k 0 a` then solve the quaternionic Dirac
equation up to `E`, whose symbol is an isometry in each direction.  Hence in every direction the
derivative carries at most three quarters of the full derivative, up to a margin and `E`.

## Main results

* `Gauge.RemovableSingularity.norm_dirac_symbol_sq`
* `Gauge.RemovableSingularity.sum_inner_sq_le`
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Gauge.RemovableSingularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The squared norm of a two-tensor. -/
def normSq₂ (F : Fin 4 → Fin 4 → V) : ℝ :=
  ∑ p, ∑ q, ‖F p q‖ ^ 2

/-- The squared defect of anti-self-duality of a two-tensor. -/
def asdDefect (F : Fin 4 → Fin 4 → V) : ℝ :=
  ‖F 0 1 + F 2 3‖ ^ 2 + ‖F 0 2 + F 3 1‖ ^ 2 + ‖F 0 3 + F 1 2‖ ^ 2

/-- The symbol of the Dirac operator on the three components is, in every direction, an isometry
up to the length of the direction. -/
theorem norm_dirac_symbol_sq (c : Fin 4 → ℝ) (u₁ u₂ u₃ : V) :
    ‖c 1 • u₁ + c 2 • u₂ + c 3 • u₃‖ ^ 2 + ‖c 0 • u₁ + c 2 • u₃ - c 3 • u₂‖ ^ 2 +
        ‖c 0 • u₂ + c 3 • u₁ - c 1 • u₃‖ ^ 2 + ‖c 0 • u₃ + c 1 • u₂ - c 2 • u₁‖ ^ 2 =
      (∑ k, c k ^ 2) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_four,
    real_inner_comm u₁ u₂, real_inner_comm u₁ u₃, real_inner_comm u₂ u₃]
  ring

omit [InnerProductSpace ℝ V] in
/-- The square of the norm of a sum of three vectors. -/
theorem norm_add_three_sq_le (a b c : V) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := a) (b := b) (c := c)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

omit [InnerProductSpace ℝ V] in
/-- The square of the norm of a sum, with weights. -/
theorem norm_add_sq_le {t : ℝ} (ht : 0 < t) (a b : V) :
    ‖a + b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + t⁻¹) * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : 2 * (‖a‖ * ‖b‖) ≤ t * ‖a‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2 := by
    have h3 : 0 ≤ t⁻¹ * (t * ‖a‖ - ‖b‖) ^ 2 :=
      mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg _)
    have h4 : t⁻¹ * (t * ‖a‖ - ‖b‖) ^ 2 =
        t * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + t⁻¹ * ‖b‖ ^ 2 := by
      field_simp
      ring
    linarith
  nlinarith

omit [InnerProductSpace ℝ V] in
/-- The square of the norm of a sum, from below. -/
theorem le_norm_add_sq {t : ℝ} (ht : 0 < t) (a b : V) :
    (1 - t) * ‖a‖ ^ 2 ≤ ‖a + b‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2 := by
  have h := norm_add_sq_le ht (a + b) (-b)
  rw [add_neg_cancel_right, norm_neg] at h
  have ht1 : 0 < 1 + t := by linarith
  have h5 : (1 - t) * (1 + t) * ‖a‖ ^ 2 ≤
      (1 + t) * (‖a + b‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2) := by
    have hb : (1 + t⁻¹) * ‖b‖ ^ 2 = (1 + t) * (t⁻¹ * ‖b‖ ^ 2) := by
      field_simp
      ring
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖a‖)]
  exact le_of_mul_le_mul_left (by linarith) ht1

variable {d : Fin 4 → Fin 4 → Fin 4 → V}

/-- In every unit direction the derivative carries at most `19 / 25` of the full derivative, up to
the defect of anti-self-duality. -/
theorem normSq₂_direction_le (hskew : ∀ k p q, d k p q = -d k q p)
    (hcyc : ∀ i j k, d i j k + d j k i + d k i j = 0) {c : Fin 4 → ℝ} (hc : ∑ k, c k ^ 2 = 1) :
    normSq₂ (fun p q => ∑ k, c k • d k p q) ≤
      19 / 25 * ∑ k, normSq₂ (d k) + 10000 * ∑ k, asdDefect (d k) := by
  have hdiag : ∀ k p, d k p p = 0 := fun k p => by
    have h := hskew k p p
    have h2 : (2 : ℝ) • d k p p = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hdir : ∀ p q, (∑ k, c k • d k p q) = -∑ k, c k • d k q p := fun p q => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hskew k p q, smul_neg]
  -- the three components and the defects
  set v : Fin 4 → Fin 3 → V := fun k => ![d k 0 1, d k 0 2, d k 0 3] with hv
  set e : Fin 4 → Fin 3 → V :=
    fun k => ![d k 0 1 + d k 2 3, d k 0 2 + d k 3 1, d k 0 3 + d k 1 2] with he
  set u : Fin 3 → V := fun a => ∑ k, c k • v k a with hu
  set g : Fin 3 → V := fun a => ∑ k, c k • e k a with hg
  set S : ℝ := ∑ k, ∑ a, ‖v k a‖ ^ 2 with hS
  set R : ℝ := ∑ k, ∑ a, ‖e k a‖ ^ 2 with hR
  have hE : ∑ k, asdDefect (d k) = R := by
    simp [hR, he, asdDefect, Fin.sum_univ_three]
  have hN : ∀ F : Fin 4 → Fin 4 → V, (∀ p q, F p q = -F q p) → (∀ p, F p p = 0) →
      normSq₂ F = 2 * (‖F 0 1‖ ^ 2 + ‖F 0 2‖ ^ 2 + ‖F 0 3‖ ^ 2 + ‖F 2 3‖ ^ 2 + ‖F 3 1‖ ^ 2 +
        ‖F 1 2‖ ^ 2) := fun F hF hF0 => by
    simp only [normSq₂, Fin.sum_univ_four, hF0, norm_zero, hF 1 0, hF 2 0, hF 3 0, hF 3 2,
      hF 1 3, hF 2 1, norm_neg]
    ring
  -- the equations
  have hres : ‖c 1 • u 0 + c 2 • u 1 + c 3 • u 2‖ ^ 2 + ‖c 0 • u 0 + c 2 • u 2 - c 3 • u 1‖ ^ 2 +
      ‖c 0 • u 1 + c 3 • u 0 - c 1 • u 2‖ ^ 2 + ‖c 0 • u 2 + c 1 • u 1 - c 2 • u 0‖ ^ 2 =
        ∑ a, ‖u a‖ ^ 2 := by
    rw [norm_dirac_symbol_sq, hc, one_mul, Fin.sum_univ_three]
  set v' : Fin 4 → Fin 3 → V := fun k a => v k a - c k • u a with hv'
  have hv'S : ∑ k, ∑ a, ‖v' k a‖ ^ 2 = S - ∑ a, ‖u a‖ ^ 2 := by
    rw [Finset.sum_comm, hS, Finset.sum_comm (f := fun k a => ‖v k a‖ ^ 2),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∑ k, ⟪v k a, c k • u a⟫ = ‖u a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [hu]
      simp [sum_inner, real_inner_smul_left, real_inner_smul_right]
    simp only [hv', norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, hc]
    ring
  have he1 : ∀ k, d k 2 3 = e k 0 - v k 0 ∧ d k 3 1 = e k 1 - v k 1 ∧ d k 1 2 = e k 2 - v k 2 :=
    fun k => by simp [he, hv]
  have q0 : c 1 • u 0 + c 2 • u 1 + c 3 • u 2 =
      (e 1 0 + e 2 1 + e 3 2) + -(v' 1 0 + v' 2 1 + v' 3 2) := by
    have h := hcyc 1 2 3
    rw [(he1 1).1, (he1 2).2.1, (he1 3).2.2] at h
    simp only [hv']
    linear_combination (norm := module) -h
  have q1 : c 0 • u 0 + c 2 • u 2 - c 3 • u 1 =
      e 0 0 + -(v' 0 0 + v' 2 2 + -v' 3 1) := by
    have h := hcyc 2 3 0
    rw [hskew 2 3 0, (he1 0).1] at h
    simp only [hv', hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
    linear_combination (norm := module) -h
  have q2 : c 0 • u 1 + c 3 • u 0 - c 1 • u 2 =
      e 0 1 + -(v' 0 1 + v' 3 0 + -v' 1 2) := by
    have h := hcyc 3 1 0
    rw [hskew 3 1 0, (he1 0).2.1] at h
    simp only [hv', hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
    linear_combination (norm := module) -h
  have q3 : c 0 • u 2 + c 1 • u 1 - c 2 • u 0 =
      e 0 2 + -(v' 0 2 + v' 1 1 + -v' 2 0) := by
    have h := hcyc 1 2 0
    rw [hskew 1 2 0, (he1 0).2.2] at h
    simp only [hv', hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
    linear_combination (norm := module) -h
  have hu2 : ∑ a, ‖u a‖ ^ 2 ≤
      301 / 300 * (3 * (S - ∑ a, ‖u a‖ ^ 2)) + 301 * (3 * R) := by
    have hb : ∀ z w : V,
        ‖z + -w‖ ^ 2 ≤ 301 / 300 * ‖w‖ ^ 2 + 301 * ‖z‖ ^ 2 := fun z w => by
      have h := norm_add_sq_le (t := 1 / 300) (by norm_num) (-w) z
      rw [norm_neg, add_comm (-w)] at h
      norm_num at h ⊢
      linarith
    calc ∑ a, ‖u a‖ ^ 2 = _ := hres.symm
      _ ≤ (301 / 300 * ‖v' 1 0 + v' 2 1 + v' 3 2‖ ^ 2 + 301 * ‖e 1 0 + e 2 1 + e 3 2‖ ^ 2) +
          (301 / 300 * ‖v' 0 0 + v' 2 2 + -v' 3 1‖ ^ 2 + 301 * ‖e 0 0‖ ^ 2) +
          (301 / 300 * ‖v' 0 1 + v' 3 0 + -v' 1 2‖ ^ 2 + 301 * ‖e 0 1‖ ^ 2) +
          (301 / 300 * ‖v' 0 2 + v' 1 1 + -v' 2 0‖ ^ 2 + 301 * ‖e 0 2‖ ^ 2) := by
        rw [q0, q1, q2, q3]
        exact add_le_add (add_le_add (add_le_add (hb _ _) (hb _ _)) (hb _ _)) (hb _ _)
      _ ≤ _ := by
        have e0 := norm_add_three_sq_le (e 1 0) (e 2 1) (e 3 2)
        have n0 := norm_add_three_sq_le (v' 1 0) (v' 2 1) (v' 3 2)
        have n1 := norm_add_three_sq_le (v' 0 0) (v' 2 2) (-v' 3 1)
        have n2 := norm_add_three_sq_le (v' 0 1) (v' 3 0) (-v' 1 2)
        have n3 := norm_add_three_sq_le (v' 0 2) (v' 1 1) (-v' 2 0)
        rw [norm_neg] at n1 n2 n3
        rw [← hv'S]
        simp only [hR, Fin.sum_univ_four, Fin.sum_univ_three]
        linarith [sq_nonneg ‖e 1 1‖, sq_nonneg ‖e 1 2‖, sq_nonneg ‖e 2 0‖, sq_nonneg ‖e 2 2‖,
          sq_nonneg ‖e 3 0‖, sq_nonneg ‖e 3 1‖, sq_nonneg ‖e 0 0‖, sq_nonneg ‖e 0 1‖,
          sq_nonneg ‖e 0 2‖]
  -- back to all six components
  have hlow : ∀ k, (4 - 1 / 300) * ∑ a, ‖v k a‖ ^ 2 ≤
      normSq₂ (d k) + 1200 * ∑ a, ‖e k a‖ ^ 2 := fun k => by
    rw [hN _ (hskew k) (hdiag k), (he1 k).1, (he1 k).2.1, (he1 k).2.2]
    simp only [Fin.sum_univ_three]
    have l0 := le_norm_add_sq (t := 1 / 600) (by norm_num) (v k 0) (-e k 0)
    have l1 := le_norm_add_sq (t := 1 / 600) (by norm_num) (v k 1) (-e k 1)
    have l2 := le_norm_add_sq (t := 1 / 600) (by norm_num) (v k 2) (-e k 2)
    rw [← sub_eq_add_neg, norm_sub_rev, norm_neg] at l0 l1 l2
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at l0 l1 l2 ⊢
    norm_num at l0 l1 l2 ⊢
    linarith
  have hg2 : ∑ a, ‖g a‖ ^ 2 ≤ 4 * R := by
    calc ∑ a, ‖g a‖ ^ 2 ≤ ∑ a, 4 * ∑ k, ‖e k a‖ ^ 2 := Finset.sum_le_sum fun a _ => by
          refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
          refine (sq_sum_le_card_mul_sum_sq).trans ?_
          simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (hc ▸ Finset.single_le_sum (f := fun k => c k ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ k))
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have hup : normSq₂ (fun p q => ∑ k, c k • d k p q) ≤
      2 * ∑ a, ‖u a‖ ^ 2 + (2 * (301 / 300) * ∑ a, ‖u a‖ ^ 2 + 2 * 301 * ∑ a, ‖g a‖ ^ 2) := by
    rw [hN _ hdir (fun p => by simp [hdiag])]
    have h23 : (∑ k, c k • d k 2 3) = g 0 + -u 0 := by
      simp [hu, hg, (he1 _).1, sub_eq_add_neg, Finset.sum_add_distrib]
    have h31 : (∑ k, c k • d k 3 1) = g 1 + -u 1 := by
      simp [hu, hg, (he1 _).2.1, sub_eq_add_neg, Finset.sum_add_distrib]
    have h12 : (∑ k, c k • d k 1 2) = g 2 + -u 2 := by
      simp [hu, hg, (he1 _).2.2, sub_eq_add_neg, Finset.sum_add_distrib]
    have hb : ∀ z w : V, ‖z + -w‖ ^ 2 ≤ 301 / 300 * ‖w‖ ^ 2 + 301 * ‖z‖ ^ 2 := fun z w => by
      have h := norm_add_sq_le (t := 1 / 300) (by norm_num) (-w) z
      rw [norm_neg, add_comm (-w)] at h
      norm_num at h ⊢
      linarith
    rw [h23, h31, h12, show (∑ k, c k • d k 0 1) = u 0 from rfl,
      show (∑ k, c k • d k 0 2) = u 1 from rfl, show (∑ k, c k • d k 0 3) = u 2 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [hb (g 0) (u 0), hb (g 1) (u 1), hb (g 2) (u 2)]
  have hsum : (4 - 1 / 300) * S ≤ ∑ k, normSq₂ (d k) + 1200 * R := by
    rw [hS, hR, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => hlow k
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hD0 : 0 ≤ ∑ k, normSq₂ (d k) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      sq_nonneg _
  rw [hE]
  linarith

/-- **Refined Kato inequality.**  The derivatives of `‖F‖² / 2` are controlled by `19 / 25` of the
product of the squared norms of `F` and of its derivative, up to the defect. -/
theorem sum_inner_sq_le (F : Fin 4 → Fin 4 → V) (hskew : ∀ k p q, d k p q = -d k q p)
    (hcyc : ∀ i j k, d i j k + d j k i + d k i j = 0) :
    ∑ k, (∑ p, ∑ q, ⟪F p q, d k p q⟫) ^ 2 ≤
      normSq₂ F * (19 / 25 * ∑ k, normSq₂ (d k) + 10000 * ∑ k, asdDefect (d k)) := by
  set y : Fin 4 → ℝ := fun k => ∑ p, ∑ q, ⟪F p q, d k p q⟫
  set Y : ℝ := ∑ k, y k ^ 2
  set B : ℝ := normSq₂ F * (19 / 25 * ∑ k, normSq₂ (d k) + 10000 * ∑ k, asdDefect (d k))
  have hF0 : 0 ≤ normSq₂ F :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun k _ => sq_nonneg (y k)
  rcases hY0.eq_or_lt' with hY | hY
  · show Y ≤ B
    rw [hY]
    refine mul_nonneg hF0 (add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_))
    · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
        sq_nonneg _
    · exact Finset.sum_nonneg fun k _ =>
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  set c : Fin 4 → ℝ := fun k => y k / √Y
  have hs : 0 < √Y := Real.sqrt_pos.2 hY
  have hc : ∑ k, c k ^ 2 = 1 := by
    simp only [c, div_pow, Real.sq_sqrt hY.le, ← Finset.sum_div]
    exact div_self hY.ne'
  have hid : √Y = ∑ p, ∑ q, ⟪F p q, ∑ k, c k • d k p q⟫ := by
    simp only [inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm_cycle]
    simp only [c, ← Finset.mul_sum]
    calc √Y = Y / √Y := Real.div_sqrt.symm
      _ = ∑ k, y k ^ 2 / √Y := Finset.sum_div _ _ _
      _ = _ := Finset.sum_congr rfl fun k _ => by simp only [y]; ring
  have hcs : √Y ≤ √(normSq₂ F) * √(normSq₂ fun p q => ∑ k, c k • d k p q) := by
    rw [hid]
    simp only [normSq₂, ← Fintype.sum_prod_type']
    exact (Finset.sum_le_sum fun pq _ => real_inner_le_norm _ _).trans
      (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  have hY' : Y ≤ normSq₂ F * normSq₂ fun p q => ∑ k, c k • d k p q := by
    rw [← Real.sqrt_mul hF0] at hcs
    exact (Real.sqrt_le_sqrt_iff (mul_nonneg hF0 (Finset.sum_nonneg fun p _ =>
      Finset.sum_nonneg fun q _ => sq_nonneg _))).1 hcs
  exact hY'.trans (mul_le_mul_of_nonneg_left (normSq₂_direction_le hskew hcyc hc) hF0)

end Gauge.RemovableSingularity
