/-
The limits of the singular vectors in the two directions of a flow line are transverse.
-/
import Canon.Lemmas.FurtherNotions.Anosov.LimitFlag

/-!
# Transversality of the limit flags

The limits of the first singular vectors in the two directions of a flow line, in complementary
dimensions, have no common vector.  Otherwise they would have one along the whole flow line, and the
compounds of the matrices met on it would decrease faster than any exponential.

## Main results

* `FurtherNotions.Anosov.GappedFlow.eq_zero_of_limProj`
-/

open Matrix Module FockGoncharov Filter Topology SUnitEquation
open scoped Matrix.Norms.L2Operator MatrixGroups

namespace FurtherNotions.Anosov

/-- A function that is at most linear cannot lose a linear amount each time that its length
doubles. -/
theorem false_of_double_le {L : ℕ → ℕ → ℝ} {b c C : ℝ} {r₀ : ℕ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hb : ∀ i r, |L i r| ≤ b * r)
    (h : ∀ i r, r₀ ≤ r → L i (2 * r) ≤ L i r + L (i + r) r - c * r + C) : False := by
  have key : ∀ j i : ℕ, L i (2 ^ j * r₀) ≤ 2 ^ j * (b * r₀ + C - j * (c * r₀ / 2)) - C := by
    intro j
    induction j with
    | zero =>
      intro i
      have := (le_abs_self _).trans (hb i (2 ^ 0 * r₀))
      simp only [pow_zero, one_mul] at this ⊢
      push_cast
      linarith
    | succ j ih =>
      intro i
      have h1 := h i (2 ^ j * r₀) (Nat.le_mul_of_pos_left _ (by positivity))
      have h2 := ih i
      have h3 := ih (i + 2 ^ j * r₀)
      rw [pow_succ', mul_assoc]
      refine h1.trans ?_
      push_cast at h1 h2 h3 ⊢
      rw [pow_succ']
      nlinarith
  have hcr : 0 < c * r₀ / 2 := by positivity
  obtain ⟨j, hj⟩ := exists_nat_gt ((2 * (b * r₀) + |C|+ |C|) / (c * r₀ / 2))
  rw [div_lt_iff₀ hcr] at hj
  have h1 := key j 0
  have h2 := (neg_le_of_abs_le (hb 0 (2 ^ j * r₀))).trans h1
  have h3 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h4 := neg_abs_le C
  have h5 := le_abs_self C
  push_cast at h2
  have h6 : (2 : ℝ) ^ j * (2 * (b * r₀) + C - j * (c * r₀ / 2)) - C ≥ 0 := by nlinarith
  have h7 : 2 * (b * r₀) + C - j * (c * r₀ / 2) ≤ -|C| := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h7 (zero_le_one.trans h3), abs_nonneg C]

namespace GappedFlow

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] {m : ℕ} (D : GappedFlow Γ X m)

/-- A common vector of the two limits stays one along the flow line. -/
theorem toEuclideanLin_limProj_mat (p : ℕ) (x : X) (γ : Γ) {v : EuclideanSpace ℝ (Fin m)}
    (hv : toEuclideanLin (D.limProj p x) v = v) :
    toEuclideanLin (D.limProj p ((D.hol γ).symm x)) (toEuclideanLin (D.mat γ⁻¹).val v) =
      toEuclideanLin (D.mat γ⁻¹).val v := by
  have h := congrArg (fun A => toEuclideanLin A v) (D.one_sub_limProj_mul p γ⁻¹ x)
  simp only [toEuclideanLin_mul_apply, hv] at h
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, map_zero, LinearMap.zero_apply,
    sub_eq_zero, map_inv D.hol] at h
  exact h.symm

/-- A vector fixed by the limit is almost fixed by the projections that converge to it. -/
theorem norm_one_sub_topProj_le {p : ℕ} {x : X} {A : GL (Fin m) ℝ} {e : EuclideanSpace ℝ (Fin m)}
    (he : ‖e‖ = 1) (h : toEuclideanLin (D.limProj p x) e = e) :
    ‖toEuclideanLin (1 - topProj A p) e‖ ≤ ‖D.limProj p x - topProj A p‖ := by
  have h1 : toEuclideanLin (1 - topProj A p) e =
      toEuclideanLin (D.limProj p x - topProj A p) e := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h, toEuclideanLin_one_apply]
  rw [h1]
  simpa [he] using norm_toEuclideanLin_le (D.limProj p x - topProj A p) e

/-- The points that follow a flow line, seen from the translates of the core. -/
theorem inv_mul_mem {x : X} {γ : ℕ → Γ} (hγ : ∀ n : ℕ, D.flow n x ∈ D.tile (γ n)) (i r : ℕ) :
    D.flow r ((D.hol (γ i)).symm (D.flow i x)) ∈ D.tile ((γ i)⁻¹ * γ (i + r)) := by
  have h := hγ (i + r)
  rwa [← D.symm_flow, D.symm_mem_tile, ← D.flow.map_add, ← Nat.cast_add, add_comm r i]

/-- The same for the flow line in the opposite direction. -/
theorem inv_mul_rev_mem {x : X} {γ : ℕ → Γ} (hγ : ∀ n : ℕ, D.flow n x ∈ D.tile (γ n)) (i r : ℕ) :
    D.rev.flow r ((D.hol (γ (i + r))).symm (D.flow (i + r : ℕ) x)) ∈
      D.rev.tile ((γ (i + r))⁻¹ * γ i) := by
  show D.flow (-r) ((D.hol (γ (i + r))).symm (D.flow (i + r : ℕ) x)) ∈ D.tile _
  rw [← D.symm_flow, D.symm_mem_tile, ← D.flow.map_add, Nat.cast_add, neg_add_eq_sub,
    add_sub_cancel_right]
  exact hγ i

/-- The compounds of the elements between the translates met at integer times. -/
theorem exists_norm_compound_le (q : ℕ) : ∃ b, 0 ≤ b ∧ ∀ (x : X) (γ : ℕ → Γ),
    (∀ n : ℕ, D.flow n x ∈ D.tile (γ n)) → ∀ i r,
      ‖compound q (D.mat ((γ i)⁻¹ * γ (i + r))).val‖ ≤ Real.exp (b * r) ∧
        ‖compound q (D.mat ((γ (i + r))⁻¹ * γ i)).val‖ ≤ Real.exp (b * r) := by
  obtain ⟨M, hM⟩ := ((D.finite_setOf_flow_mem 1).image fun γ =>
    ‖compound q (D.mat γ).val‖ + ‖compound q (D.mat γ⁻¹).val‖).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x γ hγ i r => ?_⟩
  have hstep : ∀ n, ‖compound q (D.mat ((γ n)⁻¹ * γ (n + 1))).val‖ ≤ Real.exp (max M 0) ∧
      ‖compound q (D.mat ((γ (n + 1))⁻¹ * γ n)).val‖ ≤ Real.exp (max M 0) := fun n => by
    have h1 : ‖compound q (D.mat ((γ n)⁻¹ * γ (n + 1))).val‖ +
        ‖compound q (D.mat ((γ n)⁻¹ * γ (n + 1))⁻¹).val‖ ≤ M :=
      hM ⟨_, ⟨_, hγ n, 1, ⟨zero_le_one, le_rfl⟩, by simpa using D.inv_mul_mem hγ n 1⟩, rfl⟩
    rw [_root_.mul_inv_rev, _root_.inv_inv] at h1
    have h2 := (le_max_left M 0).trans ((lt_add_one _).le.trans (Real.add_one_le_exp (max M 0)))
    exact ⟨by linarith [norm_nonneg (compound q (D.mat ((γ (n + 1))⁻¹ * γ n)).val)],
      by linarith [norm_nonneg (compound q (D.mat ((γ n)⁻¹ * γ (n + 1))).val)]⟩
  induction r with
  | zero =>
    have : ‖(1 : Matrix (Sub (Fin m) q) (Sub (Fin m) q) ℝ)‖ ≤ 1 := by
      rw [← compound_one]
      exact norm_compound_le_one (by
        rw [← topProj_of_le 1 le_rfl]; exact norm_topProj_le_one _ _) q
    simpa [compound_one] using this
  | succ r ih =>
    have hmul : ∀ α β : Γ, ‖compound q (D.mat (α * β)).val‖ ≤
        ‖compound q (D.mat α).val‖ * ‖compound q (D.mat β).val‖ := fun α β => by
      rw [map_mul, Units.val_mul, compound_mul]
      exact norm_mul_le _ _
    have h1 : (γ i)⁻¹ * γ (i + (r + 1)) =
        (γ i)⁻¹ * γ (i + r) * ((γ (i + r))⁻¹ * γ (i + r + 1)) := by
      rw [← add_assoc]; group
    have h2 : (γ (i + (r + 1)))⁻¹ * γ i =
        (γ (i + r + 1))⁻¹ * γ (i + r) * ((γ (i + r))⁻¹ * γ i) := by
      rw [← add_assoc]; group
    have e1 : Real.exp (max M 0 * ((r + 1 : ℕ) : ℝ)) =
        Real.exp (max M 0 * r) * Real.exp (max M 0) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, e1]
    refine ⟨(hmul _ _).trans (mul_le_mul ih.1 (hstep (i + r)).1 (norm_nonneg _)
      (Real.exp_pos _).le), (hmul _ _).trans ?_⟩
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul (hstep (i + r)).2 ih.2 (norm_nonneg _) (Real.exp_pos _).le

/-- The limits in the opposite direction do not change along the flow. -/
theorem limProj_rev_flow (p : ℕ) (s : ℝ) (x : X) :
    D.rev.limProj p (D.flow s x) = D.rev.limProj p x := by
  have h := D.rev.limProj_flow p (-s) x
  rwa [show D.rev.flow (-s) x = D.flow s x from congrArg (D.flow · x) (neg_neg s)] at h

/-- **Transversality.**  The limits in complementary dimensions in the two directions of a flow line
have no common vector. -/
theorem eq_zero_of_limProj {p k : ℕ} (h : k + p = m) (x : X) {v : EuclideanSpace ℝ (Fin m)}
    (h1 : toEuclideanLin (D.limProj p x) v = v)
    (h2 : toEuclideanLin (D.rev.limProj k x) v = v) : v = 0 := by
  rcases p with _ | p
  · rwa [limProj_zero, map_zero, LinearMap.zero_apply, eq_comm] at h1
  rcases k with _ | k
  · rwa [limProj_zero, map_zero, LinearMap.zero_apply, eq_comm] at h2
  by_contra hv
  set γ := D.code x
  have hγ : ∀ n : ℕ, D.flow n x ∈ D.tile (γ n) := D.code_mem x
  set y : ℕ → X := fun n => (D.hol (γ n)).symm (D.flow n x)
  have hy : ∀ n, y n ∈ D.tile 1 := fun n => D.mem_tile_one.2 (hγ n)
  set w : ℕ → EuclideanSpace ℝ (Fin m) := fun n => toEuclideanLin (D.mat (γ n)⁻¹).val v
  have hw : ∀ n, w n ≠ 0 := fun n h0 => hv <| by
    have := congrArg (toEuclideanLin (D.mat (γ n)).val) h0
    rwa [map_zero, ← toEuclideanLin_mul_apply, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, toEuclideanLin_one_apply] at this
  set e : ℕ → EuclideanSpace ℝ (Fin m) := fun n => (‖w n‖)⁻¹ • w n
  have he : ∀ n, ‖e n‖ = 1 := fun n => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw n))]
  have F1 : ∀ n, toEuclideanLin (D.limProj (p + 1) (y n)) (e n) = e n := fun n => by
    rw [map_smul]
    exact congrArg _ (D.toEuclideanLin_limProj_mat (p + 1) _ (γ n) (by rw [limProj_flow, h1]))
  have F2 : ∀ n, toEuclideanLin (D.rev.limProj (k + 1) (y n)) (e n) = e n := fun n => by
    rw [map_smul]
    exact congrArg _ (D.rev.toEuclideanLin_limProj_mat (k + 1) _ (γ n)
      (by rw [limProj_rev_flow, h2]))
  obtain ⟨C₁, hC₁, H1⟩ := D.exists_norm_limProj_sub_le 1
  obtain ⟨C₁', hC₁', H1'⟩ := D.rev.exists_norm_limProj_sub_le 1
  obtain ⟨C, hC, H2⟩ := D.exists_ratio_le 1
  obtain ⟨b, hb, H3⟩ := D.exists_norm_compound_le (p + 1)
  set C₂ := max C₁ C₁'
  have hC₂ : 0 ≤ C₂ := hC₁.trans (le_max_left _ _)
  -- the estimate for the two halves of a segment
  have key : ∀ i r : ℕ, (C₂ + C) * Real.exp (-D.rate * r) ≤ 1 / 2 →
      ‖compound (p + 1) (D.mat ((γ i)⁻¹ * γ (i + 2 * r))).val‖ ≤
        (4 * C₂ + 6 * C) * Real.exp (-D.rate * r) *
          (‖compound (p + 1) (D.mat ((γ i)⁻¹ * γ (i + r))).val‖ *
            ‖compound (p + 1) (D.mat ((γ (i + r))⁻¹ * γ (i + r + r))).val‖) := by
    intro i r hr
    have r1 : ratio (D.mat ((γ i)⁻¹ * γ (i + r))) p ≤ C * Real.exp (-D.rate * r) :=
      H2 _ (hy i) r r.cast_nonneg _ (D.inv_mul_mem hγ i r) p (by omega)
    have r2 : ratio (D.mat ((γ (i + r))⁻¹ * γ (i + r + r))) p ≤ C * Real.exp (-D.rate * r) :=
      H2 _ (hy (i + r)) r r.cast_nonneg _ (D.inv_mul_mem hγ (i + r) r) p (by omega)
    have a1 : ‖toEuclideanLin (1 - topProj (D.mat ((γ (i + r))⁻¹ * γ (i + r + r))) (p + 1))
        (e (i + r))‖ ≤ C₂ * Real.exp (-D.rate * r) :=
      ((D.norm_one_sub_topProj_le (he _) (F1 (i + r))).trans
        (H1 _ _ (hy (i + r)) r r.cast_nonneg _ (D.inv_mul_mem hγ (i + r) r))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have a2 : ‖toEuclideanLin (1 - topProj (D.mat ((γ i)⁻¹ * γ (i + r)))⁻¹ (k + 1))
        (e (i + r))‖ ≤ C₂ * Real.exp (-D.rate * r) := by
      rw [← map_inv, _root_.mul_inv_rev, _root_.inv_inv]
      exact ((D.rev.norm_one_sub_topProj_le (he _) (F2 (i + r))).trans
        (H1' _ _ (hy (i + r)) r r.cast_nonneg _ (D.inv_mul_rev_mem hγ i r))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have h3 := norm_compound_mul_le (D.mat ((γ i)⁻¹ * γ (i + r)))
      (D.mat ((γ (i + r))⁻¹ * γ (i + r + r))) (k := k) (p := p) (by omega) (he (i + r))
      (by linarith) a1 a2
    rw [← map_mul, show (γ i)⁻¹ * γ (i + r) * ((γ (i + r))⁻¹ * γ (i + r + r)) =
      (γ i)⁻¹ * γ (i + 2 * r) by rw [two_mul, ← add_assoc]; group] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  -- the compounds are invertible, so their norms are at most exponentially small
  have hne : Nonempty (Sub (Fin m) (p + 1)) :=
    ⟨⟨Finset.univ.filter fun i => (i : ℕ) < p + 1, by
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]⟩⟩
  have hone : ∀ g : Γ,
      1 ≤ ‖compound (p + 1) (D.mat g).val‖ * ‖compound (p + 1) (D.mat g⁻¹).val‖ := by
    intro g
    have h3 : compound (p + 1) (D.mat g).val * compound (p + 1) (D.mat g⁻¹).val = 1 := by
      rw [← compound_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        compound_one]
    have h4 := norm_mul_le (compound (p + 1) (D.mat g).val) (compound (p + 1) (D.mat g⁻¹).val)
    rwa [h3, CStarRing.norm_one] at h4
  have hpos : ∀ g : Γ, 0 < ‖compound (p + 1) (D.mat g).val‖ := fun g =>
    (norm_nonneg _).lt_of_ne fun h0 => by
      have := hone g
      rw [← h0, zero_mul] at this
      norm_num at this
  have hC3 : 0 < 4 * C₂ + 6 * C + 1 := by positivity
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 ((D.tendsto_exp_mul (C₂ + C)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine false_of_double_le (L := fun i r =>
    Real.log ‖compound (p + 1) (D.mat ((γ i)⁻¹ * γ (i + r))).val‖) (b := b) (c := D.rate)
    (C := Real.log (4 * C₂ + 6 * C + 1)) (r₀ := r₀ + 1) D.rate_pos r₀.succ_pos (fun i r => ?_)
    fun i r hr => ?_
  · obtain ⟨h3, h4⟩ := H3 x γ hγ i r
    have h5 := hone ((γ i)⁻¹ * γ (i + r))
    rw [_root_.mul_inv_rev, _root_.inv_inv] at h5
    refine abs_le.2 ⟨?_, (Real.log_le_iff_le_exp (hpos _)).2 h3⟩
    rw [Real.le_log_iff_exp_le (hpos _), Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact h5.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
  · have h3 := (key i r (hr₀ r (by omega))).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have h4 := Real.log_le_log (hpos _) h3
    rw [Real.log_mul (by positivity) (mul_pos (hpos _) (hpos _)).ne', Real.log_mul hC3.ne'
      (Real.exp_pos _).ne', Real.log_exp, Real.log_mul (hpos _).ne' (hpos _).ne'] at h4
    linarith

end GappedFlow

end FurtherNotions.Anosov
