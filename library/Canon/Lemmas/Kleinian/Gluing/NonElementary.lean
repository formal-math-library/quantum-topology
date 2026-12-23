/-
Groups of finite area are not commutative.
-/
import Canon.Lemmas.Kleinian.Gluing.ShortCurves
import Canon.Lemmas.Kleinian.Gluing.ShortLoop
import Canon.Lemmas.Kleinian.Gluing.Short.ParabolicLevel

/-!
# Groups of finite area are not commutative

A torsion-free discrete commutative group of isometries of the hyperbolic plane moves some points
arbitrarily far with all of its nontrivial elements.  In a group of finite area every point is
moved boundedly by some nontrivial element, so such a group is not commutative.

## Main results

* `Kleinian.Gluing.exists_forall_le_dist_of_commute_parabolic`: far from a cusp all elements
  commuting with a parabolic one move a point far.
* `Kleinian.Gluing.exists_not_commute`: the statement.
-/

open Matrix MeasureTheory Metric Set UpperHalfPlane
open scoped ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The elements commuting with a parabolic one all move some point at least a given amount. -/
theorem exists_forall_le_dist_of_commute_parabolic {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    (hneg : (-1 : SL(2, ℝ)) ∉ Γ) {s : SL(2, ℝ)} (hsΓ : s ∈ Γ) (hs1 : s ≠ 1)
    (hs : (s 0 0 + s 1 1) ^ 2 = 4) (ε : ℝ) :
    ∃ q : ℍ, ∀ g ∈ Γ, g ≠ 1 → Commute g s → ε ≤ dist q (g • q) := by
  classical
  obtain ⟨M, hM⟩ := exists_conj_apply_one_zero_eq_zero hs
  set N := M⁻¹ * s * M with hN
  have hNt : (N 0 0 + N 1 1) ^ 2 = 4 := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h := M.det_coe; rwa [det_fin_two] at h
    have e : N 0 0 + N 1 1 = s 0 0 + s 1 1 := by
      simp only [hN, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
      linear_combination (s 0 0 + s 1 1) * hd
    rw [e]; exact hs
  obtain ⟨hNe, hNa⟩ := apply_eq_of_trace_sq hM hNt
  have hinj : ∀ x, M⁻¹ * x * M = 1 → x = 1 := fun x h => by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, mul_one] at h
    exact mul_right_cancel (h.trans (one_mul M).symm)
  have hb : N 0 1 ≠ 0 := apply_zero_one_ne_zero hM hNt (fun h => hs1 (hinj s h)) fun h => by
    have hs' : s = -1 := by
      have h' : M * N * M⁻¹ = M * (-1) * M⁻¹ := by rw [h]
      simpa [hN, mul_assoc] using h'
    exact hneg (hs' ▸ hsΓ)
  have ha : N 0 0 ≠ 0 := fun h => by simp [h] at hNa
  -- the commuting elements translate in the coordinates `M`
  have key : ∀ g ∈ Γ, Commute g s → ∃ b : ℝ, (b = 0 → g = 1) ∧
      ∀ w : ℍ, Real.sinh (dist (M • w) (g • M • w) / 2) = |b| / (2 * w.im) := by
    intro g hg hc
    set B := M⁻¹ * g * M with hB
    have hBN : B * N = N * B := by
      simp only [hB, hN, mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc g, hc.eq, mul_assoc]
    obtain ⟨hc0, he⟩ := eq_zero_and_eq_of_commute (B := B) hM hNe hb ha fun w => by
      rw [← mul_smul, hBN, mul_smul]
    refine ⟨B 0 1, fun h0 => ?_, fun w => ?_⟩
    · have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
        have h := B.det_coe; rwa [det_fin_two] at h
      rw [h0, zero_mul, sub_zero, ← he] at hd
      rcases mul_self_eq_one_iff.1 hd with h | h
      · refine hinj g (Subtype.ext (Matrix.ext fun i j => ?_))
        fin_cases i <;> fin_cases j <;> simp [← hB, h0, hc0, ← he, h]
      · refine absurd (hg : g ∈ Γ) fun hg' => hneg ?_
        have hB1 : B = -1 := Subtype.ext (Matrix.ext fun i j => by
          fin_cases i <;> fin_cases j <;> simp [h0, hc0, ← he, h])
        have h' : M * B * M⁻¹ = M * (-1) * M⁻¹ := by rw [hB1]
        have : g = -1 := by simpa [hB, mul_assoc] using h'
        exact this ▸ hg'
    · rw [show g • M • w = M • B • w by rw [hB, mul_smul, mul_smul, smul_inv_smul], dist_smul]
      exact sinh_half_dist_smul_of_eq_zero hc0 he w
  choose b hb0 hbd using fun g : {g : SL(2, ℝ) // g ∈ Γ ∧ Commute g s} => key g g.2.1 g.2.2
  have hfin : (Set.ofPred fun g : {g : SL(2, ℝ) // g ∈ Γ ∧ Commute g s} =>
      dist (M • UpperHalfPlane.I) ((g : SL(2, ℝ)) • M • UpperHalfPlane.I) ≤
        2 * Real.arsinh 1).Finite :=
    Set.Finite.of_finite_image ((finite_setOf_dist_le Γ (M • UpperHalfPlane.I)
      (2 * Real.arsinh 1)).subset (by rintro _ ⟨g, hg, rfl⟩; exact ⟨g.2.1, hg⟩))
      Subtype.val_injective.injOn
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ g : {g : SL(2, ℝ) // g ∈ Γ ∧ Commute g s},
      (g : SL(2, ℝ)) ≠ 1 → m ≤ |b g| := by
    set T : Finset {g : SL(2, ℝ) // g ∈ Γ ∧ Commute g s} :=
      hfin.toFinset.filter fun g : {g : SL(2, ℝ) // g ∈ Γ ∧ Commute g s} => g.1 ≠ 1
    refine ⟨(insert (1 : ℝ) (T.image fun g => |b g|)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 fun x hx => ?_, fun g hg1 => ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact one_pos
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      exact abs_pos.2 fun h0 => (Finset.mem_filter.1 hg).2 (hb0 g h0)
    by_cases h1 : 1 ≤ |b g|
    · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans h1
    refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
    refine Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ?_, hg1⟩
    show dist _ _ ≤ _
    have h := hbd g UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, mul_one] at h
    have h2 : Real.sinh (dist (M • UpperHalfPlane.I)
        ((g : SL(2, ℝ)) • M • UpperHalfPlane.I) / 2) ≤ Real.sinh (Real.arsinh 1) := by
      rw [h, Real.sinh_arsinh]
      push Not at h1
      linarith [abs_nonneg (b g)]
    linarith [Real.sinh_le_sinh.1 h2]
  -- a low point of the coordinates is moved far
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ Real.sinh (ε / 2) * (2 * y) ≤ m := by
    refine ⟨m / (2 * (|Real.sinh (ε / 2)| + 1)), by positivity, ?_⟩
    have h1 : Real.sinh (ε / 2) ≤ |Real.sinh (ε / 2)| + 1 := by
      linarith [le_abs_self (Real.sinh (ε / 2))]
    calc Real.sinh (ε / 2) * (2 * (m / (2 * (|Real.sinh (ε / 2)| + 1))))
        ≤ (|Real.sinh (ε / 2)| + 1) * (2 * (m / (2 * (|Real.sinh (ε / 2)| + 1)))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = m := by field_simp
  refine ⟨M • ⟨⟨0, y⟩, hy0⟩, fun g hg hg1 hc => ?_⟩
  have h := hbd ⟨g, hg, hc⟩ ⟨⟨0, y⟩, hy0⟩
  have h2 : Real.sinh (ε / 2) ≤ Real.sinh (dist (M • (⟨⟨0, y⟩, hy0⟩ : ℍ))
      (g • M • (⟨⟨0, y⟩, hy0⟩ : ℍ)) / 2) := by
    rw [h, le_div_iff₀ (by positivity)]
    exact hy.trans (hm ⟨g, hg, hc⟩ hg1)
  linarith [Real.sinh_le_sinh.1 h2]

/-- **A group of finite area is not commutative.** -/
theorem exists_not_commute {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) {F : Set ℍ}
    (hF : IsFundamentalDomain Γ F (volume : Measure ℍ)) (hA : volume F ≠ ⊤) :
    ∃ g ∈ Γ, ∃ h ∈ Γ, ¬Commute g h := by
  have hneg : (-1 : SL(2, ℝ)) ∉ Γ := fun h => by
    have h0 := congrArg (fun M : SL(2, ℝ) => M 0 0) (htf _ h 2 two_pos (neg_one_sq))
    simp at h0
    norm_num at h0
  have := countable_subgroup_of_discrete Γ
  have : IsIsometricSMul Γ ℍ := ⟨fun g => isometry_smul ℍ (g : SL(2, ℝ))⟩
  obtain ⟨L, hL⟩ := exists_short_loop (A := volume F) hA
  obtain ⟨g₀, hg₀, -⟩ := hL Γ F hF le_rfl UpperHalfPlane.I
  by_contra hall
  push Not at hall
  have hs1 : (g₀ : SL(2, ℝ)) ≠ 1 := fun e => hg₀ (Subtype.ext e)
  obtain ⟨q, hq⟩ : ∃ q : ℍ, ∀ g ∈ Γ, g ≠ 1 → Commute g g₀ → L + 1 ≤ dist q (g • q) := by
    by_cases hs : ((g₀ : SL(2, ℝ)) 0 0 + (g₀ : SL(2, ℝ)) 1 1) ^ 2 = 4
    · exact exists_forall_le_dist_of_commute_parabolic hneg g₀.2 hs1 hs _
    · exact exists_forall_le_dist_of_commute hneg hs _
  obtain ⟨g, hg, hd⟩ := hL Γ F hF le_rfl q
  have := hq g g.2 (fun e => hg (Subtype.ext e)) (hall g g.2 g₀ g₀.2)
  rw [show (g : SL(2, ℝ)) • q = g • q from rfl] at this
  linarith

end Kleinian.Gluing
