/-
A group whose orbit misses a part of the sphere at infinity has balls that it almost separates.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.Centraliser

/-!
# Missed boundary directions and infinitely many balls with few translates

Hyperbolic space is given in hyperboloid coordinates as in
`Canon.Lemmas.Hyperbolic.Rigidity.Centraliser`.  Suppose that the orbit of the origin under a set
of isometries stays away from the boundary point `ξ`.  Then there are infinitely many disjoint
unit balls, running out towards `ξ`, such that every isometry of the set that maps a point of one
of them into another moves the origin by a bounded amount
(`Hyperbolic.HyperboloidCoord.exists_balls_of_forall_le`).  For a group acting properly
discontinuously these are finitely many isometries, so that the orbit space has infinite volume.
-/

open Filter Metric Real
open scoped RealInnerProductSpace

noncomputable section

namespace Hyperbolic.HyperboloidCoord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [PseudoMetricSpace X] {c : X → E}
  (hc : ∀ x y, cosh (dist x y) = time (c x) * time (c y) - ⟪c x, c y⟫)

/-- The hyperbolic cosine grows at most by the factor `exp b` over an interval of length `b`
of non-negative numbers. -/
theorem cosh_le_exp_mul {a a' b : ℝ} (ha' : 0 ≤ a') (ha : a' ≤ a + b) (hb : 0 ≤ b) : cosh a' ≤ exp b * cosh a := by
  have h1 : cosh a' ≤ cosh (a + b) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg ha', abs_of_nonneg (ha'.trans ha)]
    exact ha
  refine h1.trans ?_
  rw [Real.cosh_eq, Real.cosh_eq, mul_div_assoc', mul_add, ← exp_add, ← exp_add, add_comm b a]
  gcongr
  linarith

include hc

/-- If the orbit of the origin under a set of isometries closed under inverses keeps away from
the boundary point `ξ` in the projective model, then there are points `x k` at pairwise distance
at least three such that every isometry of the set that moves some `x a` to within distance two
of some `x b` moves the origin by an amount bounded independently of the isometry. -/
theorem exists_balls_of_forall_le {o : X} (ho : c o = 0) (hcs : Function.Surjective c)
    (Γ : Set (X ≃ᵢ X)) (hinv : ∀ γ ∈ Γ, γ.symm ∈ Γ) {ξ : E} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hΓ : ∀ γ ∈ Γ, ε ≤ ‖klein (c (γ o)) - ξ‖) :
    ∃ (x : ℕ → X) (C : ℝ), (∀ a b, a ≠ b → 3 ≤ dist (x a) (x b)) ∧
      ∀ γ ∈ Γ, ∀ a b, dist (γ (x a)) (x b) ≤ 2 → dist o (γ o) ≤ C := by
  have hx : ∀ k : ℕ, ∃ p, c p = sinh (3 * k) • ξ := fun k => hcs _
  choose x hx using hx
  have htime : ∀ k : ℕ, time (c (x k)) = cosh (3 * (k : ℝ)) := fun k => by
    rw [time, hx, norm_smul, hξ, mul_one, Real.norm_eq_abs, sq_abs,
      show 1 + sinh (3 * (k : ℝ)) ^ 2 = cosh (3 * (k : ℝ)) ^ 2 by rw [cosh_sq]; ring,
      Real.sqrt_sq (cosh_pos _).le]
  have hxd : ∀ k : ℕ, dist o (x k) = 3 * (k : ℝ) := fun k => by
    have e := cosh_dist_origin hc ho (x k)
    rw [htime] at e
    exact cosh_strictMonoOn.injOn dist_nonneg (Set.mem_Ici.2 (by positivity)) e
  set δ := min 1 (ε ^ 2 / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hkey : ∀ γ ∈ Γ, ∀ k : ℕ,
      δ * (cosh (dist o (x k)) * cosh (dist o (γ o))) ≤ cosh (dist (x k) (γ o)) := by
    intro γ hγ k
    rw [hc (x k) (γ o), time_mul_time_sub_inner, cosh_dist_origin hc ho,
      cosh_dist_origin hc ho, mul_comm δ]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (time_pos _).le (time_pos _).le)
    set u := klein (c (γ o)) with hu
    have hk : klein (c (x k)) = tanh (3 * (k : ℝ)) • ξ := by
      rw [klein, htime, hx, smul_smul, tanh_eq_sinh_div_cosh, inv_mul_eq_div]
    have ht0 : 0 ≤ tanh (3 * (k : ℝ)) := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.2 (by positivity)) (cosh_pos _).le
    have ht1 : tanh (3 * (k : ℝ)) ≤ 1 := (tanh_lt_one _).le
    rw [hk, real_inner_smul_left]
    have hu1 : ε ^ 2 / 2 ≤ 1 - ⟪ξ, u⟫ := by
      have h1 : ε ^ 2 ≤ ‖u - ξ‖ ^ 2 := pow_le_pow_left₀ hε.le (hΓ γ hγ) 2
      rw [norm_sub_sq_real, hξ, real_inner_comm] at h1
      nlinarith [norm_nonneg u, norm_klein_lt_one (c (γ o))]
    rcases le_total ⟪ξ, u⟫ 0 with hneg | hpos
    · nlinarith [min_le_left 1 (ε ^ 2 / 2)]
    · nlinarith [min_le_right 1 (ε ^ 2 / 2)]
  refine ⟨x, arsinh (exp 2 / δ), fun a b hab => ?_, fun γ hγ a b hd => ?_⟩
  · have h1 := abs_dist_sub_le (x a) (x b) o
    rw [dist_comm (x a) o, dist_comm (x b) o, hxd, hxd] at h1
    have h2 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · rw [abs_of_neg (sub_neg.2 (Nat.cast_lt.2 h))]
        have : (a : ℝ) + 1 ≤ b := mod_cast h
        linarith
      · rw [abs_of_pos (sub_pos.2 (Nat.cast_lt.2 h))]
        have : (b : ℝ) + 1 ≤ a := mod_cast h
        linarith
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
    linarith
  · set g := cosh (dist o (γ o)) with hg
    have e1 : dist (x b) (γ o) ≤ dist o (x a) + 2 := by
      linarith [dist_triangle (x b) (γ (x a)) (γ o), γ.dist_eq (x a) o, dist_comm (x a) o,
        dist_comm (x b) (γ (x a))]
    have e2 : dist (x a) (γ.symm o) ≤ dist o (x b) + 2 := by
      rw [← γ.dist_eq, γ.apply_symm_apply]
      linarith [dist_triangle (γ (x a)) (x b) o, dist_comm (x b) o]
    have e3 : dist o (γ.symm o) = dist o (γ o) := by
      rw [← γ.dist_eq, γ.apply_symm_apply, dist_comm]
    have f1 := (hkey γ hγ b).trans
      (cosh_le_exp_mul dist_nonneg e1 zero_le_two)
    have f2 := (hkey γ.symm (hinv γ hγ) a).trans
      (cosh_le_exp_mul dist_nonneg e2 zero_le_two)
    rw [e3] at f2
    have hA := cosh_pos (dist o (x a))
    have hB := cosh_pos (dist o (x b))
    have hg0 : 0 < g := cosh_pos _
    have hle : g ≤ exp 2 / δ := by
      rw [le_div_iff₀ hδ0]
      refine (pow_le_pow_iff_left₀ (by positivity) (exp_pos 2).le two_ne_zero).1 ?_
      refine le_of_mul_le_mul_right ?_ (mul_pos hA hB)
      nlinarith [mul_le_mul f1 f2 (by positivity) (by positivity)]
    rw [← arsinh_sinh (dist o (γ o)), arsinh_le_arsinh]
    linarith [sinh_lt_cosh (dist o (γ o))]

end Hyperbolic.HyperboloidCoord

end
