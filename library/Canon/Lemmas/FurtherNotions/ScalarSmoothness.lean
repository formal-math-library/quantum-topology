/-
Smoothness under bounded linear forms.
-/
import Canon.FieldTheory.ConvenientSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Smoothness under bounded linear forms

Families of vectors that are smooth under each of a set of linear forms, with derivatives that are
such families again, are smooth under every linear form that is bounded on the sets on which the
given ones are: by Taylor's formula the remainders of second order form a bounded set.
-/

open Filter Topology
open scoped ContDiff

namespace FurtherNotions.ScalarSmoothness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The first Taylor polynomial approximates a function to second order. -/
theorem exists_eventually_abs_sub_le {f : X → ℝ} {x : X} (hf : ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, |f y - f x - fderiv ℝ f x (y - x)| ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨K, t, ht, hK⟩ :=
    (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and ht)
  refine ⟨K, (Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun y hy => ?_⟩)⟩
  have hs : Metric.closedBall x ‖y - x‖ ⊆ Metric.ball x ε :=
    Metric.closedBall_subset_ball (by rwa [← dist_eq_norm])
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderiv ℝ f) (φ := fderiv ℝ f x) (C := K * ‖y - x‖)
    (fun z hz => (hb z (hs hz)).1.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (hK.norm_sub_le (hb z (hs hz)).2 (mem_of_mem_nhds ht)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) K.2))
    (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rwa [Real.norm_eq_abs, mul_assoc, ← sq] at h

variable [FiniteDimensional ℝ X] {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set (V → ℝ)}
  {ι A : Type*} [Fintype ι] {e : Module.Basis ι ℝ X} {D : Set X} {T : A → X → V} {δ : ι → A → A}
  {ψ : V →ₗ[ℝ] ℝ}

/-- A bounded linear form of the family is differentiable. -/
theorem hasFDerivAt_of_isBounded
    (hP : ∀ φ ∈ P, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) (hD : IsOpen D)
    (hT : ∀ a, ∀ φ ∈ P, ContDiffOn ℝ ∞ (fun x => φ (T a x)) D ∧
      ∀ x ∈ D, ∀ i, fderiv ℝ (fun x => φ (T a x)) x (e i) = φ (T (δ i a) x))
    (hψ : ∀ B, IsScalarlyBounded (fun φ : P => φ.1) B → ∃ C, ∀ b ∈ B, |ψ b| ≤ C) (a : A) {x : X}
    (hx : x ∈ D) : HasFDerivAt (fun x => ψ (T a x))
      (∑ i, ψ (T (δ i a) x) • LinearMap.toContinuousLinearMap (e.coord i)) x := by
  refine hasFDerivAt_iff_tendsto.2 (tendsto_of_seq_tendsto fun u hu => ?_)
  let R (m : ℕ) : V := T a (u m) - T a x - ∑ i, e.repr (u m - x) i • T (δ i a) x
  have hv : IsScalarlyBounded (fun φ : P => φ.1)
      (Set.range fun m => (‖u m - x‖ ^ 2)⁻¹ • R m) := fun φ => by
    have h0 : φ.1 0 = 0 := by simpa using hP _ φ.2 1 0 0
    let f : V →ₗ[ℝ] ℝ := IsLinearMap.mk' φ.1 ⟨fun a b => by simpa using hP _ φ.2 1 a b,
      fun c a => by simpa [h0] using hP _ φ.2 c a 0⟩
    obtain ⟨hc, hd⟩ := hT a φ.1 φ.2
    obtain ⟨C, hC⟩ := exists_eventually_abs_sub_le
      ((hc.contDiffAt (hD.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))
    have hf : ∀ m, φ.1 ((‖u m - x‖ ^ 2)⁻¹ • R m) = (‖u m - x‖ ^ 2)⁻¹ * (φ.1 (T a (u m)) -
        φ.1 (T a x) - fderiv ℝ (fun x => φ.1 (T a x)) x (u m - x)) := fun m => by
      change f _ = _
      rw [map_smul, map_sub, map_sub, map_sum, smul_eq_mul]
      refine congrArg _ (congrArg _ (Eq.trans ?_ (congrArg _ (e.sum_repr (u m - x)))))
      simp only [map_sum, map_smul, smul_eq_mul, hd x hx]
      rfl
    have hb : ∀ᶠ m in atTop, |φ.1 ((‖u m - x‖ ^ 2)⁻¹ • R m)| ≤ |C| :=
      (hu.eventually hC).mono fun m hm => by
        rw [hf, abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ((le_abs_self _).trans ?_)
        rw [mul_left_comm, abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg C) ?_
        rw [abs_of_nonneg (by positivity)]
        exact inv_mul_le_one
    obtain ⟨C', hC'⟩ := (isBoundedUnder_of_eventually_le hb).bddAbove_range
    refine ⟨C', ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hC' ⟨m, rfl⟩
  obtain ⟨C, hC⟩ := hψ _ hv
  refine squeeze_zero (g := fun m => C * ‖u m - x‖)
    (fun _ => by simp only [Function.comp]; positivity) (fun m => ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul C)
  have h := hC _ ⟨m, rfl⟩
  have e' : ψ (R m) = ψ (T a (u m)) - ψ (T a x) -
      (∑ i, ψ (T (δ i a) x) • LinearMap.toContinuousLinearMap (e.coord i)) (u m - x) := by
    simp [R, mul_comm]
  simp only [Function.comp, ← e']
  rcases eq_or_ne (u m) x with hu | hu
  · simp [hu]
  · have hpos : 0 < ‖u m - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hu)
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)] at h
    rw [inv_mul_le_iff₀ hpos]
    exact h.trans_eq (by ring)

/-- **Smoothness under bounded linear forms**: the family is smooth under every linear form that is
bounded on the sets bounded under the given ones, with the same derivatives. -/
theorem contDiffOn_of_isBounded
    (hP : ∀ φ ∈ P, ∀ (c : ℝ) a b, φ (c • a + b) = c * φ a + φ b) (hD : IsOpen D)
    (hT : ∀ a, ∀ φ ∈ P, ContDiffOn ℝ ∞ (fun x => φ (T a x)) D ∧
      ∀ x ∈ D, ∀ i, fderiv ℝ (fun x => φ (T a x)) x (e i) = φ (T (δ i a) x))
    (hψ : ∀ B, IsScalarlyBounded (fun φ : P => φ.1) B → ∃ C, ∀ b ∈ B, |ψ b| ≤ C) (a : A) :
    ContDiffOn ℝ ∞ (fun x => ψ (T a x)) D ∧
      ∀ x ∈ D, ∀ i, fderiv ℝ (fun x => ψ (T a x)) x (e i) = ψ (T (δ i a) x) := by
  have hd := fun a x hx => hasFDerivAt_of_isBounded hP hD hT hψ a (x := x) hx
  refine ⟨contDiffOn_infty.2 fun m => ?_, fun x hx i => ?_⟩
  · induction m generalizing a with
    | zero =>
      exact contDiffOn_zero.2 fun x hx => (hd a x hx).continuousAt.continuousWithinAt
    | succ m ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hD]
      refine ⟨fun x hx => (hd a x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (ContDiffOn.sum fun i _ => (ih (δ i a)).smul contDiffOn_const).congr fun x hx =>
        (hd a x hx).fderiv
  · rw [(hd a x hx).fderiv]
    classical
    simp [Finsupp.single_apply]

end FurtherNotions.ScalarSmoothness
