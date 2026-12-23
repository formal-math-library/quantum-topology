/-
An equation with transverse derivatives: solutions, stability and smoothness.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Equations with transverse derivatives

Let `g` and `ψ` be maps of the plane to a normed space, with derivatives near linear maps `A` and
`B` that have transverse images.  Then the equation `g ξ = ψ u` has a stable solution near any point
where it is nearly satisfied, up to vectors that a projection to the sum of the images kills.  The
first derivative may be small: all bounds are uniform in its size `l`.

## Main definitions

* `FarFloer.Taubes.IsPlanePair A B P l K`: transverse planes and a projection to their sum.

## Main results

* `FarFloer.Taubes.IsPlanePair.le_norm_difference`: stability.
* `FarFloer.Taubes.IsPlanePair.exists_solution`: existence.
* `FarFloer.Taubes.IsPlanePair.exists_smooth_solution`: dependence on a parameter.
-/

open Filter Metric Set
open scoped ContDiff NNReal Topology

noncomputable section

namespace FarFloer.Taubes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A B : ℂ →L[ℝ] V} {P : V →L[ℝ] V}
  {l K : ℝ}

/-- The planes that are the images of `A` and `B` are transverse, and `P` is a projection to their
sum.  The first map may be small, of the size `l`. -/
structure IsPlanePair (A B : ℂ →L[ℝ] V) (P : V →L[ℝ] V) (l K : ℝ) : Prop where
  pos : 0 < l
  le_norm (a u : ℂ) : l * ‖a‖ + ‖u‖ ≤ K * ‖A a + B u‖
  apply_left (a : ℂ) : P (A a) = A a
  apply_right (u : ℂ) : P (B u) = B u
  exists_eq (m : V) : ∃ a u, P m = A a + B u
  norm_le : ‖P‖ ≤ K

namespace IsPlanePair

variable (h : IsPlanePair A B P l K)
include h

theorem eq_of_eq {a u a' u' : ℂ} (h' : A a + B u = A a' + B u') : a = a' ∧ u = u' := by
  have h1 := h.le_norm (a - a') (u - u')
  have h2 : A (a - a') + B (u - u') = 0 := by
    rw [map_sub, map_sub, sub_add_sub_comm, h', sub_self]
  rw [h2, norm_zero, mul_zero] at h1
  have h3 := mul_nonneg h.pos.le (norm_nonneg (a - a'))
  have h4 : ‖u - u'‖ = 0 := le_antisymm ((le_add_of_nonneg_left h3).trans h1) (norm_nonneg _)
  have h5 : ‖a - a'‖ = 0 :=
    (mul_eq_zero.1 (le_antisymm ((le_add_of_nonneg_right h4.ge).trans h1) h3)).resolve_left
        h.pos.ne'
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 h5), sub_eq_zero.1 (norm_eq_zero.1 h4)⟩

theorem nonneg : 0 ≤ K := (norm_nonneg P).trans h.norm_le

/-- The coordinates of the projection. -/
theorem exists_coordinates : ∃ Q : V →L[ℝ] ℂ × ℂ, (∀ m, A (Q m).1 + B (Q m).2 = P m) ∧
    ∀ m, l * ‖(Q m).1‖ + ‖(Q m).2‖ ≤ K ^ 2 * ‖m‖ := by
  choose a u hau using h.exists_eq
  have h1 (m : V) : l * ‖a m‖ + ‖u m‖ ≤ K ^ 2 * ‖m‖ := by
    refine (h.le_norm _ _).trans ?_
    rw [← hau, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.le_of_opNorm_le h.norm_le m) h.nonneg
  let Q : V →ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun m => (a m, u m)
      map_add' := fun m m' => by
        have h2 := h.eq_of_eq (a := a (m + m')) (u := u (m + m')) (a' := a m + a m')
          (u' := u m + u m') (by rw [← hau, map_add, map_add, map_add, hau m, hau m']; abel)
        exact Prod.ext h2.1 h2.2
      map_smul' := fun c m => by
        have h2 := h.eq_of_eq (a := a (c • m)) (u := u (c • m)) (a' := c • a m) (u' := c • u m)
          (by rw [← hau, map_smul, map_smul, map_smul, hau m, smul_add])
        exact Prod.ext h2.1 h2.2 }
  have hl := h.pos
  refine ⟨Q.mkContinuous (K ^ 2 * (l⁻¹ + 1)) fun m => max_le ?_ ?_, fun m => (hau m).symm, h1⟩
  · have h2 : l * ‖a m‖ ≤ K ^ 2 * ‖m‖ := (le_add_of_nonneg_right (norm_nonneg _)).trans (h1 m)
    have h3 : ‖a m‖ ≤ l⁻¹ * (K ^ 2 * ‖m‖) := by
      rwa [← div_eq_inv_mul, le_div_iff₀' hl]
    refine h3.trans ?_
    nlinarith [mul_nonneg (sq_nonneg K) (norm_nonneg m)]
  · have h2 : ‖u m‖ ≤ K ^ 2 * ‖m‖ :=
      (le_add_of_nonneg_left (mul_nonneg hl.le (norm_nonneg _))).trans (h1 m)
    refine h2.trans ?_
    have h3 : 0 ≤ K ^ 2 * ‖m‖ * l⁻¹ := by positivity
    change K ^ 2 * ‖m‖ ≤ K ^ 2 * (l⁻¹ + 1) * ‖m‖
    linarith

section Equation

variable {g ψ : ℂ → V} {ρ η : ℝ}
  (hg : ∀ ξ ∈ ball (0 : ℂ) ρ, DifferentiableAt ℝ g ξ ∧ ‖fderiv ℝ g ξ - A‖ ≤ η * l)
  (hψ : ∀ u ∈ ball (0 : ℂ) ρ, DifferentiableAt ℝ ψ u ∧ ‖fderiv ℝ ψ u - B‖ ≤ η)
include hg hψ

omit h in
theorem norm_difference_le {ξ ξ' u u' : ℂ} (hξ : ξ ∈ ball (0 : ℂ) ρ) (hξ' : ξ' ∈ ball (0 : ℂ) ρ)
    (hu : u ∈ ball (0 : ℂ) ρ) (hu' : u' ∈ ball (0 : ℂ) ρ) :
    ‖g ξ - ψ u - (g ξ' - ψ u') - (A (ξ - ξ') - B (u - u'))‖ ≤
      η * (l * ‖ξ - ξ'‖ + ‖u - u'‖) := by
  have h1 := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le' (fun x hx => (hg x hx).1)
    (fun x hx => (hg x hx).2) hξ' hξ
  have h2 := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le' (fun x hx => (hψ x hx).1)
    (fun x hx => (hψ x hx).2) hu' hu
  have h3 : g ξ - ψ u - (g ξ' - ψ u') - (A (ξ - ξ') - B (u - u')) =
      g ξ - g ξ' - A (ξ - ξ') - (ψ u - ψ u' - B (u - u')) := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-- **Solutions are stable**: the differences of the arguments are bounded by that of the values. -/
theorem le_norm_difference (hη : 2 * K * η ≤ 1) {ξ ξ' u u' : ℂ} (hξ : ξ ∈ ball (0 : ℂ) ρ)
    (hξ' : ξ' ∈ ball (0 : ℂ) ρ) (hu : u ∈ ball (0 : ℂ) ρ) (hu' : u' ∈ ball (0 : ℂ) ρ) :
    l * ‖ξ - ξ'‖ + ‖u - u'‖ ≤ 2 * K * ‖g ξ - ψ u - (g ξ' - ψ u')‖ := by
  have h1 := norm_difference_le hg hψ hξ hξ' hu hu'
  have h2 := h.le_norm (ξ - ξ') (-(u - u'))
  rw [norm_neg, map_neg, ← sub_eq_add_neg] at h2
  have h3 : ‖A (ξ - ξ') - B (u - u')‖ ≤ ‖g ξ - ψ u - (g ξ' - ψ u')‖ +
      η * (l * ‖ξ - ξ'‖ + ‖u - u'‖) := by
    rw [norm_sub_rev] at h1
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right h1 _)
  have h4 : 0 ≤ l * ‖ξ - ξ'‖ + ‖u - u'‖ := by have := h.pos; positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h.nonneg, mul_le_mul_of_nonneg_right hη h4]

/-- **Solutions exist** near points that are nearly solutions. -/
theorem exists_solution (hl : l ≤ 1) (hη : 4 * K ^ 2 * η ≤ 1) {ξ₀ u₀ : ℂ} (hξ : 2 * ‖ξ₀‖ ≤ ρ)
    (hu : 2 * ‖u₀‖ ≤ ρ) (h0 : 8 * K ^ 2 * ‖g ξ₀ - ψ u₀‖ < l * ρ) :
    ∃ ξ ∈ ball (0 : ℂ) ρ, ∃ u ∈ ball (0 : ℂ) ρ, P (g ξ - ψ u) = 0 ∧
      l * ‖ξ - ξ₀‖ ≤ 2 * K ^ 2 * ‖g ξ₀ - ψ u₀‖ ∧ ‖u - u₀‖ ≤ 2 * K ^ 2 * ‖g ξ₀ - ψ u₀‖ := by
  obtain ⟨Q, hQ, hQ'⟩ := h.exists_coordinates
  have hl0 := h.pos
  let y (p : ℂ × ℂ) : V := g (l⁻¹ • p.1) - ψ p.2
  let H (p : ℂ × ℂ) : ℂ × ℂ := (l • (Q (y p)).1, -(Q (y p)).2)
  have hH (p : ℂ × ℂ) : ‖H p‖ ≤ K ^ 2 * ‖y p‖ := by
    refine (max_le ?_ ?_).trans (hQ' (y p))
    · exact (norm_smul_of_nonneg hl0.le _).trans_le (le_add_of_nonneg_right (norm_nonneg _))
    · exact (norm_neg _).trans_le (le_add_of_nonneg_left (by positivity))
  let s : Set (ℂ × ℂ) := {p | l⁻¹ • p.1 ∈ ball (0 : ℂ) ρ ∧ p.2 ∈ ball (0 : ℂ) ρ}
  have hHs : ApproximatesLinearOn H (ContinuousLinearMap.id ℝ (ℂ × ℂ)) s (1 / 2 : ℝ≥0) := by
    intro p hp q hq
    set D := y p - y q - (A (l⁻¹ • p.1 - l⁻¹ • q.1) - B (p.2 - q.2)) with hD
    have h1 := norm_difference_le hg hψ hp.1 hq.1 hp.2 hq.2
    have h2 : l * ‖l⁻¹ • p.1 - l⁻¹ • q.1‖ = ‖p.1 - q.1‖ := by
      rw [← smul_sub, norm_smul_of_nonneg (inv_nonneg.2 hl0.le), mul_inv_cancel_left₀ hl0.ne']
    rw [h2] at h1
    have h3 : Q (y p - y q) = Q D + (l⁻¹ • p.1 - l⁻¹ • q.1, -(p.2 - q.2)) := by
      rw [hD, ← sub_eq_iff_eq_add', ← map_sub, sub_sub_cancel]
      set m := A (l⁻¹ • p.1 - l⁻¹ • q.1) - B (p.2 - q.2) with hm
      have h4 : P m = m := by rw [hm, map_sub, h.apply_left, h.apply_right]
      have h5 := h.eq_of_eq ((hQ m).trans (h4.trans (hm.trans (by rw [map_neg, sub_eq_add_neg] :
        _ = A (l⁻¹ • p.1 - l⁻¹ • q.1) + B (-(p.2 - q.2))))))
      exact Prod.ext h5.1 h5.2
    have h4 : H p - H q - (p - q) = (l • (Q D).1, -(Q D).2) := by
      rw [map_sub] at h3
      have h5 : (Q (y p)).1 = (Q D).1 + (l⁻¹ • p.1 - l⁻¹ • q.1) + (Q (y q)).1 :=
        sub_eq_iff_eq_add.1 (congrArg Prod.fst h3)
      have h6 : (Q (y p)).2 = (Q D).2 + -(p.2 - q.2) + (Q (y q)).2 :=
        sub_eq_iff_eq_add.1 (congrArg Prod.snd h3)
      refine Prod.ext ?_ ?_
      · change l • (Q (y p)).1 - l • (Q (y q)).1 - (p.1 - q.1) = l • (Q D).1
        rw [h5, smul_add, smul_add, smul_sub, smul_inv_smul₀ hl0.ne', smul_inv_smul₀ hl0.ne']
        abel
      · change -(Q (y p)).2 - -(Q (y q)).2 - (p.2 - q.2) = -(Q D).2
        rw [h6]
        abel
    change ‖H p - H q - (p - q)‖ ≤ (1 / 2 : ℝ) * ‖p - q‖
    have h5 : ‖(l • (Q D).1, -(Q D).2)‖ ≤ K ^ 2 * ‖D‖ := by
      refine (max_le ?_ ?_).trans (hQ' D)
      · exact (norm_smul_of_nonneg hl0.le _).trans_le (le_add_of_nonneg_right (norm_nonneg _))
      · exact (norm_neg _).trans_le (le_add_of_nonneg_left (by positivity))
    rw [h4]
    have h6 : 0 ≤ η := (norm_nonneg _).trans (hψ p.2 hp.2).2
    have h7 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
    have h8 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
    calc ‖(l • (Q D).1, -(Q D).2)‖ ≤ K ^ 2 * (η * (‖p - q‖ + ‖p - q‖)) :=
          h5.trans (mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (sq_nonneg K))
      _ = 4 * K ^ 2 * η * (1 / 2 * ‖p - q‖) := by ring
      _ ≤ 1 / 2 * ‖p - q‖ := mul_le_of_le_one_left (by positivity) hη
  set b : ℂ × ℂ := (l • ξ₀, u₀)
  have hb : y b = g ξ₀ - ψ u₀ := by simp [y, b, hl0.ne']
  have hb' := hH b
  rw [hb] at hb'
  have hρ : 0 < ρ := (mul_pos_iff_of_pos_left hl0).1 ((mul_nonneg (by positivity)
    (norm_nonneg _)).trans_lt h0)
  have hsub : closedBall b (2 * ‖H b‖) ⊆ s := by
    intro p hp
    rw [mem_closedBall_iff_norm] at hp
    have h1 : ‖p.1 - l • ξ₀‖ ≤ 2 * ‖H b‖ := (norm_fst_le (p - b)).trans hp
    have h2 : ‖p.2 - u₀‖ ≤ 2 * ‖H b‖ := (norm_snd_le (p - b)).trans hp
    have h3 := norm_le_norm_add_norm_sub' p.1 (l • ξ₀)
    have h4 := norm_le_norm_add_norm_sub' p.2 u₀
    rw [norm_smul_of_nonneg hl0.le] at h3
    have h5 := mul_le_mul_of_nonneg_left hξ hl0.le
    have h6 : l * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hl
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 (by linarith)⟩
    rw [norm_smul_of_nonneg (inv_nonneg.2 hl0.le), inv_mul_lt_iff₀ hl0]
    linarith [norm_nonneg (H b)]
  obtain ⟨p, hp, hp0⟩ := hHs.surjOn_closedBall_of_nonlinearRightInverse
    (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)).toNonlinearRightInverse
    (mul_nonneg zero_le_two (norm_nonneg (H b))) hsub (a := 0) (by
      have h1 : ((ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)).toNonlinearRightInverse.nnnorm : ℝ) = 1 :=
        ContinuousLinearMap.norm_id
      rw [mem_closedBall, dist_zero_left, h1, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      linarith)
  obtain ⟨h1, h2⟩ := hsub hp
  rw [mem_closedBall_iff_norm] at hp
  have h3 : Q (y p) = 0 := Prod.ext ((smul_eq_zero.1 (congrArg Prod.fst hp0)).resolve_left hl0.ne')
    (neg_eq_zero.1 (congrArg Prod.snd hp0))
  refine ⟨_, h1, _, h2, ?_, ?_, (norm_snd_le (p - b)).trans (hp.trans (by linarith))⟩
  · change P (y p) = 0
    rw [← hQ, h3]
    simp
  · have h4 : l⁻¹ • p.1 - ξ₀ = l⁻¹ • (p.1 - l • ξ₀) := by rw [smul_sub, inv_smul_smul₀ hl0.ne']
    rw [h4, norm_smul_of_nonneg (inv_nonneg.2 hl0.le), mul_inv_cancel_left₀ hl0.ne']
    exact (norm_fst_le (p - b)).trans (hp.trans (by linarith))

end Equation

/-- **Solutions are smooth** functions of a parameter, and their derivatives are bounded by the
failure of the derivatives to be equal. -/
theorem exists_smooth_solution {g : ℂ → V} {Θ : ℂ × ℂ → V} {η : ℝ} {ξ₁ u₁ : ℂ}
    (hg : ContDiffAt ℝ ∞ g ξ₁) (hΘ : ContDiffAt ℝ ∞ Θ (0, u₁))
    (hg' : ‖fderiv ℝ g ξ₁ - A‖ ≤ η * l)
    (hΘ' : ∀ b, ‖fderiv ℝ Θ (0, u₁) (0, b) - B b‖ ≤ η * ‖b‖) (hη : 2 * K ^ 2 * η ≤ 1)
    (h0 : g ξ₁ = Θ (0, u₁)) : ∃ ψ : ℂ → ℂ × ℂ, ψ 0 = (ξ₁, u₁) ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      (∀ᶠ ξ in 𝓝 0, P (g (ψ ξ).1 - Θ (ξ, (ψ ξ).2)) = 0) ∧
      ∀ a, ‖(fderiv ℝ ψ 0 a).2‖ ≤
        2 * K ^ 2 * ‖fderiv ℝ Θ (0, u₁) (a, 0) - fderiv ℝ g ξ₁ a‖ := by
  obtain ⟨Q, hQ, -⟩ := h.exists_coordinates
  have hl := h.pos
  -- the linear estimate
  have key (b c : ℂ) : l * ‖b‖ + ‖c‖ ≤
      2 * K * ‖P (fderiv ℝ g ξ₁ b - fderiv ℝ Θ (0, u₁) (0, c))‖ := by
    set D := fderiv ℝ g ξ₁ b - fderiv ℝ Θ (0, u₁) (0, c) - (A b - B c) with hD
    have h1 : ‖D‖ ≤ η * (l * ‖b‖ + ‖c‖) := by
      have h2 : D = (fderiv ℝ g ξ₁ - A) b - (fderiv ℝ Θ (0, u₁) (0, c) - B c) := by
        rw [hD, sub_apply]
        abel
      rw [h2]
      refine (norm_sub_le _ _).trans ((add_le_add (ContinuousLinearMap.le_of_opNorm_le _ hg' b)
        (hΘ' c)).trans (le_of_eq (by ring)))
    have h2 : P (fderiv ℝ g ξ₁ b - fderiv ℝ Θ (0, u₁) (0, c)) = A b + B (-c) + P D := by
      rw [hD, map_sub P _ (A b - B c), map_sub P (A b), h.apply_left, h.apply_right, map_neg]
      abel
    have h3 := h.le_norm b (-c)
    have h4 : ‖A b + B (-c)‖ ≤ ‖P (fderiv ℝ g ξ₁ b - fderiv ℝ Θ (0, u₁) (0, c))‖ +
        K * (η * (l * ‖b‖ + ‖c‖)) := by
      rw [← sub_eq_iff_eq_add] at h2
      rw [← h2]
      exact (norm_sub_le _ _).trans (add_le_add_right ((P.le_of_opNorm_le h.norm_le D).trans
        (mul_le_mul_of_nonneg_left h1 h.nonneg)) _)
    have h5 := mul_le_mul_of_nonneg_left h4 h.nonneg
    have h6 : 0 ≤ l * ‖b‖ + ‖c‖ := by positivity
    have h7 := mul_le_mul_of_nonneg_right hη h6
    rw [norm_neg] at h3
    linarith
  let f (q : ℂ × ℂ × ℂ) : ℂ × ℂ := Q (g q.2.1 - Θ (q.1, q.2.2))
  have hf : ContDiffAt ℝ ∞ f (0, ξ₁, u₁) :=
    Q.contDiff.contDiffAt.comp _ ((ContDiffAt.comp (g := g) (0, ξ₁, u₁) hg
      (contDiffAt_snd.fst)).sub (ContDiffAt.comp (g := Θ) (0, ξ₁, u₁) hΘ
        (contDiffAt_fst.prodMk contDiffAt_snd.snd)))
  have hf' (a b c : ℂ) : fderiv ℝ f (0, ξ₁, u₁) (a, b, c) =
      Q (fderiv ℝ g ξ₁ b - fderiv ℝ Θ (0, u₁) (a, c)) := by
    have h1 : HasFDerivAt f _ (0, ξ₁, u₁) := Q.hasFDerivAt.comp (0, ξ₁, u₁)
      ((HasFDerivAt.comp (g := g) (0, ξ₁, u₁) (hg.differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_snd.fst)).sub (HasFDerivAt.comp (g := Θ) (0, ξ₁, u₁)
          (hΘ.differentiableAt (by simp)).hasFDerivAt
            (hasFDerivAt_fst.prodMk hasFDerivAt_snd.snd)))
    rw [h1.fderiv]
    rfl
  have hf0 : f (0, ξ₁, u₁) = 0 := by simp [f, h0]
  have hQ0 {m : V} (hm : Q m = 0) : P m = 0 := by
    rw [← hQ, hm]
    simp
  have hi : (fderiv ℝ f (0, ξ₁, u₁) ∘L .inr ℝ ℂ (ℂ × ℂ)).IsInvertible := by
    have h1 : Function.Injective (fderiv ℝ f (0, ξ₁, u₁) ∘L .inr ℝ ℂ (ℂ × ℂ)) := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨b, c⟩ hbc => ?_
      have h2 := key b c
      rw [hQ0 ((hf' 0 b c).symm.trans hbc), norm_zero, mul_zero] at h2
      have h3 : 0 ≤ l * ‖b‖ := by positivity
      have h4 : ‖c‖ = 0 := le_antisymm ((le_add_of_nonneg_left h3).trans h2) (norm_nonneg _)
      have h5 : ‖b‖ = 0 := (mul_eq_zero.1 (le_antisymm ((le_add_of_nonneg_right h4.ge).trans h2)
        h3)).resolve_left hl.ne'
      exact Prod.ext (norm_eq_zero.1 h5) (norm_eq_zero.1 h4)
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f (0, ξ₁, u₁) ∘L .inr ℝ ℂ (ℂ × ℂ)).toLinearMap
      h1).toContinuousLinearEquiv, rfl⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := hf.hasStrictFDerivAt_implicitFunction hn hi
  refine ⟨hf.implicitFunction hn hi, hf.implicitFunction_apply_self hn hi,
    hf.contDiffAt_implicitFunction hn hi, ?_, fun a => ?_⟩
  · filter_upwards [hf.eventually_apply_implicitFunction hn hi] with ξ hξ
    exact hQ0 (hξ.trans hf0)
  · have h2 : HasFDerivAt f (fderiv ℝ f (0, ξ₁, u₁)) (0, hf.implicitFunction hn hi 0) := by
      rw [hf.implicitFunction_apply_self hn hi]
      exact (hf.differentiableAt (by simp)).hasFDerivAt
    have h3 := (HasFDerivAt.comp (g := f) (0 : ℂ) h2
      ((hasFDerivAt_id (0 : ℂ)).prodMk h1.hasFDerivAt)).unique
      ((hasFDerivAt_const (f (0, ξ₁, u₁)) (0 : ℂ)).congr_of_eventuallyEq
        (hf.eventually_apply_implicitFunction hn hi))
    rw [h1.hasFDerivAt.fderiv]
    set q := (-(fderiv ℝ f (0, ξ₁, u₁) ∘L .inr ℝ ℂ (ℂ × ℂ)).inverse ∘L
      (fderiv ℝ f (0, ξ₁, u₁) ∘L .inl ℝ ℂ (ℂ × ℂ))) a with hq
    have h4 : P (fderiv ℝ g ξ₁ q.1 - fderiv ℝ Θ (0, u₁) (a, q.2)) = 0 :=
      hQ0 ((hf' a q.1 q.2).symm.trans (DFunLike.congr_fun h3 a))
    have h5 : fderiv ℝ g ξ₁ (q.1 - a) - fderiv ℝ Θ (0, u₁) (0, q.2) =
        fderiv ℝ g ξ₁ q.1 - fderiv ℝ Θ (0, u₁) (a, q.2) +
          (fderiv ℝ Θ (0, u₁) (a, 0) - fderiv ℝ g ξ₁ a) := by
      have h6 : ((a, q.2) : ℂ × ℂ) = (a, 0) + (0, q.2) := by simp
      rw [h6, map_add, map_sub]
      abel
    have h6 := key (q.1 - a) q.2
    rw [h5, map_add, h4, zero_add] at h6
    have h7 := P.le_of_opNorm_le h.norm_le (fderiv ℝ Θ (0, u₁) (a, 0) - fderiv ℝ g ξ₁ a)
    have h8 := mul_le_mul_of_nonneg_left h7 h.nonneg
    have h9 : 0 ≤ l * ‖q.1 - a‖ := by positivity
    linarith

end IsPlanePair

end FarFloer.Taubes
