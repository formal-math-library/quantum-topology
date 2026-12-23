/-
Smooth maps of the plane which are homogeneous of degree two.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-!
# Squares of the plane

A smooth map of the plane that carries rays to rays, at the square of the distance, is up to a
constant `|w|²`, the square `w²` or its conjugate.  In a continuous family the type does not change.

## Main result

* `FurtherProofs.ConicalBifolds.exists_eventually_eq_sq`
-/

open scoped ContDiff Topology ComplexConjugate
open Filter Complex

namespace FurtherProofs.ConicalBifolds

/-- A map with continuous second derivatives that is homogeneous of degree two is quadratic. -/
private theorem exists_bilinear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g)
    (h : ∀ r : ℝ, 0 ≤ r → ∀ w, g (r • w) = r ^ 2 • g w) :
    ∃ B : E →L[ℝ] E →L[ℝ] F, ∀ w, g w = B w w := by
  have hd : Differentiable ℝ g := hg.differentiable two_ne_zero
  have h1 : ∀ r : ℝ, 0 < r → ∀ w, fderiv ℝ g (r • w) = r • fderiv ℝ g w := by
    intro r hr w
    have e : r • fderiv ℝ g (r • w) = r • r • fderiv ℝ g w := by
      rw [← fderiv_comp_smul, smul_smul, ← pow_two, ← fderiv_const_smul (hd w)]
      exact congrArg (fun k => fderiv ℝ k w) (funext (h r hr.le))
    exact smul_right_injective _ hr.ne' e
  have h0 : fderiv ℝ g 0 = 0 := by
    have := h1 2 two_pos 0
    rwa [smul_zero, two_smul, left_eq_add] at this
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero 0).hasFDerivAt
  refine ⟨(2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ g) 0, fun w => ?_⟩
  have hw : fderiv ℝ (fderiv ℝ g) 0 w = fderiv ℝ g w := by
    refine tendsto_nhds_unique (hD.lim w (c := fun t : ℝ => t) tendsto_norm_atTop_atTop)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [h0, sub_zero, zero_add, h1 _ (inv_pos.2 ht), smul_inv_smul₀ ht.ne']
  have h2 : fderiv ℝ g w w = (2 : ℝ) • g w := by
    have a : HasDerivAt (fun t : ℝ => g (t • w)) (fderiv ℝ g w w) 1 := by
      have l : HasDerivAt (fun t : ℝ => t • w) w 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
      exact (show HasFDerivAt g (fderiv ℝ g w) ((1 : ℝ) • w) by
        simpa using (hd w).hasFDerivAt).comp_hasDerivAt 1 l
    refine a.unique (HasDerivAt.congr_of_eventuallyEq ?_
      ((eventually_ge_nhds one_pos).mono fun t ht => h t ht w))
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).smul_const (g w)
  rw [smul_apply, smul_apply, hw, h2, inv_smul_smul₀ two_ne_zero]

/-- A smooth map of the plane that carries rays to rays, at the square of the distance, is up to a
constant `|w|²`, `w²` or its conjugate. -/
private theorem eq_sq_or {g : ℂ → ℂ} (hg : ContDiff ℝ 2 g)
    (h : ∀ r : ℝ, 0 ≤ r → ∀ w, g (r • w) = r ^ 2 • g w) (hn : ∀ w, ‖g w‖ = ‖w‖ ^ 2) :
    (∀ w, g w = g 1 * (w * conj w)) ∨ (∀ w, g w = g 1 * w ^ 2) ∨ ∀ w, g w = g 1 * conj w ^ 2 := by
  obtain ⟨B, hB⟩ := exists_bilinear hg h
  have h1 : g 1 * conj (g 1) = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  obtain ⟨c, d, hcd⟩ : ∃ c d : ℂ, ∀ w, g w = g 1 * (w.re ^ 2 + w.re * w.im * c + w.im ^ 2 * d) := by
    refine ⟨conj (g 1) * (B 1 I + B I 1), conj (g 1) * g I, fun w => ?_⟩
    have hw : B w w = B (w.re • 1 + w.im • I) (w.re • 1 + w.im • I) := by
      congr <;> simp
    rw [hB w, hw]
    simp only [map_add, map_smul, add_apply, smul_apply, ← hB]
    simp only [Complex.real_smul]
    linear_combination (-(w.re * w.im * (B 1 I + B I 1) + w.im ^ 2 * g I)) * h1
  have key : ∀ x y : ℝ, (x ^ 2 + x * y * c.re + y ^ 2 * d.re) ^ 2 +
      (x * y * c.im + y ^ 2 * d.im) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 := by
    intro x y
    have e := hn ⟨x, y⟩
    rw [hcd, norm_mul, hn, norm_one, one_pow, one_mul] at e
    have e2 := congrArg (· ^ 2) e
    simp only [← Complex.normSq_eq_norm_sq] at e2
    simp [Complex.normSq_apply, pow_two] at e2
    linarith
  have k1 := key 0 1
  have k2 := key 1 1
  have k3 := key 1 (-1)
  have k4 := key 2 1
  have k5 := key 2 (-1)
  have hc : c.re = 0 := by linarith
  rw [hc] at k1 k2 k3 k4 k5
  have hcd' : c.im * d.im = 0 := by linarith
  have hc2 : c.im ^ 2 + 2 * d.re = 2 := by linarith
  have hd2 : d.re ^ 2 + d.im ^ 2 = 1 := by linarith
  have fin {u : ℂ → ℂ} {x y z : ℝ} (hx : c.im = x) (hy : d.re = y) (hz : d.im = z)
      (hu : ∀ w : ℂ, w.re ^ 2 + w.re * w.im * (⟨0, x⟩ : ℂ) + w.im ^ 2 * (⟨y, z⟩ : ℂ) = u w)
      (w : ℂ) : g w = g 1 * u w := by
    rw [hcd, ← hu, ← hx, ← hy, ← hz, ← hc]
  by_cases e : c.im = 0
  · have hd : d.re = 1 := by rw [e] at hc2; linarith
    have hd' : d.im = 0 := by rw [hd] at hd2; nlinarith
    exact Or.inl (fin e hd hd' fun w => Complex.ext (by simp [pow_two]) (by simp [pow_two]; ring))
  · have hd' : d.im = 0 := (mul_eq_zero.1 hcd').resolve_left e
    have hd : d.re = -1 := by
      refine (mul_self_eq_one_iff.1 (by rw [hd'] at hd2; linarith)).resolve_left fun hd => e ?_
      rw [hd] at hc2
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hc4 : (c.im - 2) * (c.im + 2) = 0 := by rw [hd] at hc2; linarith
    rcases mul_eq_zero.1 hc4 with e | e
    · exact Or.inr (Or.inl (fin (sub_eq_zero.1 e) hd hd' fun w =>
        Complex.ext (by simp [pow_two]; ring) (by simp [pow_two]; ring)))
    · exact Or.inr (Or.inr (fin (eq_neg_of_add_eq_zero_left e) hd hd' fun w =>
        Complex.ext (by simp [pow_two]; ring) (by simp [pow_two]; ring)))

/-- **A family of such maps** consists of squares of one real linear coordinate, up to factors,
unless the map at the given point is `|w|²`. -/
theorem exists_eventually_eq_sq {X : Type*} [TopologicalSpace X] {Q : X → ℂ → ℂ} {x : X}
    (hQ : ∀ w, ContinuousAt (fun y => Q y w) x) (hs : ∀ y, ContDiff ℝ 2 (Q y))
    (h : ∀ y, ∀ r : ℝ, 0 ≤ r → ∀ w, Q y (r • w) = r ^ 2 • Q y w)
    (hn : ∀ y w, ‖Q y w‖ = ‖w‖ ^ 2) : (∀ w, Q x w = Q x 1 * (w * conj w)) ∨
      ∃ κ : ℂ ≃L[ℝ] ℂ, ∀ᶠ y in 𝓝 x, ∀ w, Q y w = Q y 1 * κ w ^ 2 := by
  let τ (y : X) : ℝ := (Q y (1 + I) * conj (Q y 1)).im
  have hτ : ContinuousAt τ x := Complex.continuous_im.continuousAt.comp
    ((hQ (1 + I)).mul (Complex.continuous_conj.continuousAt.comp (hQ 1)))
  have hcase (y : X) : (τ y = 0 ∧ ∀ w, Q y w = Q y 1 * (w * conj w)) ∨
      (τ y = 2 ∧ ∀ w, Q y w = Q y 1 * w ^ 2) ∨ (τ y = -2 ∧ ∀ w, Q y w = Q y 1 * conj w ^ 2) := by
    have h1 : Q y 1 * conj (Q y 1) = 1 := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    refine (eq_sq_or (hs y) (h y) (hn y)).imp (fun e => ⟨?_, e⟩)
      (Or.imp (fun e => ⟨?_, e⟩) fun e => ⟨?_, e⟩) <;>
    · simp only [τ]
      rw [e, mul_right_comm, h1]
      norm_num [pow_two]
  rcases hcase x with ⟨-, h0⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · exact .inl h0
  · refine .inr ⟨.refl ℝ ℂ, ?_⟩
    filter_upwards [hτ.eventually_const_lt (h0.symm ▸ two_pos)] with y hy w
    rcases hcase y with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd hy (by rw [e]; norm_num)
    · exact e w
    · exact absurd hy (by rw [e]; norm_num)
  · refine .inr ⟨conjCLE, ?_⟩
    filter_upwards [hτ.eventually_lt_const (h0.symm ▸ neg_lt_zero.2 two_pos)] with y hy w
    rcases hcase y with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd hy (by rw [e]; norm_num)
    · exact absurd hy (by rw [e]; norm_num)
    · exact e w

end FurtherProofs.ConicalBifolds
