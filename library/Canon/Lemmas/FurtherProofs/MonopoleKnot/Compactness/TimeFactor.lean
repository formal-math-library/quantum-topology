/-
Norms of paths of fields under products with functions of the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm

/-!
# Products with functions of the time

The norms of a path of fields on `[0, 1] × Y` bound those of its product with a function of the
time.  If a constant is added to the time component of a connection, the covariant norm changes by
a factor and the norm of the component is a quadratic polynomial.

## Main results

* `FurtherProofs.MonopoleKnot.pathNormNat_smul_le`,
  `FurtherProofs.MonopoleKnot.covariantNormSq_smul_le`: products.
* `FurtherProofs.MonopoleKnot.covariantNormSq_le_add_const`,
  `FurtherProofs.MonopoleKnot.functionNormSq_add_const`: a constant in the time component.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The square of the norm of a combination with small coefficients. -/
private theorem norm_sq_le_of_eq {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {b r B : ℝ} (hb : |b| ≤ B) (hr : |r| ≤ B) {v x y : V} (h : v = b • x + r • y) :
    ‖v‖ ^ 2 ≤ 2 * B ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖v‖ ≤ B * (‖x‖ + ‖y‖) := by
    rw [h, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    exacts [mul_le_mul_of_nonneg_right hb (norm_nonneg _),
      mul_le_mul_of_nonneg_right hr (norm_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [mul_pow, mul_comm 2 (B ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg B)

/-- Integrals are linear. -/
private theorem integral_mul_add_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {g g' : X → ℝ}
    (hg : Integrable g μ) (hg' : Integrable g' μ) (r s : ℝ) :
    ∫ x, r * g x + s * g' x ∂μ = r * ∫ x, g x ∂μ + s * ∫ x, g' x ∂μ := by
  rw [integral_add (hg.const_mul r) (hg'.const_mul s), integral_const_mul, integral_const_mul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c : ℝ → Y → ℝ} {a : ℝ → Y → Fin 3 → ℝ}
  {w : ℝ → MonopoleFloer.Field Y} {β : ℝ → ℝ} {B : ℝ}

/-- The density of the covariant norm bounds the square of the path. -/
theorem sq_le_covariantSq (t : ℝ) (y : Y) :
    ‖(w t).2 y‖ ^ 2 + ∑ i, (w t).1 y i ^ 2 ≤ covariantSq he u c a w t y := by
  simp only [covariantSq, add_assoc]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- The density of the covariant norm of a product with a function of the time. -/
theorem covariantSq_smul_le (hβ : ContDiff ℝ ∞ β) (h0 : ∀ t, |β t| ≤ B) (h1 : ∀ t, |deriv β t| ≤ B)
    (hw : IsSmoothFamily w) (t : ℝ) (y : Y) :
    covariantSq he u c a (fun t => β t • w t) t y ≤ 4 * B ^ 2 * covariantSq he u c a w t y := by
  have hw1 := contDiff_of_isSmoothFamily hw y
  have hw2 := isSmoothField_slice hw t
  have hβ1 := (hβ.differentiable (by simp) t).hasDerivAt
  have h2 : |(0 : ℝ)| ≤ B := by simpa using (abs_nonneg _).trans (h0 0)
  have e1 := norm_sq_le_of_eq (h0 t) h2 (v := (β t • w t).2 y) (x := (w t).2 y) (y := 0) (by simp)
  have e2 (i : Fin 3) := norm_sq_le_of_eq (h0 t) h2 (v := (β t • w t).1 y i) (x := (w t).1 y i)
    (y := 0) (by simp)
  have e3 := norm_sq_le_of_eq (h0 t) (h1 t) (v := deriv (fun s => (β s • w s).2 y) t +
    (c t y / 2) • spinorSMul (direction he u y) Complex.I ((β t • w t).2 y))
    (x := deriv (fun s => (w s).2 y) t + (c t y / 2) • spinorSMul (direction he u y) Complex.I
      ((w t).2 y)) (y := (w t).2 y) (by
      rw [show deriv (fun s => (β s • w s).2 y) t = _ from
        (hβ1.smul (hw1.2.differentiable (by simp) t).hasDerivAt).deriv]
      simp only [Prod.smul_snd, Pi.smul_apply, spinorSMul_smul, smul_add,
        smul_comm (β t) (c t y / 2)]
      abel)
  have e4 (i : Fin 3) := norm_sq_le_of_eq (h0 t) h2 (v := spinorDeriv he u y (a t y)
    ((β t • w t).2 y) (fun j => frameDeriv e j (β t • w t).2 y) i) (x := spinorDeriv he u y (a t y)
      ((w t).2 y) (fun j => frameDeriv e j (w t).2 y) i) (y := 0) (by
      have h (j : Fin 3) : frameDeriv e j (β t • (w t).2) y = β t • frameDeriv e j (w t).2 y :=
        frameDeriv_const_smul j _ (hw2.2.mdifferentiableAt (by simp))
      simp only [spinorDeriv, h, Prod.smul_snd, Pi.smul_apply, smul_sub, smul_add, mul_smul_comm,
        smul_mul_assoc, smul_zero, add_zero, smul_comm (β t)])
  have e5 (i : Fin 3) := norm_sq_le_of_eq (h0 t) (h1 t) (v := deriv (fun s => (β s • w s).1 y i) t)
    (hβ1.smul ((contDiff_pi.1 hw1.1 i).differentiable (by simp) t).hasDerivAt).deriv
  have e6 (i j : Fin 3) := norm_sq_le_of_eq (h0 t) h2
    (v := frameDeriv e j (fun p => (β t • w t).1 p i) y)
    (x := frameDeriv e j (fun p => (w t).1 p i) y) (y := 0) (by
      rw [smul_zero, add_zero]
      exact frameDeriv_const_smul j _
        ((contMDiff_pi_space.1 hw2.1 i).mdifferentiableAt (by simp)))
  have h3 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e1
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e2 i)) e3)
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e4 i))
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e5 i))
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e6 i j)
  have h4 := mul_le_mul_of_nonneg_left
    (sq_le_covariantSq he (u := u) (c := c) (a := a) (w := w) t y) (sq_nonneg B)
  simp only [Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, ← Finset.mul_sum, Finset.sum_add_distrib] at h3
  simp only [covariantSq] at h4 ⊢
  linarith

/-- The density of the covariant norm if a constant is added to the time component. -/
theorem covariantSq_le_add_const (hu0 : ∀ y, u y ≠ 0) (κ t : ℝ) (y : Y) :
    covariantSq he u c a w t y ≤
      (2 + κ ^ 2 / 2) * covariantSq he u (fun t y => c t y + κ) a w t y := by
  have h0 := norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I ((w t).2 y)
  simp only [covariantSq]
  set v := deriv (fun s => (w s).2 y) t
  set x := spinorSMul (direction he u y) Complex.I ((w t).2 y)
  have h1 : ‖v + (c t y / 2) • x‖ ^ 2 ≤
      2 * ‖v + ((c t y + κ) / 2) • x‖ ^ 2 + κ ^ 2 / 2 * ‖(w t).2 y‖ ^ 2 := by
    have h : v + (c t y / 2) • x = (v + ((c t y + κ) / 2) • x) + (-(κ / 2)) • x := by
      module
    rw [h]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans_eq ?_)
    rw [norm_smul, h0, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h2 {A₁ A₂ A₃ A₄ A₅ A₆ V : ℝ} (hV : V ≤ 2 * A₃ + κ ^ 2 / 2 * A₁) (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂)
      (h3 : 0 ≤ A₃) (h4 : 0 ≤ A₄) (h5 : 0 ≤ A₅) (h6 : 0 ≤ A₆) :
      A₁ + A₂ + V + A₄ + A₅ + A₆ ≤ (2 + κ ^ 2 / 2) * (A₁ + A₂ + A₃ + A₄ + A₅ + A₆) := by
    nlinarith [mul_nonneg (sq_nonneg κ) (add_nonneg (add_nonneg h2 h3) (add_nonneg h4
      (add_nonneg h5 h6)))]
  exact h2 h1 (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

section Covariant

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hc : Continuous fun p : ℝ × Y => c p.1 p.2)
  (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
  (hw : IsSmoothFamily w)
include hn hc ha hw

/-- The covariant norm of a product with a function of the time. -/
theorem covariantNormSq_smul_le (hβ : ContDiff ℝ ∞ β) (h0 : ∀ t, |β t| ≤ B)
    (h1 : ∀ t, |deriv β t| ≤ B) : covariantNormSq he u c a (fun t => β t • w t) ≤
      4 * B ^ 2 * covariantNormSq he u c a w := by
  refine (cylinderIntegral_mono he (continuous_covariantSq hn hc ha (isSmoothFamily_smul hw hβ))
    ((continuous_covariantSq hn hc ha hw).const_mul (4 * B ^ 2)) fun p =>
      covariantSq_smul_le he hβ h0 h1 hw p.1 p.2).trans_eq ?_
  simp only [cylinderIntegral, integral_const_mul]
  rfl

/-- The covariant norm if a constant is added to the time component of the connection. -/
theorem covariantNormSq_le_add_const (hu0 : ∀ y, u y ≠ 0) (κ : ℝ) : covariantNormSq he u c a w ≤
    (2 + κ ^ 2 / 2) * covariantNormSq he u (fun t y => c t y + κ) a w := by
  refine (cylinderIntegral_mono he (continuous_covariantSq hn hc ha hw)
    ((continuous_covariantSq hn (c := fun t y => c t y + κ) (hc.add_const κ) ha hw).const_mul
      (2 + κ ^ 2 / 2)) fun p => covariantSq_le_add_const he hu0 κ p.1 p.2).trans_eq ?_
  simp only [cylinderIntegral, integral_const_mul]
  rfl

end Covariant

include he

/-- Integrals over `[0, 1] × Y` are linear. -/
theorem cylinderIntegral_add_mul {G G' : ℝ × Y → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (r s : ℝ) : cylinderIntegral e (fun p => r * G p + s * G' p) =
      r * cylinderIntegral e G + s * cylinderIntegral e G' := by
  have h2 {G : ℝ × Y → ℝ} (hG : Continuous G) :
      IntegrableOn (fun t => ∫ y, G (t, y) ∂frameVolume e) (Icc 0 1) :=
    (continuous_integral_frameVolume he hG).continuousOn.integrableOn_Icc
  have h3 {G : ℝ × Y → ℝ} (hG : Continuous G) (t : ℝ) :
      Integrable (fun y => G (t, y)) (frameVolume e) :=
    integrable_frameVolume he (hG.comp (Continuous.prodMk_right t))
  simp only [cylinderIntegral, integral_mul_add_mul (h3 hG _) (h3 hG' _)]
  exact integral_mul_add_mul (h2 hG) (h2 hG') r s

/-- The norm of a function, if a constant is added. -/
theorem functionNormSq_add_const {c : ℝ → Y → ℝ}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) (κ : ℝ) :
    functionNormSq e (fun t y => c t y + κ) = functionNormSq e c + (2 * κ *
      cylinderIntegral e (fun p => c p.1 p.2) + κ ^ 2 * cylinderIntegral e fun _ => 1) := by
  set G : ℝ × Y → ℝ := fun p => c p.1 p.2 ^ 2 + deriv (fun s => c s p.2) p.1 ^ 2 +
    ∑ j, frameDeriv e j (c p.1) p.2 ^ 2
  have hG : Continuous G := ((hc.continuous.pow 2).add
    ((contMDiff_deriv_family hc).continuous.pow 2)).add (continuous_finsetSum _ fun j _ =>
      (SeibergWitten.contMDiff_frameDeriv_family he j hc).continuous.pow 2)
  have h1 (t : ℝ) (y : Y) (j : Fin 3) :
      frameDeriv e j (fun y => c t y + κ) y = frameDeriv e j (c t) y := by
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c t) := hc.comp (contMDiff_const.prodMk contMDiff_id)
    rw [frameDeriv_fun_add e j (h.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      frameDeriv_fun_const, add_zero]
  have h2 : Continuous fun p : ℝ × Y => 2 * κ * c p.1 p.2 + κ ^ 2 * 1 :=
    (hc.continuous.const_mul _).add continuous_const
  rw [← cylinderIntegral_add_mul he hc.continuous continuous_const, ← one_mul (functionNormSq e c),
    ← one_mul (cylinderIntegral e fun p => 2 * κ * c p.1 p.2 + κ ^ 2 * 1)]
  refine Eq.trans ?_ (cylinderIntegral_add_mul he hG h2 1 1)
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [h1, deriv_add_const, G]
  ring

/-- The norm of the product of a path of fields with a function of the time. -/
theorem pathNormNat_smul_le [T2Space Y] (k : ℕ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {B : ℝ}
    (hB : ∀ j ≤ k, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv j β t| ≤ B)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    pathNormNat e k (fun t => β t • z t) ≤ 6 ^ k * B * pathNormNat e k z := by
  have h0 (k : ℕ) (w : ℝ → MonopoleFloer.Field Y) : 0 ≤ pathNormNat e k w := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le k) 0 (left_mem_Icc.2 zero_le_one))
  induction k generalizing β z with
  | zero =>
    have h1 (t : ℝ) : fieldNorm e 0 (β t • z t) = |β t| * fieldNorm e 0 (z t) := by
      rw [← pathNormNat_const, ← pathNormNat_const]
      exact pathNormNat_smul he 0 (isSmoothFamily_const (isSmoothField_slice hz t)) (β t)
    rw [pow_zero, one_mul]
    refine (sq_le_sq₀ (h0 _ _) (mul_nonneg hB0 (h0 _ _))).1 ?_
    rw [mul_pow, pathNormNat_zero_sq, pathNormNat_zero_sq, ← integral_const_mul]
    refine setIntegral_mono_on
      (continuous_fieldNorm_sq he (isSmoothFamily_smul hz hβ) 0).integrableOn_Icc
      ((continuous_fieldNorm_sq he hz 0).integrableOn_Icc.const_mul _) measurableSet_Icc
      fun t ht => ?_
    have h2 := hB 0 le_rfl t ht
    rw [iteratedDeriv_zero] at h2
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h2 2) (sq_nonneg _)
  | succ k ih =>
    have hd : ContDiff ℝ ∞ (deriv β) := hβ.iterate_deriv 1
    have h1 := ih hβ (fun j hj => hB j (hj.trans k.le_succ)) hz
    have h2 := ih (β := deriv β) (z := z) hd (fun j hj t ht => by
      rw [← iteratedDeriv_succ']
      exact hB (j + 1) (Nat.succ_le_succ hj) t ht) hz
    have hz' := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
    have h3 := ih hβ (fun j hj => hB j (hj.trans k.le_succ)) hz'
    have h4 (i : Fin 3) := ih hβ (fun j hj => hB j (hj.trans k.le_succ))
      (isSmoothFamily_sliceDeriv he hz i)
    have h5 : timeDeriv 1 (fun t => β t • z t) =
        (fun t => deriv β t • z t) + fun t => β t • timeDeriv 1 z t := by
      have hz1 := contDiff_of_isSmoothFamily hz
      have hβ1 (t : ℝ) := (hβ.differentiable (by simp) t).hasDerivAt
      refine funext fun t => Prod.ext (funext fun y => ?_) (funext fun y => ?_)
      · simp only [timeDeriv, iteratedDeriv_one]
        refine ((hβ1 t).smul ((hz1 y).1.differentiable (by simp) t).hasDerivAt).deriv.trans ?_
        exact add_comm _ _
      · simp only [timeDeriv, iteratedDeriv_one]
        refine ((hβ1 t).smul ((hz1 y).2.differentiable (by simp) t).hasDerivAt).deriv.trans ?_
        exact add_comm _ _
    have h6 (i : Fin 3) :
        sliceDeriv e i (fun t => β t • z t) = fun t => β t • sliceDeriv e i z t := by
      have h (t : ℝ) := isSmoothField_slice hz t
      exact funext fun t => Prod.ext
        (funext fun y => frameDeriv_const_smul i _ ((h t).1.mdifferentiableAt (by simp)))
        (funext fun y => frameDeriv_const_smul i _ ((h t).2.mdifferentiableAt (by simp)))
    obtain ⟨a1, a2, a3, -⟩ := pathNormNat_succ_le he hz k
    obtain ⟨-, -, -, b4⟩ := pathNormNat_succ_le he (isSmoothFamily_smul hz hβ) k
    have h7 := pathNormNat_add_le he k (isSmoothFamily_smul hz hd) (isSmoothFamily_smul hz' hβ)
    rw [h5] at b4
    simp only [h6] at b4
    have hc {x : ℝ} (hx : x ≤ pathNormNat e (k + 1) z) :
        6 ^ k * B * x ≤ 6 ^ k * B * pathNormNat e (k + 1) z :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    rw [Fin.sum_univ_three] at b4
    rw [pow_succ']
    linarith [hc a1, hc a2, hc (a3 0), hc (a3 1), hc (a3 2), h4 0, h4 1, h4 2]

end FurtherProofs.MonopoleKnot
