/-
Higher Sobolev bounds for forms in Coulomb gauge with small fourth powers on the four-torus.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.GaugeAction
import Canon.Lemmas.Gauge.Uhlenbeck.TorusEnergy
import Mathlib.Algebra.QuadraticDiscriminant
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Bootstrap

A form `a = gaugeAct u A` on the four-torus with `div a = 0` satisfies `da = u⋆ F u - a ∧ a`.
Differentiating this identity once, twice and three times, the terms of top order carry a factor
`a` whose norm in `L⁴` is small and are absorbed, so that bounds on the covariant derivatives of
`F` and on the norm `L²₁` of `a` give a bound on its norm `L²₄`, and with it bounds on conjugated
tensors.

## Main results

* `Gauge.Uhlenbeck.sum_pdEnergy_le_curl`: derivatives of a form without divergence are controlled
  by those of its exterior derivative.
* `Gauge.Uhlenbeck.exists_sobolev_four_le`: the bootstrap.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

section JetIntegrals

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The energy of the derivatives of one order is at most the integral of the square of their
size. -/
theorem pdEnergy_le_integral_sq_jetSize (k : ℕ) {f : (Fin 4 → ℝ) → W} (hf : SmoothPeriodic f) :
    pdEnergy k f ≤ ∫ x in cube, jetSize k f x ^ 2 := by
  induction k generalizing f with
  | zero => exact le_rfl
  | succ k ih =>
    have hc : ∀ i, Continuous fun x => jetSize k (pd i f) x ^ 2 := fun i =>
      (continuous_jetSize k (hf.pd i)).pow 2
    refine (Finset.sum_le_sum fun i _ => ih (hf.pd i)).trans ?_
    rw [← integral_finsetSum _ fun i _ => integrableOn_cube (hc i)]
    refine setIntegral_mono (integrableOn_cube (continuous_finsetSum _ fun i _ => hc i))
      (integrableOn_cube ((continuous_jetSize (k + 1) hf).pow 2)) fun x => ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => jetSize_nonneg k (pd i f) x

/-- The integral of the square of the size of the derivatives of one order. -/
theorem integral_sq_jetSize_le (k : ℕ) {f : (Fin 4 → ℝ) → W} (hf : SmoothPeriodic f) :
    ∫ x in cube, jetSize k f x ^ 2 ≤ 4 ^ k * pdEnergy k f := by
  induction k generalizing f with
  | zero => exact (by simp [jetSize, pdEnergy, energy] : _ = _).le
  | succ k ih =>
    have hc : ∀ i, Continuous fun x => jetSize k (pd i f) x ^ 2 := fun i =>
      (continuous_jetSize k (hf.pd i)).pow 2
    calc ∫ x in cube, jetSize (k + 1) f x ^ 2
        ≤ ∫ x in cube, 4 * ∑ i, jetSize k (pd i f) x ^ 2 := by
          refine setIntegral_mono (integrableOn_cube ((continuous_jetSize (k + 1) hf).pow 2))
            (integrableOn_cube (continuous_const.mul (continuous_finsetSum _ fun i _ => hc i)))
            fun x => ?_
          simpa [jetSize] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun i : Fin 4 => jetSize k (pd i f) x)
      _ ≤ 4 * ∑ i, 4 ^ k * pdEnergy k (pd i f) := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_cube (hc i)]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih (hf.pd i))
            (by norm_num)
      _ = 4 ^ (k + 1) * pdEnergy (k + 1) f := by
          rw [← Finset.mul_sum, pow_succ, show pdEnergy (k + 1) f = ∑ i, pdEnergy k (pd i f)
            from rfl]
          ring

/-- The fourth power of a sum of four numbers. -/
theorem pow_four_sum_le (g : Fin 4 → ℝ) : (∑ i, g i) ^ 4 ≤ 64 * ∑ i, g i ^ 4 := by
  have h1 : (∑ i, g i) ^ 2 ≤ 4 * ∑ i, g i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := g)
  have h2 : (∑ i, g i ^ 2) ^ 2 ≤ 4 * ∑ i, g i ^ 4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => g i ^ 2)
    simp only [← pow_mul] at h
    simpa using h
  calc (∑ i, g i) ^ 4 = ((∑ i, g i) ^ 2) ^ 2 := by ring
    _ ≤ (4 * ∑ i, g i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ 64 * ∑ i, g i ^ 4 := by rw [mul_pow]; linarith

/-- The integral of the fourth power of the size of the derivatives of one order. -/
theorem integral_pow_four_jetSize_le {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ f : (Fin 4 → ℝ) → W, SmoothPeriodic f → quartic f ≤ C * sobolev 1 f ^ 2) (k : ℕ)
    {f : (Fin 4 → ℝ) → W} (hf : SmoothPeriodic f) :
    ∫ x in cube, jetSize k f x ^ 4 ≤ C * 64 ^ k * (pdEnergy k f + pdEnergy (k + 1) f) ^ 2 := by
  induction k generalizing f with
  | zero =>
    have h : sobolev 1 f = pdEnergy 0 f + pdEnergy 1 f := by
      simp [sobolev, Finset.sum_range_succ]
    simpa [jetSize, quartic, h] using hq f hf
  | succ k ih =>
    have hc : ∀ i, Continuous fun x => jetSize k (pd i f) x ^ 4 := fun i =>
      (continuous_jetSize k (hf.pd i)).pow 4
    calc ∫ x in cube, jetSize (k + 1) f x ^ 4
        ≤ ∫ x in cube, 64 * ∑ i, jetSize k (pd i f) x ^ 4 :=
          setIntegral_mono (integrableOn_cube ((continuous_jetSize (k + 1) hf).pow 4))
            (integrableOn_cube (continuous_const.mul (continuous_finsetSum _ fun i _ => hc i)))
            fun x => pow_four_sum_le fun i => jetSize k (pd i f) x
      _ ≤ 64 * ∑ i, C * 64 ^ k * (pdEnergy k (pd i f) + pdEnergy (k + 1) (pd i f)) ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_cube (hc i)]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih (hf.pd i))
            (by norm_num)
      _ ≤ 64 * (C * 64 ^ k * (∑ i, (pdEnergy k (pd i f) + pdEnergy (k + 1) (pd i f))) ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
              add_nonneg (pdEnergy_nonneg _ _) (pdEnergy_nonneg _ _)) (by positivity))
            (by norm_num)
      _ = _ := by
          rw [Finset.sum_add_distrib, show pdEnergy (k + 1) f = ∑ i, pdEnergy k (pd i f) from rfl,
            show pdEnergy (k + 1 + 1) f = ∑ i, pdEnergy (k + 1) (pd i f) from rfl]
          ring

/-- The Cauchy-Schwarz inequality on the cube. -/
theorem integral_mul_le_sqrt_mul_sqrt {f g : (Fin 4 → ℝ) → ℝ} (hf : Continuous f)
    (hg : Continuous g) {A B : ℝ} (hA : ∫ x in cube, f x ^ 2 ≤ A)
    (hB : ∫ x in cube, g x ^ 2 ≤ B) :
    ∫ x in cube, f x * g x ≤ √A * √B := by
  have key : (∫ x in cube, f x * g x) ^ 2 ≤ (∫ x in cube, f x ^ 2) * ∫ x in cube, g x ^ 2 := by
    have h : ∀ t : ℝ, 0 ≤ (∫ x in cube, f x ^ 2) * (t * t) +
        2 * (∫ x in cube, f x * g x) * t + ∫ x in cube, g x ^ 2 := by
      intro t
      have h0 : 0 ≤ ∫ x in cube, (t * f x + g x) ^ 2 := integral_nonneg fun x => sq_nonneg _
      have he : ∀ x, (t * f x + g x) ^ 2 = t * t * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 :=
        fun x => by ring
      simp only [he] at h0
      rw [integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
        integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
        integral_const_mul, integral_const_mul] at h0
      linarith
    have := discrim_le_zero h
    rw [discrim] at this
    linarith
  have hA0 : 0 ≤ A := (integral_nonneg fun x => sq_nonneg _).trans hA
  have hB0 : 0 ≤ B := (integral_nonneg fun x => sq_nonneg _).trans hB
  rw [← Real.sqrt_mul hA0]
  refine Real.le_sqrt_of_sq_le (key.trans ?_)
  exact mul_le_mul hA hB (integral_nonneg fun x => sq_nonneg _) hA0

end JetIntegrals

/-- **Derivatives of a form without divergence are controlled by those of its exterior
derivative.** -/
theorem sum_pdEnergy_le_curl {C : ℝ}
    (hC : ∀ a : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, SmoothPeriodic (a i)) →
      ∑ i, pdEnergy 1 (a i) ≤
        C * (∑ i, ∑ j, energy (fun x => pd i (a j) x - pd j (a i) x) + energy (div a)))
    (k : ℕ) {a : Fin 4 → (Fin 4 → ℝ) → 𝔹} (ha : ∀ i, SmoothPeriodic (a i))
    (hdiv : ∀ x, div a x = 0) :
    ∑ i, pdEnergy (k + 1) (a i) ≤
      C * ∑ i, ∑ j, pdEnergy k (fun x => pd i (a j) x - pd j (a i) x) := by
  induction k generalizing a with
  | zero =>
    have h0 : energy (div a) = 0 := by simp [energy, hdiv]
    simpa [h0, pdEnergy] using hC a ha
  | succ k ih =>
    have hcomm : ∀ f, SmoothPeriodic f → ∀ (i l : Fin 4), pd l (pd i f) = pd i (pd l f) :=
      fun f (hf : SmoothPeriodic (V := 𝔹) f) i l => funext fun x =>
        pd_pd_comm ((hf.1.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt) i l
    have hd : ∀ l x, div (fun i => pd l (a i)) x = 0 := by
      intro l x
      calc div (fun i => pd l (a i)) x = ∑ i, pd l (pd i (a i)) x :=
            Finset.sum_congr rfl fun i _ => by rw [hcomm _ (ha i) i l]
        _ = pd l (fun y => ∑ i, pd i (a i) y) x :=
            (pd_sum Finset.univ (fun i _ => ((ha i).pd i).differentiable x) l).symm
        _ = 0 := by
            rw [show (fun y => ∑ i, pd i (a i) y) = fun _ => (0 : 𝔹) from funext hdiv]
            simp [pd]
    calc ∑ i, pdEnergy (k + 1 + 1) (a i) = ∑ l, ∑ i, pdEnergy (k + 1) (pd l (a i)) :=
          Finset.sum_comm
      _ ≤ ∑ l, C * ∑ i, ∑ j,
            pdEnergy k (fun x => pd i (pd l (a j)) x - pd j (pd l (a i)) x) :=
          Finset.sum_le_sum fun l _ => ih (fun i => (ha i).pd l) (hd l)
      _ = C * ∑ i, ∑ j, ∑ l, pdEnergy k (pd l fun x => pd i (a j) x - pd j (a i) x) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg (C * ·) (Finset.sum_congr rfl fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          congr 1
          funext x
          rw [pd_fun_sub (((ha j).pd i).differentiable x) (((ha i).pd j).differentiable x),
            hcomm _ (ha j) i l, hcomm _ (ha i) j l]

/-- The exterior derivative of a transformed form is its conjugated curvature minus the
commutator of the form with itself. -/
theorem curl_gaugeAct {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {u : (Fin 4 → ℝ) → 𝔹}
    (hA : ∀ i, SmoothPeriodic (A i)) (hu : SmoothPeriodic u) (huu : ∀ x, u x ∈ unitary 𝔹)
    (i j : Fin 4) :
    (fun x => pd i (gaugeAct u A j) x - pd j (gaugeAct u A i) x) =
      fun x => conjTensor u (curv A i j) x - bracket (gaugeAct u A i) (gaugeAct u A j) x := by
  funext x
  rw [← curv_gaugeAct hA hu huu]
  simp [curv, bracket]

/-- The derivatives of one order of a transformed form without divergence are bounded by the
integral of any bound on those of `u⋆ F u` and of the commutator of the form. -/
theorem sum_pdEnergy_gaugeAct_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ a : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, SmoothPeriodic (a i)) →
      ∑ i, pdEnergy 1 (a i) ≤
        C * (∑ i, ∑ j, energy (fun x => pd i (a j) x - pd j (a i) x) + energy (div a)))
    {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {u : (Fin 4 → ℝ) → 𝔹}
    (hA : ∀ i, SmoothPeriodic (A i)) (hu : SmoothPeriodic u) (huu : ∀ x, u x ∈ unitary 𝔹)
    (hdiv : ∀ x, div (gaugeAct u A) x = 0) (k : ℕ) {g : (Fin 4 → ℝ) → ℝ} (hg : Continuous g)
    (hle : ∀ i j x, (jetSize k (conjTensor u (curv A i j)) x +
      jetSize k (bracket (gaugeAct u A i) (gaugeAct u A j)) x) ^ 2 ≤ g x) :
    ∑ i, pdEnergy (k + 1) (gaugeAct u A i) ≤ C * 16 * ∫ x in cube, g x := by
  have ha : ∀ i, SmoothPeriodic (gaugeAct u A i) := smoothPeriodic_gaugeAct hu hA
  have hone : ∀ i j, pdEnergy k
      (fun x => pd i (gaugeAct u A j) x - pd j (gaugeAct u A i) x) ≤ ∫ x in cube, g x := by
    intro i j
    rw [curl_gaugeAct hA hu huu]
    have hs := (hu.conjTensor (smoothPeriodic_curv hA i j)).sub ((ha i).bracket (ha j))
    refine (pdEnergy_le_integral_sq_jetSize k hs).trans ?_
    refine setIntegral_mono (integrableOn_cube ((continuous_jetSize k hs).pow 2))
      (integrableOn_cube hg) fun x => ?_
    exact (pow_le_pow_left₀ (jetSize_nonneg _ _ _)
      (jetSize_sub_le k (hu.conjTensor (smoothPeriodic_curv hA i j))
        ((ha i).bracket (ha j)) x) 2).trans (hle i j x)
  refine (sum_pdEnergy_le_curl hC k ha hdiv).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    hone i j).trans (le_of_eq ?_)) hC0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The integral of the square of the size of the derivatives of a form. -/
theorem integral_sq_formJetSize_le {a : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    (ha : ∀ i, SmoothPeriodic (a i)) (k : ℕ) :
    ∫ x in cube, formJetSize k a x ^ 2 ≤ 4 ^ (k + 1) * ∑ i, pdEnergy k (a i) := by
  have hc : ∀ i, Continuous fun x => jetSize k (a i) x ^ 2 := fun i =>
    (continuous_jetSize k (ha i)).pow 2
  calc ∫ x in cube, formJetSize k a x ^ 2
      ≤ ∫ x in cube, 4 * ∑ i, jetSize k (a i) x ^ 2 := by
        refine setIntegral_mono (integrableOn_cube ((continuous_finsetSum _ fun i _ =>
          continuous_jetSize k (ha i)).pow 2))
          (integrableOn_cube (continuous_const.mul (continuous_finsetSum _ fun i _ => hc i)))
          fun x => ?_
        simpa [formJetSize] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin 4 => jetSize k (a i) x)
    _ ≤ 4 * ∑ i, 4 ^ k * pdEnergy k (a i) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_cube (hc i)]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => integral_sq_jetSize_le k (ha i)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The integral of the fourth power of the size of the derivatives of a form. -/
theorem integral_pow_four_formJetSize_le {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ f : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic f → quartic f ≤ C * sobolev 1 f ^ 2)
    {a : Fin 4 → (Fin 4 → ℝ) → 𝔹} (ha : ∀ i, SmoothPeriodic (a i)) (k : ℕ) :
    ∫ x in cube, formJetSize k a x ^ 4 ≤
      C * 64 ^ (k + 1) * (∑ i, pdEnergy k (a i) + ∑ i, pdEnergy (k + 1) (a i)) ^ 2 := by
  have hc : ∀ i, Continuous fun x => jetSize k (a i) x ^ 4 := fun i =>
    (continuous_jetSize k (ha i)).pow 4
  calc ∫ x in cube, formJetSize k a x ^ 4
      ≤ ∫ x in cube, 64 * ∑ i, jetSize k (a i) x ^ 4 :=
        setIntegral_mono (integrableOn_cube ((continuous_finsetSum _ fun i _ =>
          continuous_jetSize k (ha i)).pow 4))
          (integrableOn_cube (continuous_const.mul (continuous_finsetSum _ fun i _ => hc i)))
          fun x => pow_four_sum_le fun i => jetSize k (a i) x
    _ ≤ 64 * ∑ i, C * 64 ^ k * (pdEnergy k (a i) + pdEnergy (k + 1) (a i)) ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_cube (hc i)]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => integral_pow_four_jetSize_le hC hq k (ha i)) (by norm_num)
    _ ≤ 64 * (C * 64 ^ k * (∑ i, (pdEnergy k (a i) + pdEnergy (k + 1) (a i))) ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
            add_nonneg (pdEnergy_nonneg _ _) (pdEnergy_nonneg _ _)) (by positivity)) (by norm_num)
    _ = _ := by rw [Finset.sum_add_distrib]; ring

/-- The fourth powers of the size of a form, by the integrals of fourth powers of its
components. -/
theorem integral_pow_four_formJetSize_zero_le {a : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    (ha : ∀ i, SmoothPeriodic (a i)) :
    ∫ x in cube, formJetSize 0 a x ^ 4 ≤ 64 * ∑ i, quartic (a i) := by
  have hc : ∀ i, Continuous fun x => ‖a i x‖ ^ 4 := fun i => (ha i).continuous.norm.pow 4
  calc ∫ x in cube, formJetSize 0 a x ^ 4 ≤ ∫ x in cube, 64 * ∑ i, ‖a i x‖ ^ 4 :=
        setIntegral_mono (integrableOn_cube ((continuous_finsetSum _ fun i _ =>
          continuous_jetSize 0 (ha i)).pow 4))
          (integrableOn_cube (continuous_const.mul (continuous_finsetSum _ fun i _ => hc i)))
          fun x => pow_four_sum_le fun i => ‖a i x‖
    _ = 64 * ∑ i, quartic (a i) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_cube (hc i)]
        rfl

/-- The product of the squares of a small factor and a factor with bounded fourth powers. -/
theorem integral_sq_mul_sq_le {f g : (Fin 4 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {η c P : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hfη : ∫ x in cube, f x ^ 4 ≤ 64 * η)
    (hgP : ∫ x in cube, g x ^ 4 ≤ c * P ^ 2) :
    ∫ x in cube, f x ^ 2 * g x ^ 2 ≤ 8 * √η * √c * P := by
  have h := integral_mul_le_sqrt_mul_sqrt (hf.pow 2) (hg.pow 2) (A := 64 * η) (B := c * P ^ 2)
    (by simpa [← pow_mul] using hfη) (by simpa [← pow_mul] using hgP)
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hc, Real.sqrt_sq hP,
    show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  ring

/-- The sum over the components of a form of the energies of its derivatives of one order. -/
def formEnergy (k : ℕ) (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) : ℝ :=
  ∑ i, pdEnergy k (a i)

/-- The energies of the derivatives of a form are not negative. -/
theorem formEnergy_nonneg (k : ℕ) (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) : 0 ≤ formEnergy k a :=
  Finset.sum_nonneg fun _ _ => pdEnergy_nonneg _ _

/-- The derivatives of one component are bounded by those of the form. -/
theorem pdEnergy_le_formEnergy (k : ℕ) (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i : Fin 4) :
    pdEnergy k (a i) ≤ formEnergy k a :=
  Finset.single_le_sum (f := fun i => pdEnergy k (a i)) (fun _ _ => pdEnergy_nonneg _ _)
    (Finset.mem_univ i)

/-- The norms `L²₄` of the components, by the energies of the single orders. -/
theorem sum_sobolev_four (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) :
    ∑ i, sobolev 4 (a i) = formEnergy 0 a + formEnergy 1 a + formEnergy 2 a + formEnergy 3 a +
      formEnergy 4 a := by
  simp [sobolev, formEnergy, Finset.sum_range_succ, Finset.sum_add_distrib]

/-- The size of a form is continuous. -/
theorem continuous_formJetSize (k : ℕ) {a : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    (ha : ∀ i, SmoothPeriodic (a i)) : Continuous (formJetSize k a) :=
  continuous_finsetSum _ fun i _ => continuous_jetSize k (ha i)

/-- The commutator of two components, by the sizes of the form. -/
theorem jetSize_mul_le_formJetSize (k l : ℕ) (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i j : Fin 4)
    (x : Fin 4 → ℝ) :
    jetSize k (a i) x * jetSize l (a j) x ≤ formJetSize k a x * formJetSize l a x :=
  mul_le_mul (jetSize_le_formJetSize k a i x) (jetSize_le_formJetSize l a j x)
    (jetSize_nonneg _ _ _) (formJetSize_nonneg k a x)

section Orders

variable {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {u : (Fin 4 → ℝ) → 𝔹} {Cd Cq N η : ℝ}
  (hA : ∀ i, SmoothPeriodic (A i)) (hu : SmoothPeriodic u) (huu : ∀ x, u x ∈ unitary 𝔹)
  (hdiv : ∀ x, div (gaugeAct u A) x = 0) (hCd0 : 0 ≤ Cd)
  (hCd : ∀ a : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, SmoothPeriodic (a i)) →
    ∑ i, pdEnergy 1 (a i) ≤
      Cd * (∑ i, ∑ j, energy (fun x => pd i (a j) x - pd j (a i) x) + energy (div a)))
  (hCq0 : 0 ≤ Cq)
  (hCq : ∀ f : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic f → quartic f ≤ Cq * sobolev 1 f ^ 2)

include hA hu huu hdiv hCd0 hCd hCq0 hCq

/-- The energy of the second derivatives, with the top order multiplied by a small factor. -/
theorem formEnergy_two_le (hη : ∑ i, quartic (gaugeAct u A i) ≤ η)
    (hj : ∀ i j x, jetSize 1 (conjTensor u (curv A i j)) x ≤
      N * (1 + formJetSize 0 (gaugeAct u A) x)) :
    formEnergy 2 (gaugeAct u A) ≤ Cd * 16 *
      (4 * N ^ 2 * (1 + 4 * formEnergy 0 (gaugeAct u A)) + 32 * (8 * √η * √(Cq * 64 ^ 2) *
        (formEnergy 1 (gaugeAct u A) + formEnergy 2 (gaugeAct u A)))) := by
  set a := gaugeAct u A
  have ha : ∀ i, SmoothPeriodic (a i) := smoothPeriodic_gaugeAct hu hA
  have h0 := continuous_formJetSize 0 ha
  have h1 := continuous_formJetSize 1 ha
  refine (sum_pdEnergy_gaugeAct_le hCd0 hCd hA hu huu hdiv 1
    (g := fun x => 4 * N ^ 2 * (1 + formJetSize 0 a x ^ 2) +
      32 * (formJetSize 0 a x ^ 2 * formJetSize 1 a x ^ 2)) (by fun_prop) fun i j x => ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have h2 : jetSize 1 (bracket (a i) (a j)) x ≤
        4 * (formJetSize 0 a x * formJetSize 1 a x) := by
      refine (jetSize_one_bracket_le (ha i) (ha j) x).trans ?_
      linarith [jetSize_mul_le_formJetSize 1 0 a i j x, jetSize_mul_le_formJetSize 0 1 a i j x,
        mul_comm (formJetSize 0 a x) (formJetSize 1 a x)]
    calc (_ + _) ^ 2 ≤ (N * (1 + formJetSize 0 a x) +
          4 * (formJetSize 0 a x * formJetSize 1 a x)) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (jetSize_nonneg _ _ _) (jetSize_nonneg _ _ _))
            (add_le_add (hj i j x) h2) 2
      _ ≤ 2 * ((N * (1 + formJetSize 0 a x)) ^ 2 +
          (4 * (formJetSize 0 a x * formJetSize 1 a x)) ^ 2) := add_sq_le
      _ ≤ _ := by nlinarith [sq_nonneg (N * (1 - formJetSize 0 a x))]
  · rw [integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      integral_const_mul, integral_const_mul,
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      setIntegral_const, volume_real_cube, one_smul]
    gcongr
    · exact integral_sq_formJetSize_le ha 0 |>.trans (by simp [formEnergy])
    · exact integral_sq_mul_sq_le h0 h1 (by positivity)
        (add_nonneg (formEnergy_nonneg _ _) (formEnergy_nonneg _ _))
        ((integral_pow_four_formJetSize_zero_le ha).trans (by linarith))
        (integral_pow_four_formJetSize_le hCq0 hCq ha 1)

/-- The energy of the third derivatives, with the top order multiplied by a small factor. -/
theorem formEnergy_three_le (hη : ∑ i, quartic (gaugeAct u A i) ≤ η)
    (hj : ∀ i j x, jetSize 2 (conjTensor u (curv A i j)) x ≤
      N * (1 + formJetSize 0 (gaugeAct u A) x ^ 2 + formJetSize 1 (gaugeAct u A) x)) :
    formEnergy 3 (gaugeAct u A) ≤ Cd * 16 *
      (6 * N ^ 2 * (1 + 64 * η + 16 * formEnergy 1 (gaugeAct u A)) +
        64 * (8 * √η * √(Cq * 64 ^ 3) *
            (formEnergy 2 (gaugeAct u A) + formEnergy 3 (gaugeAct u A)) +
          Cq * 64 ^ 2 * (formEnergy 1 (gaugeAct u A) + formEnergy 2 (gaugeAct u A)) ^ 2)) := by
  set a := gaugeAct u A
  have ha : ∀ i, SmoothPeriodic (a i) := smoothPeriodic_gaugeAct hu hA
  have h0 := continuous_formJetSize 0 ha
  have h1 := continuous_formJetSize 1 ha
  have h2 := continuous_formJetSize 2 ha
  have hη' := (integral_pow_four_formJetSize_zero_le ha).trans
    (mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 64))
  refine (sum_pdEnergy_gaugeAct_le hCd0 hCd hA hu huu hdiv 2
    (g := fun x => 6 * N ^ 2 * (1 + formJetSize 0 a x ^ 4 + formJetSize 1 a x ^ 2) +
      64 * (formJetSize 0 a x ^ 2 * formJetSize 2 a x ^ 2 + formJetSize 1 a x ^ 4))
      (by fun_prop) fun i j x => ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have hb : jetSize 2 (bracket (a i) (a j)) x ≤
        4 * (formJetSize 0 a x * formJetSize 2 a x) + 4 * formJetSize 1 a x ^ 2 := by
      refine (jetSize_two_bracket_le (ha i) (ha j) x).trans ?_
      linarith [jetSize_mul_le_formJetSize 2 0 a i j x, jetSize_mul_le_formJetSize 0 2 a i j x,
        jetSize_mul_le_formJetSize 1 1 a i j x, sq (formJetSize 1 a x),
        mul_comm (formJetSize 0 a x) (formJetSize 2 a x)]
    calc (_ + _) ^ 2 ≤ (N * (1 + formJetSize 0 a x ^ 2 + formJetSize 1 a x) +
          (4 * (formJetSize 0 a x * formJetSize 2 a x) + 4 * formJetSize 1 a x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (jetSize_nonneg _ _ _) (jetSize_nonneg _ _ _))
            (add_le_add (hj i j x) hb) 2
      _ ≤ 2 * ((N * (1 + formJetSize 0 a x ^ 2 + formJetSize 1 a x)) ^ 2 +
          (4 * (formJetSize 0 a x * formJetSize 2 a x) + 4 * formJetSize 1 a x ^ 2) ^ 2) :=
          add_sq_le
      _ ≤ _ := by
          nlinarith [sq_nonneg (N * (1 - formJetSize 0 a x ^ 2)),
            sq_nonneg (N * (1 - formJetSize 1 a x)),
            sq_nonneg (N * (formJetSize 0 a x ^ 2 - formJetSize 1 a x)),
            sq_nonneg (formJetSize 0 a x * formJetSize 2 a x - formJetSize 1 a x ^ 2)]
  · rw [integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      integral_const_mul, integral_const_mul,
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      setIntegral_const, volume_real_cube, one_smul,
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop))]
    gcongr
    · exact integral_sq_formJetSize_le ha 1 |>.trans (by norm_num [formEnergy])
    · exact integral_sq_mul_sq_le h0 h2 (by positivity)
        (add_nonneg (formEnergy_nonneg _ _) (formEnergy_nonneg _ _)) hη'
        (integral_pow_four_formJetSize_le hCq0 hCq ha 2)
    · exact integral_pow_four_formJetSize_le hCq0 hCq ha 1

/-- The energy of the fourth derivatives of a bounded form. -/
theorem formEnergy_four_le {S : ℝ} (hS : ∀ x, formJetSize 0 (gaugeAct u A) x ≤ S)
    (hj : ∀ i j x, jetSize 3 (conjTensor u (curv A i j)) x ≤
      N * (1 + S ^ 3) + N * (1 + S) * formJetSize 1 (gaugeAct u A) x +
        N * formJetSize 2 (gaugeAct u A) x) :
    formEnergy 4 (gaugeAct u A) ≤ Cd * 16 *
      (5 * (N ^ 2 * (1 + S ^ 3) ^ 2 + (N * (1 + S)) ^ 2 * (16 * formEnergy 1 (gaugeAct u A)) +
        N ^ 2 * (64 * formEnergy 2 (gaugeAct u A)) +
        16 * S ^ 2 * (256 * formEnergy 3 (gaugeAct u A)) +
        72 * (Cq * 64 ^ 3 * (formEnergy 2 (gaugeAct u A) + formEnergy 3 (gaugeAct u A)) ^ 2 +
          Cq * 64 ^ 2 * (formEnergy 1 (gaugeAct u A) + formEnergy 2 (gaugeAct u A)) ^ 2))) := by
  set a := gaugeAct u A
  have ha : ∀ i, SmoothPeriodic (a i) := smoothPeriodic_gaugeAct hu hA
  have h1 := continuous_formJetSize 1 ha
  have h2 := continuous_formJetSize 2 ha
  have h3 := continuous_formJetSize 3 ha
  refine (sum_pdEnergy_gaugeAct_le hCd0 hCd hA hu huu hdiv 3
    (g := fun x => 5 * (N ^ 2 * (1 + S ^ 3) ^ 2 + (N * (1 + S)) ^ 2 * formJetSize 1 a x ^ 2 +
      N ^ 2 * formJetSize 2 a x ^ 2 + 16 * S ^ 2 * formJetSize 3 a x ^ 2 +
      72 * (formJetSize 2 a x ^ 4 + formJetSize 1 a x ^ 4))) (by fun_prop)
      fun i j x => ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have hb : jetSize 3 (bracket (a i) (a j)) x ≤
        4 * S * formJetSize 3 a x + 12 * (formJetSize 2 a x * formJetSize 1 a x) := by
      refine (jetSize_three_bracket_le (ha i) (ha j) x).trans ?_
      have hn := formJetSize_nonneg 3 a x
      linarith [jetSize_mul_le_formJetSize 3 0 a i j x, jetSize_mul_le_formJetSize 0 3 a i j x,
        jetSize_mul_le_formJetSize 2 1 a i j x, jetSize_mul_le_formJetSize 1 2 a i j x,
        mul_comm (formJetSize 1 a x) (formJetSize 2 a x),
        mul_comm (formJetSize 0 a x) (formJetSize 3 a x),
        mul_le_mul_of_nonneg_right (hS x) hn]
    calc (_ + _) ^ 2 ≤ (N * (1 + S ^ 3) + N * (1 + S) * formJetSize 1 a x +
          N * formJetSize 2 a x +
          (4 * S * formJetSize 3 a x + 12 * (formJetSize 2 a x * formJetSize 1 a x))) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (jetSize_nonneg _ _ _) (jetSize_nonneg _ _ _))
            (add_le_add (hj i j x) hb) 2
      _ ≤ 5 * ((N * (1 + S ^ 3)) ^ 2 + (N * (1 + S) * formJetSize 1 a x) ^ 2 +
            (N * formJetSize 2 a x) ^ 2 + (4 * S * formJetSize 3 a x) ^ 2 +
            (12 * (formJetSize 2 a x * formJetSize 1 a x)) ^ 2) := by
          have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ![N * (1 + S ^ 3),
            N * (1 + S) * formJetSize 1 a x, N * formJetSize 2 a x, 4 * S * formJetSize 3 a x,
            12 * (formJetSize 2 a x * formJetSize 1 a x)])
          simp [Fin.sum_univ_five] at h
          linarith
      _ ≤ _ := by nlinarith [sq_nonneg (formJetSize 2 a x ^ 2 - formJetSize 1 a x ^ 2)]
  · rw [integral_const_mul,
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
      setIntegral_const, volume_real_cube, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop))]
    gcongr
    · exact integral_sq_formJetSize_le ha 1 |>.trans (by norm_num [formEnergy])
    · exact integral_sq_formJetSize_le ha 2 |>.trans (by norm_num [formEnergy])
    · exact integral_sq_formJetSize_le ha 3 |>.trans (by norm_num [formEnergy])
    · exact integral_pow_four_formJetSize_le hCq0 hCq ha 2
    · exact integral_pow_four_formJetSize_le hCq0 hCq ha 1

end Orders

/-- Bounds on the sizes of order zero and one, affine in those of order two and three, bound the
norm `L²₄` of a periodic smooth map. -/
theorem sobolev_four_le_of_jetSize_le {a : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    (ha : ∀ i, SmoothPeriodic (a i)) {f : (Fin 4 → ℝ) → 𝔹} (hf : SmoothPeriodic f) {c e₀ e₁ : ℝ}
    (hle : ∀ k ∈ Finset.range 5, ∀ x,
      jetSize k f x ≤ c * (e₀ + e₁ * formJetSize 2 a x + e₁ * formJetSize 3 a x)) :
    sobolev 4 f ≤
      5 * (c ^ 2 * (3 * (e₀ ^ 2 + e₁ ^ 2 * (64 * formEnergy 2 a + 256 * formEnergy 3 a)))) := by
  set g : (Fin 4 → ℝ) → ℝ := fun x => e₀ + e₁ * formJetSize 2 a x + e₁ * formJetSize 3 a x
  have h2 := continuous_formJetSize 2 ha
  have h3 := continuous_formJetSize 3 ha
  have hgc : Continuous g := by fun_prop
  have hint : ∫ x in cube, g x ^ 2 ≤
      3 * (e₀ ^ 2 + e₁ ^ 2 * (64 * formEnergy 2 a + 256 * formEnergy 3 a)) := by
    calc ∫ x in cube, g x ^ 2 ≤ ∫ x in cube,
          3 * (e₀ ^ 2 + e₁ ^ 2 * (formJetSize 2 a x ^ 2 + formJetSize 3 a x ^ 2)) :=
          setIntegral_mono (integrableOn_cube (hgc.pow 2)) (integrableOn_cube (by fun_prop))
            fun x => by
              show (e₀ + e₁ * formJetSize 2 a x + e₁ * formJetSize 3 a x) ^ 2 ≤ _
              nlinarith [sq_nonneg (e₀ - e₁ * formJetSize 2 a x),
                sq_nonneg (e₀ - e₁ * formJetSize 3 a x),
                sq_nonneg (e₁ * formJetSize 2 a x - e₁ * formJetSize 3 a x)]
      _ ≤ _ := by
          rw [integral_const_mul,
            integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop)),
            setIntegral_const, volume_real_cube, one_smul, integral_const_mul,
            integral_add (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop))]
          gcongr
          · exact integral_sq_formJetSize_le ha 2 |>.trans (by norm_num [formEnergy])
          · exact integral_sq_formJetSize_le ha 3 |>.trans (by norm_num [formEnergy])
  calc sobolev 4 f ≤ ∑ _k ∈ Finset.range 5, ∫ x in cube, (c * g x) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => (pdEnergy_le_integral_sq_jetSize k hf).trans ?_
        exact setIntegral_mono (integrableOn_cube ((continuous_jetSize k hf).pow 2))
          (integrableOn_cube ((continuous_const.mul hgc).pow 2))
          fun x => pow_le_pow_left₀ (jetSize_nonneg _ _ _) (hle k hk x) 2
    _ = 5 * (c ^ 2 * ∫ x in cube, g x ^ 2) := by
        simp only [mul_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_const_mul]
        norm_num
    _ ≤ _ := by gcongr

/-- Absorption of a small multiple of the quantity to be bounded. -/
theorem le_of_le_add_small_mul {p q w v : ℝ} (hv0 : 0 ≤ p) (hv : v ≤ 1 / 2) (hq : 0 ≤ q)
    (h : p ≤ w + v * (q + p)) : p ≤ 2 * w + q := by
  nlinarith [mul_le_mul_of_nonneg_right hv (add_nonneg hq hv0)]

/-- A form with bounded energies up to order three is bounded. -/
theorem formJetSize_zero_le {Cs B : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ f : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic f → ∀ x, ‖f x‖ ^ 2 ≤ Cs * sobolev 3 f)
    {a : Fin 4 → (Fin 4 → ℝ) → 𝔹} (ha : ∀ i, SmoothPeriodic (a i))
    (hB : formEnergy 0 a + formEnergy 1 a + formEnergy 2 a + formEnergy 3 a ≤ B)
    (x : Fin 4 → ℝ) : formJetSize 0 a x ≤ 4 * √(Cs * B) := by
  refine (Finset.sum_le_sum fun i _ => (?_ : jetSize 0 (a i) x ≤ √(Cs * B))).trans
    (le_of_eq (by simp))
  refine Real.le_sqrt_of_sq_le ((hCs _ (ha i) x).trans (mul_le_mul_of_nonneg_left ?_ hCs0))
  simp only [sobolev, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [pdEnergy_le_formEnergy 0 a i, pdEnergy_le_formEnergy 1 a i,
    pdEnergy_le_formEnergy 2 a i, pdEnergy_le_formEnergy 3 a i]

/-- A form with bounded energies up to order four has bounded first derivatives. -/
theorem formJetSize_one_le {Cs B : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ f : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic f → ∀ x, ‖f x‖ ^ 2 ≤ Cs * sobolev 3 f)
    {a : Fin 4 → (Fin 4 → ℝ) → 𝔹} (ha : ∀ i, SmoothPeriodic (a i))
    (hB : formEnergy 1 a + formEnergy 2 a + formEnergy 3 a + formEnergy 4 a ≤ B)
    (x : Fin 4 → ℝ) : formJetSize 1 a x ≤ 16 * √(Cs * B) := by
  refine (Finset.sum_le_sum fun i _ => (?_ : jetSize 1 (a i) x ≤ 4 * √(Cs * B))).trans
    (le_of_eq (by simp; ring))
  refine (Finset.sum_le_sum fun l _ => (?_ : jetSize 0 (pd l (a i)) x ≤ √(Cs * B))).trans
    (le_of_eq (by simp))
  refine Real.le_sqrt_of_sq_le ((hCs _ ((ha i).pd l) x).trans (mul_le_mul_of_nonneg_left ?_ hCs0))
  have hle : ∀ k, pdEnergy k (pd l (a i)) ≤ formEnergy (k + 1) a := fun k =>
    le_trans (Finset.single_le_sum (f := fun m => pdEnergy k (pd m (a i)))
        (fun _ _ => pdEnergy_nonneg _ _) (Finset.mem_univ l))
      (pdEnergy_le_formEnergy (k + 1) a i)
  simp only [sobolev, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [hle 0, hle 1, hle 2, hle 3]

/-- The pointwise bounds of a conjugated tensor with bounded form and first derivatives, affine in
the second and third derivatives. -/
theorem jetSize_conjTensor_le_affine {C₀ K S S₁ : ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {u X : (Fin 4 → ℝ) → 𝔹} {x : Fin 4 → ℝ}
    (hS : formJetSize 0 (gaugeAct u A) x ≤ S) (hS₁ : formJetSize 1 (gaugeAct u A) x ≤ S₁)
    (h0 : jetSize 0 (conjTensor u X) x ≤ K)
    (h1 : jetSize 1 (conjTensor u X) x ≤ C₀ * K * (1 + formJetSize 0 (gaugeAct u A) x))
    (h2 : jetSize 2 (conjTensor u X) x ≤ C₀ * K *
      (1 + formJetSize 0 (gaugeAct u A) x ^ 2 + formJetSize 1 (gaugeAct u A) x))
    (h3 : jetSize 3 (conjTensor u X) x ≤ C₀ * K *
      (1 + formJetSize 0 (gaugeAct u A) x ^ 3 +
        (1 + formJetSize 0 (gaugeAct u A) x) * formJetSize 1 (gaugeAct u A) x +
        formJetSize 2 (gaugeAct u A) x))
    (h4 : jetSize 4 (conjTensor u X) x ≤ C₀ * K *
      (1 + formJetSize 0 (gaugeAct u A) x ^ 4 +
        (1 + formJetSize 0 (gaugeAct u A) x ^ 2) * formJetSize 1 (gaugeAct u A) x +
        formJetSize 1 (gaugeAct u A) x ^ 2 +
        (1 + formJetSize 0 (gaugeAct u A) x) * formJetSize 2 (gaugeAct u A) x +
        formJetSize 3 (gaugeAct u A) x)) :
    ∀ k ∈ Finset.range 5, jetSize k (conjTensor u X) x ≤ (C₀ + 1) * K *
      (3 + S + S ^ 2 + S ^ 3 + S ^ 4 + (2 + S + S ^ 2) * S₁ + S₁ ^ 2 +
        (1 + S) * formJetSize 2 (gaugeAct u A) x + (1 + S) * formJetSize 3 (gaugeAct u A) x) := by
  set s0 := formJetSize 0 (gaugeAct u A) x
  set s1 := formJetSize 1 (gaugeAct u A) x
  set s2 := formJetSize 2 (gaugeAct u A) x
  set s3 := formJetSize 3 (gaugeAct u A) x
  have a0 : 0 ≤ s0 := formJetSize_nonneg _ _ _
  have a1 : 0 ≤ s1 := formJetSize_nonneg _ _ _
  have a2 : 0 ≤ s2 := formJetSize_nonneg _ _ _
  have a3 : 0 ≤ s3 := formJetSize_nonneg _ _ _
  have hS0 : 0 ≤ S := a0.trans hS
  have hS₁0 : 0 ≤ S₁ := a1.trans hS₁
  have p2 := pow_le_pow_left₀ a0 hS 2
  have p3 := pow_le_pow_left₀ a0 hS 3
  have p4 := pow_le_pow_left₀ a0 hS 4
  have m1 : s0 * s1 ≤ S * S₁ := mul_le_mul hS hS₁ a1 hS0
  have m2 : s0 ^ 2 * s1 ≤ S ^ 2 * S₁ := mul_le_mul p2 hS₁ a1 (sq_nonneg S)
  have m3 : s1 ^ 2 ≤ S₁ ^ 2 := pow_le_pow_left₀ a1 hS₁ 2
  have m4 : s0 * s2 ≤ S * s2 := mul_le_mul_of_nonneg_right hS a2
  have q1 : 0 ≤ S * S₁ := mul_nonneg hS0 hS₁0
  have q2 : 0 ≤ S ^ 2 * S₁ := mul_nonneg (sq_nonneg S) hS₁0
  have q3 : 0 ≤ S * s2 := mul_nonneg hS0 a2
  have q4 : 0 ≤ S * s3 := mul_nonneg hS0 a3
  have r2 := pow_nonneg hS0 2
  have r3 := pow_nonneg hS0 3
  have r4 := pow_nonneg hS0 4
  have r5 := sq_nonneg S₁
  set e := 3 + S + S ^ 2 + S ^ 3 + S ^ 4 + (2 + S + S ^ 2) * S₁ + S₁ ^ 2 + (1 + S) * s2 +
    (1 + S) * s3 with he
  have he1 : 1 ≤ e := by rw [he]; linarith
  have key : ∀ c, c ≤ e → C₀ * K * c ≤ (C₀ + 1) * K * e := fun c hc => by
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hC₀ hK),
      mul_nonneg hK (zero_le_one.trans he1)]
  have hK1 := mul_le_mul_of_nonneg_left he1 hK
  have hK2 := mul_nonneg (mul_nonneg hC₀ hK) (zero_le_one.trans he1)
  intro k hk
  rw [Finset.mem_range] at hk
  interval_cases k
  · exact h0.trans (by linarith)
  · exact h1.trans (key _ (by rw [he]; linarith))
  · exact h2.trans (key _ (by rw [he]; linarith))
  · exact h3.trans (key _ (by rw [he]; linarith))
  · exact h4.trans (key _ (by rw [he]; linarith))

variable [FiniteDimensional ℂ 𝔹]

/-- **The bootstrap.**  A form in Coulomb gauge with small fourth powers is bounded in `L²₄` in
terms of its norm `L²₁` and the covariant derivatives of the curvature, and so are conjugated
tensors in terms of their covariant derivatives. -/
theorem exists_sobolev_four_le :
    ∃ η : ℝ, 0 < η ∧ ∀ M : ℝ, ∃ Φ : ℝ, ∀ (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (u : (Fin 4 → ℝ) → 𝔹),
      (∀ i, SmoothPeriodic (A i)) → SmoothPeriodic u → (∀ x, u x ∈ unitary 𝔹) →
      (∀ x, div (gaugeAct u A) x = 0) → ∑ i, quartic (gaugeAct u A i) ≤ η →
      ∑ i, sobolev 1 (gaugeAct u A i) ≤ M → (∀ i j, CovBound A 3 (curv A i j) M) →
      ∑ i, sobolev 4 (gaugeAct u A i) ≤ Φ ∧
      ∀ X K, SmoothPeriodic X → CovBound A 4 X K →
        sobolev 4 (fun x => star (u x) * X x * u x) ≤ Φ * K ^ 2 := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_pdEnergy_le_curl_div (𝔹 := 𝔹)
  have : FiniteDimensional ℝ 𝔹 := Module.Finite.trans ℂ 𝔹
  obtain ⟨Cq, hCq0, hCq⟩ := exists_quartic_le 𝔹
  obtain ⟨Cs, hCs0, hCs⟩ := exists_sq_norm_le_sobolev (𝔹 := 𝔹)
  obtain ⟨C₀, hC₀0, hjet⟩ := exists_jetSize_conjTensor_le (𝔹 := 𝔹)
  set r₁ := √(Cq * 64 ^ 2) with hr₁
  set r₂ := √(Cq * 64 ^ 3) with hr₂
  set L := Cd * 16 * 64 * 8 * (r₁ + r₂) + 1 with hL
  have hr₁0 : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂0 : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact le_add_of_nonneg_left (by positivity)
  set η := (1 / (2 * L)) ^ 2
  have hsqη : √η = 1 / (2 * L) := Real.sqrt_sq (by positivity)
  refine ⟨η, by positivity, fun M => ?_⟩
  set N := C₀ * M
  set B₂ := 2 * (Cd * 16 * (4 * N ^ 2 * (1 + 4 * M))) + M with hB₂
  set B₃ := 2 * (Cd * 16 * (6 * N ^ 2 * (1 + 64 * η + 16 * M) +
    64 * (Cq * 64 ^ 2 * (M + B₂) ^ 2))) + B₂ with hB₃
  set S := 4 * √(Cs * (M + B₂ + B₃)) with hS
  set B₄ := Cd * 16 * (5 * (N ^ 2 * (1 + S ^ 3) ^ 2 + (N * (1 + S)) ^ 2 * (16 * M) +
    N ^ 2 * (64 * B₂) + 16 * S ^ 2 * (256 * B₃) +
    72 * (Cq * 64 ^ 3 * (B₂ + B₃) ^ 2 + Cq * 64 ^ 2 * (M + B₂) ^ 2))) with hB₄
  set S₁ := 16 * √(Cs * (M + B₂ + B₃ + B₄))
  set e₀ := 3 + S + S ^ 2 + S ^ 3 + S ^ 4 + (2 + S + S ^ 2) * S₁ + S₁ ^ 2
  refine ⟨max (M + B₂ + B₃ + B₄)
    (5 * ((C₀ + 1) ^ 2 * (3 * (e₀ ^ 2 + (1 + S) ^ 2 * (64 * B₂ + 256 * B₃))))),
    fun A u hA hu huu hdiv hη4 hM1 hF => ?_⟩
  have ha : ∀ i, SmoothPeriodic (gaugeAct u A i) := smoothPeriodic_gaugeAct hu hA
  have hF' := fun i j x => hjet A u hA hu huu (curv A i j) M x (smoothPeriodic_curv hA i j)
  have hp : ∀ k, 0 ≤ formEnergy k (gaugeAct u A) := fun k => formEnergy_nonneg k _
  have hp01 : formEnergy 0 (gaugeAct u A) + formEnergy 1 (gaugeAct u A) ≤ M := by
    refine le_trans (le_of_eq ?_) hM1
    simp [formEnergy, sobolev, Finset.sum_range_succ, Finset.sum_add_distrib]
  have hk : ∀ r : ℝ, r ≤ r₁ + r₂ → ∀ c : ℝ, 0 ≤ c → c ≤ 64 → 0 ≤ r →
      Cd * 16 * (c * (8 * √η * r)) ≤ 1 / 2 := by
    intro r hr c hc0 hc hr0
    rw [hsqη]
    calc Cd * 16 * (c * (8 * (1 / (2 * L)) * r))
        ≤ Cd * 16 * (64 * (8 * (1 / (2 * L)) * (r₁ + r₂))) := by gcongr
      _ = (L - 1) / (2 * L) := by rw [hL]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hp2 : formEnergy 2 (gaugeAct u A) ≤ B₂ := by
    have h := formEnergy_two_le hA hu huu hdiv hCd0.le hCd hCq0.le hCq hη4
      (fun i j x => (hF' i j x).2.1 (hF i j).of_succ.of_succ)
    have h' := le_of_le_add_small_mul (hp 2)
      (hk r₁ (le_add_of_nonneg_right hr₂0) 32 (by norm_num) (by norm_num) hr₁0) (hp 1)
      (w := Cd * 16 * (4 * N ^ 2 * (1 + 4 * formEnergy 0 (gaugeAct u A))))
      (h.trans (le_of_eq (by ring)))
    refine h'.trans ?_
    rw [hB₂]
    gcongr <;> linarith [hp 0, hp 1]
  have hp3 : formEnergy 3 (gaugeAct u A) ≤ B₃ := by
    have h := formEnergy_three_le hA hu huu hdiv hCd0.le hCd hCq0.le hCq hη4
      (fun i j x => (hF' i j x).2.2.1 (hF i j).of_succ)
    have h' := le_of_le_add_small_mul (hp 3)
      (hk r₂ (le_add_of_nonneg_left hr₁0) 64 (by norm_num) le_rfl hr₂0) (hp 2)
      (w := Cd * 16 * (6 * N ^ 2 * (1 + 64 * η + 16 * formEnergy 1 (gaugeAct u A)) +
        64 * (Cq * 64 ^ 2 * (formEnergy 1 (gaugeAct u A) + formEnergy 2 (gaugeAct u A)) ^ 2)))
      (h.trans (le_of_eq (by ring)))
    refine h'.trans ?_
    rw [hB₃]
    gcongr
    · linarith [hp 0]
    · exact add_nonneg (hp 1) (hp 2)
    · linarith [hp 0]
  have hB₂0 : 0 ≤ B₂ := (hp 2).trans hp2
  have hB₃0 : 0 ≤ B₃ := (hp 3).trans hp3
  have hM0 : 0 ≤ M := (add_nonneg (hp 0) (hp 1)).trans hp01
  have hS0 : 0 ≤ S := by positivity
  have hsS : ∀ x, formJetSize 0 (gaugeAct u A) x ≤ S :=
    formJetSize_zero_le hCs0.le hCs ha (by linarith)
  have hN : 0 ≤ N := mul_nonneg hC₀0.le hM0
  have hp4 : formEnergy 4 (gaugeAct u A) ≤ B₄ := by
    refine (formEnergy_four_le hA hu huu hdiv hCd0.le hCd hCq0.le hCq hsS
      (N := N) fun i j x => ?_).trans ?_
    · refine ((hF' i j x).2.2.2.1 (hF i j)).trans ?_
      have b := hsS x
      have s1 := formJetSize_nonneg 1 (gaugeAct u A) x
      calc N * (1 + formJetSize 0 (gaugeAct u A) x ^ 3 +
            (1 + formJetSize 0 (gaugeAct u A) x) * formJetSize 1 (gaugeAct u A) x +
            formJetSize 2 (gaugeAct u A) x)
          ≤ N * (1 + S ^ 3 + (1 + S) * formJetSize 1 (gaugeAct u A) x +
            formJetSize 2 (gaugeAct u A) x) := by
            gcongr
            exact formJetSize_nonneg _ _ _
        _ = _ := by ring
    · rw [hB₄]
      gcongr
      · linarith [hp 0]
      · exact add_nonneg (hp 2) (hp 3)
      · exact add_nonneg (hp 1) (hp 2)
      · linarith [hp 0]
  have hS₁ : ∀ x, formJetSize 1 (gaugeAct u A) x ≤ S₁ :=
    formJetSize_one_le hCs0.le hCs ha (add_le_add (add_le_add
      (add_le_add ((le_add_of_nonneg_left (hp 0)).trans hp01) hp2) hp3) hp4)
  refine ⟨le_max_of_le_left ((sum_sobolev_four _).trans_le
    (add_le_add (add_le_add (add_le_add hp01 hp2) hp3) hp4)), fun X K hX hXK => ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hXK.norm_le 0)
  show sobolev 4 (conjTensor u X) ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg K))
  refine (sobolev_four_le_of_jetSize_le ha (hu.conjTensor hX) (c := (C₀ + 1) * K) (e₀ := e₀)
    (e₁ := 1 + S) fun k hk x => ?_).trans ?_
  · obtain ⟨h0, h1, h2, h3, h4⟩ := hjet A u hA hu huu X K x hX
    exact jetSize_conjTensor_le_affine hC₀0.le hK (hsS x) (hS₁ x)
      (h0 hXK.of_succ.of_succ.of_succ.of_succ) (h1 hXK.of_succ.of_succ.of_succ)
      (h2 hXK.of_succ.of_succ) (h3 hXK.of_succ) (h4 hXK) k hk
  · calc 5 * (((C₀ + 1) * K) ^ 2 * (3 * (e₀ ^ 2 + (1 + S) ^ 2 *
          (64 * formEnergy 2 (gaugeAct u A) + 256 * formEnergy 3 (gaugeAct u A)))))
        ≤ 5 * (((C₀ + 1) * K) ^ 2 * (3 * (e₀ ^ 2 + (1 + S) ^ 2 * (64 * B₂ + 256 * B₃)))) := by
          gcongr
      _ = _ := by clear_value e₀ B₂ B₃ S; ring

end Gauge.Uhlenbeck
