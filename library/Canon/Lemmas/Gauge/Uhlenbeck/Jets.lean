/-
The size of the higher partial derivatives of conjugated tensors in terms of the gauge form.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.CubeIntegral
import Canon.Lemmas.Gauge.Uhlenbeck.Fold
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Tactic.NoncommRing

/-!
# Higher derivatives of conjugated tensors

For a gauge transformation `u` and `a = gaugeAct u A` the partial derivatives of `Y = u⋆ X u` are
those of the covariant derivatives of `X` minus commutators with `a`.  Iterating this identity
bounds the derivatives of `Y` of order up to four by polynomials in the sizes of the derivatives
of `a`, with coefficients a bound on the covariant derivatives of `X`.

## Main definitions

* `Gauge.Uhlenbeck.jetSize`: the sum of the norms of all partial derivatives of one order.
* `Gauge.Uhlenbeck.formJetSize`: the same summed over the components of a form.

## Main results

* `Gauge.Uhlenbeck.pd_conjTensor`: the derivative of `u⋆ X u`.
* `Gauge.Uhlenbeck.curv_gaugeAct`: the curvature of the transformed form.
* `Gauge.Uhlenbeck.exists_jetSize_conjTensor_le`: the pointwise bounds.
-/

open scoped ContDiff

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

section Calculus

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The sum of two periodic smooth maps. -/
theorem SmoothPeriodic.add {f g : (Fin 4 → ℝ) → W} (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g) : SmoothPeriodic fun x => f x + g x :=
  ⟨hf.1.add hg.1, fun x m => by simp [hf.2 x m, hg.2 x m]⟩

/-- The difference of two periodic smooth maps. -/
theorem SmoothPeriodic.sub {f g : (Fin 4 → ℝ) → W} (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g) : SmoothPeriodic fun x => f x - g x :=
  ⟨hf.1.sub hg.1, fun x m => by simp [hf.2 x m, hg.2 x m]⟩

/-- A finite sum of periodic smooth maps. -/
theorem SmoothPeriodic.sum {ι : Type*} {s : Finset ι} {f : ι → (Fin 4 → ℝ) → W}
    (hf : ∀ i ∈ s, SmoothPeriodic (f i)) : SmoothPeriodic fun x => ∑ i ∈ s, f i x :=
  ⟨ContDiff.sum fun i hi => (hf i hi).1,
    fun x m => Finset.sum_congr rfl fun i hi => (hf i hi).2 x m⟩

/-- The partial derivative of a sum. -/
theorem pd_fun_add {f g : (Fin 4 → ℝ) → W} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp [pd, fderiv_fun_add hf hg]

/-- The partial derivative of a difference. -/
theorem pd_fun_sub {f g : (Fin 4 → ℝ) → W} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp [pd, fderiv_fun_sub hf hg]

/-- The sum of the norms of all partial derivatives of order `k`. -/
def jetSize : ℕ → ((Fin 4 → ℝ) → W) → (Fin 4 → ℝ) → ℝ
  | 0, f, x => ‖f x‖
  | k + 1, f, x => ∑ i, jetSize k (pd i f) x

/-- The size of the derivatives is not negative. -/
theorem jetSize_nonneg (k : ℕ) (f : (Fin 4 → ℝ) → W) (x : Fin 4 → ℝ) : 0 ≤ jetSize k f x := by
  induction k generalizing f with
  | zero => exact norm_nonneg _
  | succ k ih => exact Finset.sum_nonneg fun i _ => ih _

/-- The size of the derivatives of a smooth map is continuous. -/
theorem continuous_jetSize (k : ℕ) {f : (Fin 4 → ℝ) → W} (hf : SmoothPeriodic f) :
    Continuous (jetSize k f) := by
  induction k generalizing f with
  | zero => exact hf.1.continuous.norm
  | succ k ih => exact continuous_finsetSum _ fun i _ => ih (hf.pd i)

/-- The size of the derivatives of a sum. -/
theorem jetSize_add_le (k : ℕ) {f g : (Fin 4 → ℝ) → W} (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g) (x : Fin 4 → ℝ) :
    jetSize k (fun y => f y + g y) x ≤ jetSize k f x + jetSize k g x := by
  induction k generalizing f g with
  | zero => exact norm_add_le _ _
  | succ k ih =>
    simp only [jetSize, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show pd i (fun y => f y + g y) = fun y => pd i f y + pd i g y from
      funext fun y => pd_fun_add (hf.differentiable y) (hg.differentiable y) i]
    exact ih (hf.pd i) (hg.pd i)

/-- The size of the derivatives of a difference. -/
theorem jetSize_sub_le (k : ℕ) {f g : (Fin 4 → ℝ) → W} (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g) (x : Fin 4 → ℝ) :
    jetSize k (fun y => f y - g y) x ≤ jetSize k f x + jetSize k g x := by
  induction k generalizing f g with
  | zero => exact norm_sub_le _ _
  | succ k ih =>
    simp only [jetSize, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show pd i (fun y => f y - g y) = fun y => pd i f y - pd i g y from
      funext fun y => pd_fun_sub (hf.differentiable y) (hg.differentiable y) i]
    exact ih (hf.pd i) (hg.pd i)

end Calculus

section Bracket

/-- The commutator of two functions. -/
def bracket (f g : (Fin 4 → ℝ) → 𝔹) (x : Fin 4 → ℝ) : 𝔹 :=
  f x * g x - g x * f x

variable {f g : (Fin 4 → ℝ) → 𝔹}

/-- The commutator of periodic smooth maps. -/
theorem SmoothPeriodic.bracket (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    SmoothPeriodic (bracket f g) :=
  ⟨(hf.1.mul hg.1).sub (hg.1.mul hf.1),
    fun x m => by simp [Gauge.Uhlenbeck.bracket, hf.2 x m, hg.2 x m]⟩

/-- Leibniz's rule for commutators. -/
theorem pd_bracket (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (i : Fin 4) :
    pd i (bracket f g) = fun x => bracket (pd i f) g x + bracket f (pd i g) x := by
  funext x
  have hf' := (hf.differentiable x).hasFDerivAt
  have hg' := (hg.differentiable x).hasFDerivAt
  have h : HasFDerivAt (bracket f g) _ x := (hf'.fun_mul' hg').fun_sub (hg'.fun_mul' hf')
  rw [pd, h.fderiv]
  simp [pd, bracket]
  abel

/-- The norm of a commutator. -/
theorem norm_bracket_le (x : Fin 4 → ℝ) :
    ‖bracket f g x‖ ≤ 2 * (jetSize 0 f x * jetSize 0 g x) := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le (f x) (g x)
  have h2 := norm_mul_le (g x) (f x)
  simp only [jetSize]
  linarith [mul_comm ‖f x‖ ‖g x‖]

/-- The first derivatives of a commutator. -/
theorem jetSize_one_bracket_le (hf : SmoothPeriodic f) (hg : SmoothPeriodic g)
    (x : Fin 4 → ℝ) :
    jetSize 1 (bracket f g) x ≤
      2 * (jetSize 1 f x * jetSize 0 g x + jetSize 0 f x * jetSize 1 g x) := by
  calc jetSize 1 (bracket f g) x = ∑ i, jetSize 0 (pd i (bracket f g)) x := rfl
    _ ≤ ∑ i, (2 * (jetSize 0 (pd i f) x * jetSize 0 g x) +
          2 * (jetSize 0 f x * jetSize 0 (pd i g) x)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [pd_bracket hf hg i]
        exact (norm_add_le _ _).trans (add_le_add (norm_bracket_le x) (norm_bracket_le x))
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [show jetSize 1 f x = ∑ i, jetSize 0 (pd i f) x from rfl,
          show jetSize 1 g x = ∑ i, jetSize 0 (pd i g) x from rfl]
        ring

/-- The second derivatives of a commutator. -/
theorem jetSize_two_bracket_le (hf : SmoothPeriodic f) (hg : SmoothPeriodic g)
    (x : Fin 4 → ℝ) :
    jetSize 2 (bracket f g) x ≤ 2 * (jetSize 2 f x * jetSize 0 g x +
      2 * (jetSize 1 f x * jetSize 1 g x) + jetSize 0 f x * jetSize 2 g x) := by
  calc jetSize 2 (bracket f g) x = ∑ i, jetSize 1 (pd i (bracket f g)) x := rfl
    _ ≤ ∑ i, (2 * (jetSize 1 (pd i f) x * jetSize 0 g x + jetSize 0 (pd i f) x * jetSize 1 g x) +
          2 * (jetSize 1 f x * jetSize 0 (pd i g) x + jetSize 0 f x * jetSize 1 (pd i g) x)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [pd_bracket hf hg i]
        exact (jetSize_add_le 1 ((hf.pd i).bracket hg) (hf.bracket (hg.pd i)) x).trans
          (add_le_add (jetSize_one_bracket_le (hf.pd i) hg x)
            (jetSize_one_bracket_le hf (hg.pd i) x))
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [show jetSize 2 f x = ∑ i, jetSize 1 (pd i f) x from rfl,
          show jetSize 2 g x = ∑ i, jetSize 1 (pd i g) x from rfl,
          show ∑ i, jetSize 0 (pd i f) x = jetSize 1 f x from rfl,
          show ∑ i, jetSize 0 (pd i g) x = jetSize 1 g x from rfl]
        ring

/-- The third derivatives of a commutator. -/
theorem jetSize_three_bracket_le (hf : SmoothPeriodic f) (hg : SmoothPeriodic g)
    (x : Fin 4 → ℝ) :
    jetSize 3 (bracket f g) x ≤ 2 * (jetSize 3 f x * jetSize 0 g x +
      3 * (jetSize 2 f x * jetSize 1 g x) + 3 * (jetSize 1 f x * jetSize 2 g x) +
      jetSize 0 f x * jetSize 3 g x) := by
  calc jetSize 3 (bracket f g) x = ∑ i, jetSize 2 (pd i (bracket f g)) x := rfl
    _ ≤ ∑ i, (2 * (jetSize 2 (pd i f) x * jetSize 0 g x +
            2 * (jetSize 1 (pd i f) x * jetSize 1 g x) +
            jetSize 0 (pd i f) x * jetSize 2 g x) +
          2 * (jetSize 2 f x * jetSize 0 (pd i g) x +
            2 * (jetSize 1 f x * jetSize 1 (pd i g) x) +
            jetSize 0 f x * jetSize 2 (pd i g) x)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [pd_bracket hf hg i]
        exact (jetSize_add_le 2 ((hf.pd i).bracket hg) (hf.bracket (hg.pd i)) x).trans
          (add_le_add (jetSize_two_bracket_le (hf.pd i) hg x)
            (jetSize_two_bracket_le hf (hg.pd i) x))
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [show jetSize 3 f x = ∑ i, jetSize 2 (pd i f) x from rfl,
          show jetSize 3 g x = ∑ i, jetSize 2 (pd i g) x from rfl,
          show ∑ i, jetSize 1 (pd i f) x = jetSize 2 f x from rfl,
          show ∑ i, jetSize 1 (pd i g) x = jetSize 2 g x from rfl,
          show ∑ i, jetSize 0 (pd i f) x = jetSize 1 f x from rfl,
          show ∑ i, jetSize 0 (pd i g) x = jetSize 1 g x from rfl]
        ring

end Bracket

section Conjugation

/-- The tensor `u⋆ X u`. -/
def conjTensor (u X : (Fin 4 → ℝ) → 𝔹) (x : Fin 4 → ℝ) : 𝔹 :=
  star (u x) * X x * u x

variable {u X : (Fin 4 → ℝ) → 𝔹} {A : Fin 4 → (Fin 4 → ℝ) → 𝔹}

/-- The adjoint of a periodic smooth map. -/
theorem SmoothPeriodic.star (hu : SmoothPeriodic u) : SmoothPeriodic fun x => star (u x) :=
  ⟨(starL' ℝ : 𝔹 ≃L[ℝ] 𝔹).contDiff.comp hu.1, fun x m => by simp [hu.2 x m]⟩

/-- The conjugated tensor is periodic and smooth. -/
theorem SmoothPeriodic.conjTensor (hu : SmoothPeriodic u) (hX : SmoothPeriodic X) :
    SmoothPeriodic (conjTensor u X) :=
  ⟨(hu.star.1.mul hX.1).mul hu.1,
    fun x m => by simp [Gauge.Uhlenbeck.conjTensor, hu.2 x m, hX.2 x m]⟩

/-- The transformed form is periodic and smooth. -/
theorem smoothPeriodic_gaugeAct (hu : SmoothPeriodic u) (hA : ∀ i, SmoothPeriodic (A i))
    (i : Fin 4) : SmoothPeriodic (gaugeAct u A i) :=
  ⟨((hu.star.1.mul (hA i).1).mul hu.1).add (hu.star.1.mul (hu.pd i).1),
    fun x m => by simp [gaugeAct, hu.2 x m, (hA i).2 x m, (hu.pd i).2 x m]⟩

/-- The covariant derivative of a periodic smooth tensor is periodic and smooth. -/
theorem smoothPeriodic_covD (hA : ∀ i, SmoothPeriodic (A i)) (hX : SmoothPeriodic X) (i : Fin 4) :
    SmoothPeriodic (covD A i X) :=
  (hX.pd i).add ((hA i).bracket hX)

/-- The partial derivative of the adjoint is the adjoint of the partial derivative. -/
theorem pd_star (hu : SmoothPeriodic u) (i : Fin 4) (x : Fin 4 → ℝ) :
    pd i (fun y => star (u y)) x = star (pd i u x) := by
  simp [pd, ((hu.differentiable x).hasFDerivAt.star).fderiv]

/-- The derivative of the adjoint of a unitary valued map. -/
theorem pd_star_unitary (hu : SmoothPeriodic u) (huu : ∀ x, u x ∈ unitary 𝔹) (i : Fin 4)
    (x : Fin 4 → ℝ) : star (pd i u x) = -(star (u x) * pd i u x * star (u x)) := by
  have h1 : pd i (fun y => star (u y) * u y) x = 0 := by
    simp [funext fun y => (Unitary.mem_iff.1 (huu y)).1, pd]
  have h2 : star (pd i u x) * u x + star (u x) * pd i u x = 0 := by
    rw [← pd_star hu i x, ← h1]
    simp [pd, ((hu.star.differentiable x).hasFDerivAt.fun_mul'
      (hu.differentiable x).hasFDerivAt).fderiv, add_comm]
  have h3 := (Unitary.mem_iff.1 (huu x)).2
  have h4 : star (pd i u x) * u x = -(star (u x) * pd i u x) := eq_neg_of_add_eq_zero_left h2
  calc star (pd i u x) = star (pd i u x) * u x * star (u x) := by rw [mul_assoc, h3, mul_one]
    _ = _ := by rw [h4, neg_mul]

/-- **The derivative of a conjugated tensor.** -/
theorem pd_conjTensor (hu : SmoothPeriodic u) (huu : ∀ x, u x ∈ unitary 𝔹)
    (hX : SmoothPeriodic X) (i : Fin 4) :
    pd i (conjTensor u X) = fun x =>
      conjTensor u (covD A i X) x - bracket (gaugeAct u A i) (conjTensor u X) x := by
  funext x
  have h : HasFDerivAt (conjTensor u X) _ x :=
    ((hu.star.differentiable x).hasFDerivAt.fun_mul' (hX.differentiable x).hasFDerivAt).fun_mul'
      (hu.differentiable x).hasFDerivAt
  have h3 := (Unitary.mem_iff.1 (huu x)).2
  have e : pd i (conjTensor u X) x = star (pd i u x) * X x * u x +
      star (u x) * pd i X x * u x + star (u x) * X x * pd i u x := by
    rw [← pd_star hu i x, pd, h.fderiv]
    simp [pd, mul_assoc]
    abel
  rw [e, pd_star_unitary hu huu i x]
  have hw : ∀ y : 𝔹, u x * (star (u x) * y) = y := fun y => by rw [← mul_assoc, h3, one_mul]
  simp only [covD, bracket, conjTensor, gaugeAct, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc, hw, neg_mul]
  abel

/-- The curvature of the transformed form is the conjugated curvature. -/
theorem curv_gaugeAct (hA : ∀ i, SmoothPeriodic (A i)) (hu : SmoothPeriodic u)
    (huu : ∀ x, u x ∈ unitary 𝔹) (i j : Fin 4) :
    curv (gaugeAct u A) i j = conjTensor u (curv A i j) := by
  funext x
  have hpd : ∀ a b, pd a (gaugeAct u A b) x =
      pd a (conjTensor u (A b)) x + (star (pd a u x) * pd b u x +
        star (u x) * pd a (pd b u) x) := by
    intro a b
    rw [show gaugeAct u A b = fun y => conjTensor u (A b) y + star (u y) * pd b u y from rfl,
      pd_fun_add ((hu.conjTensor (hA b)).differentiable x)
        (f := conjTensor u (A b)) (g := fun y => star (u y) * pd b u y)
        (((hu.star.1.mul (hu.pd b).1).differentiable (by simp)) x) a]
    congr 1
    rw [← pd_star hu a x, pd, ((hu.star.differentiable x).hasFDerivAt.fun_mul'
      ((hu.pd b).differentiable x).hasFDerivAt).fderiv]
    simp [pd, add_comm]
  have hsym : pd i (pd j u) x = pd j (pd i u) x :=
    pd_pd_comm ((hu.1.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt) j i
  have h3 := (Unitary.mem_iff.1 (huu x)).2
  simp only [curv, hpd, hsym, pd_conjTensor (A := A) hu huu (hA _), pd_star_unitary hu huu]
  have hw : ∀ y : 𝔹, u x * (star (u x) * y) = y := fun y => by rw [← mul_assoc, h3, one_mul]
  simp only [bracket, conjTensor, gaugeAct, curv, covD, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc, hw, neg_mul]
  abel

/-- Conjugation by a unitary does not increase the norm. -/
theorem norm_conjTensor_le (huu : ∀ x, u x ∈ unitary 𝔹) (x : Fin 4 → ℝ) :
    ‖conjTensor u X x‖ ≤ ‖X x‖ := by
  rw [conjTensor, CStarRing.norm_mul_mem_unitary _ (huu x),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (huu x))]

/-- The size of the derivatives of a form. -/
def formJetSize (k : ℕ) (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, jetSize k (a i) x

/-- The size of the derivatives of a component is at most that of the form. -/
theorem jetSize_le_formJetSize (k : ℕ) (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i : Fin 4)
    (x : Fin 4 → ℝ) : jetSize k (a i) x ≤ formJetSize k a x :=
  Finset.single_le_sum (f := fun i => jetSize k (a i) x) (fun i _ => jetSize_nonneg k (a i) x)
    (Finset.mem_univ i)

/-- The size of the derivatives of a form is not negative. -/
theorem formJetSize_nonneg (k : ℕ) (a : Fin 4 → (Fin 4 → ℝ) → 𝔹) (x : Fin 4 → ℝ) :
    0 ≤ formJetSize k a x :=
  Finset.sum_nonneg fun i _ => jetSize_nonneg k (a i) x

/-- A bound on the covariant derivatives up to order `k + 1` is one up to order `k`. -/
theorem CovBound.of_succ {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {k : ℕ} {X : (Fin 4 → ℝ) → 𝔹} {K : ℝ}
    (h : CovBound A (k + 1) X K) : CovBound A k X K := by
  induction k generalizing X with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

/-- A bound on the covariant derivatives bounds the tensor. -/
theorem CovBound.norm_le {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {k : ℕ} {X : (Fin 4 → ℝ) → 𝔹} {K : ℝ}
    (h : CovBound A k X K) (x : Fin 4 → ℝ) : ‖X x‖ ≤ K := by
  cases k with
  | zero => exact h x
  | succ k => exact h.1 x

/-- **Pointwise bounds on the derivatives of a conjugated tensor.**  The sizes are `s₀, …, s₃` for
the derivatives of the transformed form and `K` for the covariant derivatives of the tensor. -/
theorem exists_jetSize_conjTensor_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (u : (Fin 4 → ℝ) → 𝔹),
      (∀ i, SmoothPeriodic (A i)) → SmoothPeriodic u → (∀ x, u x ∈ unitary 𝔹) →
      ∀ X K x, SmoothPeriodic X →
        let s : ℕ → ℝ := fun k => formJetSize k (gaugeAct u A) x
        (CovBound A 0 X K → jetSize 0 (conjTensor u X) x ≤ K) ∧
        (CovBound A 1 X K → jetSize 1 (conjTensor u X) x ≤ C * K * (1 + s 0)) ∧
        (CovBound A 2 X K → jetSize 2 (conjTensor u X) x ≤ C * K * (1 + s 0 ^ 2 + s 1)) ∧
        (CovBound A 3 X K → jetSize 3 (conjTensor u X) x ≤
          C * K * (1 + s 0 ^ 3 + (1 + s 0) * s 1 + s 2)) ∧
        (CovBound A 4 X K → jetSize 4 (conjTensor u X) x ≤
          C * K * (1 + s 0 ^ 4 + (1 + s 0 ^ 2) * s 1 + s 1 ^ 2 + (1 + s 0) * s 2 + s 3)) := by
  refine ⟨2000, by norm_num, fun A u hA hu huu X K x hX => ?_⟩
  intro s
  have ha : ∀ i, SmoothPeriodic (gaugeAct u A i) := smoothPeriodic_gaugeAct hu hA
  have hs : ∀ k, 0 ≤ s k := fun k => formJetSize_nonneg k _ x
  have hsum : ∀ k, ∑ i, jetSize k (gaugeAct u A i) x = s k := fun k => rfl
  -- order zero
  have b0 : ∀ Z, CovBound A 0 Z K → jetSize 0 (conjTensor u Z) x ≤ K := fun Z h =>
    (norm_conjTensor_le huu x).trans (h x)
  have hK : CovBound A 0 X K → 0 ≤ K := fun h => (norm_nonneg _).trans (h x)
  -- the step from order `k` to order `k + 1`
  have step : ∀ k, ∀ Z, SmoothPeriodic Z →
      jetSize (k + 1) (conjTensor u Z) x ≤ ∑ i, (jetSize k (conjTensor u (covD A i Z)) x +
        jetSize k (bracket (gaugeAct u A i) (conjTensor u Z)) x) := by
    intro k Z hZ
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pd_conjTensor (A := A) hu huu hZ i]
    exact jetSize_sub_le k (hu.conjTensor (smoothPeriodic_covD hA hZ i))
      ((ha i).bracket (hu.conjTensor hZ)) x
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h0 := hs 0
  -- order one
  have b1 : ∀ Z, SmoothPeriodic Z → CovBound A 1 Z K →
      jetSize 1 (conjTensor u Z) x ≤ K * (4 + 2 * s 0) := by
    intro Z hZ h
    refine (step 0 Z hZ).trans ?_
    calc _ ≤ ∑ i, (K + 2 * (jetSize 0 (gaugeAct u A i) x * K)) := by
          refine Finset.sum_le_sum fun i _ => add_le_add (b0 _ (h.2 i)) (norm_bracket_le x |>.trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b0 Z h.of_succ)
              (jetSize_nonneg _ _ _)) zero_le_two))
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- order two
  set c2 := 4 * (4 + 2 * s 0) + 2 * (s 1 + s 0 * (4 + 2 * s 0)) with hc2
  have b2 : ∀ Z, SmoothPeriodic Z → CovBound A 2 Z K →
      jetSize 2 (conjTensor u Z) x ≤ K * c2 := by
    intro Z hZ h
    refine (step 1 Z hZ).trans ?_
    calc _ ≤ ∑ i, (K * (4 + 2 * s 0) + 2 * (jetSize 1 (gaugeAct u A i) x * K +
            jetSize 0 (gaugeAct u A i) x * (K * (4 + 2 * s 0)))) := by
          refine Finset.sum_le_sum fun i _ => add_le_add
            (b1 _ (smoothPeriodic_covD hA hZ i) (h.2 i))
            ((jetSize_one_bracket_le (ha i) (hu.conjTensor hZ) x).trans ?_)
          gcongr
          exacts [jetSize_nonneg _ _ _, b0 Z h.of_succ.of_succ, jetSize_nonneg _ _ _,
            b1 Z hZ h.of_succ]
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hc2]
          ring
  -- order three
  set c3 := 4 * c2 + 2 * (s 2 + 2 * (s 1 * (4 + 2 * s 0)) + s 0 * c2) with hc3
  have b3 : ∀ Z, SmoothPeriodic Z → CovBound A 3 Z K →
      jetSize 3 (conjTensor u Z) x ≤ K * c3 := by
    intro Z hZ h
    refine (step 2 Z hZ).trans ?_
    calc _ ≤ ∑ i, (K * c2 + 2 * (jetSize 2 (gaugeAct u A i) x * K +
            2 * (jetSize 1 (gaugeAct u A i) x * (K * (4 + 2 * s 0))) +
            jetSize 0 (gaugeAct u A i) x * (K * c2))) := by
          refine Finset.sum_le_sum fun i _ => add_le_add
            (b2 _ (smoothPeriodic_covD hA hZ i) (h.2 i))
            ((jetSize_two_bracket_le (ha i) (hu.conjTensor hZ) x).trans ?_)
          gcongr
          exacts [jetSize_nonneg _ _ _, b0 Z h.of_succ.of_succ.of_succ, jetSize_nonneg _ _ _,
            b1 Z hZ h.of_succ.of_succ, jetSize_nonneg _ _ _, b2 Z hZ h.of_succ]
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hc3]
          ring
  refine ⟨b0 X, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine (b1 X hX h).trans ?_
    have := hK h.of_succ
    calc K * (4 + 2 * s 0) ≤ K * (2000 * (1 + s 0)) := by gcongr; linarith
      _ = _ := by ring
  · refine (b2 X hX h).trans ?_
    have := hK h.of_succ.of_succ
    calc K * c2 ≤ K * (2000 * (1 + s 0 ^ 2 + s 1)) := by
          gcongr
          rw [hc2]
          nlinarith [sq_nonneg (s 0 - 1)]
      _ = _ := by ring
  · refine (b3 X hX h).trans ?_
    have := hK h.of_succ.of_succ.of_succ
    calc K * c3 ≤ K * (2000 * (1 + s 0 ^ 3 + (1 + s 0) * s 1 + s 2)) := by
          gcongr
          rw [hc3, hc2]
          nlinarith [sq_nonneg (s 0 - 1), mul_nonneg h0 (sq_nonneg (s 0 - 1)), mul_nonneg h0 h1]
      _ = _ := by ring
  · -- order four
    refine (step 3 X hX).trans ?_
    have hK0 := hK h.of_succ.of_succ.of_succ.of_succ
    calc _ ≤ ∑ i, (K * c3 + 2 * (jetSize 3 (gaugeAct u A i) x * K +
            3 * (jetSize 2 (gaugeAct u A i) x * (K * (4 + 2 * s 0))) +
            3 * (jetSize 1 (gaugeAct u A i) x * (K * c2)) +
            jetSize 0 (gaugeAct u A i) x * (K * c3))) := by
          refine Finset.sum_le_sum fun i _ => add_le_add
            (b3 _ (smoothPeriodic_covD hA hX i) (h.2 i))
            ((jetSize_three_bracket_le (ha i) (hu.conjTensor hX) x).trans ?_)
          gcongr
          exacts [jetSize_nonneg _ _ _, b0 X h.of_succ.of_succ.of_succ.of_succ,
            jetSize_nonneg _ _ _, b1 X hX h.of_succ.of_succ.of_succ, jetSize_nonneg _ _ _,
            b2 X hX h.of_succ.of_succ, jetSize_nonneg _ _ _, b3 X hX h.of_succ]
      _ = K * (4 * c3 + 2 * (s 3 + 3 * (s 2 * (4 + 2 * s 0)) + 3 * (s 1 * c2) + s 0 * c3)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ K * (2000 * (1 + s 0 ^ 4 + (1 + s 0 ^ 2) * s 1 + s 1 ^ 2 + (1 + s 0) * s 2 + s 3)) := by
          gcongr
          rw [hc3, hc2]
          nlinarith [sq_nonneg (s 0 - 1), mul_nonneg h0 (sq_nonneg (s 0 - 1)),
            sq_nonneg (s 0 ^ 2 - 1), mul_nonneg h1 (sq_nonneg (s 0 - 1)),
            mul_nonneg (mul_nonneg h0 h0) (sq_nonneg (s 0 - 1))]
      _ = _ := by ring

end Conjugation

end Gauge.Uhlenbeck
