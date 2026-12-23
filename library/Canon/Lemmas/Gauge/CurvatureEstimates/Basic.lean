/-
Covariant derivatives of all orders of the curvature of a connection form on Euclidean space.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Covariant derivatives of the curvature in coordinates

A connection form on an open subset of `ℝⁿ` is a family of functions `a i` with values in a real
inner product space `V` with an invariant bracket, the Lie algebra of a compact group.  This file
sets up the tensors `covTensor k`, the covariant derivatives of order `k` of the curvature, and
their calculus.

## Main definitions

* `Gauge.CurvatureEstimates.InvariantBracket`: a Lie bracket which preserves the inner product.
* `Gauge.CurvatureEstimates.covD`, `Gauge.CurvatureEstimates.curv`: the covariant derivative and
  the curvature.
* `Gauge.CurvatureEstimates.covTensor`, `Gauge.CurvatureEstimates.covNormSq`: the iterated
  covariant derivatives of the curvature and their squared norms.

## Main results

* `Gauge.CurvatureEstimates.covD_comm`: the commutator of two covariant derivatives.
* `Gauge.CurvatureEstimates.covD_curv_cyclic`: the Bianchi identity.
* `Gauge.CurvatureEstimates.pd_inner`: the covariant derivative is compatible with the inner
  product.
-/

open scoped ContDiff RealInnerProductSpace
open Set

noncomputable section

namespace Gauge.CurvatureEstimates

/-- The model space of the coordinates. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The `i`-th vector of the standard basis. -/
abbrev basisVec {n : ℕ} (i : Fin n) : Space n := EuclideanSpace.single i 1

/-- A Lie bracket on a real inner product space which preserves the inner product. -/
structure InvariantBracket (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The bracket as a continuous bilinear map. -/
  toCLM : V →L[ℝ] V →L[ℝ] V
  /-- The bracket is antisymmetric. -/
  skew : ∀ u v, toCLM u v = -toCLM v u
  /-- The adjoint action is skew for the inner product. -/
  invariant : ∀ u v w, ⟪toCLM u v, w⟫ = -⟪v, toCLM u w⟫
  /-- The Jacobi identity, as a Leibniz rule. -/
  leibniz : ∀ u v w, toCLM u (toCLM v w) = toCLM (toCLM u v) w + toCLM v (toCLM u w)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The partial derivative in the `i`-th coordinate. -/
def pd (i : Fin n) (f : Space n → W) (x : Space n) : W :=
  fderiv ℝ f x (basisVec i)

/-- The covariant derivative `∂ᵢ f + [a i, f]`. -/
def covD (β : InvariantBracket V) (a : Fin n → Space n → V) (i : Fin n) (f : Space n → V)
    (x : Space n) : V :=
  pd i f x + β.toCLM (a i x) (f x)

/-- The curvature `∂ᵢ aⱼ - ∂ⱼ aᵢ + [aᵢ, aⱼ]`. -/
def curv (β : InvariantBracket V) (a : Fin n → Space n → V) (i j : Fin n) (x : Space n) : V :=
  pd i (a j) x - pd j (a i) x + β.toCLM (a i x) (a j x)

/-- The `k`-fold covariant derivative of the curvature, the last derivative first among the
indices. -/
def covTensor (β : InvariantBracket V) (a : Fin n → Space n → V) :
    (k : ℕ) → (Fin (k + 2) → Fin n) → Space n → V
  | 0, I => curv β a (I 0) (I 1)
  | k + 1, I => covD β a (I 0) (covTensor β a k (Fin.tail I))

/-- The squared norm of the `k`-fold covariant derivative of the curvature. -/
def covNormSq (β : InvariantBracket V) (a : Fin n → Space n → V) (k : ℕ) (x : Space n) : ℝ :=
  ∑ I : Fin (k + 2) → Fin n, ‖covTensor β a k I x‖ ^ 2

variable {β : InvariantBracket V} {a : Fin n → Space n → V} {U : Set (Space n)}

/-- The squared norms are nonnegative. -/
theorem covNormSq_nonneg (k : ℕ) (x : Space n) : 0 ≤ covNormSq β a k x :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Every component is bounded by the norm of the tensor. -/
theorem norm_covTensor_le (k : ℕ) (I : Fin (k + 2) → Fin n) (x : Space n) :
    ‖covTensor β a k I x‖ ≤ √(covNormSq β a k x) := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun I => ‖covTensor β a k I x‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ I)

/-- The partial derivative of a function smooth on an open set is smooth there. -/
theorem contDiffOn_pd (hU : IsOpen U) {f : Space n → W} (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (pd i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- A function smooth on an open set has a derivative at each of its points. -/
theorem differentiableAt_of_contDiffOn (hU : IsOpen U) {f : Space n → W}
    (hf : ContDiffOn ℝ ∞ f U) {x : Space n} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

/-- Partial derivatives only depend on the function near the point. -/
theorem pd_congr (hU : IsOpen U) {f g : Space n → W} (h : EqOn f g U) {x : Space n} (hx : x ∈ U)
    (i : Fin n) : pd i f x = pd i g x := by
  rw [pd, pd, (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h).fderiv_eq]

/-- The partial derivative of a constant. -/
@[simp] theorem pd_const (i : Fin n) (c : W) (x : Space n) : pd i (fun _ => c) x = 0 := by
  simp [pd]

/-- The partial derivative of a sum. -/
theorem pd_add {f g : Space n → W} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp [pd, fderiv_fun_add hf hg]

/-- The partial derivative of a difference. -/
theorem pd_sub {f g : Space n → W} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp [pd, fderiv_fun_sub hf hg]

/-- The partial derivative of a negative. -/
theorem pd_neg (f : Space n → W) (i : Fin n) (x : Space n) :
    pd i (fun y => -f y) x = -pd i f x := by
  simp [pd]

/-- The partial derivative of a finite sum. -/
theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → Space n → W} {x : Space n}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    pd i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, pd i (f j) x := by
  simp [pd, fderiv_fun_sum hf]

/-- The product rule for a scalar factor. -/
theorem pd_smul {w : Space n → ℝ} {f : Space n → W} {x : Space n}
    (hw : DifferentiableAt ℝ w x) (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pd i (fun y => w y • f y) x = pd i w x • f x + w x • pd i f x := by
  simp [pd, fderiv_fun_smul hw hf, add_comm]

/-- The product rule for scalar functions. -/
theorem pd_mul {f g : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  simp [pd, fderiv_fun_mul hf hg]
  ring

/-- The product rule for the bracket. -/
theorem pd_bracket {f g : Space n → V} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => β.toCLM (f y) (g y)) x =
      β.toCLM (pd i f x) (g x) + β.toCLM (f x) (pd i g x) := by
  have h : HasFDerivAt (fun y => β.toCLM (f y) (g y)) _ x :=
    β.toCLM.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt
  rw [pd, h.fderiv]
  simp [pd, add_comm]

/-- Mixed partial derivatives commute. -/
theorem pd_pd_comm (hU : IsOpen U) {f : Space n → W} (hf : ContDiffOn ℝ ∞ f U) {x : Space n}
    (hx : x ∈ U) (i j : Fin n) : pd i (pd j f) x = pd j (pd i f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have h2 : ∀ u v : Space n,
      fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
    intro u v
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  show fderiv ℝ (fun y => fderiv ℝ f y (basisVec j)) x (basisVec i) =
    fderiv ℝ (fun y => fderiv ℝ f y (basisVec i)) x (basisVec j)
  rw [h2, h2]
  exact (hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) _ _

/-- The bracket of smooth functions is smooth. -/
theorem contDiffOn_bracket {f g : Space n → V} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun y => β.toCLM (f y) (g y)) U :=
  (β.toCLM.contDiff.comp_contDiffOn hf).clm_apply hg

/-- The covariant derivative of a smooth function is smooth. -/
theorem contDiffOn_covD (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {f : Space n → V}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) : ContDiffOn ℝ ∞ (covD β a i f) U :=
  (contDiffOn_pd hU hf i).add ((β.toCLM.contDiff.comp_contDiffOn (ha i)).clm_apply hf)

/-- The curvature of a smooth connection form is smooth. -/
theorem contDiffOn_curv (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (curv β a i j) U :=
  ((contDiffOn_pd hU (ha j) i).sub (contDiffOn_pd hU (ha i) j)).add
    ((β.toCLM.contDiff.comp_contDiffOn (ha i)).clm_apply (ha j))

/-- The covariant derivatives of the curvature of a smooth connection form are smooth. -/
theorem contDiffOn_covTensor (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) :
    ∀ (k : ℕ) (I : Fin (k + 2) → Fin n), ContDiffOn ℝ ∞ (covTensor β a k I) U
  | 0, I => contDiffOn_curv hU ha (I 0) (I 1)
  | k + 1, I => contDiffOn_covD hU ha (contDiffOn_covTensor hU ha k (Fin.tail I)) (I 0)

/-- The squared norms of the covariant derivatives of the curvature are smooth. -/
theorem contDiffOn_covNormSq (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (k : ℕ) :
    ContDiffOn ℝ ∞ (covNormSq β a k) U :=
  ContDiffOn.sum fun I _ => (contDiffOn_covTensor hU ha k I).norm_sq ℝ

/-- A covariant derivative only depends on the function near the point. -/
theorem covD_congr (hU : IsOpen U) {f g : Space n → V} (h : EqOn f g U) {x : Space n}
    (hx : x ∈ U) (i : Fin n) : covD β a i f x = covD β a i g x := by
  rw [covD, covD, pd_congr hU h hx, h hx]

/-- A further covariant derivative of the curvature tensor. -/
theorem covTensor_cons (k : ℕ) (m : Fin n) (I : Fin (k + 2) → Fin n) :
    covTensor β a (k + 1) (Fin.cons m I) = covD β a m (covTensor β a k I) := by
  simp [covTensor]

/-- The covariant derivative of the zero function. -/
@[simp] theorem covD_zero (i : Fin n) (x : Space n) : covD β a i (fun _ => 0) x = 0 := by
  simp [covD]

/-- The covariant derivative of a sum. -/
theorem covD_add {f g : Space n → V} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    covD β a i (fun y => f y + g y) x = covD β a i f x + covD β a i g x := by
  simp only [covD, pd_add hf hg, map_add]
  abel

/-- The covariant derivative of a finite sum. -/
theorem covD_sum {ι : Type*} (s : Finset ι) {f : ι → Space n → V} {x : Space n}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    covD β a i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, covD β a i (f j) x := by
  simp only [covD, pd_sum s hf, map_sum, Finset.sum_add_distrib]

/-- The covariant derivative of a negative. -/
theorem covD_neg (f : Space n → V) (i : Fin n) (x : Space n) :
    covD β a i (fun y => -f y) x = -covD β a i f x := by
  simp only [covD, pd_neg, map_neg]
  abel

/-- The product rule of the covariant derivative for a scalar factor. -/
theorem covD_smul {w : Space n → ℝ} {f : Space n → V} {x : Space n}
    (hw : DifferentiableAt ℝ w x) (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    covD β a i (fun y => w y • f y) x = pd i w x • f x + w x • covD β a i f x := by
  simp only [covD, pd_smul hw hf, map_smul, smul_add]
  abel

/-- The covariant derivative is a derivation of the bracket. -/
theorem covD_bracket {f g : Space n → V} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    covD β a i (fun y => β.toCLM (f y) (g y)) x =
      β.toCLM (covD β a i f x) (g x) + β.toCLM (f x) (covD β a i g x) := by
  simp only [covD, pd_bracket hf hg, map_add, add_apply,
    β.leibniz (a i x) (f x) (g x)]
  abel

/-- The covariant derivative is compatible with the inner product. -/
theorem pd_inner {f g : Space n → V} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => ⟪f y, g y⟫) x = ⟪covD β a i f x, g x⟫ + ⟪f x, covD β a i g x⟫ := by
  have h : pd i (fun y => ⟪f y, g y⟫) x = ⟪f x, pd i g x⟫ + ⟪pd i f x, g x⟫ :=
    fderiv_inner_apply ℝ hf hg _
  rw [h, covD, covD, inner_add_left, inner_add_right, β.invariant]
  ring

/-- The commutator of two covariant derivatives is the bracket with the curvature. -/
theorem covD_comm (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {f : Space n → V}
    (hf : ContDiffOn ℝ ∞ f U) {x : Space n} (hx : x ∈ U) (i j : Fin n) :
    covD β a i (covD β a j f) x =
      covD β a j (covD β a i f) x + β.toCLM (curv β a i j x) (f x) := by
  have hd : ∀ {φ : Space n → V}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
    fun hφ => differentiableAt_of_contDiffOn hU hφ hx
  have e : ∀ p q : Fin n, covD β a p (covD β a q f) x =
      pd p (pd q f) x + (β.toCLM (pd p (a q) x) (f x) + β.toCLM (a q x) (pd p f x)) +
        β.toCLM (a p x) (pd q f x) + β.toCLM (a p x) (β.toCLM (a q x) (f x)) := by
    intro p q
    show pd p (fun y => pd q f y + β.toCLM (a q y) (f y)) x +
      β.toCLM (a p x) (pd q f x + β.toCLM (a q x) (f x)) = _
    rw [pd_add (hd (contDiffOn_pd hU hf q))
      (hd (contDiffOn_bracket (ha q) hf)),
      pd_bracket (hd (ha q)) (hd hf), map_add]
    abel
  rw [e, e, pd_pd_comm hU hf hx i j, curv, β.leibniz (a i x) (a j x) (f x)]
  simp only [map_add, map_sub, add_apply, sub_apply]
  abel

/-- The curvature is antisymmetric. -/
theorem curv_swap (i j : Fin n) (x : Space n) : curv β a i j x = -curv β a j i x := by
  rw [curv, curv, β.skew (a i x) (a j x)]
  abel

/-- The Bianchi identity. -/
theorem covD_curv_cyclic (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {x : Space n}
    (hx : x ∈ U) (i j k : Fin n) :
    covD β a i (curv β a j k) x + covD β a j (curv β a k i) x + covD β a k (curv β a i j) x
      = 0 := by
  have hd : ∀ {φ : Space n → V}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
    fun hφ => differentiableAt_of_contDiffOn hU hφ hx
  have e : ∀ p q r : Fin n, covD β a p (curv β a q r) x =
      pd p (pd q (a r)) x - pd p (pd r (a q)) x +
        (β.toCLM (pd p (a q) x) (a r x) + β.toCLM (a q x) (pd p (a r) x)) +
        (β.toCLM (a p x) (pd q (a r) x) - β.toCLM (a p x) (pd r (a q) x)) +
        β.toCLM (a p x) (β.toCLM (a q x) (a r x)) := by
    intro p q r
    show pd p (fun y => pd q (a r) y - pd r (a q) y + β.toCLM (a q y) (a r y)) x +
      β.toCLM (a p x) (pd q (a r) x - pd r (a q) x + β.toCLM (a q x) (a r x)) = _
    rw [pd_add (f := fun y => pd q (a r) y - pd r (a q) y)
      ((hd (contDiffOn_pd hU (ha r) q)).sub (hd (contDiffOn_pd hU (ha q) r)))
      (hd (contDiffOn_bracket (ha q) (ha r))),
      pd_sub (hd (contDiffOn_pd hU (ha r) q)) (hd (contDiffOn_pd hU (ha q) r)),
      pd_bracket (hd (ha q)) (hd (ha r)), map_add, map_sub]
    abel
  rw [e i j k, e j k i, e k i j, pd_pd_comm hU (ha k) hx j i, pd_pd_comm hU (ha i) hx k j,
    pd_pd_comm hU (ha j) hx k i,
    β.skew (pd i (a j) x) (a k x), β.skew (pd j (a k) x) (a i x), β.skew (pd k (a i) x) (a j x),
    β.leibniz (a i x) (a j x) (a k x), β.skew (β.toCLM (a i x) (a j x)) (a k x),
    β.skew (a k x) (a i x), map_neg]
  abel

end Gauge.CurvatureEstimates
