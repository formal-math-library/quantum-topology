/-
The system solved by the curvature of a flow, read on domains of four-space.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Flow
import Canon.Lemmas.Gauge.CurvatureEstimates.Coefficients
import Canon.Lemmas.Gauge.CurvatureEstimates.System
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The curvature system of a flow

Let `N` be the matrix `√(det G) G⁻¹` of a metric `G` and `b` a path of connection forms with
`N (∂ b / ∂ t) = -F b`.  The connection form on four-space then solves a system with the second
order coefficients `diag (det N, N)`.  The Bianchi identity gives the rows of the system, and the
cofactors of `N` cancel the first derivatives of the curvature, so that `N` is never inverted.

## Main definitions

* `Gauge.CylinderDecay.cylinderCoeff`: the coefficients `diag (det N, N)`.
* `Gauge.CylinderDecay.cylinderLower`: the coefficients of the divergence.

## Main results

* `Gauge.CylinderDecay.Model.IsFlow.div_curv`: the divergence equation.
* `Gauge.CylinderDecay.Model.IsFlow.exists_isSystem`: the time translates of a flow form a system.
-/

open scoped RealInnerProductSpace ContDiff
open Filter Set Gauge.CurvatureEstimates

noncomputable section

namespace Gauge.CurvatureEstimates

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Partial derivatives commute with translations. -/
theorem pd_comp_add (f : Space n → W) (v : Space n) (i : Fin n) (x : Space n) :
    pd i (fun y => f (y + v)) x = pd i f (x + v) := by
  simp only [pd, fderiv_comp_add_right]

/-- The covariant derivatives of the curvature commute with translations. -/
theorem covTensor_comp_add (β : InvariantBracket V) (a : Fin n → Space n → V) (v : Space n) :
    ∀ (k : ℕ) (I : Fin (k + 2) → Fin n) (x : Space n),
      covTensor β (fun i y => a i (y + v)) k I x = covTensor β a k I (x + v)
  | 0, I, x => by simp only [covTensor, curv, pd_comp_add]
  | k + 1, I, x => by
    have h : covTensor β (fun i y => a i (y + v)) k (Fin.tail I) =
        fun y => covTensor β a k (Fin.tail I) (y + v) :=
      funext fun y => covTensor_comp_add β a v k (Fin.tail I) y
    simp only [covTensor, covD, h, pd_comp_add]

/-- The squared norms of the tensors commute with translations. -/
theorem covNormSq_comp_add (β : InvariantBracket V) (a : Fin n → Space n → V) (v : Space n)
    (k : ℕ) (x : Space n) :
    covNormSq β (fun i y => a i (y + v)) k x = covNormSq β a k (x + v) := by
  simp only [covNormSq, covTensor_comp_add]

end Gauge.CurvatureEstimates

namespace Gauge.CylinderDecay

/-- The place coordinates of the time direction vanish. -/
theorem placeOf_basisVec_zero : placeOf (basisVec 0) = 0 := by
  ext i
  simp [placeOf, Fin.succ_ne_zero]

/-- The place coordinates of a direction of place. -/
theorem placeOf_basisVec_succ (k : Fin 3) : placeOf (basisVec k.succ) = Pi.single k 1 := by
  ext i
  simp [placeOf, Pi.single_apply, PiLp.single_apply]

/-- The time coordinate of the time direction is one. -/
theorem timeOf_basisVec_zero : timeOf (basisVec 0) = 1 := by
  simp [timeOf]

/-- The time coordinate of a direction of place vanishes. -/
theorem timeOf_basisVec_succ (k : Fin 3) : timeOf (basisVec k.succ) = 0 := by
  simp [timeOf, (Fin.succ_ne_zero k).symm]

section Coordinates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Coord → V} {p : Space 4}

/-- A function of the place does not change along the time. -/
theorem pd_comp_placeOf_zero (hf : DifferentiableAt ℝ f (placeOf p)) :
    CurvatureEstimates.pd 0 (fun q => f (placeOf q)) p = 0 := by
  have h : HasFDerivAt (fun q => f (placeOf q)) _ p := hf.hasFDerivAt.comp p placeOf.hasFDerivAt
  simp [CurvatureEstimates.pd, h.fderiv, placeOf_basisVec_zero]

/-- The derivatives of a function of the place along the directions of place. -/
theorem pd_comp_placeOf_succ (hf : DifferentiableAt ℝ f (placeOf p)) (k : Fin 3) :
    CurvatureEstimates.pd k.succ (fun q => f (placeOf q)) p = pd k f (placeOf p) := by
  have h : HasFDerivAt (fun q => f (placeOf q)) _ p := hf.hasFDerivAt.comp p placeOf.hasFDerivAt
  simp [CurvatureEstimates.pd, pd, h.fderiv, placeOf_basisVec_succ]

variable {g : ℝ × Coord → V}

/-- The derivative along the time of a function of time and place. -/
theorem pd_comp_timePlace_zero (hg : DifferentiableAt ℝ g (timeOf p, placeOf p)) :
    CurvatureEstimates.pd 0 (fun q => g (timeOf q, placeOf q)) p =
      deriv (fun s => g (s, placeOf p)) (timeOf p) := by
  have h : HasFDerivAt (fun q => g (timeOf q, placeOf q)) _ p :=
    hg.hasFDerivAt.comp p (timeOf.prod placeOf).hasFDerivAt
  have h' : HasDerivAt (fun s => g (s, placeOf p))
      (fderiv ℝ g (timeOf p, placeOf p) (1, 0)) (timeOf p) :=
    hg.hasFDerivAt.comp_hasDerivAt (timeOf p)
      (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _))
  simp [CurvatureEstimates.pd, h.fderiv, h'.deriv, placeOf_basisVec_zero, timeOf_basisVec_zero]

/-- The derivatives along the place of a function of time and place. -/
theorem pd_comp_timePlace_succ (hg : DifferentiableAt ℝ g (timeOf p, placeOf p)) (k : Fin 3) :
    CurvatureEstimates.pd k.succ (fun q => g (timeOf q, placeOf q)) p =
      pd k (fun y => g (timeOf p, y)) (placeOf p) := by
  have h : HasFDerivAt (fun q => g (timeOf q, placeOf q)) _ p :=
    hg.hasFDerivAt.comp p (timeOf.prod placeOf).hasFDerivAt
  have h' : HasFDerivAt (fun y => g (timeOf p, y)) _ (placeOf p) :=
    hg.hasFDerivAt.comp _ ((hasFDerivAt_const (timeOf p) _).prodMk (hasFDerivAt_id _))
  simp [CurvatureEstimates.pd, pd, h.fderiv, h'.fderiv, placeOf_basisVec_succ,
    timeOf_basisVec_succ]

end Coordinates

/-- The second order coefficients `diag (det N, N)`. -/
def cylinderCoeff (N : Coord → Matrix (Fin 3) (Fin 3) ℝ) (i l : Fin 4) (p : Space 4) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) (if l = 0 then (N (placeOf p)).det else 0)
    (fun i' => Fin.cases (motive := fun _ => ℝ) 0 (fun l' => N (placeOf p) i' l') l) i

/-- The coefficients of the divergence: combinations of the first derivatives of `N`. -/
def cylinderLower (N : Coord → Matrix (Fin 3) (Fin 3) ℝ) (k q r : Fin 4) (p : Space 4) : ℝ :=
  if q = 0 then
    Fin.cases (motive := fun _ => ℝ) 0 (fun j => Fin.cases (motive := fun _ => ℝ)
      (∑ l, pd l (fun y => N y l j) (placeOf p))
      (fun m => ∑ l, (N (placeOf p) (m + 1) l * pd l (fun y => N y (m + 2) j) (placeOf p) -
        N (placeOf p) (m + 2) l * pd l (fun y => N y (m + 1) j) (placeOf p))) k) r
  else 0

/-- The cofactors of a symmetric matrix cancel the principal part of the divergence. -/
theorem det_smul_add_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : Matrix (Fin 3) (Fin 3) ℝ} (hn : ∀ i j, n i j = n j i) (e d0 : Fin 3 → V)
    (d : Fin 3 → Fin 3 → V) (dn : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h : ∀ p, ∑ j, n p j • d0 j = d (p + 2) (p + 1) - d (p + 1) (p + 2)) (m : Fin 3) :
    n.det • d0 m + ∑ l, (n (m + 2) l • -(∑ j, (dn l (m + 1) j • e j + n (m + 1) j • d l j)) -
        n (m + 1) l • -(∑ j, (dn l (m + 2) j • e j + n (m + 2) j • d l j))) =
      ∑ j, (∑ l, (n (m + 1) l * dn l (m + 2) j - n (m + 2) l * dn l (m + 1) j)) • e j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    hn 1 0, hn 2 0, hn 2 1] at h0 h1 h2
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three, Fin.isValue,
      zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
      Matrix.det_fin_three, hn 1 0, hn 2 0, hn 2 1]
  · linear_combination (norm := module) (n 1 1 * n 2 2 - n 1 2 * n 1 2) • h0 +
      (n 1 2 * n 0 2 - n 0 1 * n 2 2) • h1 + (n 0 1 * n 1 2 - n 1 1 * n 0 2) • h2
  · linear_combination (norm := module) (n 1 2 * n 0 2 - n 0 1 * n 2 2) • h0 +
      (n 0 0 * n 2 2 - n 0 2 * n 0 2) • h1 + (n 0 2 * n 0 1 - n 0 0 * n 1 2) • h2
  · linear_combination (norm := module) (n 0 1 * n 1 2 - n 1 1 * n 0 2) • h0 +
      (n 0 2 * n 0 1 - n 0 0 * n 1 2) • h1 + (n 0 0 * n 1 1 - n 0 1 * n 0 1) • h2

/-- A sum over three indices, started at one of them. -/
theorem sum_fin_three_rotate {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (m : Fin 3) :
    ∑ i, f i = f m + f (m + 1) + f (m + 2) := by
  fin_cases m <;>
    simp [Fin.sum_univ_three, show (2 : Fin 3) + 1 = 0 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> abel

/-- The form on four-space of a path of connections in a coordinate system. -/
abbrev flowForm {ι : Type*} (a : ℝ → ι → Fin 3 → Coord → Fib) (γ : ι) : Fin 4 → Space 4 → Fib :=
  cylinderForm fun s => a s γ

namespace Model.IsFlow

variable {ι : Type*} [Fintype ι] {Y : Model ι} {a : ℝ → ι → Fin 3 → Coord → Fib}
  (ha : Y.IsFlow a) {γ : ι} {p : Space 4}
include ha

/-- The form on four-space is smooth. -/
theorem contDiffOn_flowForm (γ : ι) (k : Fin 4) :
    ContDiffOn ℝ ∞ (flowForm a γ k) (cylinder (Y.Q γ)) :=
  contDiffOn_cylinderForm (ha.smooth γ) k

/-- The curvature in a direction of time and one of place is the velocity. -/
theorem curv_flowForm_zero (hp : p ∈ cylinder (Y.Q γ)) (i : Fin 3) :
    CurvatureEstimates.curv fibBracket (flowForm a γ) 0 i.succ p =
      velocity a (timeOf p) γ i (placeOf p) := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × Coord => a q.1 γ i q.2) (timeOf p, placeOf p) :=
    ((ha.smooth γ i).contDiffAt ((isOpen_Ioi.prod (Y.isOpen_Q γ)).mem_nhds hp)).differentiableAt
      (by simp)
  have h0 : CurvatureEstimates.pd i.succ (flowForm a γ 0) p = 0 :=
    pd_const (n := 4) i.succ (0 : Fib) p
  rw [CurvatureEstimates.curv, h0,
    show flowForm a γ i.succ = fun q => (fun q : ℝ × Coord => a q.1 γ i q.2) (timeOf q, placeOf q)
      from rfl, pd_comp_timePlace_zero hd, flowForm, cylinderForm_zero]
  simp [velocity]

/-- The curvature in two directions of place is the curvature of the slice. -/
theorem curv_flowForm_succ (hp : p ∈ cylinder (Y.Q γ)) (i : Fin 3) :
    CurvatureEstimates.curv fibBracket (flowForm a γ) (i + 1).succ (i + 2).succ p =
      Gauge.CylinderDecay.curv (a (timeOf p) γ) i (placeOf p) := by
  have hd : ∀ j, DifferentiableAt ℝ (fun q : ℝ × Coord => a q.1 γ j q.2) (timeOf p, placeOf p) :=
    fun j => ((ha.smooth γ j).contDiffAt
      ((isOpen_Ioi.prod (Y.isOpen_Q γ)).mem_nhds hp)).differentiableAt (by simp)
  have e : ∀ j k : Fin 3, CurvatureEstimates.pd k.succ (flowForm a γ j.succ) p =
      pd k (a (timeOf p) γ j) (placeOf p) := fun j k => pd_comp_timePlace_succ (hd j) k
  rw [CurvatureEstimates.curv, e, e]
  rfl

/-- The flow equation for the curvature on four-space. -/
theorem sum_smul_curv_zero (hp : p ∈ cylinder (Y.Q γ)) (i : Fin 3) :
    ∑ j, Y.N γ (placeOf p) i j • CurvatureEstimates.curv fibBracket (flowForm a γ) 0 j.succ p =
      -CurvatureEstimates.curv fibBracket (flowForm a γ) (i + 1).succ (i + 2).succ p := by
  simp only [ha.curv_flowForm_zero hp, ha.curv_flowForm_succ hp]
  exact ha.eqn _ hp.1 γ i _ hp.2

/-- The flow equation, covariantly differentiated on four-space. -/
theorem covD_curv_succ (hp : p ∈ cylinder (Y.Q γ)) (μ : Fin 4) (i : Fin 3) :
    covD fibBracket (flowForm a γ) μ
        (CurvatureEstimates.curv fibBracket (flowForm a γ) (i + 1).succ (i + 2).succ) p =
      -∑ j, (CurvatureEstimates.pd μ (fun q => Y.N γ (placeOf q) i j) p •
          CurvatureEstimates.curv fibBracket (flowForm a γ) 0 j.succ p +
        Y.N γ (placeOf p) i j • covD fibBracket (flowForm a γ) μ
          (CurvatureEstimates.curv fibBracket (flowForm a γ) 0 j.succ) p) := by
  have hΩ := isOpen_cylinder (Y.isOpen_Q γ)
  have hE : ∀ j, DifferentiableAt ℝ
      (CurvatureEstimates.curv fibBracket (flowForm a γ) 0 (Fin.succ j)) p := fun j =>
    CurvatureEstimates.differentiableAt_of_contDiffOn hΩ
      (CurvatureEstimates.contDiffOn_curv hΩ (ha.contDiffOn_flowForm γ) _ _) hp
  have hN : ∀ j, DifferentiableAt ℝ (fun q => Y.N γ (placeOf q) i j) p := fun j =>
    (((Y.N_smooth γ i j).contDiffAt ((Y.isOpen_Q γ).mem_nhds hp.2)).differentiableAt
      (by simp)).comp p placeOf.differentiableAt
  have h : EqOn (fun q => ∑ j, Y.N γ (placeOf q) i j •
      CurvatureEstimates.curv fibBracket (flowForm a γ) 0 j.succ q)
      (fun q => -CurvatureEstimates.curv fibBracket (flowForm a γ) (i + 1).succ (i + 2).succ q)
      (cylinder (Y.Q γ)) := fun q hq => ha.sum_smul_curv_zero hq i
  have h' := covD_congr (β := fibBracket) (a := flowForm a γ) hΩ h hp μ
  rw [covD_neg, CurvatureEstimates.covD_sum _ fun j _ => (hN j).fun_smul (hE j)] at h'
  rw [eq_comm, ← neg_inj] at h'
  simp only [neg_neg] at h'
  rw [h']
  exact congrArg Neg.neg
    (Finset.sum_congr rfl fun j _ => CurvatureEstimates.covD_smul (hN j) (hE j) μ)

/-- The divergence equation of the curvature of a flow. -/
theorem div_curv (hp : p ∈ cylinder (Y.Q γ)) (k : Fin 4) :
    ∑ i, ∑ l, cylinderCoeff (Y.N γ) i l p • covD fibBracket (flowForm a γ) l
        (CurvatureEstimates.curv fibBracket (flowForm a γ) i k) p =
      ∑ q, ∑ r, cylinderLower (Y.N γ) k q r p •
        CurvatureEstimates.curv fibBracket (flowForm a γ) q r p := by
  have hΩ := isOpen_cylinder (Y.isOpen_Q γ)
  set A := flowForm a γ
  set F := CurvatureEstimates.curv fibBracket A with hF
  set D := covD fibBracket A with hD
  have hN : ∀ i j, DifferentiableAt ℝ (fun y => Y.N γ y i j) (placeOf p) := fun i j =>
    ((Y.N_smooth γ i j).contDiffAt ((Y.isOpen_Q γ).mem_nhds hp.2)).differentiableAt (by simp)
  have hsw : ∀ μ i j, D μ (F i j) p = -D μ (F j i) p := fun μ i j => by
    rw [hD, ← CurvatureEstimates.covD_neg, hF,
      funext (CurvatureEstimates.curv_swap (β := fibBracket) (a := A) i j)]
  have hdiag : ∀ μ i, D μ (F i i) p = 0 := fun μ i => by
    have h : F i i = fun _ => 0 := funext fun q => by simp [F, CurvatureEstimates.curv, fibBracket]
    rw [h, hD, CurvatureEstimates.covD_zero]
  have hb : ∀ i j l, D i (F j l) p + D j (F l i) p + D l (F i j) p = 0 := fun i j l =>
    covD_curv_cyclic hΩ (ha.contDiffOn_flowForm γ) hp i j l
  have hq : ∀ l q : Fin 3, D l.succ (F (q + 1).succ (q + 2).succ) p =
      -∑ j, (pd l (fun y => Y.N γ y q j) (placeOf p) • F 0 j.succ p +
        Y.N γ (placeOf p) q j • D l.succ (F 0 j.succ) p) := fun l q => by
    refine (ha.covD_curv_succ hp l.succ q).trans ?_
    simp only [pd_comp_placeOf_succ (hN _ _)]
    rfl
  refine Fin.cases ?_ (fun m => ?_) k
  · -- the time component: the Bianchi identity of the slices
    have hs : ∑ l : Fin 3, D l.succ (F (l + 1).succ (l + 2).succ) p = 0 := by
      rw [Fin.sum_univ_three]
      exact hb 1 2 3
    simp only [hq, Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_add_distrib] at hs
    simp only [Fin.sum_univ_succ (n := 3), cylinderCoeff, cylinderLower, Fin.cases_zero,
      Fin.cases_succ, if_true, Fin.succ_ne_zero, if_false, zero_smul, Finset.sum_const_zero,
      add_zero, hdiag, smul_zero, zero_add, hsw _ _ 0, smul_neg, Finset.sum_smul]
    rw [← eq_neg_iff_add_eq_zero] at hs
    simp only [neg_zero, zero_add, Finset.sum_const_zero, Finset.sum_neg_distrib]
    have e : ∑ i, ∑ l : Fin 3, Y.N γ (placeOf p) i l • D l.succ (F 0 i.succ) p =
        ∑ l : Fin 3, ∑ i, Y.N γ (placeOf p) l i • D l.succ (F 0 i.succ) p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
        rw [Y.N_symm γ (placeOf p) i l]
    rw [e, ← hs, Finset.sum_comm]
  · -- a component of place
    have h0 : ∀ q : Fin 3, ∑ j, Y.N γ (placeOf p) q j • D 0 (F 0 j.succ) p =
        D (q + 2).succ (F 0 (q + 1).succ) p - D (q + 1).succ (F 0 (q + 2).succ) p := fun q => by
      have h := ha.covD_curv_succ hp 0 q
      simp only [pd_comp_placeOf_zero (hN _ _), zero_smul, zero_add] at h
      have h' := hb 0 (q + 1).succ (q + 2).succ
      rw [hsw _ (q + 2).succ 0] at h'
      have h'' : D 0 (F (q + 1).succ (q + 2).succ) p =
          -∑ j, Y.N γ (placeOf p) q j • D 0 (F 0 j.succ) p := h
      rw [h''] at h'
      linear_combination (norm := module) -(1 : ℝ) • h'
    have e1 : ∀ l, D l (F (m + 1).succ m.succ) p = -D l (F (m + 2 + 1).succ (m + 2 + 2).succ) p :=
      fun l => by
      rw [hsw, show m + 2 + 1 = m by rw [add_assoc]; exact add_zero m,
        show m + 2 + 2 = m + 1 by rw [add_assoc]; rfl]
    have e2 : ∀ l, D l (F (m + 2).succ m.succ) p = D l (F (m + 1 + 1).succ (m + 1 + 2).succ) p :=
      fun l => by
      rw [show m + 1 + 1 = m + 2 by rw [add_assoc]; rfl,
        show m + 1 + 2 = m by rw [add_assoc]; exact add_zero m]
    simp only [Fin.sum_univ_succ (n := 3), cylinderCoeff, cylinderLower, Fin.cases_zero,
      Fin.cases_succ, if_true, Fin.succ_ne_zero, if_false, zero_smul, Finset.sum_const_zero,
      add_zero, zero_add]
    rw [sum_fin_three_rotate _ m]
    simp only [hdiag, smul_zero, Finset.sum_const_zero, zero_add, e1, e2, hq]
    refine Eq.trans ?_ (det_smul_add_eq (Y.N_symm γ (placeOf p)) (fun j => F 0 j.succ p)
      (fun j => D 0 (F 0 j.succ) p) (fun l j => D l.succ (F 0 j.succ) p)
      (fun l q j => pd l (fun y => Y.N γ y q j) (placeOf p)) h0 m)
    simp only [Finset.sum_sub_distrib, smul_neg, neg_neg, Finset.sum_neg_distrib]
    abel

end Model.IsFlow

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι) {γ : ι}

/-- The matrices of the metric have positive determinant. -/
theorem det_N_pos {x : Coord} (hx : x ∈ Y.Q γ) : 0 < (Y.N γ x).det := by
  suffices h : (Y.N γ x).PosDef from h.det_pos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.ext fun i j => by simpa using Y.N_symm γ x j i) fun ξ hξ => ?_
  refine lt_of_lt_of_eq (Y.N_pos γ x hx ξ hξ) ?_
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- On a compact part of a coordinate system the matrices of the metric are uniformly positive
and their determinants are bounded below. -/
theorem exists_ellipticity {L : Set Coord} (hL : IsCompact L) (hLQ : L ⊆ Y.Q γ) :
    ∃ μ > 0, ∀ x ∈ L, μ ≤ (Y.N γ x).det ∧
      ∀ ξ : Fin 3 → ℝ, μ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, Y.N γ x i j * ξ i * ξ j := by
  have hN : ∀ i j, ContinuousOn (fun x => Y.N γ x i j) L := fun i j =>
    (Y.N_smooth γ i j).continuousOn.mono hLQ
  obtain ⟨d, hd, hdL⟩ := hL.exists_forall_le' (f := fun x => (Y.N γ x).det) (a := 0)
    (by simp only [Matrix.det_fin_three]; fun_prop) fun x hx => Y.det_N_pos (hLQ hx)
  have hq : ContinuousOn (fun q : Coord × (Fin 3 → ℝ) =>
      ∑ i, ∑ j, Y.N γ q.1 i j * q.2 i * q.2 j) (L ×ˢ Metric.sphere 0 1) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((((hN i j).comp continuous_fst.continuousOn fun q hq => hq.1).mul
      ((continuous_apply i).comp continuous_snd).continuousOn).mul
        ((continuous_apply j).comp continuous_snd).continuousOn)
  obtain ⟨m, hm, hmq⟩ := (hL.prod (isCompact_sphere _ _)).exists_forall_le' (a := 0) hq
    fun q hq => Y.N_pos γ q.1 (hLQ hq.1) q.2 fun h => by
      simpa [h] using hq.2
  refine ⟨min d (m / 3), lt_min hd (by positivity), fun x hx =>
    ⟨(min_le_left _ _).trans (hdL x hx), fun ξ => ?_⟩⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h := hmq (x, ‖ξ‖⁻¹ • ξ) ⟨hx, by simp [norm_smul, hn.ne']⟩
  have h2 : ∑ i, ξ i ^ 2 ≤ 3 * ‖ξ‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => show ξ i ^ 2 ≤ ‖ξ‖ ^ 2 from ?_).trans_eq (by simp)
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
  have h3 : m * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, Y.N γ x i j * ξ i * ξ j :=
    calc m * ‖ξ‖ ^ 2
        ≤ (∑ i, ∑ j, Y.N γ x i j * (‖ξ‖⁻¹ • ξ) i * (‖ξ‖⁻¹ • ξ) j) * ‖ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
  have h4 : min d (m / 3) * ∑ i, ξ i ^ 2 ≤ m / 3 * (3 * ‖ξ‖ ^ 2) :=
    mul_le_mul (min_le_right _ _) h2 (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  linarith

/-- The second order coefficients are smooth over the coordinate system. -/
theorem contDiffOn_cylinderCoeff (i l : Fin 4) :
    ContDiffOn ℝ ∞ (cylinderCoeff (Y.N γ) i l) (placeOf ⁻¹' Y.Q γ) := by
  have hN : ∀ i j, ContDiffOn ℝ ∞ (fun p => Y.N γ (placeOf p) i j) (placeOf ⁻¹' Y.Q γ) :=
    fun i j => (Y.N_smooth γ i j).comp placeOf.contDiff.contDiffOn fun _ hp => hp
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun l' => ?_) l
    · have hdet : ContDiffOn ℝ ∞ (fun p => (Y.N γ (placeOf p)).det) (placeOf ⁻¹' Y.Q γ) := by
        simp only [Matrix.det_fin_three]
        fun_prop
      exact hdet.congr fun p _ => by simp [cylinderCoeff]
    · exact contDiffOn_const.congr fun p _ => by
        simp [cylinderCoeff, Fin.succ_ne_zero]; rfl
  · exact Fin.cases contDiffOn_const (fun l' => hN i' l') l

/-- The coefficients of the divergence are smooth over the coordinate system. -/
theorem contDiffOn_cylinderLower (k q r : Fin 4) :
    ContDiffOn ℝ ∞ (cylinderLower (Y.N γ) k q r) (placeOf ⁻¹' Y.Q γ) := by
  have hN : ∀ i j, ContDiffOn ℝ ∞ (fun p => Y.N γ (placeOf p) i j) (placeOf ⁻¹' Y.Q γ) :=
    fun i j => (Y.N_smooth γ i j).comp placeOf.contDiff.contDiffOn fun _ hp => hp
  have hd : ∀ l i j, ContDiffOn ℝ ∞ (fun p => pd l (fun y => Y.N γ y i j) (placeOf p))
      (placeOf ⁻¹' Y.Q γ) := fun l i j =>
    (contDiffOn_pd (Y.isOpen_Q γ) (Y.N_smooth γ i j) l).comp placeOf.contDiff.contDiffOn
      fun _ hp => hp
  by_cases hq : q = 0
  · subst hq
    refine Fin.cases contDiffOn_const (fun j => ?_) r
    refine Fin.cases ?_ (fun m => ?_) k
    · exact (ContDiffOn.sum (s := Finset.univ) fun l _ => hd l l j).congr fun p _ => by
        simp [cylinderLower]
    · refine (ContDiffOn.sum (s := Finset.univ) fun l _ =>
        ((hN (m + 1) l).mul (hd l (m + 2) j)).sub ((hN (m + 2) l).mul (hd l (m + 1) j))).congr
        fun p _ => ?_
      simp [cylinderLower]
  · exact contDiffOn_const.congr fun p _ => if_neg hq

/-- On a bounded part of four-space over a compact part of a coordinate system, the time
translates of a flow form a uniformly elliptic system with uniformly smooth coefficients. -/
theorem IsFlow.exists_isSystem {Y : Model ι} {a : ℝ → ι → Fin 3 → Coord → Fib} (ha : Y.IsFlow a)
    {U K : Set (Space 4)} (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    (hKQ : K ⊆ cylinder (Y.Q γ)) :
    ∃ μ, IsSystem fibBracket U (fun _ : Ici (0 : ℝ) => cylinderCoeff (Y.N γ))
      (fun _ => cylinderLower (Y.N γ))
      (fun c i p => flowForm a γ i (p + join c 0)) μ := by
  have hΩ : IsOpen (placeOf ⁻¹' Y.Q γ) := (Y.isOpen_Q γ).preimage placeOf.continuous
  have hKΩ : K ⊆ placeOf ⁻¹' Y.Q γ := fun p hp => (hKQ hp).2
  have hshift : ∀ c : Ici (0 : ℝ), ∀ p ∈ U, p + join c 0 ∈ cylinder (Y.Q γ) := fun c p hp =>
    ⟨by rw [map_add, timeOf_join]; exact add_pos_of_pos_of_nonneg (hKQ (hUK hp)).1 c.2,
      by rw [map_add, placeOf_join, add_zero]; exact (hKQ (hUK hp)).2⟩
  have hcur : ∀ (c : Ici (0 : ℝ)) i j,
      CurvatureEstimates.curv fibBracket (fun i p => flowForm a γ i (p + join c 0)) i j =
        fun p => CurvatureEstimates.curv fibBracket (flowForm a γ) i j (p + join c 0) :=
    fun c i j => funext fun p => covTensor_comp_add fibBracket (flowForm a γ) _ 0 ![i, j] p
  obtain ⟨μ, hμ, hμL⟩ :=
    Y.exists_ellipticity (γ := γ) (hK.image placeOf.continuous) (image_subset_iff.2 hKΩ)
  refine ⟨μ, hU, fun c i => (ha.contDiffOn_flowForm γ i).comp
      (contDiff_id.add contDiff_const).contDiffOn (hshift c),
    fun i l => unifSmooth_of_isCompact hK hUK hKΩ hΩ (Y.contDiffOn_cylinderCoeff i l),
    fun k q r => unifSmooth_of_isCompact hK hUK hKΩ hΩ (Y.contDiffOn_cylinderLower k q r),
    fun c i l p _ => ?_, hμ, fun c p hp ξ => ?_, fun c k p hp => ?_⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun l' => ?_) l <;> simp [cylinderCoeff, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun l' => ?_) l
      · simp [cylinderCoeff, Fin.succ_ne_zero]
      · simp [cylinderCoeff, Y.N_symm γ (placeOf p) i' l']
  · obtain ⟨hdet, hN⟩ := hμL _ (mem_image_of_mem placeOf (hUK hp))
    simp only [cylinderCoeff, Fin.sum_univ_succ (n := 3), Fin.cases_zero, Fin.cases_succ,
      if_true, Fin.succ_ne_zero, if_false, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    nlinarith [hN fun i => ξ i.succ, mul_le_mul_of_nonneg_right hdet (sq_nonneg (ξ 0))]
  · have hd : ∀ l i, covD fibBracket (fun i p => flowForm a γ i (p + join c 0)) l
        (CurvatureEstimates.curv fibBracket (fun i p => flowForm a γ i (p + join c 0)) i k) p =
        covD fibBracket (flowForm a γ) l
          (CurvatureEstimates.curv fibBracket (flowForm a γ) i k) (p + join c 0) := fun l i => by
      simp only [covD, hcur, CurvatureEstimates.pd_comp_add]
    have hpl : placeOf (p + join c 0) = placeOf p := by rw [map_add, placeOf_join, add_zero]
    simp only [hd]
    simp only [hcur]
    have h := ha.div_curv (hshift c p hp) k
    simp only [cylinderCoeff, cylinderLower, hpl] at h
    simp only [cylinderCoeff, cylinderLower]
    exact h

end Model

end Gauge.CylinderDecay

end
