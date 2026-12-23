/-
Flows of bounded derivations of commutative Banach algebras.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Flows of bounded derivations

A bounded derivation `D` of a commutative Banach algebra has the flow `exp (t D)` of automorphisms.
Products of elements that are moved independently by the flow are smooth in the times.
-/

open scoped ContDiff

noncomputable section

namespace FurtherNotions.DerivationFlow

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (D : A →L[ℝ] A)

/-- The flow of a bounded linear map. -/
def flow (t : ℝ) : A →L[ℝ] A := NormedSpace.exp (t • D)

omit [CompleteSpace A] in
theorem flow_zero : flow D 0 = ContinuousLinearMap.id ℝ A := by
  rw [flow, zero_smul ℝ D, NormedSpace.exp_zero]
  rfl

theorem flow_add (s t : ℝ) (a : A) : flow D (s + t) a = flow D t (flow D s a) := by
  let _ : NormedAlgebra ℚ (A →L[ℝ] A) := NormedAlgebra.restrictScalars ℚ ℝ (A →L[ℝ] A)
  have h : Commute (t • D) (s • D) := ContinuousLinearMap.ext fun a => by simp [smul_comm s t]
  rw [add_comm, flow, add_smul t s D, NormedSpace.exp_add_of_commute h]
  rfl

theorem contDiff_flow (a : A) : ContDiff ℝ ∞ fun t => flow D t a := by
  have h : ContDiff ℝ ∞ fun t : ℝ => NormedSpace.exp (t • D) :=
    contDiff_iff_contDiffAt.2 fun t => (NormedSpace.exp_analytic (𝕂 := ℝ) (t • D)).contDiffAt.comp t
      (contDiff_id.smul contDiff_const).contDiffAt
  exact h.clm_apply contDiff_const

theorem flow_comm (a : A) (t : ℝ) : flow D t (D a) = D (flow D t a) := by
  have := (hasDerivAt_exp_smul_const D t).unique (hasDerivAt_exp_smul_const' D t)
  exact congrArg (fun f : A →L[ℝ] A => f a) this

theorem hasDerivAt_flow (a : A) (t : ℝ) : HasDerivAt (fun t => flow D t a) (flow D t (D a)) t := by
  simpa [flow] using (hasDerivAt_exp_smul_const D t).clm_apply (hasDerivAt_const t a)

/-- The flow can be differentiated along with a curve. -/
theorem hasDerivAt_flow_sub {c : ℝ → A} {c' : A} {t : ℝ} (hc : HasDerivAt c c' t) (s : ℝ) :
    HasDerivAt (fun u => flow D (s - u) (c u)) (flow D (s - t) (c' - D (c t))) t := by
  rw [map_sub, sub_eq_neg_add]
  exact (HasDerivAt.comp_const_sub s t (hasDerivAt_exp_smul_const D (s - t))).clm_apply hc

/-- The flow scales eigenvectors by the exponential. -/
theorem flow_eigenvector {a : A} {c : ℝ} (h : D a = c • a) (t : ℝ) :
    flow D t a = Real.exp (c * t) • a := by
  have h' (u : ℝ) := hasDerivAt_flow_sub D
    ((HasDerivAt.exp (HasDerivAt.const_mul c (hasDerivAt_id u))).smul_const a) t
  have h0 := is_const_of_deriv_eq_zero (fun u => (h' u).differentiableAt) (fun u => by
    rw [(h' u).deriv, map_smul, h, smul_smul]; simp) 0 t
  simpa [flow_zero] using h0

/-- Products of elements moved by the flow are smooth in the times. -/
theorem contDiff_prod_flow {k : ℕ} (a : Fin k → A) :
    ContDiff ℝ ∞ (fun x : Fin k → EuclideanSpace ℝ (Fin 1) => ∏ j, flow D (x j 0) (a j)) ∧
      ∀ x j i, fderiv ℝ (fun x : Fin k → EuclideanSpace ℝ (Fin 1) => ∏ j, flow D (x j 0) (a j)) x
        (Pi.single j (EuclideanSpace.single i 1)) =
          ∏ l, flow D (x l 0) (Function.update a j (D (a j)) l) := by
  let L (j : Fin k) : (Fin k → EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp (ContinuousLinearMap.proj j)
  refine ⟨contDiff_prod fun j _ => (contDiff_flow D (a j)).comp (L j).contDiff, fun x j i => ?_⟩
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (x := x) fun j _ =>
    (hasDerivAt_flow D (a j) (x j 0)).hasFDerivAt.comp x (L j).hasFDerivAt
  refine (congrArg (fun f => f (Pi.single j (EuclideanSpace.single i 1))) h.fderiv).trans ?_
  rw [sum_apply, Finset.sum_eq_single j (fun l _ hl => ?_) (by simp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
  · have h0 : L j (Pi.single j (EuclideanSpace.single i 1)) = 1 := by
      simp [L, Subsingleton.elim i 0]
    refine congrArg₂ _ (Finset.prod_congr rfl fun l hl => ?_) ?_
    · rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rfl
    · simp [h0]
  · have h0 : L l (Pi.single j (EuclideanSpace.single i 1)) = 0 := by
      simp [L, Pi.single_eq_of_ne hl]
    simp [h0]

variable {D} (hD : ∀ a b, D (a * b) = D a * b + a * D b)
include hD

theorem flow_mul (t : ℝ) (a b : A) : flow D t (a * b) = flow D t a * flow D t b := by
  have h (u : ℝ) := hasDerivAt_flow_sub D ((hasDerivAt_flow D a u).mul (hasDerivAt_flow D b u)) t
  have h0 := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => by
    rw [(h u).deriv, Pi.mul_apply, hD, flow_comm, flow_comm, sub_self, map_zero]) 0 t
  simpa [flow_zero] using h0

theorem flow_one (t : ℝ) : flow D t 1 = 1 := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  have h0 := is_const_of_deriv_eq_zero (fun u => (hasDerivAt_flow D 1 u).differentiableAt)
    (fun u => by rw [(hasDerivAt_flow D 1 u).deriv, h1, map_zero]) t 0
  simpa [flow_zero] using h0

end FurtherNotions.DerivationFlow
