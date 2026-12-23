/-
Paths of bounded operators which commute with an operator over a line up to bounded terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Inverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Turned

/-!
# Operators which commute with the inverse of a Green operator

Let `R` be the inverse of an operator `d/dt + A` over the line.  Paths of bounded operators `b` of
the values may commute with `d/dt + A` up to bounded terms `c`.  Sums and products of such paths are
such paths.  They give turns and complex structures.

## Main definition

* `FurtherProofs.InstantonKnot.CommutesUpTo R b c`: the paths `b` and their terms `c`.

## Main results

* `FurtherProofs.InstantonKnot.CommutesUpTo.mul`: products.
* `FurtherProofs.InstantonKnot.CommutesUpTo.isTurn`: invertible paths are turns.
* `FurtherProofs.InstantonKnot.CommutesUpTo.isComplexFor`: complex structures.
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {b b' c c' : ℝ →ᵇ H →L[ℝ] H}

/-- The operators `b` commute with `R⁻¹` up to the terms `c`. -/
def CommutesUpTo (R : PathOperator H) (b c : ℝ →ᵇ H →L[ℝ] H) : Prop :=
  ∀ f, R (fibreMul volume 2 b f + fibreMul volume 2 c (R f)) = fibreMul volume 2 b (R f)

/-- It is enough to know this on a dense set. -/
theorem commutesUpTo_of_dense {S : Set (SquarePaths H)} (hS : Dense S) (h : ∀ f ∈ S,
    R (fibreMul volume 2 b f + fibreMul volume 2 c (R f)) = fibreMul volume 2 b (R f)) :
    CommutesUpTo R b c :=
  hS.induction h (isClosed_eq (by fun_prop) (by fun_prop))

theorem fibreMul_add_apply (b b' : ℝ →ᵇ H →L[ℝ] H) (f : SquarePaths H) :
    fibreMul volume 2 (b + b') f = fibreMul volume 2 b f + fibreMul volume 2 b' f := by
  rw [map_add, add_apply]

/-- Terms are given by their products with paths. -/
theorem fibreMul_injective :
    Function.Injective (fibreMul (V := H) (U := H) (volume : Measure ℝ) 2) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  ext t x
  have h1 : MemLp (fun t : ℝ => (1 + t ^ 2)⁻¹ • x) 2 := by
    have h2 : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun t => (by positivity : (1 + t ^ 2) ≠ 0)
    refine (ContinuousLinearMap.toSpanSingleton ℝ x).comp_memLp'
      ((memLp_two_iff_integrable_sq h2.aestronglyMeasurable).2 ?_)
    refine integrable_inv_one_add_sq.mono' (h2.pow 2).aestronglyMeasurable (.of_forall fun t => ?_)
    have h3 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_of_le_one (by positivity) h3 two_ne_zero
  have h2 : (fun t => b t x) =ᵐ[volume] fun _ => 0 := by
    have h3 := coeFn_fibreMul b (h1.toLp _)
    rw [hb] at h3
    filter_upwards [h3, h1.coeFn_toLp, Lp.coeFn_zero H 2 (volume : Measure ℝ)] with t h3 h4 h5
    rw [h4, map_smul, zero_apply, h5] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (by positivity)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).1 h2) t

namespace CommutesUpTo

theorem one : CommutesUpTo R 1 0 := fun f => by
  rw [fibreMul_one, fibreMul_one, map_zero, zero_apply, add_zero]

theorem add (h : CommutesUpTo R b c) (h' : CommutesUpTo R b' c') :
    CommutesUpTo R (b + b') (c + c') := fun f => by
  rw [fibreMul_add_apply, fibreMul_add_apply, fibreMul_add_apply, ← h, ← h', ← map_add]
  congr 1
  abel

theorem smul (h : CommutesUpTo R b c) (a : ℝ) : CommutesUpTo R (a • b) (a • c) := fun f => by
  rw [map_smul, map_smul, smul_apply, smul_apply, smul_apply, ← smul_add, map_smul, h]

/-- **Products** of operators which commute up to terms. -/
theorem mul (h : CommutesUpTo R b c) (h' : CommutesUpTo R b' c') :
    CommutesUpTo R (b * b') (b * c' + c * b') := fun f => by
  have h1 := h (fibreMul volume 2 b' f + fibreMul volume 2 c' (R f))
  rw [h' f, map_add (fibreMul volume 2 b), ← fibreMul_mul, ← fibreMul_mul, ← fibreMul_mul,
    ← fibreMul_mul] at h1
  rw [← h1, fibreMul_add_apply, add_assoc]

/-- The terms are unique. -/
theorem term_unique (h : CommutesUpTo R b c) (h' : CommutesUpTo R b c')
    (hR : IsInverse R) : c = c' := by
  refine fibreMul_injective (ContinuousLinearMap.ext fun f => ?_)
  refine hR.denseRange.induction_on (p := fun f => fibreMul volume 2 c f = fibreMul volume 2 c' f) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  exact add_left_cancel (hR.injective ((h f).trans (h' f).symm))

/-- **Invertible paths** are turns. -/
theorem isTurn {U : (ℝ →ᵇ H →L[ℝ] H)ˣ} (h : CommutesUpTo R U.1 c) (h' : CommutesUpTo R U⁻¹.1 c')
    (hR : IsInverse R) : IsTurn R U c := by
  have h1 := h.mul h'
  rw [Units.mul_inv] at h1
  have h2 : U.1 * c' + c * U⁻¹.1 = 0 := h1.term_unique one hR
  have h3 (t : ℝ) := DFunLike.congr_fun U.mul_inv t
  have h4 (t : ℝ) := DFunLike.congr_fun U.inv_mul t
  have h5 (t : ℝ) := DFunLike.congr_fun h2 t
  exact ⟨fun f => (h f).symm, ⟨U⁻¹.1, c', h3, h4, h5, fun f => (h' f).symm⟩⟩

/-- **Complex structures.** -/
theorem isComplexFor {J C : H →L[ℝ] H} (h : CommutesUpTo R (.const ℝ J) (.const ℝ C))
    (hJ : J ∘L J = -.id ℝ H) (hR : IsInverse R) : IsComplexFor R J C where
  comp_self := hJ
  comp_comm := by
    have h1 : BoundedContinuousFunction.const ℝ J * .const ℝ J = (-1 : ℝ) • 1 := by
      ext t x
      exact (DFunLike.congr_fun hJ x).trans (by simp)
    have h2 := h.mul h
    rw [h1] at h2
    have h3 := DFunLike.congr_fun (h2.term_unique (one.smul (-1)) hR) (0 : ℝ)
    rw [smul_zero] at h3
    exact eq_neg_of_add_eq_zero_right h3
  comm f := by
    have h1 := h f
    rw [fibreMul_const, fibreMul_const, fibreMul_const, map_add] at h1
    exact sub_eq_iff_eq_add'.2 h1.symm

/-- The adjoints. -/
theorem adjoint [CompleteSpace H] (h : CommutesUpTo R b c) :
    CommutesUpTo (ContinuousLinearMap.adjoint R) (adjointTerm b) (-adjointTerm c) := fun f => by
  have h1 : R ∘L (fibreMul volume 2 b + fibreMul volume 2 c ∘L R) = fibreMul volume 2 b ∘L R :=
    ContinuousLinearMap.ext h
  have h2 := DFunLike.congr_fun (congrArg ContinuousLinearMap.adjoint h1) f
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, map_add,
    ContinuousLinearMap.adjoint_comp, adjoint_fibreMul, adjoint_fibreMul] at h2
  change fibreMul volume 2 (adjointTerm b) (ContinuousLinearMap.adjoint R f) +
    ContinuousLinearMap.adjoint R (fibreMul volume 2 (adjointTerm c)
      (ContinuousLinearMap.adjoint R f)) = ContinuousLinearMap.adjoint R _ at h2
  rw [map_neg, neg_apply, ← sub_eq_add_neg, map_sub]
  exact sub_eq_iff_eq_add.2 h2.symm

end CommutesUpTo

section Static

variable [CompleteSpace H] {G : H →L[ℝ] H}

/-- **Operators which depend on the time** and commute with static ones up to terms. -/
theorem commutesUpTo_timeGreen_of_hasDerivAt (hG : G.toLinearMap.IsSymmetric)
    (hb : ∀ t, HasDerivAt b (b' t) t) (h : ∀ t x, G (b t x + c t (G x)) = b t (G x)) :
    CommutesUpTo (timeGreen G) b (b' + c) := fun y => by
  have h1 (x : SquarePaths H) : G.compLpL 2 volume (fibreMul volume 2 b x +
      fibreMul volume 2 c (G.compLpL 2 volume x)) = fibreMul volume 2 b (G.compLpL 2 volume x) := by
    refine Lp.ext ?_
    filter_upwards [G.coeFn_compLpL (p := 2) (fibreMul volume 2 b x +
        fibreMul volume 2 c (G.compLpL 2 volume x)),
      Lp.coeFn_add (fibreMul volume 2 b x) (fibreMul volume 2 c (G.compLpL 2 volume x)),
      coeFn_fibreMul b x, coeFn_fibreMul c (G.compLpL 2 volume x), G.coeFn_compLpL (p := 2) x,
      coeFn_fibreMul b (G.compLpL 2 volume x)] with t h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, h4, h5, h6, h5, h]
  refine induction_staticMap hG (P := fun y => timeGreen G (fibreMul volume 2 b y +
    fibreMul volume 2 (b' + c) (timeGreen G y)) = fibreMul volume 2 b (timeGreen G y))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' hx => ?_) y
  have h2 := (hx.compLpL G).timeGreen_eq hG (y := x) rfl
  rw [add_comm] at h2
  rw [h2, ← ((hx.compLpL G).fibreMul hb).timeGreen_eq hG (h1 x), fibreMul_add_apply,
    map_add (fibreMul volume 2 b)]
  congr 1
  abel

/-- **Static operators.** -/
theorem commutesUpTo_timeGreen {B C : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric)
    (h : ∀ x, G (B x + C (G x)) = B (G x)) :
    CommutesUpTo (timeGreen G) (.const ℝ B) (.const ℝ C) := by
  simpa using commutesUpTo_timeGreen_of_hasDerivAt (b := .const ℝ B) (b' := 0) (c := .const ℝ C)
    hG (fun t => hasDerivAt_const t B) fun _ => h

end Static

end FurtherProofs.InstantonKnot
