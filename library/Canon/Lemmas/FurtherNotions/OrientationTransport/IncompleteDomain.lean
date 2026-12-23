/-
A bijective bounded operator onto a Hilbert space from a space which is not complete.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Domains which are not complete

On a space of infinite dimension there is a linear functional which is not continuous.  Its graph is
projected to the space by a bijective bounded operator, but it is not complete.

## Main results

* `FurtherNotions.OrientationTransport.exists_not_continuous`: functionals which are not continuous.
* `FurtherNotions.OrientationTransport.exists_bijective_not_completeSpace`: such an operator onto the
  space of square summable sequences.
-/

open Module

namespace FurtherNotions.OrientationTransport

/-- On a space of infinite dimension there is a functional which is not continuous. -/
theorem exists_not_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E) : ∃ f : E →ₗ[ℝ] ℝ, ¬ Continuous f := by
  let b := Basis.ofVectorSpace ℝ E
  have : Infinite (Basis.ofVectorSpaceIndex ℝ E) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hE (Module.Finite.of_basis b)
  let u := Infinite.natEmbedding (Basis.ofVectorSpaceIndex ℝ E)
  let f := b.constr ℝ fun i => ((Function.invFun u i : ℕ) : ℝ) * ‖b i‖
  refine ⟨f, fun hf => ?_⟩
  let g : E →L[ℝ] ℝ := ⟨f, hf⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖g‖
  have h := g.le_opNorm (b (u n))
  have h1 : g (b (u n)) = n * ‖b (u n)‖ := by
    refine (b.constr_basis ℝ _ _).trans ?_
    rw [Function.leftInverse_invFun u.injective n]
  rw [h1, norm_mul, norm_norm, Real.norm_natCast] at h
  exact hn.not_ge (le_of_mul_le_mul_right h (norm_pos_iff.2 (b.ne_zero (u n))))

/-- There is a bijective bounded operator onto the space of square summable sequences from a normed
space which is not complete. -/
theorem exists_bijective_not_completeSpace : ∃ (X : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2 × ℝ))
    (j : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2), Function.Bijective j ∧ ¬ CompleteSpace X := by
  have hE : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := fun h =>
    have h1 := (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)).orthonormal.linearIndependent
    have := h1.finite_of_isNoetherian
    not_finite ℕ
  obtain ⟨f, hf⟩ := exists_not_continuous hE
  let j := (ContinuousLinearMap.fst ℝ (lp (fun _ : ℕ => ℝ) 2) ℝ).comp f.graph.subtypeL
  have hj : Function.Bijective j := by
    refine ⟨fun x y h => Subtype.ext (Prod.ext h ?_), fun x => ⟨⟨(x, f x), rfl⟩, rfl⟩⟩
    have h1 := (f.mem_graph_iff x.1).1 x.2
    exact h1.trans ((congrArg f h).trans ((f.mem_graph_iff y.1).1 y.2).symm)
  refine ⟨f.graph, j, hj, fun _ => ?_⟩
  let e := ContinuousLinearEquiv.ofBijective j (LinearMap.ker_eq_bot.2 hj.1)
    (LinearMap.range_eq_top.2 hj.2)
  refine hf (((continuous_snd.comp continuous_subtype_val).comp e.symm.continuous).congr
    fun x => ?_)
  have h1 : (e.symm x).1.1 = x := e.apply_symm_apply x
  exact ((f.mem_graph_iff _).1 (e.symm x).2).trans (congrArg f h1)

end FurtherNotions.OrientationTransport
