/-
The index of an operator which is complex linear up to a compact operator.
-/
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Complex
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Intertwined

/-!
# The index of an almost complex linear operator

A Fredholm operator which is complex linear up to a limit of operators of finite rank has the index
of its complex linear part, so the real index is even.

## Main results

* `FurtherProofs.PropertyP.IsAlmostComplex.even_index`: the index is even.
-/

open ContinuousLinearMap (IsFredholm)

namespace FurtherProofs.PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
  {T : E →L[ℝ] F}

/-- **The index of an almost complex linear operator is even.** -/
theorem IsAlmostComplex.even_index (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (h : IsAlmostComplex J J' T) (hT : IsFredholm T) : Even T.toLinearMap.index := by
  have h1 : complexPart J J' T - T ∈ approximable E F := by
    simpa using neg_mem (sub_complexPart_mem hJ' h)
  obtain ⟨hP, hi⟩ :=
    FloerAnalysis.isFredholm_add_compact hT (isCompactOperator_of_mem_approximable h1)
  rw [add_sub_cancel] at hP hi
  set P := complexPart J J' T
  have hc : ∀ x, P (J x) = J' (P x) := DFunLike.congr_fun (complexPart_comp hJ hJ' T)
  have hJJ : ∀ x, J (J x) = -x := DFunLike.congr_fun hJ
  have hJJ' : ∀ x, J' (J' x) = -x := DFunLike.congr_fun hJ'
  have := hP.finite_ker
  have : FiniteDimensional ℝ (F ⧸ P.range) := hP.finite_coker
  have hk : ∀ x ∈ P.ker, J x ∈ P.ker := fun x hx => by
    show P (J x) = 0
    rw [hc, show P x = 0 from hx, map_zero]
  have hr : P.range ≤ P.range.comap J'.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨J x, hc x⟩
  rw [← hi, LinearMap.index_eq_finrank_sub]
  refine Even.sub ?_ ?_
  · exact_mod_cast LinearMap.even_finrank_of_comp_self_eq_neg_id (J.toLinearMap.restrict hk)
      (LinearMap.ext fun x => Subtype.ext (hJJ x))
  · refine (Int.even_coe_nat _).2 (LinearMap.even_finrank_of_comp_self_eq_neg_id
      (P.range.mapQ P.range J'.toLinearMap hr) (LinearMap.ext fun x => ?_))
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact congrArg P.range.mkQ (hJJ' x)

end FurtherProofs.PropertyP
