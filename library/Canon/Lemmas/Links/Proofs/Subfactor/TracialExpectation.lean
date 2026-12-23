import Canon.Lemmas.Subfactor.TowerOfTracialData
import Canon.Lemmas.Subfactor.TraceExpectationChoice

/-!
# Conditional expectations of tracial data

For a star-algebra of operators with a tracial state, `TracialData.expect A` maps operators of the
Gelfand–Naimark–Segal space to the von Neumann algebra of a star-subalgebra `A`.  It is the
trace-preserving conditional expectation in the sense of `Subfactor.IsTraceExpectation`: a map
satisfies that condition exactly when it agrees with `TracialData.expect A` on the von Neumann
algebra of the construction.

## Main results

* `isTraceExpectation_iff_eqOn_expect`: the two notions agree.
-/

open scoped InnerProductSpace

universe u

namespace Published.Links.TracialExpectation

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  (D : TracialData H₀) (A : StarSubalgebra ℂ D.alg)

open TracialData

/-- The map `TracialData.expect A` is the conditional expectation, in the sense of
`Subfactor.IsTraceExpectation`, of the von Neumann algebra of the construction onto that of `A`. -/
theorem isTraceExpectation_expect :
    Subfactor.IsTraceExpectation D.vecTr (D.subAlg A).toStarSubalgebra D.vnAlg.toStarSubalgebra
      (D.expect A) := by
  have hτ := D.isTrace_vnAlg
  have hle := subAlg_le_vnAlg (D := D) A
  refine ⟨hle, fun x hx => ?_, fun a ha b hb => hτ.mul_comm ha hb, fun y hy hy0 => ?_⟩
  · have hxV : x ∈ D.vnAlg := hx
    have hEx : D.expect A x ∈ D.subAlg A := hτ.traceExpectation_mem hle hxV
    refine ⟨hEx, fun z hz => ?_⟩
    exact (hτ.mul_comm (hle hz) (hle hEx)).trans
      ((hτ.traceExpectation_mul hle hxV hz).trans (hτ.mul_comm hxV (hle hz)))
  · have hne : y D.Ω ≠ 0 := fun h => hy0 (D.eq_zero_of_apply_Ω_eq_zero hy h)
    exact ⟨‖y D.Ω‖ ^ 2, pow_pos (norm_pos_iff.mpr hne) 2, inner_Ω_star_mul_self y⟩

/-- **Trace-preserving conditional expectations.**  A map satisfies
`Subfactor.IsTraceExpectation`, for the von Neumann algebra of the construction and that of `A`,
exactly when it agrees with `TracialData.expect A` on the larger algebra. -/
theorem isTraceExpectation_iff_eqOn_expect (E : (D.Space →L[ℂ] D.Space) → D.Space →L[ℂ] D.Space) :
    Subfactor.IsTraceExpectation D.vecTr (D.subAlg A).toStarSubalgebra D.vnAlg.toStarSubalgebra E ↔
      ∀ x ∈ D.vnAlg, E x = D.expect A x := by
  have hF := isTraceExpectation_expect D A
  refine ⟨fun hE x hx => ?_, fun h => ⟨hF.le, fun x hx => ?_, hF.tr_mul_comm,
    hF.tr_star_mul_self_pos⟩⟩
  · exact (hF.apply_eq_of_forall_tr_mul hx (hE.apply_mem x hx).1 (hE.apply_mem x hx).2).symm
  · rw [h x hx]
    exact hF.apply_mem x hx

end Published.Links.TracialExpectation
