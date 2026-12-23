import Canon.Lemmas.Links2.ManifoldSpace.Family

/-!
# A point that runs through the line

The point that comes in from one end of the line at the time zero and leaves at the other end at the
time one is a continuous family of submanifolds of the line, which is empty at both times.
-/

open Set HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

/-- A point that runs through the line from one end to the other, and is absent at the times zero and
one. -/
theorem isStructuredFamily_point (n : ℕ∞) : IsStructuredFamily n 0 univ
    (fun _ : Unit => (⊥ : Submodule ℝ ℝ))
      fun t : ℝ => {z : ℝ × Unit | t * (1 - t) * z.1 = 2 * t - 1} := by
  have hM (t : ℝ) : Prod.fst '' {z : ℝ × Unit | t * (1 - t) * z.1 = 2 * t - 1} =
      {x | t * (1 - t) * x = 2 * t - 1} := by
    ext x
    simp
  have hc : IsContinuousFamily n 0 univ fun t : ℝ =>
      Prod.fst '' {z : ℝ × Unit | t * (1 - t) * z.1 = 2 * t - 1} := by
    simp only [hM]
    refine isContinuousFamily_of_isFamilyEquation (fun _ => subset_univ _) (fun z hz _ => ?_)
      fun t x hx => ⟨1, fun t x _ => t * (1 - t) * x - (2 * t - 1), by simp,
        isFamilyEquation_of_contDiff (F := fun z _ => z.1 * (1 - z.1) * z.2 - (2 * z.1 - 1))
          (by fun_prop) ?_ ?_⟩
    · exact closure_minimal (fun _ hw => hw) (isClosed_eq
        (f := fun z : ℝ × ℝ => z.1 * (1 - z.1) * z.2) (g := fun z => 2 * z.1 - 1)
          (by fun_prop) (by fun_prop)) hz
    · have ht : t * (1 - t) ≠ 0 := fun h => by
        have h1 : 2 * t - 1 = 0 := by rw [← show _ = _ from hx, h, zero_mul]
        nlinarith
      have hd : HasFDerivAt (fun (y : ℝ) (_ : Fin 1) => t * (1 - t) * y - (2 * t - 1))
          (ContinuousLinearMap.pi fun _ => (t * (1 - t)) • ContinuousLinearMap.id ℝ ℝ) x :=
        hasFDerivAt_pi.2 fun _ => ((hasFDerivAt_id x).const_mul _).sub_const _
      intro w
      refine ⟨(t * (1 - t))⁻¹ * w 0, ?_⟩
      rw [hd.fderiv]
      funext i
      simp only [ContinuousLinearMap.coe_pi', smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, Subsingleton.elim i 0, mul_inv_cancel_left₀ ht]
    · exact Filter.Eventually.of_forall fun z => by simp [funext_iff, sub_eq_zero]
  exact ⟨fun _ _ => rfl, hc, fun _ O hO => Filter.Eventually.of_forall fun _ _ _ =>
    mem_of_mem_nhds hO, fun {t x _} hx => Submodule.finrank_eq_zero.1
      (finrank_tangentSpace (hc.isSubmanifold t) ⟨_, hx, rfl⟩)⟩

end Published2.ManifoldSpace
