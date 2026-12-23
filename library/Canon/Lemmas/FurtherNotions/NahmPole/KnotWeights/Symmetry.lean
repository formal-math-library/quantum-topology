/-
The symmetry of the roots of the system of a model along a straight knot.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Basic

/-!
# The symmetry of the roots

The symbol along the knot maps the solutions to those of the adjoint system, and the adjoint symbol
of the radius maps these back to solutions of another degree.  So the adjoint system has the same
roots, and they are symmetric about `-1`.

## Main results

* `KapustinWitten.KnotEstimate.System.HasRoot.symm`: the symmetry.
* `KapustinWitten.KnotEstimate.System.hasRoot_of_adjointSystem`: the roots of the adjoint system.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : System F} {d : ℝ}

/-- The formal adjoint on the three coordinates is the negative of the adjoint system. -/
theorem opThreeAdj_eq_neg (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) :
    S.opThreeAdj u x = -S.adjointSystem.opThree u x := by
  simp [opThreeAdj, opThree, spatialAdj, spatial, adjointSystem, Fin.sum_univ_three, add_comm]

/-- The adjoint system after the symbol along the knot. -/
theorem opThreeAdj_symbol {u : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} (hx : x ∈ upperThree)
    (hu : DifferentiableAt ℝ u x) :
    S.opThreeAdj (fun y => S.symbol 0 (u y)) x = -S.symbol 0 (S.opThree u x) := by
  have e : fderiv ℝ (fun y => S.symbol 0 (u y)) x = S.symbol 0 ∘L fderiv ℝ u x :=
    ((S.symbol 0).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  simp only [opThreeAdj, opThree, e, ContinuousLinearMap.comp_apply, S.spatialAdj_symbol, map_sum,
    map_add, S.anticomm x hx, neg_add, neg_neg]

/-- Roots of the system are roots of the adjoint system. -/
theorem HasRoot.adjoint (h : S.HasRoot d) : S.adjointSystem.HasRoot d := by
  obtain ⟨u, hu, hhom, heq, ⟨δ, hδ, C, hC⟩, x, hx, hux⟩ := h
  refine ⟨fun y => S.symbol 0 (u y), (S.symbol 0).contDiff.comp_contDiffOn hu,
    fun c hc y hy => by simp only [hhom c hc y hy, map_smul], fun y hy => ?_,
    ⟨δ, hδ, C, fun y hy h1 h2 => (S.norm_symbol 0 _).trans_le (hC y hy h1 h2)⟩, x, hx,
    fun h0 => hux (norm_eq_zero.1 ((S.norm_symbol 0 _).symm.trans (norm_eq_zero.2 h0)))⟩
  rw [← neg_eq_zero, ← opThreeAdj_eq_neg, opThreeAdj_symbol hy
    ((hu.contDiffAt (isOpen_upperThree.mem_nhds hy)).differentiableAt (by simp)), heq y hy,
    map_zero, neg_zero]

/-- The roots of the adjoint system are roots of the system. -/
theorem hasRoot_of_adjointSystem (h : S.adjointSystem.HasRoot d) : S.HasRoot d :=
  S.adjointSystem_adjointSystem ▸ h.adjoint

/-- **The roots are symmetric about `-1`.** -/
theorem HasRoot.symm (h : S.HasRoot d) : S.HasRoot (-2 - d) := by
  obtain ⟨u, hu, hhom, heq, hedge, x, hx, hux⟩ := h.adjoint
  obtain ⟨w, hw, hwhom, hweq, hwedge, h0⟩ := S.exists_opThree_eq_zero hu hhom
    (fun y hy => by rw [opThreeAdj_eq_neg, heq y hy, neg_zero]) hedge
  exact ⟨w, hw, hwhom, hweq, hwedge, x, hx, fun h => hux (h0 x hx h)⟩

end KapustinWitten.KnotEstimate.System

end
