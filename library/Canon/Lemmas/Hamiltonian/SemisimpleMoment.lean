/-
Moment maps of semisimple groups are determined by the action.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.Lemmas.Lie.Cohomology.Whitehead
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.MomentMap

/-!
# Moment maps of semisimple groups

The Lie algebra of a semisimple group is perfect, so that its moment map is determined by the
action.  A linear map that commutes with the action and respects the bracket up to a factor respects
the moment map up to that factor.

## Main results

* `HamiltonianAction.map_comoment_eq_smul`: moment maps of semisimple groups correspond.
-/

noncomputable section

open HopfAlgebra

namespace HamiltonianAction

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {G : ComplexAlgebraicGroup}

/-- **Moment maps of semisimple groups correspond.** -/
theorem map_comoment_eq_smul [LieAlgebra.IsSemisimple ℂ G.LieAlg] {a : HamiltonianAction P G}
    {b : HamiltonianAction Q G} {L : A →ₗ[ℂ] B} (hL : Function.Surjective L) {c : ℂ} (hc : c ≠ 0)
    (hb : ∀ x y, c • L (P.bracket x y) = Q.bracket (L x) (L y))
    (ha : ∀ g x, L (a.act g x) = b.act g (L x)) (ξ : G.LieAlg) :
    L (a.comoment ξ) = c • b.comoment ξ := by
  have key : ∀ ξ y, Q.bracket (L (a.comoment ξ)) y = c • Q.bracket (b.comoment ξ) y := fun ξ y ↦ by
    obtain ⟨x, rfl⟩ := hL y
    rw [← hb, a.bracket_comoment, b.bracket_comoment,
      FurtherTheorems.MooreTachikawa.formAction_comm ha]
  have hξ : ξ ∈ LieAlgebra.derivedSeries ℂ G.LieAlg 1 :=
    LieAlgebra.IsKilling.derivedSeries_one_eq_top ℂ G.LieAlg ▸ LieSubmodule.mem_top ξ
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hξ
  induction hξ using Submodule.span_induction with
  | mem ξ hξ =>
    obtain ⟨η, -, ζ, -, rfl⟩ := hξ
    refine smul_right_injective B hc ?_
    show c • L (a.comoment ⁅η, ζ⁆) = c • c • b.comoment ⁅η, ζ⁆
    rw [a.comoment_lie, b.comoment_lie, hb, key, Q.bracket_swap, key, Q.bracket_swap]
    simp only [smul_neg, neg_neg]
  | zero => simp
  | add ξ η _ _ hξ hη => rw [map_add, map_add, map_add, smul_add, hξ, hη]
  | smul z ξ _ hξ => rw [map_smul, map_smul, map_smul, hξ, smul_comm]

end HamiltonianAction

end
