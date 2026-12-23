import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ConeExtension

/-!
# Images of coCartesian lifts

Two coCartesian lifts of one edge with the same source differ by an equivalence.

## Main results

* `InfinityCat.isCoCartesianEdge_app_of_lift`: a map that keeps one coCartesian lift of an edge
  keeps all of them.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- Two coCartesian lifts of the same edge with the same source differ by an equivalence; so a map
that sends one of them to a coCartesian edge does the same with the other. -/
theorem isCoCartesianEdge_app_of_lift {Y V R S : SSet.{u}} {r : Y ⟶ R} {q : V ⟶ S} (t : Y ⟶ V)
    [InnerFibration r] [InnerFibration q] [Quasicategory R] [Quasicategory S] {e e₀ : Y _⦋1⦌}
    (he : IsCoCartesianEdge r e) (he₀ : IsCoCartesianEdge r e₀)
    (h₀ : IsCoCartesianEdge q (t.app _ e₀)) (hs : Y.δ 1 e = Y.δ 1 e₀)
    (hr : r.app _ e₀ = r.app _ e) : IsCoCartesianEdge q (t.app _ e) := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := he₀.exists_two_simplex e hs (R.σ 1 (r.app _ e₀))
    (δ_comp_σ_succ_apply (i := 1) _) ((δ_comp_σ_self_apply (i := 1) _).trans hr)
  have hc : IsCoCartesianEdge r (Y.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle ‹_› σ (h₂.symm ▸ he₀) (h₁.symm ▸ he)
  obtain ⟨I⟩ := hc.invStruct_of_degenerate (s := R.δ 0 (r.app _ e₀)) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)
  rw [← h₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle ‹_› (t.app _ σ) ?_ ?_
  · rw [← δ_naturality_apply, h₂]
    exact h₀
  · rw [← δ_naturality_apply]
    exact isCoCartesianEdge_of_invStruct q ⟨(I.map t).ofEq rfl⟩

end InfinityCat
