import Canon.HigherFusion.Ribbon.OrientedTangle

/-!
# The values of the diagram of tangles at standard cells

The diagram of oriented framed tangles on cells and tubes agrees with the triple simplicial space
of these tangles: its value at the standard cell of a multi-index is the part of the level of that
multi-index whose tangles fill boxes over the standard intervals.

## Main results

* `HigherFusion.OrientedTang.onCells.existsUnique_reading_eq_iff`
-/

open CategoryTheory Simplicial Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- A simplex of the level `k` of the space of oriented framed tangles is read off from exactly one
simplex of the diagram of tangles at the standard cell of `k` if its intervals are the standard
ones, and from none otherwise. -/
theorem OrientedTang.onCells.existsUnique_reading_eq_iff (k : Fin 3 → SimplexCategory) (n : ℕ)
    (σ : OrientedTangSimplex (fun i => (k i).len) n) :
    (∃! F, (OrientedTang.onCells.reading k).app (op ⦋n⦌) F = σ) ↔
      ∀ i, σ.I i = HigherTangle.standardIntervals _ n := by
  constructor
  · rintro ⟨F, rfl, -⟩ i
    exact congrFun (F.2.1 n (OrderHom.const _ 0) OrderHom.id) i
  · intro hσ
    refine ⟨⟨fun p _ η => σ.spatial η, fun p θ η => funext fun i => ?_,
      fun p q α θ η => (OrientedTangSimplex.spatial_comp α η σ).symm⟩,
      OrientedTangSimplex.spatial_id σ, ?_⟩
    · exact congrArg (IntSimplex.spatial (η : Fin (p + 1) → Fin (n + 1))) (hσ i)
    · intro (F : TangleFamily (Cell.standard fun i => (k i).len) n) hF
      refine TangleFamily.ext' fun p θ η => ?_
      have hθ : θ = (OrderHom.const (Fin (n + 1)) (0 : Fin 1)).comp η :=
        OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _)
      subst hθ
      exact (F.2.2 n p η (OrderHom.const _ 0) OrderHom.id).symm.trans
        (congrArg (OrientedTangSimplex.spatial η) hF)

end HigherFusion
