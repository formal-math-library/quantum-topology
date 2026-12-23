import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

/-!
# Two interior simplices of the simplicial interval

`Δ[1]` has two `2`-simplices off its boundary, the
degeneracies `(0, 1, 1)` and `(0, 0, 1)` of its edge. They give non-base simplices of the sphere
spectrum whose coordinates can be told apart.
-/

universe u

open CategoryTheory Simplicial SSet

namespace FoundationalLemmas.Symmetric

/-- The interior `2`-simplex `(0, 1, 1)` of `Δ[1]`. -/
def earlyEdge : (Δ[1] : SSet.{u}).obj (Opposite.op ⦋2⦌) :=
  SSet.stdSimplex.objMk ⟨fun i => if i = 0 then 0 else 1, by decide⟩

/-- The interior `2`-simplex `(0, 0, 1)` of `Δ[1]`. -/
def lateEdge : (Δ[1] : SSet.{u}).obj (Opposite.op ⦋2⦌) :=
  SSet.stdSimplex.objMk ⟨fun i => if i = 2 then 1 else 0, by decide⟩

/-- `(0, 1, 1)` is off the boundary of `Δ[1]`. -/
theorem earlyEdge_interior : CubeInterior (Opposite.op ⦋2⦌) earlyEdge.{u} :=
  fun hb => hb fun i => by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

/-- `(0, 0, 1)` is off the boundary of `Δ[1]`. -/
theorem lateEdge_interior : CubeInterior (Opposite.op ⦋2⦌) lateEdge.{u} :=
  fun hb => hb fun i => by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

/-- The two simplices differ in their middle vertex. -/
theorem earlyEdge_ne_lateEdge : earlyEdge.{u} ≠ lateEdge.{u} := fun h => by
  have := congrArg (fun t : (Δ[1] : SSet.{u}).obj (Opposite.op ⦋2⦌) =>
    (SSet.stdSimplex.objEquiv t).toOrderHom 1) h
  exact absurd this (show ((if (1 : Fin 3) = 0 then 0 else 1 : Fin 2)) ≠
    (if (1 : Fin 3) = 2 then 1 else 0) by decide)

end FoundationalLemmas.Symmetric
