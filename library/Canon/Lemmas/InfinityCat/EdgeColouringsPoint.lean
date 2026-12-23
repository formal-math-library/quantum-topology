import Canon.Lemmas.InfinityCat.EdgeColourings
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# A vertex of the simplicial set of colourings of edges

The inclusion of a vertex in the simplicial set of colourings of edges is not an inner
fibration: a `2`-simplex whose two edges through the vertex `1` have the colour of the
degenerate edge at the chosen vertex, while its edge from `0` to `2` has the other colour,
is not constant, although its inner horn is.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The vertex of the simplicial set of colourings of edges at which the degenerate edge has
the colour `false`. -/
def edgeColourings.base : edgeColourings _⦋0⦌ := fun _ ↦ false

/-- The inclusion of the vertex `edgeColourings.base` in the simplicial set of colourings of
edges is not an inner fibration: the constant horn `Λ[2, 1]` extends to a `2`-simplex whose
edge from `0` to `2` has the colour `true`, and this `2`-simplex does not come from the
point. -/
theorem not_innerFibration_const_edgeColourings :
    ¬ InnerFibration (SSet.const edgeColourings.base : (Δ[0] : SSet.{0}) ⟶ edgeColourings) := by
  intro h
  have hl : HasLiftingProperty (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).ι
      (SSet.const edgeColourings.base : (Δ[0] : SSet.{0}) ⟶ edgeColourings) :=
    h.mem _ (innerHornInclusions.intro (n := 0) 1 (by decide) (by decide))
  have he : stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3)) ∉
      (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
    rw [mem_horn_iff, not_not, stdSimplex.coe_asOrderHom_objEquiv_symm, SimplexCategory.coe_δ,
      Fin.range_succAbove, Set.compl_union_self]
  obtain ⟨σ, hσ, hcol⟩ := exists_ι_comp_eq Λ[2, 1] (SSet.const edgeColourings.base) true
  have sq : CommSq (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      ((Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ Δ[0]) Λ[2, 1].ι
      (SSet.const edgeColourings.base) σ := ⟨hσ.symm⟩
  have h1 := hcol _ he
  rw [← sq.fac_right] at h1
  exact Bool.noConfusion h1

end InfinityCat
