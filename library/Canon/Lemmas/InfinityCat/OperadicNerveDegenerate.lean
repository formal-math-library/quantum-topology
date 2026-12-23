/-
Degenerate edges of the operadic nerve of a topological category.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# Degenerate edges of the operadic nerve

* `InfinityCat.OperadicNerve.σ_zero_vertex`: the degenerate edge at the vertex of a family is
  the edge of its identity.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The degenerate edge at the vertex of a family is the edge of its identity. -/
theorem σ_zero_vertex (X : Fam U hC) : (OperadicNerve U hC).σ 0 (vertex X) = edge (𝟙 X) :=
  (SSet.σ_naturality_apply (CoherentNerve.ofNerve (Fam U hC)) (0 : Fin 1)
    (nerveEquiv.symm X)).symm.trans (congrArg _ (nerve.σ_zero_nerveEquiv_symm X))

end InfinityCat.OperadicNerve
