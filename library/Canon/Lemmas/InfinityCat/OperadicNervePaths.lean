/-
The path of a homotopy in the operadic nerve.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# The path of a homotopy in the operadic nerve

* `InfinityCat.OperadicNerve.homotopy_injective`: the 2-simplex of a path of morphisms of
  families determines the path.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The edge of a path of morphisms determines the path. -/
theorem pathEdge_injective {X Y : Fam U hC} {f g : X ⟶ Y} :
    Function.Injective (Fam.pathEdge : Path f g → _) := fun _ _ h =>
  TopCat.pathEquiv.symm.injective
    ((TopCat.toSSetObjEdgeEquiv (X := TopCat.of (X ⟶ Y))).symm.injective (SSet.Edge.ext h))

/-- The simplex of a path of morphisms determines the path. -/
theorem homotopy_injective {X Y : Fam U hC} {e h : X ⟶ Y} {γ γ' : Path e h}
    (hγ : homotopy γ = homotopy γ') : γ = γ' := by
  have he := pathEdge_injective (CoherentNerve.triangle_injective h (𝟙 Y)
    (Fam.δ_zero_pathEdge _) (Fam.δ_zero_pathEdge _) hγ)
  exact Path.ext (congrArg (fun p : Path e (h ≫ 𝟙 Y) => (p : unitInterval → (X ⟶ Y))) he)

end InfinityCat.OperadicNerve
