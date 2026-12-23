import Canon.Lemmas.InfinityCat.PrLDuality.HomUniversal

/-!
# Naturality of the arrows of `arrowsFrom`

An edge of `arrowsFrom f` gives a commutative square in the homotopy category: the image of its
edge of objects followed by the arrow of its end is the arrow of its start followed by its edge of
targets.

## Main results

* `InfinityCat.arrowsFromEdge`: the arrow of a vertex, with its ends.
* `InfinityCat.homMk_map_base_comp_arrowsFromEdge`: the square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}} {f : C ⟶ D}

/-- The universal edge of the interval. -/
noncomputable def intervalEdge : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- The start of the homotopy of a map to `arrowsFrom f`. -/
theorem homotopy_app_zero {Z : SSet.{u}} (s : Z ⟶ arrowsFrom f) {d : SimplexCategoryᵒᵖ}
    (z : Z.obj d) (t : (Δ[1] : SSet.{u}).obj d) (ht : t = endSimplex d 0) :
    (arrowsFrom.homotopy s).app d (z, t) = f.app d ((arrowsFrom.base f).app d (s.app d z)) := by
  subst ht
  exact congrArg (fun φ : Z ⟶ D => φ.app d z) (arrowsFrom.ι₀_homotopy s)

/-- The end of the homotopy of a map to `arrowsFrom f`. -/
theorem homotopy_app_one {Z : SSet.{u}} (s : Z ⟶ arrowsFrom f) {d : SimplexCategoryᵒᵖ}
    (z : Z.obj d) (t : (Δ[1] : SSet.{u}).obj d) (ht : t = endSimplex d 1) :
    (arrowsFrom.homotopy s).app d (z, t) = (arrowsFrom.π f).app d (s.app d z) := by
  subst ht
  exact congrArg (fun φ : Z ⟶ D => φ.app d z) (arrowsFrom.ι₁_homotopy s)

/-- The arrow of a vertex of `arrowsFrom f`, as an edge from the value at its object to its
target. -/
noncomputable def arrowsFromEdge (z : (arrowsFrom f) _⦋0⦌) :
    Edge (f.app _ ((arrowsFrom.base f).app _ z)) ((arrowsFrom.π f).app _ z) :=
  ((LocalizationExistence.pairEdge (Edge.id z) intervalEdge).map
    (arrowsFrom.homotopy (𝟙 (arrowsFrom f)))).ofEq
    (homotopy_app_zero (𝟙 _) z _ (SSet.stdSimplex.ext _ _ fun _ => rfl))
    (homotopy_app_one (𝟙 _) z _ (SSet.stdSimplex.ext _ _ fun _ => rfl))

/-- The simplex of the arrow. -/
theorem arrowsFromEdge_edge (z : (arrowsFrom f) _⦋0⦌) : (arrowsFromEdge z).edge = vertexArrow z := by
  refine Eq.trans ?_ (vertexArrow_app (𝟙 (arrowsFrom f)) z).symm
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (arrowsFrom.homotopy (𝟙 (arrowsFrom f))).app _
    ((arrowsFrom f).map φ.op z, SSet.yonedaEquiv (𝟙 Δ[1]))) (Subsingleton.elim _ _)

/-- **Naturality of the arrows**: the image of the edge of objects followed by the arrow of the
end is the arrow of the start followed by the edge of targets. -/
theorem homMk_map_base_comp_arrowsFromEdge [Quasicategory D] {z z' : (arrowsFrom f) _⦋0⦌}
    (g : Edge z z') :
    HomotopyCategory.homMk ((g.map (arrowsFrom.base f)).map f).toTruncated ≫
        HomotopyCategory.homMk (arrowsFromEdge z').toTruncated =
      HomotopyCategory.homMk (arrowsFromEdge z).toTruncated ≫
        HomotopyCategory.homMk (g.map (arrowsFrom.π f)).toTruncated := by
  refine HoCat.square_congr (LocalizationExistence.homMk_square
    (arrowsFrom.homotopy (𝟙 (arrowsFrom f))) g intervalEdge) ?_ rfl rfl ?_
  · exact homotopy_app_zero (𝟙 _) g.edge _ (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · exact homotopy_app_one (𝟙 _) g.edge _ (SSet.stdSimplex.ext _ _ fun _ => rfl)

end InfinityCat
