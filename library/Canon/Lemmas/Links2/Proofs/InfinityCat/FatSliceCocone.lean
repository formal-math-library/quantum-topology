import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointSlice
import Canon.InfinityFoundations.MappingSpace.Proofs
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CoCartesianSlice
import Canon.Published2.InfinityCat.FatSliceCocone

/-!
# The cocone of the fat slice under a vertex

The proofs define the tautological cylinder of the fat slice under a vertex three times, as
`InfinityCat.altSlice.eval`, `InfinityCat.altSlice.cylinder` and
`InfinityCat.altSlice.pointCylinder`.  It is the official cocone
`Published2.InfinityCat.altSliceCocone` of the diagram that consists of the vertex, without the
factor `Δ[0]`.

## Main results

* `Published2.Links.InfinityCat.altSliceCocone_const`: the first of the three.
* `Published2.Links.InfinityCat.altSliceCocone_const_eq_cylinder`,
  `Published2.Links.InfinityCat.altSliceCocone_const_eq_pointCylinder`: the two others.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace Published2.Links.InfinityCat

open Published2.InfinityCat
open _root_.InfinityCat InfinityFoundations

variable {C : SSet.{u}} (s : C _⦋0⦌)

/-- The cocone of the fat slice under a vertex is its tautological family of arrows. -/
theorem altSliceCocone_const :
    altSliceCocone (SSet.const s : Δ[0] ⟶ C) = (snd Δ[0] _ ▷ Δ[1]) ≫ altSlice.eval s := by
  ext n ⟨⟨x, z⟩, e⟩
  refine Eq.trans ?_ (uncurry_app_of_eq (fatSliceUnderArrow (SSet.const s)) z
    (prismUnder n.unop ≫ z.1.1) rfl e).symm
  exact congrArg (fun x => z.1.1.app n ((x, stdSimplex.objEquiv.symm (𝟙 n.unop)), e))
    (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The cocone of the fat slice under a vertex is its tautological cylinder. -/
theorem altSliceCocone_const_eq_cylinder :
    altSliceCocone (SSet.const s : Δ[0] ⟶ C) = (snd Δ[0] _ ▷ Δ[1]) ≫ altSlice.cylinder s := by
  ext n ⟨⟨x, z⟩, e⟩
  exact congrArg (fun x => z.1.1.app n ((x, stdSimplex.objEquiv.symm (𝟙 n.unop)), e))
    (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The cocone of the fat slice under a vertex is the cylinder that runs from the vertex to the
apexes. -/
theorem altSliceCocone_const_eq_pointCylinder :
    altSliceCocone (SSet.const s : Δ[0] ⟶ C) = (snd Δ[0] _ ▷ Δ[1]) ≫ altSlice.pointCylinder s := by
  ext n ⟨⟨x, z⟩, e⟩
  exact congrArg (fun x => z.1.1.app n ((x, stdSimplex.objEquiv.symm (𝟙 n.unop)), e))
    (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))

end Published2.Links.InfinityCat
