import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineStack

/-!
# Affine maps are schematic

The base changes of an affine map to affine schemes are affine schemes.  So affine maps are
separated, and smooth schematic if their base changes are smooth.

## Main results

* `FurtherNotions.isSeparatedMap_of_isAffineMorphism`
* `FurtherNotions.isSmoothSchematic_of_isAffineMorphismWith`
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] {V X : Prestack k} {f : V ⟶ X}

/-- **Affine maps are separated.** -/
theorem isSeparatedMap_of_isAffineMorphism (hf : IsAffineMorphism (Prestack.Hom.points f)) :
    Prestack.IsSeparatedMap f :=
  isAffineMorphismWith_diagonal_baseChange hf

/-- **Affine maps with smooth base changes are smooth schematic.** -/
theorem isSmoothSchematic_of_isAffineMorphismWith [Algebra ℚ k] (hf : IsAffineMorphismWith X.proj
    {e | animatedAlgebras.IsSmooth e} (Prestack.Hom.points f)) : Prestack.IsSmoothSchematic f := by
  have := hf.quasicategory
  have := quasicategory_of_leftFibrations X.property
  refine ⟨isSeparatedMap_of_isAffineMorphism fun x => (hf.exists_initial x).imp fun _ h => h.1,
    fun x => ?_⟩
  obtain ⟨c, hc, hs⟩ := hf.exists_initial x
  exact ⟨isDerivedStack_of_isStronglyInitial (leftFibrations_baseChange V.property _ x) hc,
    PUnit, fun _ => Set.univ,
    fun _ => ⟨fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
      ⟨c, fun _ => trivial⟩, hc.fullSubcomplex _, hs⟩, fun _ _ => ⟨⟨⟩, trivial⟩⟩

end FurtherNotions

end
