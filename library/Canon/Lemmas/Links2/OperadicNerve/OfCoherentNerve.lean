import Canon.AlgebraicTopology.Quasicategory.Operad.Btop
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# The coherent nerve of a topological category inside its operadic nerve

Let `C` be a topological category with underlying sets and maps `U`, in which the underlying maps
of the morphisms are injective.  An object of `C` is a family with one member, so the homotopy
coherent nerve of `C` maps to the operadic nerve, over the pointed set `⟨1⟩`.

## Main definitions and results

* `Published2.OperadicNerve.ofCoherentNerve`: the map to the operadic nerve.
* `Published2.OperadicNerve.ofCoherentNerve_comp_proj`: it lies over `⟨1⟩`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

namespace Published2.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

/-- The morphism of one-member families that a morphism of `C` gives depends continuously on
it. -/
theorem continuous_single_map (X Y : C) :
    Continuous fun f : X ⟶ Y => (Fam.single (hC := hC) hinj).map f :=
  Continuous.subtype_mk (continuous_pi fun _ =>
    continuous_inr.comp (continuous_sigmaMk (σ := fun _ : Fin 1 => (X ⟶ Y)))) _

/-- The map from the homotopy coherent nerve of `C` to the operadic nerve given by the continuous
functor that sends an object of `C` to the family with this one member. -/
noncomputable def ofCoherentNerve :
    letI := EnrichedCategory.ofContinuousComp C hC
    topCoherentNerve C ⟶ OperadicNerve U hC :=
  letI := EnrichedCategory.ofContinuousComp C hC
  letI := EnrichedCategory.ofContinuousComp (Fam U hC) Fam.continuous_comp_hom
  topCoherentNerve.map (C := C) (D := Fam U hC) (EnrichedFunctor.ofContinuousMap hC
    Fam.continuous_comp_hom (Fam.single hinj) (continuous_single_map hinj))

/-- The simplices of one-member families lie over the pointed set `⟨1⟩`. -/
theorem ofCoherentNerve_comp_proj :
    letI := EnrichedCategory.ofContinuousComp C hC
    ofCoherentNerve (hC := hC) hinj ≫ proj U hC = SSet.const (NFin.pt 1) := by
  let _ := EnrichedCategory.ofContinuousComp C hC
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun i j h => heq_of_eq ?_)
  refine funext fun (k : Fin 1) => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine (congrArg (fun f => Fam.Hom.index f (0 : Fin 1)) ((CoherentNerve.underlying_map
    (show EnrichedFunctor SSet _ (Fam U hC) from (ofCoherentNerve hinj).app d S)
    (CoherentNerve.edgePath ⟨i⟩ ⟨j⟩ (ULift.up_le.{0, u}.2 (leOfHom h)))).trans
      (Fam.homEquiv'_symm_eq _))).trans ?_
  rfl

end Published2.OperadicNerve
