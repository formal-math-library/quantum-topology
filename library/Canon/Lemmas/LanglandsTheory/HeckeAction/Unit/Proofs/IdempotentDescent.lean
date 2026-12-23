import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointBaseChange
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentCover
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentValues
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitArrow

/-!
# An idempotent sheaf which is the unit on flat coverings of the points has the class one

A coCartesian map of pairs exhibits its target as the base change of its source.  So a sheaf that
is its own square has the class one as soon as every dg point has a finite flat covering of its
algebra on which the base change of the value is the algebra.

## Main results

* `DerivedGeometry.SemifreePair.nonempty_baseChange_iso_unit`
* `LanglandsTheory.sheafClass_eq_one_of_idempotent_cover`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Along a coCartesian map of pairs into the algebra the source base changes to the algebra.** -/
theorem nonempty_baseChange_iso_unit {P Q : SemifreePair k} (f : P ⟶ Q)
    (hf : IsCoCartesianEdge (moduleFamilyProj k) (edge f))
    (hQ : Nonempty (moduleColour Q.alg Q.module ≅ 𝟙_ (HomotopyMod Q.alg))) :
    Nonempty (moduleColour Q.alg (P.module.baseChange (algMap f).hom) ≅
      𝟙_ (HomotopyMod Q.alg)) := by
  have hq := (isCoCartesianEdge_edge_proj_iff f).1 hf
  have := isIso_chainColourHom_of_bijective (R := Q.alg)
    (M := P.module.baseChange (algMap f).hom) (N := Q.module)
    (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))
    ((DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).1 hq)
  exact hQ.map fun i => asIso (chainColourHom (R := Q.alg)
    (M := P.module.baseChange (algMap f).hom) (N := Q.module)
    (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))) ≪≫ i

end DerivedGeometry.SemifreePair

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **An idempotent sheaf whose values are the algebra on finite flat coverings has the class
one.** -/
theorem sheafClass_eq_one_of_idempotent_cover {Y : Prestack k}
    (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (h : sheafClass x * sheafClass x = sheafClass x)
    (hcover : ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      ∃ (ι : Type u) (_ : Finite ι) (T : ι → {R : CommDGAlgCat.{u} k // IsSemifree R})
        (φ : ∀ i, (sheafPair x y).alg.1 ⟶ (T i).1), (∀ i, CommDGAlgCat.IsFlatMap (φ i)) ∧
        (∀ p : PrimeSpectrum (sheafPair x y).alg.1.zeroHomology, ∃ i,
          p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom)) ∧
        ∀ i, Nonempty (moduleColour (T i) ((sheafPair x y).module.baseChange (φ i).hom) ≅
          𝟙_ (HomotopyMod (T i)))) : sheafClass x = 1 :=
  sheafClass_eq_one_of_idempotent_values x (fun y => by
    obtain ⟨ι, _, T, φ, hflat, hspec, hone⟩ := hcover y
    exact nonempty_value_iso_of_idempotent_pair h y
      (nonempty_iso_unit_of_idempotent_cover φ hflat hspec _ hone)) h

end LanglandsTheory

end
