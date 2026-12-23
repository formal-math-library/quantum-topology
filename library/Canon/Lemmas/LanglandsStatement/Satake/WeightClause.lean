import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.LanglandsStatement.Satake.WeightDecomposition

/-!
# Weight functors from the vanishing on each cell

For a connected reductive group the vanishing of the compactly supported cohomology of a Satake
module off the degree of each semi-infinite cell gives, with the facts behind Poincaré duality,
the bijections to the closures and the splitting of cohomology by weights.

## Main results

* `MatrixRealisation.bijective_weightFunctorToClosure_and_exists_split_of_vanishing`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory Opposite
  ClassicalLanglands.ProperComparison DirectSum

universe u w

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k)
  (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    ∃ adj : Q.holPush g ⊣ Q.holPull g, IsIso adj.unit)
  (closedDual : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    Nonempty (Q.holDual X ⋙ Q.holPush g ≅ (Q.holPush g).op ⋙ Q.holDual Y))
  (graphComp : ∀ {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)),
    IsClosedImmersion (toSchemeHom g) →
    Nonempty (Q.holPush g ⋙ Q.holPush (pullbackSnd (toPoint Y) (toPoint Z)) ≅
      Q.holPush (g ≫ pullbackSnd (toPoint Y) (toPoint Z))))
  (smoothDual : ∀ {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ),
    SmoothOfRelativeDimension d (toSchemeHom f) →
    Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
      (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj))
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

include closedAdj closedDual graphComp smoothDual hG in
/-- **The second and third properties of weight functors from the first.** -/
theorem bijective_weightFunctorToClosure_and_exists_split_of_vanishing
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A)
    (hcell : ∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho →
      Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
        (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A)) :
    (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
          ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
          ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
            ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
              (l P.twoRho)).app A).hom a := by
  let _ : PartialOrder (X →+ ℤ) := P.dominanceOrder hG
  exact bijective_weightFunctorToClosure_and_exists_split Q closedAdj closedDual graphComp
    smoothDual ρ P N (ρ.disjoint_semiInfiniteCell hG P)
    (ρ.semiInfiniteClosure_eq_iUnion_cells hG P) (ρ.finite_setOf_semiInfiniteCell_nonempty hG P)
    (fun l m h => P.twoRho_ne_of_dominanceLE hG h.le h.ne)
    (ρ.schubertVariety_subset_iUnion_cells hG P) hA hcell

end LanglandsStatement.MatrixRealisation
