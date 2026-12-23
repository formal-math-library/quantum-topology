import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedValues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible

/-!
# The dual of a complex with a map to its inverse image

Let `φ : T ⟶ S` be a smooth map of quotient stacks, and `Λ` the constant `ℓ`-adic sheaf. On a closed
substack of `T`, let a twist of `Λ` have a map to the inverse image of a complex `K`, and let this
map lose only torsion of the maps from `K` to the shifts of `Λ`. Then, up to a kernel that a scalar
kills, the cohomology of the dual of `K` is a part of that of the direct image of the sections of
`Λ` with support in the closed substack.

## Main results

* `WebsterWilliamson.embedsUpTo_directImage`: the maps from a constant sheaf on a closed substack.
* `WebsterWilliamson.embedsUpTo_ext_directImage`: the dual of a complex.
-/

open CategoryTheory DerivedCategory Limits Opposite
open StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

theorem EmbedsUpTo.trans {A R : Type*} [Category* A] [Preadditive A] [CommRing R] [Linear R A]
    {r r' : R} {X Y Z : A} (h : EmbedsUpTo r X Y) (h' : EmbedsUpTo r' Y Z) :
    EmbedsUpTo (r * r') X Z := by
  obtain ⟨f, h⟩ := h
  obtain ⟨f', h'⟩ := h'
  refine ⟨f ≫ f', fun W g hg ↦ ?_⟩
  rw [mul_smul]
  exact h _ ((Linear.smul_comp ..).trans (h' _ ((Category.assoc ..).trans hg)))

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {φ : Map T S} (hφ : φ.IsSmooth) (U : OpenPart T)

/-- The cohomology of the direct image of the sections of a shifted complex with support in a closed
substack. -/
theorem nonempty_homology_directImage_iso (L : Plus (WeilSheaf T F R)) (j : ℤ) :
    Nonempty ((Plus.homologyFunctor _ 0).obj
        ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj
          ((Charts.closedPart F R U true).obj (L⟦j⟧))) ≅
      (Plus.homologyFunctor _ j).obj ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj
        ((Charts.closedPart F R U true).obj L))) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  let G := (inverseImage (F := F) hφ R).rightAdjoint
  let _ := G.rightDerivedPlusCommShift
  exact ⟨(Plus.homologyFunctor _ 0).mapIso
    ((Charts.closedPart F R U true ⋙ G.rightDerivedFunctorPlus).commShiftIso j |>.app L) ≪≫
      (homologyShiftIso _ j 0).app _ ≪≫
        eqToIso (congrArg (fun i ↦ (Plus.homologyFunctor _ i).obj _) (add_zero j))⟩

variable [IsDomain R] [CharZero R] {ℓ : ℕ}

/-- The maps from the constant `ℓ`-adic sheaf on a closed substack to the shifts of a constructible
sheaf, over the charts of the target. -/
theorem embedsUpTo_directImage (hℓ : ℓ ≠ 0) (u : Rˣ) {V : WeilSheaf T F R}
    (hV : IsConstructible ℓ V) (j : ℤ) : EmbedsUpTo (ℓ : R)
      (((mapsSheaf (etaleTopology S F) R (derivedFamily (pulledRestriction (etaleTopology T F) R
        (chartMap hφ)))).obj (((Plus.singleFunctor _ 0).obj V)⟦j⟧)).obj
          (op ((Charts.closedPart F R U false).obj ((Plus.singleFunctor _ 0).obj
            (locallyConstantSheaf F (adicQuotients ℓ R) (scalarAut _ u) ∅)))))
      ((unitTwist S F u⁻¹).obj ((Plus.homologyFunctor _ 0).obj
        ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj
          ((Charts.closedPart F R U true).obj (((Plus.singleFunctor _ 0).obj V)⟦j⟧))))) := by
  let L := ((Plus.singleFunctor _ 0).obj V)⟦j⟧
  let L' := (Charts.closedPart F R U true).obj L
  let O := locallyConstantSheaf (S := S) F (constantValues R) (scalarAut _ u) ∅
  let O' := locallyConstantSheaf (S := T) F (constantValues R) (scalarAut _ u) ∅
  let e : (inverseImage hφ R).obj O ≅ O' :=
    locallyConstantIso hφ _ fun p ↦ (locus_empty _).trans (locus_empty p).symm
  let D := mapsSheaf (etaleTopology S F) R (derivedFamily (pulledRestriction (etaleTopology T F) R
    (chartMap hφ)))
  obtain ⟨e₁⟩ := nonempty_mapsSheaf_closedPart_iso R U (chartMap hφ) L
  obtain ⟨e₂⟩ := nonempty_mapsSheaf_inverseImage_iso R hφ L'
  obtain ⟨e₃⟩ := nonempty_sheafMaps_constantValues_iso (S := S) (F := F) u
  refine (embedsUpTo_mapsSheaf_closedPart hℓ u U (chartMap hφ) hV j).of_iso (Iso.refl _) ?_
  exact e₁.app (op ((Plus.singleFunctor _ 0).obj O')) ≪≫
    (D.obj L').mapIso ((singlePlusIso (inverseImage hφ R)).app O ≪≫
      (Plus.singleFunctor _ 0).mapIso e).op ≪≫ e₂.app (op ((Plus.singleFunctor _ 0).obj O)) ≪≫
        e₃.app ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj L')

variable [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R] {K : Plus (WeilSheaf S F R)}
  {a i j : ℤ} {r : R} {u : Rˣ}

/-- **The dual of a complex** `K`, for a map to the inverse image of `K` that loses only torsion. -/
theorem embedsUpTo_ext_directImage (hij : i + a = j)
    (ν : ((Charts.closedPart F R U false).obj ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ R) (scalarAut _ u) ∅)))⟦a⟧ ⟶
        (inverseImage hφ R).mapDerivedPlus.obj K)
    (h : ∀ (X : Chart S F) (x : ((derivedRestriction _ R).obj X).obj K ⟶
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅))⟦j⟧),
      ((derivedFamily (pulledRestriction (etaleTopology T F) R (chartMap hφ))).obj X).map ν ≫
        ((derivedImageIso F R hφ).hom.app K).app X ≫ (inverseImage hφ R).mapDerivedPlus.map x = 0 →
          r • x = 0) :
    EmbedsUpTo (r * ℓ)
      (((sheafMaps (etaleTopology S F) R).obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅))⟦j⟧)).obj (op K))
      ((unitTwist S F u⁻¹).obj ((Plus.homologyFunctor _ i).obj
        ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj
          ((Charts.closedPart F R U true).obj ((Plus.singleFunctor _ 0).obj
            (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅)))))) := by
  let G := (inverseImage (F := F) hφ R).mapDerivedPlus
  let V := locallyConstantSheaf (S := S) F (adicQuotients ℓ R) 1 ∅
  let V' := locallyConstantSheaf (S := T) F (adicQuotients ℓ R) 1 ∅
  let e : (inverseImage hφ R).obj V ≅ V' :=
    locallyConstantIso hφ _ fun p ↦ (locus_empty _).trans (locus_empty p).symm
  let D := mapsSheaf (etaleTopology S F) R (derivedFamily (pulledRestriction (etaleTopology T F) R
    (chartMap hφ)))
  obtain ⟨e₁⟩ := nonempty_homology_directImage_iso hφ U ((Plus.singleFunctor _ 0).obj V') i
  let e₂ : (G.obj (((Plus.singleFunctor _ 0).obj V)⟦j⟧))⟦-a⟧ ≅
      ((Plus.singleFunctor _ 0).obj V')⟦i⟧ :=
    (shiftFunctor _ (-a)).mapIso ((G.commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso
      ((singlePlusIso (inverseImage hφ R)).app V ≪≫ (Plus.singleFunctor _ 0).mapIso e)) ≪≫
        (shiftFunctorAdd' _ j (-a) i (by lia)).symm.app _
  exact (embedsUpTo_mapsSheaf_of_map (etaleTopology S F) (derivedImageIso F R hφ) ν h).trans
    ((embedsUpTo_directImage hφ U (NeZero.ne ℓ) u (isConstructible_quotients ℓ 1 ∅) i).of_iso
      ((mapsSheafShift _ (etaleTopology S F) _ (add_neg_cancel a)).app _ ≪≫ (D.mapIso e₂).app _)
        ((unitTwist S F u⁻¹).mapIso e₁))

end WebsterWilliamson
