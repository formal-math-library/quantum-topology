import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineLiftsRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraDictionary

/-!
# Lifts to affine left fibrations and pullback of sheaves

Lifts to an affine left fibration over the points of a prestack are maps out of its algebra of
functions, so they do not change along a map of prestacks with fully faithful pullback of sheaves,
provided every connective algebra has a universal arrow to an algebra over itself that is a
quasi-isomorphism and these detect equivalences of algebras.

## Main results

* `LanglandsSpectral.bijective_mapπ₀_precomp_of_isAffineMorphism`: lifts do not change.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]
  (haff : ∀ B ∈ connectiveAlgebras k, ∃ (A : (DGAlgebra k) _⦋0⦌)
    (η : Edge B ((unitAlgebras k).app _ A)), IsUniversalArrow (unitAlgebras k) η ∧
      IsQuasiIsoEdge ((algebraFamilyForget k).app _ η.edge))
  (hcons : ∀ {A A' : (DGAlgebra k) _⦋0⦌} (g : Edge A A'),
    SSet.IsCartesianEdge (algebraFamilyProj k) ((unitAlgebras k).app _ g.edge) →
      IsInvertibleEdge g)

include haff hcons

/-- **Lifts to affine left fibrations do not change** along a map with fully faithful pullback of
sheaves. -/
theorem bijective_mapπ₀_precomp_of_isAffineMorphism {P Q : Prestack k} (f : Q ⟶ P)
    [(sheafPullback f).Full] [(sheafPullback f).Faithful] {E : SSet.{u + 1}} (q : E ⟶ P.points)
    (hq : SSet.leftFibrations q) (ha : IsAffineMorphism q) :
    Function.Bijective (SSet.mapπ₀ (mapOver.precomp (Hom.points f) (Category.comp_id _) q)) := by
  let U : Prestack k := ⟨Over.mk (q ≫ P.proj),
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _ hq P.property⟩
  let g : U ⟶ P := ObjectProperty.homMk (Over.homMk q rfl)
  obtain ⟨a, m, hm, -, hy⟩ := exists_affineDictionary haff hcons g hq ha
  exact bijective_mapπ₀_precomp_of_full_faithful f hq (isPullback_dgPointsMap g) _
    (universalSectionValue_comp a) (fun _ => sectionsAt.isCoCartesianEdge_value _ _) m hm hy

end LanglandsSpectral

end
