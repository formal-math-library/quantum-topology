import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.LanglandsTheory.UnitSection.Proofs.Untwist

/-!
# A half-twisted crystal on the unit locus is determined along the unit section

Restrictions of half-twisted sheaves to the Grassmannian without homology off the unit locus are
isomorphic as soon as their pullbacks along the unit section are.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `LanglandsTheory.UnitSection.nonempty_iso_of_unitSection`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  HopfAlgebra DerivedGeometry DerivedGeometry.ClassicalPrestack Simplicial Opposite SSet
open FactorisationOperation

namespace LanglandsTheory.UnitSection

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

include hH in
/-- **Restrictions of half-twisted sheaves that vanish off the unit locus are determined by their
pullbacks along the unit section.** -/
theorem nonempty_iso_of_unitSection {M N : (localHeckeSheaves k H X) _⦋0⦌}
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (hN : N.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (hM₂ : IsHalfTwisted M) (hN₂ : IsHalfTwisted N)
    (hM₀ : ∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n) →
      ∀ (d : ℤ) a, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj a
        ).toDGModule.HomologyVanishes d)
    (hN₀ : ∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n) →
      ∀ (d : ℤ) a, ((Prestack.valueTuple _ (grassmannianRestriction N hN) y).obj a
        ).toDGModule.HomologyVanishes d)
    (e : (hoPullback (unitSection (n := n) hH)).obj (SSet.hoObj (grassmannianRestriction M hM)) ≅
      (hoPullback (unitSection (n := n) hH)).obj (SSet.hoObj (grassmannianRestriction N hN))) :
    Nonempty ((SSet.hoObj (grassmannianRestriction M hM) : hoFunctor.obj
      (Prestack.QCoh (deRham (grassmannianGerbe k H X n)) : SSet.{u + 1})) ≅
        SSet.hoObj (grassmannianRestriction N hN)) := by
  let s := sqrtSection (selfTrivialisation (pointsStack X (ULift.{u} (Fin (n + 1)))))
  let G := gerbeToGrassmannian (X := X) (n := n) hH
  let Q := halfTwistedClasses (StackLine.trivial (pointsStack X (ULift.{u} (Fin (n + 1)))))
  have hs : hoPullback (unitSection (X := X) (n := n) hH) = hoPullback G ⋙ hoPullback s :=
    (congrArg (fun f => (hoFunctor.map (Prestack.underlyingPullback f)).toFunctor)
      (deRhamMap_eq_of_toFunctor_eq (sqrtSection_comp_gerbeToGrassmannian hH).symm)).trans
      (hoPullback_comp _ _).symm
  rw [hs] at e
  have hEq : (Q.ι ⋙ hoPullback s).IsEquivalence := isEquivalence_ι_comp_sqrtSection _
  let a : Q.FullSubcategory := ⟨(hoPullback G).obj (SSet.hoObj (grassmannianRestriction M hM)),
    _, mem_halfTwisted_gerbeToGrassmannian hH M hM hM₂, ⟨Iso.refl _⟩⟩
  let b : Q.FullSubcategory := ⟨(hoPullback G).obj (SSet.hoObj (grassmannianRestriction N hN)),
    _, mem_halfTwisted_gerbeToGrassmannian hH N hN hN₂, ⟨Iso.refl _⟩⟩
  have i : a ≅ b := (Q.ι ⋙ hoPullback s).preimageIso e
  exact (UnitLocus.cutOut_unitLocus k H X n).nonempty_iso_of_forall_homologyVanishes G
    (fun P _ => gerbeToGrassmannian_mem_unitLocus hH P)
    (fun P P' _ => bijective_map_gerbeToGrassmannian hH P P')
    (fun c hc _ =>
      let ⟨P, ⟨f⟩⟩ := exists_gerbePoint_hom hH c.obj hc
      ⟨P, ⟨ObjectProperty.homMk f⟩⟩)
    (M := SSet.hoObj (grassmannianRestriction M hM))
    (N := SSet.hoObj (grassmannianRestriction N hN)) hM₀ hN₀ (Q.ι.mapIso i)

end LanglandsTheory.UnitSection

end
