import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.FurtherTheory.TStructure.Suspension
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffineTStructure
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ShiftedInverses
import Canon.Lemmas.SatakeTheory.Values.Proofs.LiftedCharts

/-!
# Perverse crystals on isomorphic prestacks

## Main results

* `LanglandsStatement.isPerverse_crystalsIso_iff`: perverse crystals correspond under isomorphisms
  of functors.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback)

namespace LanglandsStatement

/-- An isomorphism of simplicial sets followed by its inverse, at a vertex. -/
theorem inv_app_hom_app {A B : SSet.{u}} (i : A ≅ B) (x : A _⦋0⦌) :
    i.inv.app _ (i.hom.app _ x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id (op ⦋0⦌)) x

/-- Maps between the images of two vertices under an isomorphism of simplicial sets. -/
theorem subsingleton_hom_of_iso {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] (i : A ≅ B)
    {x : A _⦋0⦌} {y : B _⦋0⦌} (h : Subsingleton (hoObj x ⟶ hoObj (i.inv.app _ y))) :
    Subsingleton (hoObj (i.hom.app _ x) ⟶ hoObj y) := by
  rw [← inv_app_hom_app i x] at h
  let E := Cat.equivOfIso (hoFunctor.mapIso i.symm)
  exact ⟨fun f g => E.functor.map_injective (h.elim _ _)⟩

variable {k : Type u} [Field k] {F G : CommAlgCat.{u} k ⥤ Type u}

/-- Finite rational fibres pass along isomorphisms of functors. -/
theorem hasFiniteRationalFibres_ofFunctorMap (α : F ≅ G) {a : (ofFunctor F).obj}
    (ha : HasFiniteRationalFibres (ofFunctor F) a) :
    HasFiniteRationalFibres (ofFunctor G) ((ofFunctorMap α.hom).obj a) := by
  intro b hb
  have := ha ((ofFunctorMap α.inv).obj b) hb
  refine Finite.of_injective (β := {f : (ofFunctor F).p.obj a ⟶
    (ofFunctor F).p.obj ((ofFunctorMap α.inv).obj b) // ∃ φ, (ofFunctor F).p.map φ = f})
    (fun f => ⟨f.1, ?_⟩) fun f g h => Subtype.ext (congrArg (fun z => z.1) h)
  obtain ⟨f, φ, rfl⟩ := f
  refine ⟨CategoryOfElements.homMk _ _ φ.1 ?_, rfl⟩
  exact (ConcreteCategory.congr_hom (α.hom_inv_id_app b.1) _).symm.trans (congrArg (α.inv.app b.1)
    ((ConcreteCategory.congr_hom (α.hom.naturality φ.1) a.2).trans φ.2))

variable [CharZero k]

/-- Inverse image along an isomorphism of functors is an isomorphism on crystals. -/
def crystalsIso (α : F ≅ G) :
    (QCoh (ofFunctor G).deRham : SSet.{u + 1}) ≅ QCoh (ofFunctor F).deRham where
  hom := underlyingPullback (deRhamMap (ofFunctorMap α.hom))
  inv := underlyingPullback (deRhamMap (ofFunctorMap α.inv))
  hom_inv_id := by
    rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_id]
    exact congrArg underlyingPullback ((functorDeRham k).mapIso α).inv_hom_id
  inv_hom_id := by
    rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_id]
    exact congrArg underlyingPullback ((functorDeRham k).mapIso α).hom_inv_id

variable [IsAlgClosed k]

/-- Coconnective crystals have coconnective inverse images along isomorphisms of functors. -/
theorem mem_perverseCoconnective_crystalsIso (α : F ≅ G)
    {x : (QCoh (ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : x ∈ perverseCoconnective (ofFunctor G)) :
    (crystalsIso α).hom.app _ x ∈ perverseCoconnective (ofFunctor F) := fun d _ hz n hn =>
  SatakeTheory.valueVanishes_pullback _ (fun _ => hasFiniteRationalFibres_ofFunctorMap α)
    (fun w hw => hx d w hw n hn) hz

/-- Perverse crystals have perverse inverse images along isomorphisms of functors. -/
theorem isPerverse_crystalsIso (α : F ≅ G) {x : (QCoh (ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsPerverse (ofFunctor G) x) :
    IsPerverse (ofFunctor F) ((crystalsIso α).hom.app _ x) := by
  have := (Prestack.isStableCategory_qcoh (ofFunctor F).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (ofFunctor G).deRham).quasicategory
  refine ⟨fun y hy y' hs => subsingleton_hom_of_iso _ (hx.1 ((crystalsIso α).inv.app _ y)
    (mem_perverseCoconnective_crystalsIso α.symm hy) _ ?_),
    mem_perverseCoconnective_crystalsIso α hx.2⟩
  exact FurtherTheory.isShift_one_iff.1 (MainEquivalence.VacuumUnique.isShift_map
    (Prestack.isStableCategory_qcoh _) (Prestack.isStableCategory_qcoh _)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
    (FurtherTheory.isShift_one_iff.2 hs))

/-- **Perverse crystals correspond** under isomorphisms of functors. -/
theorem isPerverse_crystalsIso_iff (α : F ≅ G)
    {x : (QCoh (ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌} :
    IsPerverse (ofFunctor F) ((crystalsIso α).hom.app _ x) ↔ IsPerverse (ofFunctor G) x := by
  refine ⟨fun h => ?_, isPerverse_crystalsIso α⟩
  have h' : IsPerverse (ofFunctor G) ((crystalsIso α).inv.app _ ((crystalsIso α).hom.app _ x)) :=
    isPerverse_crystalsIso α.symm h
  rwa [inv_app_hom_app] at h'

end LanglandsStatement

end
