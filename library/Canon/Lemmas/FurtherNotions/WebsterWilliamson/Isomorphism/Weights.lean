import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedRestrictions

/-!
# The weights of smooth inverse images of Weil sheaves

The étale neighbourhoods of a point of the source of a smooth map are those of its image. So the
inverse image of a Weil sheaf under a smooth map of quotient stacks has the same stalks as the
sheaf, with the same Frobenius automorphisms, and it has the weights of the sheaf.

## Main results

* `FurtherNotions.WebsterWilliamson.hasPointwiseWeights_inverseImage`: the weights of the inverse image.
-/

open CategoryTheory Limits Functor WebsterWilliamson QuotientStack Weil
open WebsterWilliamson.GrothendieckTopology.Point

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
  {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {P : (lisseEtaleTopology S F).Point}
  {Q : (lisseEtaleTopology T F).Point} {ε : P.fiber ⟶ lisseMap F hφ ⋙ Q.fiber} {R : Type}
  [CommRing R]

variable (ε) in
/-- The map from the stalks of the inverse image of a Weil sheaf to the stalks of the sheaf. -/
def inverseStalk (V : WeilSystem T F R) :
    ((Weil.inverseImage F hφ R).obj V).obj.a ⋙ P.sheafFiber ⟶ V.obj.a ⋙ Q.sheafFiber where
  app m := fiberMap ε (V.obj.a.obj m).obj
  naturality _ _ f := fiberMap_naturality ε (V.obj.a.map f).hom

variable (hε : (mapElements ε).Initial) {n : ℕ}

variable (R) in
include hε in
/-- The stalks at the images under the Frobenius map. -/
theorem exists_frobeniusPoint_hom :
    ∃ ε' : (frobeniusPoint P).fiber ⟶ lisseMap F hφ ⋙ (frobeniusPoint Q).fiber,
      (mapElements ε').Initial ∧ ∀ V : WeilSystem T F R,
        inverseStalk hφ ε' V ≫ stalkFrobenius V Q =
          stalkFrobenius ((Weil.inverseImage F hφ R).obj V) P ≫ inverseStalk hφ ε V := by
  let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm
  let i : lisseMap F hφ ⋙ LisseEtale.conj σ ≅ LisseEtale.conj σ ⋙ lisseMap F hφ :=
    Iso.refl _
  obtain ⟨ε', h', h⟩ := exists_map_fiber_hom (ModuleCat.{0} R) hε i
  refine ⟨ε', h', fun V ↦ NatTrans.ext (funext fun m ↦ ?_)⟩
  let W := (Weil.inverseImage F hφ R).obj V
  have h₁ := h (P := (V.obj.a.obj m).obj) (V.obj.str.app m).hom (W.obj.str.app m).hom fun X ↦
    congrArg (· ≫ _) ((V.obj.a.obj m).obj.map_id _).symm
  rw [← sheafFiberMapIso_hom_app] at h₁
  exact h₁.trans ((congrArg (· ≫ _) (sheafFiberMapIso_hom_app (Φ := P) _ _
    (W.obj.a.obj m)).symm).trans (Category.assoc ..).symm)

variable (R) in
include hε in
/-- The stalks at the images under a power of the Frobenius map. -/
theorem exists_iterate_frobeniusPoint_hom (n : ℕ) :
    ∃ ε' : (frobeniusPoint^[n] P).fiber ⟶ lisseMap F hφ ⋙ (frobeniusPoint^[n] Q).fiber,
      (mapElements ε').Initial ∧ ∀ V : WeilSystem T F R,
        inverseStalk hφ ε' V ≫ stalkFrobeniusPow V n Q =
          stalkFrobeniusPow ((Weil.inverseImage F hφ R).obj V) n P ≫ inverseStalk hφ ε V := by
  induction n generalizing P Q with
  | zero => exact ⟨ε, hε, fun V ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ n h =>
    obtain ⟨ε₁, h₁, h₂⟩ := exists_frobeniusPoint_hom hφ R hε
    obtain ⟨ε', h', h₃⟩ := h h₁
    exact ⟨ε', h', fun V ↦ (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (h₃ V)).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (h₂ V)).trans (Category.assoc ..).symm)))⟩

include hε in
/-- Every Frobenius automorphism of the stalks of the inverse images acts on the stalks of Weil
sheaves. -/
theorem exists_iso_inverseImage (f : frobeniusPoint^[n] P ≅ P) :
    ∃ g : frobeniusPoint^[n] Q ≅ Q,
      Nonempty (Weil.inverseImage F hφ R ⋙ systemStalk f ≅ systemStalk g) := by
  obtain ⟨ε', hε', h⟩ := exists_iterate_frobeniusPoint_hom hφ R hε n
  obtain ⟨e, he⟩ := exists_iso_of_initial hε (ε' := f.hom.hom ≫ ε')
    (initial_equivalence_comp (CategoryOfElements.map f.hom.hom) (mapElements ε'))
  let i (V : WeilSystem T F R) :
      ((Weil.inverseImage F hφ R).obj V).obj.a ⋙ P.sheafFiber ≅ V.obj.a ⋙ Q.sheafFiber :=
    have (m : ℕᵒᵖ) : IsIso ((inverseStalk hφ ε V).app m) := isIso_fiberMap hε _
    have : IsIso (inverseStalk hφ ε V) := NatIso.isIso_of_isIso_app _
    asIso (inverseStalk hφ ε V)
  have h' (V : WeilSystem T F R) :
      inverseStalk hφ ε V ≫ whiskerLeft V.obj.a (isoOfFiberIso e).hom.sheafFiber =
        whiskerLeft ((Weil.inverseImage F hφ R).obj V).obj.a f.hom.sheafFiber ≫
          inverseStalk hφ ε' V :=
    NatTrans.ext (funext fun m ↦ fiberMap_comp_presheafFiber he.symm (V.obj.a.obj m).obj)
  exact ⟨isoOfFiberIso e, ⟨NatIso.ofComponents (fun V ↦ Endofunctor.Algebra.isoMk
    (i V) ((Category.assoc ..).symm.trans ((congrArg (· ≫ _) (h' V)).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (h V)).trans (Category.assoc ..).symm)))))
    fun a ↦ Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦
      fiberMap_naturality ε (a.hom.f.app m).hom))⟩⟩

end

variable [IsAlgClosure k F]

/-- The geometric points of the source of a smooth map as those of the target. -/
def pointMap : GeometricPoint S F ⥤ GeometricPoint T F where
  obj P := ⟨(lisseMap F hφ).obj P.scheme, P.value, P.value_comp_structureMap⟩
  map f := ⟨(lisseMap F hφ).map f.1, f.2⟩
  map_id P := Subtype.ext ((lisseMap F hφ).map_id P.scheme)
  map_comp f g := Subtype.ext ((lisseMap F hφ).map_comp f.1 g.1)

section

variable (P : GeometricPoint S F)

instance : (Over.post (X := P) (pointMap hφ)).Faithful where
  map_injective {_ W f g} h := Over.OverMorphism.ext (Subtype.ext (LisseEtale.hom_ext_of_comp
    W.hom.1 congr(($h).left.1.algHom) (congrArg Subtype.val ((Over.w f).trans (Over.w g).symm))))

instance : (Over.post (X := P) (pointMap hφ)).Full where
  map_surjective {V W} f := by
    obtain ⟨g, hg, hg'⟩ := exists_lisseMap_map_eq hφ (u := V.hom.1) (b := W.hom.1) (g := f.left.1)
      (congrArg Subtype.val (Over.w f)).symm
    have h := f.left.2
    rw [← hg] at h
    exact ⟨Over.homMk ⟨g, h⟩ (Subtype.ext hg'.symm), Over.OverMorphism.ext (Subtype.ext hg)⟩

instance : (Over.post (X := P) (pointMap hφ)).EssSurj where
  mem_essImage W := by
    obtain ⟨p, f, i, hi, hf, he, -⟩ := exists_isEtale_lisseMap hφ W.hom.1 W.hom.2.1
    let e : (lisseMap F hφ).obj p ≅ W.left.scheme := @asIso _ _ _ _ i hi
    have h : (W.left.value.comp e.inv.algHom).comp e.hom.algHom = W.left.value := by
      rw [AlgHom.comp_assoc, ← LisseEtale.algHom_comp, e.inv_hom_id]
      exact AlgHom.comp_id _
    have h' : (W.left.value.comp e.inv.algHom).comp f.algHom = P.value :=
      (congrArg (AlgHom.comp (W.left.value.comp e.inv.algHom)) congr(($he).algHom)).trans
        ((AlgHom.comp_assoc ..).symm.trans ((congrArg (AlgHom.comp · _) h).trans W.hom.2.2))
    let Q : GeometricPoint S F := ⟨p, W.left.value.comp e.inv.algHom,
      (AlgHom.comp_assoc ..).trans ((congrArg _ e.inv.comp_structureMap).trans
        W.left.value_comp_structureMap)⟩
    exact ⟨Over.mk (Y := Q) ⟨f, hf, h'⟩,
      ⟨Over.isoMk (GeometricPoint.isoMk e h) (Subtype.ext he.symm)⟩⟩

instance : (Over.post (X := P) (pointMap hφ)).IsEquivalence where

end

/-- The stalks at a geometric point of the source of a smooth map. -/
theorem exists_toPoint_hom (P : GeometricPoint S F) :
    ∃ ε : P.toPoint.fiber ⟶ lisseMap F hφ ⋙ ((pointMap hφ).obj P).toPoint.fiber,
      (mapElements ε).Initial := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨ε, hε, -⟩ := exists_fiber_hom_of_initial (F := lisseMap F hφ)
    (p := Over.forget P ⋙ GeometricPoint.forget)
    (q := Over.forget ((pointMap hφ).obj P) ⋙ GeometricPoint.forget)
    (t := Over.post (X := P) (pointMap hφ)) (Iso.refl _)
  exact ⟨ε, hε⟩

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] {A : Set ℤ} {V : WeilSystem T F O}

/-- The stalks of the inverse image of a Weil sheaf have the weights of those of the sheaf. -/
theorem hasStalkWeights_inverseImage (h : HasStalkWeights V A) :
    HasStalkWeights ((Weil.inverseImage F hφ O).obj V) A := fun P n f hn α hα ↦ by
  obtain ⟨ε, hε⟩ := exists_toPoint_hom hφ P
  obtain ⟨g, ⟨e⟩⟩ := exists_iso_inverseImage hφ (R := O) hε f
  exact h _ n g hn α
    (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso (e.app V))).1 hα)

/-- The inverse image of a Weil sheaf has the pointwise weights of the sheaf. -/
theorem hasPointwiseWeights_inverseImage (h : HasPointwiseWeights V A) :
    HasPointwiseWeights ((Weil.inverseImage F hφ O).obj V) A :=
  h.map (Weil.inverseImage F hφ O) (hasStalkWeights_inverseImage hφ)

end FurtherNotions.WebsterWilliamson
