/-
Objects that represent the 1-morphisms out of the values of a linear pseudofunctor.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.EssSurj
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Restrict
import Canon.Lemmas.HigherFusion.FusionTwo.Components

/-!
# Objects that represent the 1-morphisms out of the values of a pseudofunctor

Let `T` be a linear pseudofunctor from a finite semisimple 2-category to itself and `I` an object.
Then there are an object `R` and a 1-morphism `ev : T R ⟶ I` such that `g ↦ T g ≫ ev` is bijective
on isomorphism classes from the 1-morphisms `Y ⟶ R` to the 1-morphisms `T Y ⟶ I`, for every `Y`.
The object comes from the representability of module categories over the endomorphisms of an object
of which every simple object is a retract.

* `HigherFusion.exists_representing`: the statement.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

noncomputable section

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] [IsAlgClosed k] [CharZero k]
  (hB : IsFiniteSemisimpleTwoCategory B k) (T : B ⥤ᵖ B) (hT : T.LocallyLinear k) (I : B)

include hB hT

/-- An object `R` with a 1-morphism out of `T R` that is bijective on isomorphism classes at an
object of which all simple objects are retracts. -/
theorem exists_representing_at (a : B)
    (ha : ∀ s : B, Simple (𝟙 s) → ∃ (ι : s ⟶ a) (ρ : a ⟶ s), Nonempty (ι ≫ ρ ≅ 𝟙 s)) :
    ∃ (R : B) (ev : T.obj R ⟶ I), (∀ h, ∃ g : a ⟶ R, Nonempty (T.map g ≫ ev ≅ h)) ∧
      ∀ g g' : a ⟶ R, Nonempty (T.map g ≫ ev ≅ T.map g' ≫ ev) → Nonempty (g ≅ g') := by
  have := EndCat.monoidalPreadditive (a := a) k
  have := EndCat.monoidalLinear (a := a) k
  have := EndCat.isMultifusion (a := a) hB
  have : (T.mapFunctor a a).Additive := ⟨hT.map₂_add _ _⟩
  have : (T.mapFunctor a a).Linear k := ⟨fun η r => hT.map₂_smul r η⟩
  obtain ⟨R, ⟨e⟩⟩ := hB.exists_homModule_equivalence a
    (restrictModule T a I k (hB.isFiniteSemisimple _ _))
  let F := e.hom.functor
  let G := e.inv.functor
  let η : 𝟭 _ ≅ F ⋙ G :=
    ⟨e.unit.hom.1, e.unit.inv.1, congrArg Subtype.val e.unit.hom_inv_id,
      congrArg Subtype.val e.unit.inv_hom_id⟩
  let ε : G ⋙ F ≅ 𝟭 _ :=
    ⟨e.counit.hom.1, e.counit.inv.1, congrArg Subtype.val e.counit.hom_inv_id,
      congrArg Subtype.val e.counit.inv_hom_id⟩
  have := (hB.isFiniteSemisimple a R).1
  have := (hB.isFiniteSemisimple R R).1
  have := (hB.isFiniteSemisimple (T.obj R) I).1
  have := (hB.isFiniteSemisimple (T.obj a) I).1
  obtain ⟨hadd, -, -⟩ := e.hom.isRightExactLinear
  let E : (a ⟶ R) ⥤ (T.obj a ⟶ I) :=
    { obj g := (F.obj (HomCat.of g)).hom
      map {g g'} θ := F.map (X := HomCat.of g) (Y := HomCat.of g') θ
      map_id g := F.map_id (HomCat.of g)
      map_comp {g g' g''} θ θ' :=
        F.map_comp (X := HomCat.of g) (Y := HomCat.of g') (Z := HomCat.of g'') θ θ' }
  have : E.Additive := ⟨fun {g g' θ θ'} => hadd.map_add (X := HomCat.of g) (Y := HomCat.of g')⟩
  have hE (x : a ⟶ a) (g : a ⟶ R) : Nonempty (T.map x ≫ E.obj g ≅ E.obj (x ≫ g)) :=
    ⟨HomCat.forget.mapIso (Functor.RightLinear.μᵣIso F (HomCat.of g) (EndCat.of x))⟩
  obtain ⟨D⟩ := exists_simpleSummands hB R
  choose u v huv using fun i => ha (D.obj i) (D.simple i)
  let ev : T.obj R ⟶ I := ⨁ fun i => T.map (D.ρ i ≫ u i) ≫ E.obj (v i ≫ D.ι i)
  have key (g : a ⟶ R) : Nonempty (T.map g ≫ ev ≅ E.obj g) := by
    have := precomp_additive k I (T.map g)
    have := precomp_additive k R g
    have hid : Nonempty ((⨁ fun i => D.ρ i ≫ D.ι i) ≅ 𝟙 R) :=
      have : HasBiproduct fun i => D.ρ i ≫ D.ι i := HasBiproduct.mk ⟨D.bicone, D.isBilimit⟩
      ⟨(biproduct.uniqueUpToIso _ D.isBilimit).symm ≪≫ D.ptIso⟩
    refine ⟨(precomp _ (T.map g)).mapBiproduct _ ≪≫ biproduct.mapIso (fun i => ?_) ≪≫
      (E.mapBiproduct _).symm ≪≫
      E.mapIso (((precomp R g).mapBiproduct _).symm ≪≫ (precomp R g).mapIso hid.some ≪≫ ρ_ g)⟩
    exact (α_ _ _ _).symm ≪≫ whiskerRightIso (T.mapComp g (D.ρ i ≫ u i)).symm _ ≪≫
      (hE (g ≫ D.ρ i ≫ u i) (v i ≫ D.ι i)).some ≪≫ E.mapIso (Iso.refl _ ≪⊗≫
        whiskerLeftIso (g ≫ D.ρ i) (whiskerRightIso (huv i).some (D.ι i)) ≪⊗≫
        Iso.refl (g ≫ D.ρ i ≫ D.ι i))
  refine ⟨R, ev, fun h => ⟨(G.obj (HomCat.of h)).hom, ?_⟩, fun g g' ⟨i⟩ => ?_⟩
  · exact ⟨(key _).some ≪≫ HomCat.forget.mapIso (ε.app (HomCat.of h))⟩
  · exact ⟨HomCat.forget.mapIso (η.app (HomCat.of g) ≪≫
      G.mapIso (HomCat.isoMk ((key g).some.symm ≪≫ i ≪≫ (key g').some)) ≪≫
      (η.app (HomCat.of g')).symm)⟩

/-- **The 1-morphisms out of the values of a linear pseudofunctor are represented.** -/
theorem exists_representing : ∃ (R : B) (ev : T.obj R ⟶ I),
    (∀ (Y : B) (h : T.obj Y ⟶ I), ∃ g : Y ⟶ R, Nonempty (T.map g ≫ ev ≅ h)) ∧
      ∀ (Y : B) (g g' : Y ⟶ R), Nonempty (T.map g ≫ ev ≅ T.map g' ≫ ev) → Nonempty (g ≅ g') := by
  obtain ⟨a, ha⟩ := hB.exists_forall_simple_retract
  obtain ⟨R, ev, hs, hi⟩ := exists_representing_at hB T hT I a ha
  have move {Y Y' : B} (q : Y ⟶ Y') (g : Y' ⟶ R) : T.map q ≫ T.map g ≫ ev ≅ T.map (q ≫ g) ≫ ev :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (T.mapComp q g).symm ev
  -- isomorphisms that hold on each summand
  have sum {Y W : B} (D : SimpleSummands Y) (g : Y ⟶ W) [HasFiniteBiproducts (Y ⟶ W)]
      [HasFiniteBiproducts (Y ⟶ Y)] :
      Nonempty ((⨁ fun i => D.ρ i ≫ D.ι i ≫ g) ≅ g) := by
    have := postcomp_additive k Y g
    have : HasBiproduct fun i => D.ρ i ≫ D.ι i := HasBiproduct.mk ⟨D.bicone, D.isBilimit⟩
    exact ⟨biproduct.mapIso (fun i => (α_ _ _ _).symm) ≪≫ ((postcomp Y g).mapBiproduct _).symm ≪≫
      (postcomp Y g).mapIso ((biproduct.uniqueUpToIso _ D.isBilimit).symm ≪≫ D.ptIso) ≪≫ λ_ g⟩
  refine ⟨R, ev, fun Y h => ?_, fun Y g g' ⟨e⟩ => ?_⟩
  · obtain ⟨D⟩ := exists_simpleSummands hB Y
    choose u v huv using fun i => ha (D.obj i) (D.simple i)
    choose g hg using fun i => hs (T.map (v i ≫ D.ι i) ≫ h)
    have := (hB.isFiniteSemisimple Y R).1
    have := (hB.isFiniteSemisimple Y Y).1
    have := (hB.isFiniteSemisimple (T.obj Y) I).1
    have := (hB.isFiniteSemisimple (T.obj Y) (T.obj Y)).1
    have : (T.mapFunctor Y R).Additive := ⟨hT.map₂_add _ _⟩
    have : (T.mapFunctor Y Y).Additive := ⟨hT.map₂_add _ _⟩
    have := postcomp_additive k (T.obj Y) ev
    have := postcomp_additive k (T.obj Y) h
    have : HasBiproduct fun i => D.ρ i ≫ D.ι i := HasBiproduct.mk ⟨D.bicone, D.isBilimit⟩
    let H := T.mapFunctor Y Y ⋙ postcomp (T.obj Y) h
    refine ⟨⨁ fun i => (D.ρ i ≫ u i) ≫ g i,
      ⟨(T.mapFunctor Y R ⋙ postcomp (T.obj Y) ev).mapBiproduct _ ≪≫
        biproduct.mapIso (fun i => ?_) ≪≫ (H.mapBiproduct _).symm ≪≫
        H.mapIso ((biproduct.uniqueUpToIso _ D.isBilimit).symm ≪≫ D.ptIso) ≪≫
        whiskerRightIso (T.mapId Y) h ≪≫ λ_ h⟩⟩
    exact (move _ _).symm ≪≫ whiskerLeftIso _ (hg i).some ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((T.mapComp _ _).symm ≪≫ T.map₂Iso (Iso.refl _ ≪⊗≫
        whiskerLeftIso (D.ρ i) (whiskerRightIso (huv i).some (D.ι i)) ≪⊗≫ Iso.refl _)) h
  · obtain ⟨D⟩ := exists_simpleSummands hB Y
    have := (hB.isFiniteSemisimple Y R).1
    have := (hB.isFiniteSemisimple Y Y).1
    have he : ∀ i, Nonempty (D.ι i ≫ g ≅ D.ι i ≫ g') := fun i => by
      obtain ⟨u, v, ⟨huv⟩⟩ := ha (D.obj i) (D.simple i)
      obtain ⟨j⟩ := hi ((v ≫ D.ι i) ≫ g) ((v ≫ D.ι i) ≫ g')
        ⟨(move _ _).symm ≪≫ whiskerLeftIso _ e ≪≫ move _ _⟩
      exact ⟨(λ_ _).symm ≪≫ whiskerRightIso huv.symm _ ≪⊗≫ whiskerLeftIso u j ≪⊗≫
        whiskerRightIso huv _ ≪≫ λ_ _⟩
    exact ⟨(sum D g).some.symm ≪≫
      biproduct.mapIso (fun i => whiskerLeftIso (D.ρ i) (he i).some) ≪≫ (sum D g').some⟩

end HigherFusion

end
