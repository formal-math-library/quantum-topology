import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingCocone
import Canon.Published2.DeligneKelly

/-!
# Products of planes

The proofs on factorization homology use functors of several variables into the values of a functor
at the disjoint unions of planes.  They are universal exactly when they exhibit the values as tensor
products of linear categories.
-/

universe w vC uC

open CategoryTheory FactorizationHomology FactorizationHomology.Bridge
open PrTensor

namespace Published2.Links.PlaneProducts

variable {k : Type w} [CommRing k]

/-- Functors of several variables are universal for the identity tests exactly when they exhibit
their target as a tensor product. -/
theorem isUniversal_iff_isTensorProduct {J : Type} [DecidableEq J] {C : J → Pr.{w, w, w + 1} k}
    {P : Pr.{w, w, w + 1} k} {T : (∀ j, (C j).carrier) ⥤ P.carrier} :
    Bridge.IsUniversal (piTests fun j => idTests (C j)) (idTests P) T ↔
      DeligneKelly.IsTensorProduct k T := by
  have hid {D : Pr.{w, w, w + 1} k} {G : P.carrier ⥤ D.carrier} :
      IsTested (idTests P) G ↔ cocontFunctors k P.carrier D.carrier G :=
    isTested_id_iff.trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  constructor
  · intro h
    have hT : IsCocontinuousMultilinear k T := isTested_multi_iff.1
      (h.tested (D := P) (G := 𝟭 _) (hid.2 ⟨inferInstance, inferInstance, inferInstance⟩))
    refine ⟨P.isLocallyPresentable, hT, fun L _ _ _ _ => ?_⟩
    let D : Pr.{w, w, w + 1} k := ⟨L⟩
    have hb (G G' : (cocontFunctors k P.carrier L).FullSubcategory) :=
      h.bijective (D := D) (hid.2 G.property) (hid.2 G'.property)
    exact
      { faithful := ⟨fun {G G'} f g e => InducedCategory.hom_ext
          ((hb G G').1 ((ObjectProperty.ι _).congr_map e))⟩
        full := ⟨fun {G G'} f => by
          obtain ⟨g, hg⟩ := (hb G G').2 f.hom
          exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
        essSurj := ⟨fun F => by
          obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_factor (D := D) (isTested_multi_iff.2 F.property)
          exact ⟨⟨G, hid.1 hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
  · intro h
    refine ⟨fun {D G} hG => isTested_multi_iff.2 fun i x =>
      cocontFunctors_comp k D.carrier (F := single x i ⋙ T) (h.isMultilinear i x) (hid.1 hG),
      fun {D G G'} hG hG' => ?_, fun {D F} hF => ?_⟩
    · have := h.isEquivalence D.carrier
      let Φ := DeligneKelly.composition k D.carrier T h.isMultilinear
      let X : (cocontFunctors k P.carrier D.carrier).FullSubcategory := ⟨G, hid.1 hG⟩
      let X' : (cocontFunctors k P.carrier D.carrier).FullSubcategory := ⟨G', hid.1 hG'⟩
      refine ⟨fun f g e => ?_, fun f => ?_⟩
      · exact congrArg InducedCategory.Hom.hom (Φ.map_injective (X := X) (Y := X')
          (a₁ := ObjectProperty.homMk f) (a₂ := ObjectProperty.homMk g)
          (ObjectProperty.hom_ext _ e))
      · obtain ⟨g, hg⟩ := Φ.map_surjective (X := X) (Y := X') (ObjectProperty.homMk f)
        exact ⟨g.hom, (ObjectProperty.ι _).congr_map hg⟩
    · have := h.isEquivalence D.carrier
      let Φ := DeligneKelly.composition k D.carrier T h.isMultilinear
      let F' : (DeligneKelly.multilinearFunctors k (fun j => (C j).carrier)
        D.carrier).FullSubcategory := ⟨F, isTested_multi_iff.1 hF⟩
      exact ⟨(Φ.objPreimage F').obj, hid.2 (Φ.objPreimage F').property,
        ⟨(ObjectProperty.ι _).mapIso (Φ.objObjPreimageIso F')⟩⟩

/-- For every functor `F` on disks with linear values, `PlaneProducts.IsUniversal` of the proofs
holds exactly when, for each `n`, the functor of `n` variables exhibits the value of `F` at `n`
planes as the official tensor product of `n` copies of the linear category `A`. -/
theorem isUniversal_iff {S : Type uC} [Category.{vC} S] [∀ X Y : S, TopologicalSpace (X ⟶ Y)]
    {hS : ContinuousComp S} {P : S → Prop} {F : DiskFunctor.{w, w + 1} hS P} {D : PlaneModel P}
    {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] (L : F.LinearStructure k)
    (Q : PlaneProducts F D A.carrier) :
    Q.IsUniversal L ↔ ∀ n, letI := L.preadditive (D.obj n); letI := L.linear (D.obj n)
      DeligneKelly.IsTensorProduct k (Q.mult n) :=
  forall_congr' fun _ => isUniversal_iff_isTensorProduct

end Published2.Links.PlaneProducts
