/-
Presentations of the Picard categorical group by categorical groups equivalent to `Aut^br(C)`.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Transport

/-!
# Presentations of the Picard categorical group

Over a non-degenerate braided fusion category `C` a monoidal equivalence `Φ : P ≌ Aut^br(C)`
presents `P` as the Picard categorical group, an object `X` naming an invertible module category
whose braided autoequivalence is `Φ X`.

* `FurtherTheory.FourthInvariant.NamedPresentation hC Φ`: such presentations, with the
  autoequivalences of their module categories identified.
* `FurtherTheory.FourthInvariant.NamedPresentation.nonempty`: they exist.
* `FurtherTheory.FourthInvariant.reverseFunctor C`: the monoidal equivalence of `Aut^br(C)` with the
  braided autoequivalences for the reversed braiding.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open SemisimpleModuleCat (TransportData IsModuleFunctor isModuleFunctor_id isModuleFunctor_comp
  isInvertible_self isModuleFunctor_of_isInduced isModuleFunctor_of_isAssociator selfToRegular)

universe w v u

section Presentation

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)
  {P : Type u} [Category.{v} P] [MonoidalCategory P] (Φ : P ⥤ BraidedAutGroupoid k C.carrier)
  [Φ.Monoidal]

/-- Two squares of isomorphisms side by side: a product transported to other objects is natural. -/
theorem matching_naturality {D : Type*} [Category D] [MonoidalCategory D]
    {a b a' b' x x' A B A' B' X X' : D} (fa : a ⟶ A) (fb : b ⟶ B) (fa' : a' ⟶ A') (fb' : b' ⟶ B')
    (fx : x ⟶ X) (fx' : x' ⟶ X') [IsIso fa'] [IsIso fb'] [IsIso fx] [IsIso fx'] {g : A ⟶ A'}
    {h : B ⟶ B'} {l : X ⟶ X'} {m : A ⊗ B ⟶ X} {m' : A' ⊗ B' ⟶ X'}
    (H : (g ⊗ₘ h) ≫ m' = m ≫ l) :
    ((fa ⊗ₘ fb) ≫ m ≫ CategoryTheory.inv fx) ≫ fx ≫ l ≫ CategoryTheory.inv fx' =
      ((fa ≫ g ≫ CategoryTheory.inv fa') ⊗ₘ (fb ≫ h ≫ CategoryTheory.inv fb')) ≫
        (fa' ⊗ₘ fb') ≫ m' ≫ CategoryTheory.inv fx' := by
  rw [tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% H]

/-- A presentation of `P` as the Picard categorical group along a monoidal functor `Φ` to the
braided autoequivalences: the module category of `X` has the autoequivalence `Φ X`, and the
equivalences and products match the morphisms and the tensorators of `Φ`. -/
structure NamedPresentation where
  /-- The presentation. -/
  pres : (picardClass k C hC).GroupPresentation P
  /-- Transport data of the module categories. -/
  data (X : P) : TransportData (pres.obj X).1
  /-- Their autoequivalences are the values of `Φ`. -/
  hom (X : P) : (data X).aut ⟶ Φ.obj X
  /-- The equivalences match the morphisms. -/
  names_map {X Y : P} (f : X ⟶ Y) :
    TransportData.Names (data X) (data Y) (pres.map f) (hom X ≫ Φ.map f ≫ inv (hom Y))
  /-- The products match the tensorators. -/
  tensors (X Y : P) : TransportData.Tensors (data X) (data Y) (data (X ⊗ Y)) (pres.tensor X Y)
    ((hom X ⊗ₘ hom Y) ≫ Functor.LaxMonoidal.μ Φ X Y ≫ inv (hom (X ⊗ Y)))

namespace NamedPresentation

variable {hC Φ} in
/-- The product followed by the equivalence of a morphism matches the tensorator followed by the
morphism. -/
theorem tensors_postcomp (D : NamedPresentation hC Φ) {X Y Z : P} (e : X ⊗ Y ⟶ Z) :
    TransportData.Tensors (D.data X) (D.data Y) (D.data Z)
      ((D.pres.tensor X Y).postcomp (D.pres.map e) (D.pres.map_isEquiv e).2)
      ((D.hom X ⊗ₘ D.hom Y) ≫ Functor.LaxMonoidal.μ Φ X Y ≫ Φ.map e ≫ inv (D.hom Z)) := by
  obtain ⟨ν, hν⟩ := TransportData.exists_tensors (D.data X) (D.data Y) (D.data Z)
    ((D.pres.tensor X Y).postcomp (D.pres.map e) (D.pres.map_isEquiv e).2)
  have h := TransportData.tensors_naturality (isModuleFunctor_id (D.pres.obj X).1)
    (D.pres.map_isEquiv e).2
    ((D.pres.tensor X Y).isInduced_postcomp (D.pres.map e) (D.pres.map_isEquiv e).2)
    (TransportData.names_id (D.data X)) (TransportData.names_id (D.data Y)) (D.names_map e)
    (D.tensors X Y) hν
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.assoc,
    IsIso.inv_hom_id_assoc] at h
  exact h ▸ hν

variable [Φ.IsEquivalence]

/-- **Every categorical group equivalent to `Aut^br(C)` presents the Picard categorical group.** -/
theorem nonempty [IsCategoricalGroup P] : Nonempty (NamedPresentation hC Φ) := by
  choose M i using fun X : P => exists_picardAut_iso hC (Φ.obj X)
  let d (X : P) : TransportData (M X).1 := picardData hC (M X)
  let f (X : P) : (d X).aut ⟶ Φ.obj X := (i X).some.hom
  let T {X Y : P} (g : X ⟶ Y) : (d X).aut ⟶ (d Y).aut := f X ≫ Φ.map g ≫ inv (f Y)
  let ν (X Y : P) : (d X).aut ⊗ (d Y).aut ⟶ (d (X ⊗ Y)).aut :=
    (f X ⊗ₘ f Y) ≫ Functor.LaxMonoidal.μ Φ X Y ≫ inv (f (X ⊗ Y))
  choose F hF hF' hFn using fun (X Y : P) (g : X ⟶ Y) => TransportData.exists_equivalence_names hC
    (TransportData.isEquivalent_of_hom hC (M X).2 (M Y).2 (T g)) (T g)
  choose c hc using fun X Y : P =>
    TransportData.exists_product_tensors hC (M X).2 (M Y).2 (M (X ⊗ Y)).2 (ν X Y)
  have hiso {X Y : P} (g : X ⟶ Y) {H : (M X).1.toBimod ⟶ (M Y).1.toBimod}
      (hH : IsModuleFunctor H) (hH' : H.toFunctor.IsEquivalence) {u : (d X).aut ⟶ (d Y).aut}
      (hu : TransportData.Names (d X) (d Y) H u) (e : T g = u) : Nonempty (F X Y g ≅ H) :=
    TransportData.nonempty_iso_of_names hC (hF X Y g) hH (hF' X Y g) hH' (hFn X Y g) (e ▸ hu)
  obtain ⟨U, hU, hU', -⟩ := TransportData.exists_equivalence_names hC
    (TransportData.isEquivalent_of_hom hC (M (𝟙_ P)).2 (PicardModel.unit C).2
      (f (𝟙_ P) ≫ inv (Functor.LaxMonoidal.ε Φ) ≫ (PicardModel.unitIso hC).hom))
    (f (𝟙_ P) ≫ inv (Functor.LaxMonoidal.ε Φ) ≫ (PicardModel.unitIso hC).hom)
  refine ⟨⟨{
    isCategoricalGroup := inferInstance
    obj := M
    map := fun {X Y} g => F X Y g
    map_isEquiv := fun {X Y} g => ⟨⟨hF X Y g, hF' X Y g⟩, hF' X Y g⟩
    map_id := fun X => hiso _ (isModuleFunctor_id _) (TransportData.isEquivalence_id _)
      (TransportData.names_id _) (by simp [T])
    map_comp := fun {X Y Z} g h => hiso _ (isModuleFunctor_comp (hF X Y g) (hF Y Z h))
      (have := hF' X Y g
       have := hF' Y Z h
       inferInstanceAs ((F X Y g).toFunctor ⋙ (F Y Z h).toFunctor).IsEquivalence)
      ((hFn X Y g).comp (hFn Y Z h)) (by simp [T])
    map_injective := ?_
    map_surjective := ?_
    exists_obj := ?_
    exists_unit := ?_
    tensor := fun X Y => (c X Y).1
    tensor_isComposite := fun X Y => (c X Y).2
    map_tensor := ?_
    map_associator := ?_
    exists_unitor := ?_ }, d, f, fun {X Y} g => hFn X Y g, fun X Y => hc X Y⟩⟩
  · -- faithful
    rintro X Y g h ⟨e⟩
    have hT : T g = T h :=
      TransportData.Names.unique (hF' X Y h) ((hFn X Y g).of_iso e) (hFn X Y h)
    exact Φ.map_injective ((cancel_mono (inv (f Y))).1 ((cancel_epi (f X)).1 hT))
  · -- full
    intro X Y H hH
    obtain ⟨u, hu⟩ := TransportData.exists_names (d := d X) (d' := d Y) H hH.2
    exact ⟨Φ.preimage (inv (f X) ≫ u ≫ f Y), hiso _ hH.1.1 hH.2 hu (by simp [T])⟩
  · -- essentially surjective
    intro N
    let X : P := Φ.objPreimage (picardAut hC N)
    obtain ⟨H, hH, hH', -⟩ := TransportData.exists_equivalence_names hC
      (TransportData.isEquivalent_of_hom hC (M X).2 N.2
        (f X ≫ (Φ.objObjPreimageIso (picardAut hC N)).hom)) (f X ≫ (Φ.objObjPreimageIso _).hom)
    exact ⟨X, H, ⟨hH, hH'⟩, hH'⟩
  · exact ⟨U, ⟨hU, hU'⟩, hU'⟩
  · -- products of equivalences
    intro X X' Y Y' g h
    obtain ⟨H, hH, hH'⟩ := (c X Y).1.exists_isInduced_isEquivalence (c X' Y').1 (F X X' g)
      (F Y Y' h) (hF' X X' g) (hF' Y Y' h)
    obtain ⟨u, hu⟩ := TransportData.exists_names (d := d (X ⊗ Y)) (d' := d (X' ⊗ Y')) H hH'
    have hn := TransportData.tensors_naturality (hF X X' g) hH' hH (hFn X X' g) (hFn Y Y' h) hu
      (hc X Y) (hc X' Y')
    obtain ⟨e⟩ := hiso (g ⊗ₘ h) (isModuleFunctor_of_isInduced (c X Y).2 (c X' Y').2 (hF X X' g)
      (hF Y Y' h) hH) hH' hu
      ((cancel_epi (ν X Y)).1 ((matching_naturality (f X) (f Y) (f X') (f Y') (f (X ⊗ Y))
        (f (X' ⊗ Y')) (Functor.LaxMonoidal.μ_natural Φ g h)).trans hn.symm))
    have : (c X Y).1.IsInduced (c X' Y').1 (F X X' g) (F Y Y' h) (F _ _ (g ⊗ₘ h)) :=
      IsInducedFunctor.of_iso e.symm hH
    exact this
  · -- associator
    intro X Y Z
    obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.Composite.exists_isAssociator (c X Y).1
      (c (X ⊗ Y) Z).1 (c Y Z).1 (c X (Y ⊗ Z)).1
    have ha' : a.toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk' a'.toFunctor (FinBimodCat.toFunctorIso η).symm
        (FinBimodCat.toFunctorIso ε)
    obtain ⟨h, hh⟩ := TransportData.exists_names (d := d ((X ⊗ Y) ⊗ Z)) (d' := d (X ⊗ (Y ⊗ Z))) a
      ha'
    have hn := TransportData.tensors_associativity (c X Y).2 ha ha' hh (hc X Y) (hc (X ⊗ Y) Z)
      (hc Y Z) (hc X (Y ⊗ Z))
    obtain ⟨e⟩ := hiso (α_ X Y Z).hom
      (isModuleFunctor_of_isAssociator (c X Y).2 (c (X ⊗ Y) Z).2 (c Y Z).2 (c X (Y ⊗ Z)).2 ha) ha'
      hh
      ((cancel_epi (ν (X ⊗ Y) Z)).1 ((cancel_epi (ν X Y ▷ (d Z).aut)).1 (hn.symm ▸
        assoc_of_matching (fx := f (X ⊗ (Y ⊗ Z))) (fa := f X) (fb := f Y) (fc := f Z)
          (fab := f (X ⊗ Y)) (fbc := f (Y ⊗ Z)) (TP := Functor.LaxMonoidal.μ Φ X Y)
          (TX := Functor.LaxMonoidal.μ Φ (X ⊗ Y) Z ≫ Φ.map (α_ X Y Z).hom)
          (TQ := Functor.LaxMonoidal.μ Φ Y Z) (TY := Functor.LaxMonoidal.μ Φ X (Y ⊗ Z))
          (by simp [ν]) (by simp [ν, T]) (by simp [ν]) (by simp [ν])
          (Functor.LaxMonoidal.associativity Φ X Y Z).symm)))
    have : FinBimodCat.Composite.IsAssociator (c X Y).1 (c (X ⊗ Y) Z).1 (c Y Z).1 (c X (Y ⊗ Z)).1
        (F _ _ (α_ X Y Z).hom) :=
      IsAssociator.of_iso e.symm ha
    exact this
  · exact FinBimodCat.Composite.exists_unitor_equivalence (c (𝟙_ P) (𝟙_ P)).1 _ (hF' _ _ _)
      (U ≫ selfToRegular C)
      (@Functor.isEquivalence_trans _ _ _ _ _ _ U.toFunctor (selfToRegular C).toFunctor hU'
        (inferInstanceAs (𝟭 C.carrier).IsEquivalence))

end NamedPresentation

end Presentation

section Reverse

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)
  [inst : BraidedCategory C.carrier]

/-- Braided autoequivalences as ones for the reversed braiding. -/
def reverseFunctor : BraidedAutGroupoid k C.carrier ⥤ RevAutGroupoid C where
  obj F := revAut F
  map f := revAutMap f
  map_id _ :=
    let := reverseBraiding C.carrier
    hom_ext fun _ => rfl
  map_comp f g := revAutMap_comp f g

/-- Reversing the braiding does not change composition. -/
instance : (reverseFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f G =>
        (Category.comp_id _).trans
          ((revAutMap_whiskerRight f G).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun F g =>
        (Category.comp_id _).trans
          ((revAutMap_whiskerLeft F g).symm.trans (Category.id_comp _).symm)
      associativity := fun F G H => by
        refine (congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans ?_
        refine (Category.id_comp _).trans ((revAutMap_associator F G H).trans ?_)
        refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_)
        exact ((Category.comp_id _).trans (whiskerLeft_id _ _)).symm
      left_unitality := fun F => by
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).symm
        exact (let := reverseBraiding C.carrier
          hom_ext fun _ => rfl : _ = revAutMap (λ_ F).hom).trans (Category.id_comp _).symm
      right_unitality := fun F => by
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (whiskerLeft_id _ _) (Category.id_comp _)).symm
        exact (let := reverseBraiding C.carrier
          hom_ext fun _ => rfl : _ = revAutMap (ρ_ F).hom).trans (Category.id_comp _).symm }

/-- Reversing the braiding twice gives it back. -/
instance : (reverseFunctor C).IsEquivalence where
  faithful := ⟨fun {F G _ _} h => hom_ext fun x => congrArg
    (fun η : revAut F ⟶ revAut G => let := reverseBraiding C.carrier; (natTrans η).app x) h⟩
  full := ⟨fun f => ⟨@revAutMap k _ C (reverseBraiding C.carrier) _ _ f, rfl⟩⟩
  essSurj := ⟨fun F => ⟨@revAut k _ C (reverseBraiding C.carrier) F, ⟨Iso.refl F⟩⟩⟩

end Reverse

end FurtherTheory.FourthInvariant

end
