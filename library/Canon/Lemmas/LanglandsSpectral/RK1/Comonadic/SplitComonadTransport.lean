import Canon.InfinityCat.PrL
import Canon.Lemmas.CategoryTheory.Adjunction.SplitCounitTransport
import Canon.Lemmas.InfinityCat.Descent.Coaugmentation
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.InfinityCat.TwoCellComponents

/-!
# Split comonads along equivalences

Let `p : D ⟶ Y` be a comonadic functor of stable infinity-categories whose comonad is, on homotopy
categories, split by desuspension: the counit of pullback and pushforward is pointwise a split
epimorphism with kernel the desuspension.  For equivalences `E ≃ D` and `C ≃ Y` the functor
`E ⟶ C` corresponding to `p` has the same properties, so it may be the comonadic side in the
comparison of two split comonads.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5; Riehl, *Category theory in context*,
Proposition 4.4.6.

## Main results

* `LanglandsSpectral.exists_splitComonadic_of_equivalences`
-/

universe w v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial InfinityCat
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable [UnivLE.{w, v}] {E C D Y : SSet.QCat.{v}}

/-- **Split comonadic functors transport along equivalences**: the functor corresponding to `p`
under `a` and `b` is a colimit-preserving, conservative left adjoint preserving split
totalisations, whose counit is split by the desuspension if that of `p` is. -/
theorem exists_splitComonadic_of_equivalences
    (hC : IsStableCategory C.obj) (hCc : SSet.IsCocomplete.{w} C.obj)
    (hY : IsStableCategory Y.obj) {p : D ⟶ Y} {q : Y ⟶ D} (adj : Bicategory.Adjunction p q)
    (hp : SSet.PreservesSmallColimits.{w} p.hom) (hcons : IsConservative p.hom)
    (htot : ∀ V : CosimplicialObjectIn D.obj, IsFSplit p.hom V → HasPreservedTotalization p.hom V)
    (hsplit :
      letI : Preadditive ((truncation 2).obj Y.obj).HomotopyCategory := hoPreadditive hY
      letI : HasShift ((truncation 2).obj Y.obj).HomotopyCategory ℤ := suspensionHasShift hY
      ∃ (ι : shiftFunctor ((truncation 2).obj Y.obj).HomotopyCategory (-1 : ℤ) ⟶
          HoCat.functor q ⋙ HoCat.functor p)
        (w₀ : ∀ x, ι.app x ≫ (TwoCells.homotopyAdjunction adj).counit.app x = 0),
        ∀ x, Nonempty (ShortComplex.mk _ _ (w₀ x)).Splitting)
    {a : E ⟶ D} (ha : InfinityCat.IsEquivalence a.hom) {b : C ⟶ Y}
    (hb : InfinityCat.IsEquivalence b.hom) :
    ∃ (f' : E ⟶ C) (g' : C ⟶ E) (adj₂ : Bicategory.Adjunction f' g'),
      AreNaturallyEquivalent (f'.hom ≫ b.hom) (a.hom ≫ p.hom) ∧
      SSet.PreservesSmallColimits.{w} f'.hom ∧ IsConservative f'.hom ∧
      (∀ V : CosimplicialObjectIn E.obj, IsFSplit f'.hom V →
        HasPreservedTotalization f'.hom V) ∧
      (letI : Preadditive ((truncation 2).obj C.obj).HomotopyCategory := hoPreadditive hC
      ∃ (M' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
          ((truncation 2).obj C.obj).HomotopyCategory)
        (ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f'))
        (w' : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj₂.counit).app x = 0),
        M'.Full ∧ M'.Faithful ∧ M'.PreservesZeroMorphisms ∧
        (∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting) ∧
        ∀ x z, IsShift C.obj (-1) x z → Nonempty (M'.obj (mk x) ≅ mk z)) := by
  have := E.property
  have := C.property
  have := D.property
  have := Y.property
  obtain ⟨a', ⟨aA⟩, -, -, -⟩ := exists_adjoints_of_isEquivalence ha
  obtain ⟨b', -, ⟨aB⟩, -, ⟨εB⟩⟩ := exists_adjoints_of_isEquivalence hb
  let f' := a ≫ p ≫ b'
  let g' := (b ≫ q) ≫ a'
  let adj₂ : Bicategory.Adjunction f' g' := aA.comp (adj.comp aB)
  have hsq : AreNaturallyEquivalent (f'.hom ≫ b.hom) (a.hom ≫ p.hom) :=
    areNaturallyEquivalent_comp_of_iso a p εB
  obtain ⟨j⟩ := nonempty_iso_of_areNaturallyEquivalent (f := f' ≫ b) (g := a ≫ p) hsq
  refine ⟨f', g', adj₂, hsq, ?_, isConservative_of_square ha hsq.symm hcons,
    hasPreservedTotalization_of_square ha hb hsq.symm htot, ?_⟩
  · obtain ⟨adjB⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory b' b).2 ⟨aB⟩
    exact PresentableObj.preservesSmallColimits_comp ha.preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hp
        ((preservesSmallColimits_iff _).2 fun _ _ _ _ hh => adjB.isColimitCocone_comp hh))
  -- the homotopy categories
  let _ : Preadditive (hoFunctor.obj C.obj) := hoPreadditive hC
  let _ : HasShift (hoFunctor.obj C.obj) ℤ := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C.obj) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hC n
  let φC := suspensionShiftIso hC
  let _ : Pretriangulated (hoFunctor.obj C.obj) := cofiberPretriangulated hC φC
  let _ : Preadditive (hoFunctor.obj Y.obj) := hoPreadditive hY
  let _ : HasShift (hoFunctor.obj Y.obj) ℤ := suspensionHasShift hY
  have := hasZeroObject_hoFunctor hY.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj Y.obj) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hY n
  let φY := suspensionShiftIso hY
  let _ : Pretriangulated (hoFunctor.obj Y.obj) := cofiberPretriangulated hY φY
  let _ : Preadditive ((truncation 2).obj C.obj).HomotopyCategory := hoPreadditive hC
  let _ : HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ := suspensionHasShift hC
  let _ : Preadditive ((truncation 2).obj Y.obj).HomotopyCategory := hoPreadditive hY
  let _ : HasShift ((truncation 2).obj Y.obj).HomotopyCategory ℤ := suspensionHasShift hY
  let U : ((truncation 2).obj E.obj).HomotopyCategory ⥤
      ((truncation 2).obj D.obj).HomotopyCategory := HoCat.functor a
  let U' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj Y.obj).HomotopyCategory := HoCat.functor b
  have : U.IsEquivalence := isEquivalence_hoFunctor_map ha
  have : U'.IsEquivalence := isEquivalence_hoFunctor_map hb
  obtain ⟨hs, ht⟩ := exists_isTriangulated_of_preservesSmallColimits (C := C.obj) (D := Y.obj)
    (F := b.hom) hb.preservesSmallColimits hY.exists_zero φC φY hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete hCc fun _ => inferInstance) (fun _ => Iff.rfl)
    fun _ => Iff.rfl
  let : (hoFunctor.map b.hom).toFunctor.CommShift ℤ := hs
  have := ht
  let : U'.CommShift ℤ := hs
  have : U'.Additive := inferInstanceAs (hoFunctor.map b.hom).toFunctor.Additive
  have hcomp : ∀ {A B Z : SSet.QCat.{v}} (f : A ⟶ B) (g : B ⟶ Z),
      HoCat.functor (f ≫ g) = HoCat.functor f ⋙ HoCat.functor g := fun f g =>
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f.hom g.hom)
  let α : U ⋙ HoCat.functor p ≅ HoCat.functor f' ⋙ U' :=
    eqToIso (hcomp a p).symm ≪≫ TwoCells.toHo.mapIso j.symm ≪≫ eqToIso (hcomp f' b)
  obtain ⟨ι₀, w₀, hS⟩ := CategoryTheory.Adjunction.exists_splitting_counit_of_transport
    (TwoCells.homotopyAdjunction adj₂) (TwoCells.homotopyAdjunction adj) α (-1) hsplit
  let ι' : shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory (-1 : ℤ) ⟶
      TwoCells.toHo.obj (g' ≫ f') :=
    { app := fun x => ι₀.app x
      naturality := fun x z m => by
        obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
        obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective z
        exact (ι₀.naturality m).trans
          (congrArg (ι₀.app _ ≫ ·) (TwoCells.functor_comp_map g' f' m).symm) }
  refine ⟨_, ι', fun x => ?_, inferInstance, inferInstance, inferInstance, fun x => ?_,
    fun x z h => (isShift_iff φC hC (-1) x z).1 h⟩
  · obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact w₀ _
  · obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact hS _

end LanglandsSpectral

end
