import Canon.HigherFusion.GappedBoundary.InvertibleBraided
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# The Morita 4-category of finitely cocomplete braided tensor categories

The cells are those of `HigherFusion.IsInvertibleBraidedCategory`, in whose namespace the results are.

* `HasInverse.top`: an object invertible there is invertible in the presentable Morita 4-category.
* `hasInverse_vect`: the vector spaces are invertible there.
* `HasInverse.of_braided_equivalence`: invertibility passes along braided equivalences.
* `IsObj.of_isIndCompletion`: an ind-completion by a braided functor is an object there, so no
  choice of ind-completion matters.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor BraidedDualizability

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion.IsInvertibleBraidedCategory

variable {k : Type u} [Field k]

/-- Equivalence by cells that come from finitely cocomplete categories is equivalence in the
presentable Morita 4-category. -/
theorem AreEquivalentOne.top {X Y : BrTensCat k} {C D : CentralAlg X Y}
    (h : AreEquivalentOne C D) :
    IsEquivalentOne (⊤ : SubBrTens k) (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩)
      ⟨C, trivial⟩ ⟨D, trivial⟩ := by
  obtain ⟨M, N, P, Q, -, hP, ⟨e⟩, hQ, ⟨e'⟩⟩ := h
  exact ⟨⟨M, trivial⟩, ⟨N, trivial⟩, ⟨P, trivial⟩, ⟨Q, trivial⟩, hP, ⟨e, trivial, trivial⟩, hQ,
    ⟨e', trivial, trivial⟩⟩

/-- An object invertible in the Morita 4-category of finitely cocomplete braided tensor categories
is invertible in the presentable Morita 4-category. -/
theorem HasInverse.top {X : BrTensCat k} (h : HasInverse X) :
    IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩ := by
  obtain ⟨Y, P, -, hT, C, D, E, F, -, hE, hE', hF, hF'⟩ := h
  exact ⟨⟨Y, trivial⟩, ⟨P, trivial⟩, hT, ⟨C, trivial⟩, ⟨D, trivial⟩, ⟨E, trivial⟩, ⟨F, trivial⟩,
    hE, hE'.top, hF, hF'.top⟩

/-- The identity 1-morphism of an object is a 1-morphism of the same kind. -/
theorem IsObj.isOne_regular {X : BrTensCat k} (h : IsObj X) : IsOne (CentralAlg.regular X) :=
  ⟨h, fun x y hx hy => h.2.2 x y hx hy⟩

/-- The identity 2-morphism of a 1-morphism is a 2-morphism of the same kind. -/
theorem IsOne.isTwo_regular {X Y : BrTensCat k} {C : CentralAlg X Y} (h : IsOne C) :
    IsTwo (CenteredBimod.regular C) :=
  ⟨h.1.1, fun c m hc hm => h.1.2.2 c m hc hm, fun m d hm hd => h.1.2.2 m d hm hd⟩

/-- Equivalence of 1-morphisms of this kind is reflexive. -/
theorem IsOne.areEquivalentOne_refl {X Y : BrTensCat k} {C : CentralAlg X Y} (h : IsOne C) :
    AreEquivalentOne C C :=
  ⟨CenteredBimod.regular C, CenteredBimod.regular C, CenteredBimod.regular C,
    CenteredBimod.regular C,
    ⟨h.isTwo_regular, h.isTwo_regular, h.isTwo_regular, h.isTwo_regular⟩,
    ⟨CenteredBimod.Composite.ofLeftAction _⟩, ⟨Bicategory.Equivalence.id _⟩,
    ⟨CenteredBimod.Composite.ofLeftAction _⟩, ⟨Bicategory.Equivalence.id _⟩⟩

variable (k) in
/-- The vector spaces come from the finite-dimensional ones: they are locally finitely presentable
and a tensor product of finite-dimensional spaces is finite-dimensional. -/
theorem isObj_vect : IsObj (BrTensCat.vect k) := by
  refine ⟨PrTensorLemmas.isLocallyFinitelyPresentable_moduleCat k, ?_, fun (x y : ModuleCat.{u} k)
    hx hy => ?_⟩
  · exact PrTensorLemmas.isFinitelyPresentable_of_finite k (ModuleCat.of k k)
  · have := PrTensorLemmas.finite_of_isFinitelyPresentable k x hx
    have := PrTensorLemmas.finite_of_isFinitelyPresentable k y hy
    exact PrTensorLemmas.isFinitelyPresentable_of_finite k (ModuleCat.of k (TensorProduct k x y))

variable (k) in
/-- The vector spaces are invertible in the Morita 4-category of finitely cocomplete braided
tensor categories, by regular cells. -/
theorem hasInverse_vect : HasInverse (BrTensCat.vect k) := by
  have hV := isObj_vect k
  have hR := hV.isOne_regular
  exact ⟨BrTensCat.vect k, BrTensCat.vect k, ⟨hV, hV⟩, ⟨vectTensorProduct k⟩,
    CentralAlg.regular _, CentralAlg.regular _, CentralAlg.regular _, CentralAlg.regular _,
    ⟨hR, hR, hR, hR⟩,
    ⟨CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))⟩,
    hR.areEquivalentOne_refl,
    ⟨CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))⟩,
    hR.areEquivalentOne_refl⟩

/-- Invertibility passes along braided equivalences: the inverse and the product stay. -/
theorem HasInverse.of_braided_equivalence {X X' : BrTensCat k} (e : X'.carrier ≌ X.carrier)
    [e.functor.Additive] [e.functor.Linear k] [e.functor.Braided] (h : HasInverse X) :
    HasInverse X' := by
  obtain ⟨Y, P, hYP, ⟨T⟩, hP⟩ := h
  let _ : T.functor.Monoidal := T.monoidal
  have : (CategoryTheory.Equivalence.refl (C := Y.carrier)).functor.Additive :=
    inferInstanceAs (𝟭 Y.carrier).Additive
  have : (CategoryTheory.Equivalence.refl (C := Y.carrier)).functor.Linear k :=
    inferInstanceAs ((𝟭 Y.carrier).Linear k)
  refine ⟨Y, P, hYP, ⟨{
    functor := e.functor.prod (𝟭 Y.carrier) ⋙ T.functor
    monoidal := inferInstance
    isProdBraided := TensorCat.prod_braided_comp_braiding _ _ _ T.isProdBraided
    isDeligneKellyProduct := ?_ }⟩, hP⟩
  refine (T.isDeligneKellyProduct.precomp_equivalence e CategoryTheory.Equivalence.refl).of_iso
    (T := e.functor ⋙ Functor.curry.obj T.functor ⋙
      (Functor.whiskeringLeft _ _ _).obj CategoryTheory.Equivalence.refl.functor)
    (T' := Functor.curry.obj (e.functor.prod (𝟭 Y.carrier) ⋙ T.functor)) ?_
  refine NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => Iso.refl _) fun g => ?_)
    fun {x x'} f => NatTrans.ext (funext fun y => ?_)
  · change T.functor.map (Prod.mkHom (𝟙 (e.functor.obj x)) g) ≫ 𝟙 _ =
      𝟙 _ ≫ T.functor.map (Prod.mkHom (e.functor.map (𝟙 x)) g)
    rw [e.functor.map_id, Category.comp_id, Category.id_comp]
  · change T.functor.map (Prod.mkHom (e.functor.map f) (𝟙 y)) ≫ 𝟙 _ =
      𝟙 _ ≫ T.functor.map (Prod.mkHom (e.functor.map f) (𝟙 y))
    rw [Category.comp_id, Category.id_comp]

section IndCompletion

variable {B : Type (u + 1)} [Category.{u} B] {M : Type (u + 1)} [Category.{u} M]

/-- Every compact object of an ind-completion is a retract of an object that is completed. -/
theorem exists_retract {I : B ⥤ M} (hI : IsIndCompletion I) (x : M)
    [IsFinitelyPresentable.{u} x] : ∃ b : B, Nonempty (Retract x (I.obj b)) := by
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit x
  obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc e.inv
  exact ⟨F.obj j, ⟨{
    i := p
    r := c.ι.app j ≫ e.hom
    retract := by
      erw [← Category.assoc, hp, e.inv_hom_id] }⟩⟩

/-- A locally presentable category that is an ind-completion is locally finitely presentable, and
the category that is completed is then essentially small. -/
theorem isLocallyFinitelyPresentable_of_isIndCompletion [IsLocallyPresentable.{u} M] {I : B ⥤ M}
    (hI : IsIndCompletion I) :
    EssentiallySmall.{u} B ∧ IsLocallyFinitelyPresentable.{u} M := by
  have := hI.full
  have := hI.faithful
  obtain ⟨κ, hκ, _⟩ := IsLocallyPresentable.exists_cardinal.{u} M
  have : HasColimitsOfSize.{u, u} M := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have hle : ObjectProperty.isFinitelyPresentable.{u} M ≤ isCardinalPresentable M κ :=
    fun x hx => by
      have : IsCardinalPresentable x Cardinal.aleph0.{u} := hx
      exact isCardinalPresentable_of_le (κ := Cardinal.aleph0) x
        (Cardinal.IsRegular.aleph0_le hκ.out)
  have hs : ObjectProperty.EssentiallySmall.{u} (ObjectProperty.isFinitelyPresentable.{u} M) :=
    ObjectProperty.EssentiallySmall.of_le hle
  refine ⟨?_, ?_⟩
  · let L : B ⥤ (ObjectProperty.isFinitelyPresentable.{u} M).FullSubcategory :=
      ObjectProperty.lift _ I hI.isFinitelyPresentable_obj
    have : L.Full := Functor.Full.of_comp_faithful_iso
      (ObjectProperty.liftCompιIso (ObjectProperty.isFinitelyPresentable.{u} M) I
        hI.isFinitelyPresentable_obj)
    have : L.Faithful := Functor.Faithful.of_comp_iso
      (ObjectProperty.liftCompιIso (ObjectProperty.isFinitelyPresentable.{u} M) I
        hI.isFinitelyPresentable_obj)
    exact essentiallySmall_of_fully_faithful L
  · refine { exists_generator := ⟨ObjectProperty.isFinitelyPresentable.{u} M, hs, fun x hx => hx,
      fun x => ?_⟩ }
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit x
    exact ⟨J, inferInstance, (isCardinalFiltered_aleph0_iff J).2 inferInstance, ⟨{
      toColimitPresentation := ({
        diag := F ⋙ I
        ι := c.ι
        isColimit := hc } : ColimitPresentation J c.pt).ofIso e
      prop_diag_obj := fun j => hI.isFinitelyPresentable_obj (F.obj j) }⟩⟩

/-- The ind-completion of a small braided category by a braided functor is an object that comes from
finitely cocomplete categories: the unit is completed and the tensor product of two compact objects
is a retract of a completed tensor product. -/
theorem IsObj.of_isIndCompletion {X : BrTensCat k} [MonoidalCategory B] (I : B ⥤ X.carrier)
    [I.Monoidal] (hI : IsIndCompletion I) : IsObj X := by
  have := X.isPrTensor.locallyPresentable
  refine ⟨(isLocallyFinitelyPresentable_of_isIndCompletion hI).2, ?_,
    fun (x y : X.carrier) (hx : IsFinitelyPresentable.{u} x) (hy : IsFinitelyPresentable.{u} y) =>
      ?_⟩
  · have := hI.isFinitelyPresentable_obj (𝟙_ B)
    exact isCardinalPresentable_of_iso (Functor.Monoidal.εIso I).symm Cardinal.aleph0.{u}
  · obtain ⟨a, ⟨ra⟩⟩ := exists_retract hI x
    obtain ⟨b, ⟨rb⟩⟩ := exists_retract hI y
    have := hI.isFinitelyPresentable_obj (a ⊗ b)
    have : IsFinitelyPresentable.{u} (I.obj a ⊗ I.obj b) :=
      isCardinalPresentable_of_iso (Functor.Monoidal.μIso I a b).symm Cardinal.aleph0.{u}
    have : IsFinitelyPresentable.{u} ((tensorLeft (I.obj a)).obj (I.obj b)) := this
    exact ((ra.map (tensorRight y)).trans (rb.map (tensorLeft (I.obj a)))).isCardinalPresentable
      Cardinal.aleph0.{u}

end IndCompletion

end HigherFusion.IsInvertibleBraidedCategory
