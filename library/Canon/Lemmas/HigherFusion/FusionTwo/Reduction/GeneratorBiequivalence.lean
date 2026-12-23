/-
A pseudofunctor that matches the endomorphisms of generators is a biequivalence.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.LocalEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.CategoryTheory.Bicategory.SeparableMonadTransport
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.AdjunctionAlgebra

/-!
# Biequivalences from generators

Let every object of `M` be a retract of `R`, and let every object of `D` receive an adjunction
with split counit from `F R`, where the pseudofunctor `F` is an equivalence on the endomorphisms
of `R`. When the separable monads of `M` split, `F` is an equivalence of bicategories.

## Main results

* `HigherFusion.Reduction.exists_monad_preimage`: a separable monad pulls back.
* `HigherFusion.Reduction.isEquivalence_of_generator`: the biequivalence.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : M ⥤ᵖ D) {a : M}

/-- A separable monad on an image pulls back along a fully faithful functor on endomorphisms. -/
theorem exists_monad_preimage [(F.mapFunctor a a).Full] [(F.mapFunctor a a).Faithful]
    (p : a ⟶ a) [MonObj (F.map p)] (hp : IsSeparableMonad (F.map p)) :
    ∃ _ : MonObj p, IsSeparableMonad p ∧ mapMul F (monadMul p) = monadMul (F.map p) := by
  have surj : ∀ {f g : a ⟶ a} (x : F.map f ⟶ F.map g), ∃ y : f ⟶ g, F.map₂ y = x :=
    fun x => (F.mapFunctor a a).map_surjective x
  have inj : ∀ {f g : a ⟶ a} {x y : f ⟶ g}, F.map₂ x = F.map₂ y → x = y :=
    fun h => (F.mapFunctor a a).map_injective h
  obtain ⟨u, hu⟩ := surj ((F.mapId a).hom ≫ monadUnit (F.map p))
  obtain ⟨m, hm⟩ := surj ((F.mapComp p p).hom ≫ monadMul (F.map p))
  obtain ⟨c, hl, hr, hc⟩ := hp
  obtain ⟨s, hs⟩ := surj (c ≫ (F.mapComp p p).inv)
  let _ : MonObj p :=
    { one := u
      mul := m
      one_mul := by
        change u ▷ p ≫ m = (λ_ p).hom
        refine inj ?_
        have h : monadUnit (F.map p) ▷ F.map p ≫ monadMul (F.map p) = _ := MonObj.one_mul (F.map p)
        simp [hu, hm, F.map₂_whisker_right, F.map₂_left_unitor]
        rw [h]
        rfl
      mul_one := by
        change p ◁ u ≫ m = (ρ_ p).hom
        refine inj ?_
        have h : F.map p ◁ monadUnit (F.map p) ≫ monadMul (F.map p) = _ :=
          MonObj.mul_one (F.map p)
        simp [hu, hm, F.map₂_whisker_left, F.map₂_right_unitor]
        rw [h]
        rfl
      mul_assoc := by
        change m ▷ p ≫ m = (α_ p p p).hom ≫ p ◁ m ≫ m
        refine inj ?_
        have h : monadMul (F.map p) ▷ F.map p ≫ monadMul (F.map p) = _ :=
          MonObj.mul_assoc (F.map p)
        simp [hm, F.map₂_whisker_right, F.map₂_whisker_left, F.map₂_associator]
        rw [h]
        rfl }
  refine ⟨inferInstance, ⟨s, ?_, ?_, ?_⟩, ?_⟩
  · change m ≫ s = p ◁ s ≫ (α_ p p p).inv ≫ m ▷ p
    refine inj ?_
    simp [hs, hm, F.map₂_whisker_right, F.map₂_whisker_left, map₂_associator_inv',
      reassoc_of% (show monadMul (F.map p) ≫ c = _ from hl)]
  · change m ≫ s = s ▷ p ≫ (α_ p p p).hom ≫ p ◁ m
    refine inj ?_
    simp [hs, hm, F.map₂_whisker_right, F.map₂_whisker_left, F.map₂_associator,
      reassoc_of% (show monadMul (F.map p) ≫ c = _ from hr)]
  · change s ≫ m = 𝟙 p
    refine inj ?_
    simp [hs, hm, show c ≫ monadMul (F.map p) = 𝟙 _ from hc]
  · change (F.mapComp p p).inv ≫ F.map₂ m = _
    rw [hm, Iso.inv_hom_id_assoc]

variable {k : Type w} [Field k] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

include k in
/-- **A pseudofunctor matching the endomorphisms of generators is a biequivalence.** -/
theorem isEquivalence_of_generator (r : ∀ X, PointRetraction a X)
    [(F.mapFunctor a a).IsEquivalence] (hM : ∀ b c : M, IsIdempotentComplete (b ⟶ c))
    (hsplit : SeparableMonadsSplit M) (hD : ∀ b c : D, Linear.IsFiniteSemisimple k (b ⟶ c))
    (hgen : ∀ d : D, ∃ (l : F.obj a ⟶ d) (l' : d ⟶ F.obj a) (adj : Bicategory.Adjunction l l')
      (s : 𝟙 d ⟶ l' ≫ l), s ≫ adj.counit = 𝟙 (𝟙 d)) :
    F.IsEquivalence := by
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor F (fun d => ?_)
    (F.mapFunctor_isEquivalence_of_retraction r hM)
  obtain ⟨l, l', adj, s, hs⟩ := hgen d
  let p := (F.mapFunctor a a).objPreimage (l ≫ l')
  let e : F.map p ≅ l ≫ l' := (F.mapFunctor a a).objObjPreimageIso _
  obtain ⟨h1, h2⟩ := adjunctionMul_section adj s
  let sec₀ := l ◁ ((λ_ l').inv ≫ s ▷ l' ≫ (α_ l' l l').hom) ≫ (α_ l l' (l ≫ l')).inv
  let mon₀ : MonObj (C := EndMonoidal (F.obj a)) (l ≫ l') :=
    { one := adj.unit
      mul := adjunctionMul adj
      one_mul := adjunctionMul_one' adj
      mul_one := adjunctionMul_one adj
      mul_assoc := adjunctionMul_assoc adj }
  let _ : MonObj (F.map p) := MonObj.ofIso (C := EndMonoidal (F.obj a)) e.symm
  have hμ : adjunctionMul adj ≫ e.inv =
      e.inv ▷ (l ≫ l') ≫ F.map p ◁ e.inv ≫ monadMul (F.map p) := by
    change _ = _ ≫ _ ≫ (MonoidalCategoryStruct.tensorHom (C := EndMonoidal (F.obj a)) e.hom e.hom ≫
      adjunctionMul adj ≫ e.inv)
    rw [show MonoidalCategoryStruct.tensorHom (C := EndMonoidal (F.obj a)) e.hom e.hom =
      e.hom ▷ F.map p ≫ (l ≫ l') ◁ e.hom from MonoidalCategory.tensorHom_def _ _]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  have hsec : sec₀ ≫ adjunctionMul adj = 𝟙 (l ≫ l') := by
    calc _ = 𝟙 _ ⊗≫ l ◁ (s ≫ adj.counit) ▷ l' ⊗≫ 𝟙 _ := by
          simp only [sec₀, adjunctionMul]; bicategory
      _ = _ := by rw [hs]; bicategory
  obtain ⟨_, hp, hmul⟩ := exists_monad_preimage F p
    (isSeparableMonad_of_iso e.symm (adjunctionMul adj) sec₀ hμ h2 h1 hsec)
  obtain ⟨b, m, m', S, hS⟩ := hsplit a p hp
  obtain ⟨t, ht⟩ := hS.exists_splitEpi
  have h₁ : SplitsThrough p (monadMul p) b :=
    ⟨m, m', S.adj, ⟨t, ht⟩, S.ψ, (Category.assoc _ _ _).trans (by simpa using S.mul_ψ)⟩
  have h₂ : SplitsThrough (F.map p) (mapMul F (monadMul p)) d := by
    refine SplitsThrough.of_iso (m := adjunctionMul adj) e.symm ?_ ⟨l, l', adj, ⟨s, hs⟩, Iso.refl _, by simp⟩
    rw [hmul]
    exact hμ
  obtain ⟨E⟩ := (h₁.map F).nonempty_equivalence hD h₂
  exact ⟨b, E.hom, E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩

end HigherFusion.Reduction
