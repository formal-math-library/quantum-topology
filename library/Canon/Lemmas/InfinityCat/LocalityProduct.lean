import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LeftAnodyne
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres

/-!
# Locality along products

For a monomorphism `g : K ⟶ K'` and a family `Φ : K' ⊗ J ⟶ S` of maps of `K'` into the base,
restriction along `g ▷ J` is a trivial fibration on maps into a left fibration as soon as it is
one along `g` at each vertex of `J`.  This is the commutation of limits with limits.

## Main result

* `InfinityCat.LeftLocalization.restricts_whiskerRight`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S K K' J : SSet.{u}} {W : Over S}

/-- Locality along a product with `J` is tested at the vertices of `J`. -/
theorem restricts_whiskerRight (hW : SSet.leftFibrations W.hom) (g : K ⟶ K') [Mono g]
    (Φ : K' ⊗ J ⟶ S)
    (h : ∀ j : J _⦋0⦌, Restricts
      (Over.homMk g rfl : Over.mk (g ≫ lift (𝟙 K') (SSet.const j) ≫ Φ) ⟶
        Over.mk (lift (𝟙 K') (SSet.const j) ≫ Φ)) W) :
    Restricts (Over.homMk (g ▷ J) rfl : Over.mk ((g ▷ J) ≫ Φ) ⟶ Over.mk Φ) W := by
  intro P Q a ha
  have : Mono a := ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let u₀ : K' ⊗ (J ⊗ P) ⟶ W.left := (α_ _ _ _).inv ≫ u
  let v₀ : K ⊗ (J ⊗ Q) ⟶ W.left := (α_ _ _ _).inv ≫ v
  have hu₀ : u₀ ≫ W.hom = (K' ◁ fst J P) ≫ Φ := by
    refine (Category.assoc _ _ _).trans ((congrArg ((α_ _ _ _).inv ≫ ·) hu).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
  have hv₀ : v₀ ≫ W.hom = (g ▷ _) ≫ (K' ◁ fst J Q) ≫ Φ := by
    refine (Category.assoc _ _ _).trans ((congrArg ((α_ _ _ _).inv ≫ ·) hv).trans ?_)
    change (α_ _ _ _).inv ≫ fst _ _ ≫ (g ▷ J) ≫ Φ = _
    simp only [← Category.assoc]
    exact congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have huv₀ : (g ▷ _) ≫ u₀ = (K ◁ (J ◁ a)) ≫ v₀ := by
    simp only [u₀, v₀, ← Category.assoc]
    rw [associator_inv_naturality_left, associator_inv_naturality_right, Category.assoc,
      Category.assoc]
    exact congrArg ((α_ _ _ _).inv ≫ ·) huv
  let r : (ihom K').obj W.left ⟶
      pullback ((ihom K).map W.hom) ((MonoidalClosed.pre g).app S) :=
    pullback.lift ((MonoidalClosed.pre g).app W.left) ((ihom K').map W.hom)
      (((MonoidalClosed.pre g).naturality W.hom).symm)
  have hr₁ : r ≫ pullback.fst _ _ = (MonoidalClosed.pre g).app W.left := pullback.lift_fst _ _ _
  have hr₂ : r ≫ pullback.snd _ _ = (ihom K').map W.hom := pullback.lift_snd _ _ _
  let β : J ⊗ Q ⟶ pullback ((ihom K).map W.hom) ((MonoidalClosed.pre g).app S) :=
    pullback.lift (curry v₀) (curry ((K' ◁ fst J Q) ≫ Φ)) (by
      rw [← curry_natural_right, curry_pre_app, hv₀])
  have hβ₁ : β ≫ pullback.fst _ _ = curry v₀ := pullback.lift_fst _ _ _
  have hβ₂ : β ≫ pullback.snd _ _ = curry ((K' ◁ fst J Q) ≫ Φ) := pullback.lift_snd _ _ _
  have hπ : SSet.leftFibrations r := SSet.leftFibrations_pullbackObjObjπ hW
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom g W.hom)
  let q : pullback r β ⟶ J ⊗ Q := pullback.snd _ _
  have hq : SSet.leftFibrations q :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback r β) hπ
  have hqt : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    refine hq.rlp_monomorphisms_of_fibres fun z n w hw => ?_
    let j : J _⦋0⦌ := (fst J Q).app _ z
    let w₀ : (∂Δ[n] : SSet.{u}) ⟶ (ihom K').obj W.left := w ≫ pullback.fst _ _
    have hwπ : w₀ ≫ r = SSet.const z ≫ β := by
      exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) hw)))
    have hw₁ : w₀ ≫ (MonoidalClosed.pre g).app W.left = SSet.const z ≫ curry v₀ := by
      have e := congrArg (· ≫ pullback.fst _ _) hwπ
      simpa only [Category.assoc, hr₁, hβ₁] using e
    have hw₂ : w₀ ≫ (ihom K').map W.hom = SSet.const z ≫ curry ((K' ◁ fst J Q) ≫ Φ) := by
      have e := congrArg (· ≫ pullback.snd _ _) hwπ
      simpa only [Category.assoc, hr₂, hβ₂] using e
    have hj : ∀ (Z : SSet.{u}), (K' ◁ (SSet.const z : Z ⟶ J ⊗ Q)) ≫ (K' ◁ fst J Q) =
        fst K' Z ≫ lift (𝟙 K') (SSet.const j) := fun Z =>
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [j])
    obtain ⟨L, hL, hLu, hLv⟩ := exists_extension
      (h j (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
        (MorphismProperty.monomorphisms.infer_property _))
      (uncurry w₀) ((K ◁ SSet.const z) ≫ v₀)
      (by
        change uncurry w₀ ≫ W.hom = fst _ _ ≫ lift (𝟙 K') (SSet.const j) ≫ Φ
        rw [← uncurry_natural_right, hw₂, uncurry_natural_left, uncurry_curry,
          reassoc_of% (hj _)])
      (by
        change ((K ◁ SSet.const z) ≫ v₀) ≫ W.hom = fst _ _ ≫ g ≫ lift (𝟙 K') (SSet.const j) ≫ Φ
        rw [Category.assoc, hv₀, whisker_exchange_assoc, reassoc_of% (hj _),
          whiskerRight_fst_assoc])
      (by
        change (g ▷ _) ≫ uncurry w₀ = (K ◁ _) ≫ (K ◁ SSet.const z) ≫ v₀
        rw [← uncurry_pre_app, hw₁, uncurry_natural_left, uncurry_curry,
          ← MonoidalCategory.whiskerLeft_comp_assoc, SSet.comp_const])
    have hLπ : curry L ≫ r = SSet.const z ≫ β := by
      apply pullback.hom_ext
      · rw [Category.assoc, hr₁, Category.assoc, hβ₁, curry_pre_app]
        exact (congrArg curry hLv).trans (curry_natural_left _ _)
      · rw [Category.assoc, hr₂, Category.assoc, hβ₂]
        refine (curry_natural_right L W.hom).symm.trans
          ((congrArg curry ?_).trans (curry_natural_left _ _))
        exact hL.trans (by
          change fst _ _ ≫ lift (𝟙 K') (SSet.const j) ≫ Φ =
            (K' ◁ SSet.const z) ≫ (K' ◁ fst J Q) ≫ Φ
          rw [reassoc_of% (hj _)])
    refine ⟨pullback.lift (curry L) (SSet.const z) hLπ, ?_, pullback.lift_snd _ _ _⟩
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← curry_natural_left]
      exact (congrArg curry hLu).trans (curry_uncurry _)
    · rw [Category.assoc, pullback.lift_snd, SSet.comp_const]
      exact hw.symm
  have : Mono (J ◁ a) := InfinityCat.mono_whiskerLeft _
  have := hqt (J ◁ a) (MorphismProperty.monomorphisms.infer_property _)
  have sqt : CommSq (pullback.lift (f := r) (g := β) (curry u₀) (J ◁ a) (by
      apply pullback.hom_ext
      · rw [Category.assoc, hr₁, Category.assoc, hβ₁, curry_pre_app, huv₀, curry_natural_left]
      · rw [Category.assoc, hr₂, Category.assoc, hβ₂, ← curry_natural_right, hu₀, ← curry_natural_left,
          ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_fst]))
      (J ◁ a) q (𝟙 (J ⊗ Q)) :=
    ⟨by rw [pullback.lift_snd, Category.comp_id]⟩
  let w : J ⊗ Q ⟶ (ihom K').obj W.left := sqt.lift ≫ pullback.fst _ _
  have hwπ : w ≫ r = β := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, show sqt.lift ≫ pullback.snd _ _ = _
      from sqt.fac_right, Category.id_comp]
  have hwu : (J ◁ a) ≫ w = curry u₀ := by
    rw [← Category.assoc, sqt.fac_left, pullback.lift_fst]
  refine ⟨(α_ _ _ _).hom ≫ uncurry w, ?_, ?_, ?_⟩
  · have e : w ≫ (ihom K').map W.hom = curry ((K' ◁ fst J Q) ≫ Φ) :=
      (congrArg (w ≫ ·) hr₂).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) hwπ).trans hβ₂))
    change ((α_ _ _ _).hom ≫ uncurry w) ≫ W.hom = fst _ _ ≫ Φ
    rw [Category.assoc, ← uncurry_natural_right, e, uncurry_curry, ← Category.assoc]
    exact congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · change ((K' ⊗ J) ◁ a) ≫ (α_ _ _ _).hom ≫ uncurry w = u
    rw [← Category.assoc, associator_naturality_right, Category.assoc, ← uncurry_natural_left,
      hwu, uncurry_curry, Iso.hom_inv_id_assoc]
  · change ((g ▷ J) ▷ Q) ≫ (α_ _ _ _).hom ≫ uncurry w = v
    have e : w ≫ (MonoidalClosed.pre g).app W.left = curry v₀ :=
      (congrArg (w ≫ ·) hr₁).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) hwπ).trans hβ₁))
    rw [← Category.assoc, associator_naturality_left, Category.assoc, ← uncurry_pre_app, e,
      uncurry_curry, Iso.hom_inv_id_assoc]

end InfinityCat.LeftLocalization
