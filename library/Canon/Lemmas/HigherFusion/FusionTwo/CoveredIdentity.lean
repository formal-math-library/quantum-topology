/-
Identities of covered objects are values of linear functors.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.WhiskerAdjunction
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.SemisimpleAbelian.IsoClassesEquivalence
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Identities of covered objects

Let `T` be a linear pseudofunctor from a finite semisimple 2-category to itself, let `I` and `X` be
objects and let linear functors `L Y` take the 1-morphisms `I ⟶ T Y` to 1-morphisms `X ⟶ Y`,
compatibly with 1-morphisms `Y ⟶ Y'`. If `L Z` is bijective on isomorphism classes for objects `Z`
that cover `X`, then it is fully faithful there; by adjunction `L X` is fully faithful on the
1-morphisms that come from these `Z`, so the idempotent that cuts out the identity of `X` lifts and
the identity is isomorphic to a value of `L X`.

* `HigherFusion.exists_lift_of_cover`: the statement.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

noncomputable section

namespace CategoryTheory.Adjunction

variable {k : Type w} [Ring k] {C D : Type*} [Category C] [Category D] [Preadditive C]
  [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C}

/-- The bijection of an adjunction with a linear right adjoint, as a linear equivalence. -/
def homLinearEquivOfLinear (adj : F ⊣ G) [G.Additive] [G.Linear k] (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[k] (X ⟶ G.obj Y) :=
  { adj.homEquiv X Y with
    map_add' f g := by simp [homEquiv_unit]
    map_smul' r f := by simp [homEquiv_unit] }

end CategoryTheory.Adjunction

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] [IsAlgClosed k]
  (hB : IsFiniteSemisimpleTwoCategory B k) {T : B ⥤ᵖ B} (hT : T.LocallyLinear k) {I X : B}
  (L : ∀ Y, (I ⟶ T.obj Y) ⥤ (X ⟶ Y)) (hL : ∀ Y, (L Y).Additive) (hL' : ∀ Y, (L Y).Linear k)
  (e : ∀ {Y Y' : B} (c : I ⟶ T.obj Y) (p : Y ⟶ Y'), (L Y').obj (c ≫ T.map p) ≅ (L Y).obj c ≫ p)

include hB hT hL hL' e

/-- **The identity of a covered object is a value.** -/
theorem exists_lift_of_cover {J : Type*} [Fintype J] (Z : J → B)
    (injZ : ∀ j, ∀ c c', Nonempty ((L (Z j)).obj c ≅ (L (Z j)).obj c') → Nonempty (c ≅ c'))
    (surjZ : ∀ j f, ∃ c, Nonempty ((L (Z j)).obj c ≅ f))
    (ι : ∀ j, X ⟶ Z j) (π : ∀ j, Z j ⟶ X) (s : ∀ j, 𝟙 X ⟶ ι j ≫ π j)
    (r : ∀ j, ι j ≫ π j ⟶ 𝟙 X) (h : ∑ j, s j ≫ r j = 𝟙 (𝟙 X)) :
    ∃ c, Nonempty ((L X).obj c ≅ 𝟙 X) := by
  have hA (Y : B) := hB.isFiniteSemisimple I (T.obj Y)
  have (j : J) := Linear.IsFiniteSemisimple.faithful_of_isoClasses (hA (Z j)) (L (Z j)) (injZ j)
  have (j : J) := Linear.IsFiniteSemisimple.full_of_isoClasses (hA (Z j))
    (hB.isFiniteSemisimple X (Z j)) (L (Z j)) (injZ j) (surjZ j)
  -- faithfulness at the covered object
  have (Y : B) := (hA Y).1
  have hfX : (L X).Faithful := by
    refine Linear.IsFiniteSemisimple.faithful_of_isZero (hA X) (L X) fun c hc => ?_
    have : (T.mapFunctor X X).Additive := ⟨hT.map₂_add _ _⟩
    have := precomp_additive k (T.obj X) c
    let F := T.mapFunctor X X ⋙ precomp _ c
    have h0 (j : J) : IsZero (F.obj (ι j ≫ π j)) :=
      (isZero_comp_left k (Linear.IsFiniteSemisimple.isZero_of_map (L (Z j)) (injZ j)
        ((isZero_comp_left k hc (ι j)).of_iso (e c (ι j)))) (T.map (π j))).of_iso
          (whiskerLeftIso c (T.mapComp (ι j) (π j)) ≪≫ (α_ _ _ _).symm)
    have h1 : IsZero (F.obj (𝟙 X)) := (IsZero.iff_id_eq_zero _).2 <| by
      rw [← F.map_id, ← h, F.map_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [F.map_comp, (h0 j).eq_zero_of_tgt (F.map (s j)), zero_comp]
    exact h1.of_iso ((ρ_ c).symm ≪≫ whiskerLeftIso c (T.mapId X).symm)
  -- values that come from the covering objects
  choose c₀ e₀ using fun j => surjZ j (ι j)
  let c₁ (j : J) := c₀ j ≫ T.map (π j)
  let t (j : J) : (L X).obj (c₁ j) ≅ ι j ≫ π j :=
    e (c₀ j) (π j) ≪≫ whiskerRightIso (e₀ j).some (π j)
  have hl : ∀ (z : B) {y y' : B} (g : y ⟶ y'), (postcomp z g).Linear k := fun z y y' g =>
    ⟨fun θ r => LocallyLinear.smul_whiskerRight r θ g⟩
  have : ∀ a b : B, ∀ f g : a ⟶ b, FiniteDimensional k (f ⟶ g) := fun a b f g =>
    (hB.isFiniteSemisimple a b).2.1 f g
  have hfull (j : J) (c : I ⟶ T.obj X) :
      Function.Surjective ((L X).mapLinearMap k : (c₁ j ⟶ c) →ₗ[k] _) := by
    obtain ⟨⟨π', ⟨adj⟩⟩, -⟩ := hB.hasAdjoints (π j)
    let adjA := (T.mapAdjunction adj).postcompAdj I
    let adjB := adj.postcompAdj X
    have := postcomp_additive k I (T.map π')
    have := hl I (T.map π')
    have := postcomp_additive k X π'
    have := hl X π'
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 (L X).map_injective
    calc Module.finrank k (c₁ j ⟶ c)
        = Module.finrank k (c₀ j ⟶ c ≫ T.map π') :=
          (adjA.homLinearEquivOfLinear (c₀ j) c).finrank_eq
      _ = Module.finrank k ((L (Z j)).obj (c₀ j) ⟶ (L (Z j)).obj (c ≫ T.map π')) :=
          (LinearEquiv.ofBijective ((L (Z j)).mapLinearMap k)
            ⟨(L (Z j)).map_injective, (L (Z j)).map_surjective⟩).finrank_eq
      _ = Module.finrank k ((L (Z j)).obj (c₀ j) ⟶ (L X).obj c ≫ π') :=
          (Linear.homCongr k (Iso.refl _) (e c π')).finrank_eq
      _ = Module.finrank k ((L (Z j)).obj (c₀ j) ≫ π j ⟶ (L X).obj c) :=
          (adjB.homLinearEquivOfLinear ((L (Z j)).obj (c₀ j)) ((L X).obj c)).finrank_eq.symm
      _ = _ := (Linear.homCongr k (e (c₀ j) (π j)).symm (Iso.refl _)).finrank_eq
  -- the identity is a retract of the value of their sum
  classical
  let C := ⨁ c₁
  let a : 𝟙 X ⟶ (L X).obj C := ∑ j, s j ≫ (t j).inv ≫ (L X).map (biproduct.ι c₁ j)
  let b : (L X).obj C ⟶ 𝟙 X := ∑ j, (L X).map (biproduct.π c₁ j) ≫ (t j).hom ≫ r j
  have hb (j : J) : (L X).map (biproduct.ι c₁ j) ≫ b = (t j).hom ≫ r j := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single j (fun j' _ hj => ?_) (by simp),
      ← Functor.map_comp_assoc, biproduct.ι_π_self, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Functor.map_comp_assoc, biproduct.ι_π_ne _ hj.symm, Functor.map_zero, zero_comp]
  have hab : a ≫ b = 𝟙 (𝟙 X) := by
    rw [Preadditive.sum_comp, ← h]
    exact Finset.sum_congr rfl fun j _ => by simp [hb]
  obtain ⟨q, hq⟩ : ∃ q, (L X).map q = b ≫ a := by
    choose q hq using fun j => hfull j C ((L X).map (biproduct.ι c₁ j) ≫ b ≫ a)
    refine ⟨∑ j, biproduct.π c₁ j ≫ q j, ?_⟩
    have h1 (j : J) : (L X).map (biproduct.π c₁ j ≫ q j) =
        (L X).map (biproduct.π c₁ j ≫ biproduct.ι c₁ j) ≫ b ≫ a := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← hq]
      rfl
    have h2 : ∑ j, biproduct.π c₁ j ≫ biproduct.ι c₁ j = 𝟙 C :=
      IsBilimit.total (biproduct.isBilimit c₁)
    rw [Functor.map_sum, Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.sum_comp,
      ← Functor.map_sum, h2, CategoryTheory.Functor.map_id, Category.id_comp]
  have hqq : q ≫ q = q := (L X).map_injective <| by
    rw [Functor.map_comp, hq, Category.assoc, reassoc_of% hab]
  obtain ⟨c, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split C q hqq
  exact ⟨c, ⟨{
    hom := (L X).map i ≫ b
    inv := a ≫ (L X).map p
    hom_inv_id := by
      rw [Category.assoc, ← Category.assoc b, ← hq, ← Functor.map_comp, ← Functor.map_comp, ← hpi,
        Category.assoc, hip, Category.comp_id, hip, CategoryTheory.Functor.map_id]
    inv_hom_id := by
      rw [Category.assoc, ← Functor.map_comp_assoc, hpi, hq, Category.assoc, hab, Category.comp_id,
        hab] }⟩⟩

end HigherFusion

end
