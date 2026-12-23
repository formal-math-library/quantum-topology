/-
Idempotents, biproducts and evaluation in categories of module transformations.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RegularEvaluation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SplitModuleTransformation

/-!
# Categories of module transformations

Into a linear module 2-category with idempotent complete additive categories of 1-morphisms the
categories of module transformations are idempotent complete and have finite biproducts. Out of
the regular module they are finite semisimple when those of 1-morphisms are.

* `HigherFusion.ModuleTwoFunctor.isIdempotentComplete_hom`: idempotents split.
* `HigherFusion.ModuleTwoFunctor.hasFiniteBiproducts_hom`: finite biproducts.
* `CategoryTheory.Linear.IsFiniteSemisimple.of_fullyFaithful`: full additive subcategories.
* `HigherFusion.ModuleTwoFunctor.isFiniteSemisimple_hom_regular`: out of the regular module.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Linear.IsFiniteSemisimple

variable {k : Type w} [Field k] {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]

/-- A category with finite biproducts and split idempotents that is fully faithfully and linearly
contained in a finite semisimple category is finite semisimple. -/
theorem of_fullyFaithful (Φ : A ⥤ B) [Φ.Additive] [Φ.Linear k] [Φ.Full] [Φ.Faithful]
    [HasFiniteBiproducts A] [IsIdempotentComplete A] (h : IsFiniteSemisimple k B) :
    IsFiniteSemisimple k A := by
  classical
  have hfin (X Y : A) : Module.Finite k (X ⟶ Y) := by
    have := h.2.1 (Φ.obj X) (Φ.obj Y)
    exact Module.Finite.of_injective (Φ.mapLinearMap k : (X ⟶ Y) →ₗ[k] _)
      fun f g hfg => Φ.map_injective hfg
  have hreg {X Y : A} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
    obtain ⟨g, hg⟩ := exists_regular h (Φ.map f)
    exact ⟨Φ.preimage g, Φ.map_injective (by simpa using hg)⟩
  obtain ⟨s, hs⟩ := h.2.2
  let s' := {T : s // ∃ (Y : A) (u : T.1 ⟶ Φ.obj Y) (v : Φ.obj Y ⟶ T.1), u ≫ v = 𝟙 _}
  choose Yc uc vc huv using fun T : s' => T.2
  have hG : ∀ X : A, 𝟙 X ≠ 0 → ∃ (j : s') (f : Yc j ⟶ X), f ≠ 0 := by
    intro X hX
    obtain ⟨n, S, ι, π, hS, hsum⟩ := exists_cover h (Φ.obj X)
    have hreg' (a : Fin n) := exists_regular h (ι a)
    by_contra! hcon
    refine hX (Φ.map_injective ?_)
    rw [Φ.map_id, Φ.map_zero, ← hsum]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_contra hne
    have hι : ι a ≠ 0 := fun h0 => hne (by rw [h0, comp_zero])
    obtain ⟨g, hg⟩ := hreg' a
    have := hS a
    have hg1 : ι a ≫ g = 𝟙 (S a) := by
      have hne' : ι a ≫ g ≠ 0 := fun h0 => hι (by rw [← hg, reassoc_of% h0, zero_comp])
      have := @isIso_of_ne_zero _ _ _ _ _ _ h _ _ (hS a) (hS a) _ hne'
      rw [← cancel_mono (ι a ≫ g), Category.assoc, reassoc_of% hg, Category.id_comp]
    obtain ⟨T, hT, ⟨e⟩⟩ := hs (S a) (hS a)
    let j : s' := ⟨⟨T, hT⟩, X, e.inv ≫ ι a, g ≫ e.hom, by simp [reassoc_of% hg1]⟩
    have h0 := hcon j (Φ.preimage (vc j ≫ e.inv ≫ ι a))
    have h1 := congrArg Φ.map h0
    simp only [Functor.map_preimage, Functor.map_zero] at h1
    refine hι ?_
    have h2 : e.inv ≫ ι a = 0 := by
      rw [← Category.id_comp (e.inv ≫ ι a), ← huv j, Category.assoc, h1, comp_zero]
    rw [← cancel_epi e.inv, h2, comp_zero]
  have := SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin Yc hG
  have := SemisimpleAbelian.isSemisimple_of_regular k hreg fun X : A => hfin X X
  exact TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian k A

end CategoryTheory.Linear.IsFiniteSemisimple

namespace HigherFusion.ModuleTwoFunctor

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} [B.IsLinear k]

include k in
/-- Idempotent module modifications split. -/
theorem isIdempotentComplete_hom [∀ a b : N, IsIdempotentComplete (a ⟶ b)]
    (F G : ModuleTwoFunctor A B) : IsIdempotentComplete (F ⟶ G) := by
  refine ⟨fun θ e he => ?_⟩
  choose q i p hip hpi using fun m => IsIdempotentComplete.idempotents_split
    (C := F.obj m ⟶ G.obj m) (θ.trans.app m) (e.1.as.app m)
    (congrArg (fun Γ => Γ.1.as.app m) he)
  let S : Reduction.SplitData (fun _ : Unit => θ.trans) :=
    { e := fun _ _ => e.1
      q := q
      i := fun _ m => i m
      p := fun _ m => p m
      sum_eq := fun m => by simpa using hip m
      e_app := fun _ _ m => (hpi m).symm }
  refine ⟨S.transformation k (fun _ _ => e.2), S.inclusion k _ (), S.projection k _ (),
    modification_ext fun m => hip m, modification_ext fun m => hpi m⟩

include k in
/-- Module transformations have finite biproducts. -/
theorem hasFiniteBiproducts_hom [∀ a b : N, HasFiniteBiproducts (a ⟶ b)]
    (F G : ModuleTwoFunctor A B) :
    letI := homPreadditive k A B F G
    HasFiniteBiproducts (F ⟶ G) := by
  let := homPreadditive k A B F G
  refine ⟨fun n => ⟨fun θ => ?_⟩⟩
  classical
  let S : Reduction.SplitData (fun j => (θ j).trans) :=
    { e := fun j l => if h : j = l then eqToHom (by rw [h]) else (0 : θ j ⟶ θ l).1
      q := fun m => ⨁ fun j => (θ j).trans.app m
      i := fun j m => biproduct.π (fun j => (θ j).trans.app m) j
      p := fun j m => biproduct.ι (fun j => (θ j).trans.app m) j
      sum_eq := fun m => biproduct.total
      e_app := fun j l m => by
        by_cases h : j = l
        · subst h
          simp
        · rw [dif_neg h, biproduct.ι_π_ne _ h]
          rfl }
  have he (j l : Fin n) : Transformation.IsModuleModification (S.e j l) := by
    by_cases h : j = l
    · subst h
      simpa [S] using Transformation.isModuleModification_id (θ j)
    · simpa [S, h] using (0 : θ j ⟶ θ l).2
  let b : Bicone θ :=
    { pt := S.transformation k he
      π := fun j => S.inclusion k he j
      ι := fun j => S.projection k he j
      ι_π := fun j l => by
        refine modification_ext fun m => ?_
        by_cases h : j = l
        · subst h
          simp only [eqToHom_refl, dite_true]
          exact biproduct.ι_π_self _ _
        · rw [dif_neg h]
          exact biproduct.ι_π_ne _ h }
  refine HasBiproduct.mk ⟨b, isBilimitOfTotal b (modification_ext fun m => ?_)⟩
  refine Eq.trans ?_ (biproduct.total (f := fun j => (θ j).trans.app m))
  exact map_sum (AddMonoidHom.mk' (fun Γ : b.pt ⟶ b.pt => Γ.1.as.app m) fun _ _ => rfl) _ _

/-- Evaluation at an object is linear. -/
theorem evalFunctor_additive (F G : ModuleTwoFunctor A B) (m : M) :
    letI := homPreadditive k A B F G
    letI := homLinear k A B F G
    (evalFunctor F G m).Additive ∧ (evalFunctor F G m).Linear k := by
  let := homPreadditive k A B F G
  let := homLinear k A B F G
  exact ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }⟩

include k in
/-- **Out of the regular module the categories of module transformations are finite
semisimple.** -/
theorem isFiniteSemisimple_hom_regular
    (h : ∀ a b : N, Linear.IsFiniteSemisimple k (a ⟶ b))
    (F G : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B) :
    letI := homPreadditive k (ModuleTwoCategory.regular MC) B F G
    letI := homLinear k (ModuleTwoCategory.regular MC) B F G
    Linear.IsFiniteSemisimple k (F ⟶ G) := by
  let := homPreadditive k (ModuleTwoCategory.regular MC) B F G
  let := homLinear k (ModuleTwoCategory.regular MC) B F G
  have : ∀ a b : N, IsIdempotentComplete (a ⟶ b) := fun a b => have := (h a b).1; inferInstance
  have : ∀ a b : N, HasFiniteBiproducts (a ⟶ b) := fun a b => have := (h a b).1; inferInstance
  have := isIdempotentComplete_hom k F G
  have := hasFiniteBiproducts_hom k F G
  have := (evalFunctor_additive k F G MC.tensorUnit.unit).1
  have := (evalFunctor_additive k F G MC.tensorUnit.unit).2
  exact Linear.IsFiniteSemisimple.of_fullyFaithful (evalFunctor F G MC.tensorUnit.unit) (h _ _)

end HigherFusion.ModuleTwoFunctor
