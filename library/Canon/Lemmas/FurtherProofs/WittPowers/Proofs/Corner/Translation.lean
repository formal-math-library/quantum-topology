import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeEndofunctors

/-!
# Module functors on a module category with a generator

Let every object `m` of a module category be `J m ⊙ₗ g` for a module functor `J` to the acting
category. Then a module functor is known from its value at `g`. In particular a module endofunctor
of a bimodule category whose value at `g` is `g ⊙ᵣ d` is the action of `d`.

## Main results

* `FurtherProofs.WittPowers.exists_iso_of_generator`: module functors with isomorphic values at
  the generator are isomorphic.
* `FurtherProofs.WittPowers.nonempty_iso_translation`: endofunctors of a bimodule category.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace FurtherProofs.WittPowers

open Canon

universe w v u₁ u₂ u₃

attribute [local instance] MonoidalCategory.selfLeftAction

section Generator

variable {C M L : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  [Category* L] [MonoidalLeftAction C L] (J : M ⥤ C) {g : M} (s : ∀ m, J.obj m ⊙ₗ g ≅ m)
  (F : M ⥤ L) [F.LeftLinear C]

/-- The values of a module functor from its value at a generator. -/
noncomputable def fromGenerator (m : M) : J.obj m ⊙ₗ F.obj g ≅ F.obj m :=
  asIso (μₗ F (J.obj m) g) ≪≫ F.mapIso (s m)

theorem fromGenerator_hom (m : M) :
    (fromGenerator J s F m).hom = μₗ F (J.obj m) g ≫ F.map (s m).hom :=
  rfl

variable {J s}

theorem map_fromGenerator
    (hs : ∀ {m m' : M} (f : m ⟶ m'), J.map f ⊵ₗ g ≫ (s m').hom = (s m).hom ≫ f)
    {m m' : M} (f : m ⟶ m') :
    J.map f ⊵ₗ F.obj g ≫ (fromGenerator J s F m').hom =
      (fromGenerator J s F m).hom ≫ F.map f := by
  rw [fromGenerator_hom, fromGenerator_hom, μₗ_naturality_left_assoc, ← F.map_comp, hs,
    F.map_comp, Category.assoc]

variable [J.LaxLeftLinear C]

theorem μₗ_fromGenerator
    (hl : ∀ (c : C) (m : M), μₗ J c m ⊵ₗ g ≫ (s (c ⊙ₗ m)).hom =
      (αₗ c (J.obj m) g).hom ≫ c ⊴ₗ (s m).hom) (c : C) (m : M) :
    μₗ J c m ⊵ₗ F.obj g ≫ (fromGenerator J s F (c ⊙ₗ m)).hom =
      (αₗ c (J.obj m) (F.obj g)).hom ≫ c ⊴ₗ (fromGenerator J s F m).hom ≫ μₗ F c m := by
  rw [fromGenerator_hom, fromGenerator_hom, μₗ_naturality_left_assoc, ← F.map_comp, hl,
    F.map_comp, MonoidalLeftAction.actionHomRight_comp, Category.assoc, μₗ_naturality_right]
  exact (reassoc_of% μₗ_associativity F c (J.obj m) g) (F.map (c ⊴ₗ (s m).hom))

/-- Module functors with isomorphic values at a generator are isomorphic. -/
theorem exists_iso_of_generator
    (hs : ∀ {m m' : M} (f : m ⟶ m'), J.map f ⊵ₗ g ≫ (s m').hom = (s m).hom ≫ f)
    (hl : ∀ (c : C) (m : M), μₗ J c m ⊵ₗ g ≫ (s (c ⊙ₗ m)).hom =
      (αₗ c (J.obj m) g).hom ≫ c ⊴ₗ (s m).hom)
    (G : M ⥤ L) [G.LeftLinear C] (e : F.obj g ≅ G.obj g) :
    ∃ θ : F ≅ G, ∀ (c : C) (m : M),
      μₗ F c m ≫ θ.hom.app (c ⊙ₗ m) = c ⊴ₗ θ.hom.app m ≫ μₗ G c m := by
  let θ (m : M) : F.obj m ≅ G.obj m := (fromGenerator J s F m).symm ≪≫
    (MonoidalLeftAction.actionLeft L (J.obj m)).mapIso e ≪≫ fromGenerator J s G m
  have h (m : M) : (fromGenerator J s F m).hom ≫ (θ m).hom =
      J.obj m ⊴ₗ e.hom ≫ (fromGenerator J s G m).hom :=
    Iso.hom_inv_id_assoc _ _
  refine ⟨NatIso.ofComponents θ fun {m m'} f ↦ ?_, fun c m ↦ ?_⟩
  · rw [← cancel_epi (fromGenerator J s F m).hom, ← Category.assoc, ← map_fromGenerator F hs,
      Category.assoc, h, reassoc_of% h, ← map_fromGenerator G hs,
      MonoidalLeftAction.action_exchange_assoc]
  · change μₗ F c m ≫ (θ (c ⊙ₗ m)).hom = c ⊴ₗ (θ m).hom ≫ μₗ G c m
    rw [← cancel_epi (c ⊴ₗ (fromGenerator J s F m).hom),
      ← cancel_epi (αₗ c (J.obj m) (F.obj g)).hom]
    calc _ = (μₗ J c m ⊵ₗ F.obj g ≫ (fromGenerator J s F (c ⊙ₗ m)).hom) ≫ (θ (c ⊙ₗ m)).hom := by
          rw [μₗ_fromGenerator F hl]
          simp only [Category.assoc]
      _ = (c ⊗ J.obj m) ⊴ₗ e.hom ≫ μₗ J c m ⊵ₗ G.obj g ≫
          (fromGenerator J s G (c ⊙ₗ m)).hom := by
          rw [Category.assoc, h, ← MonoidalLeftAction.action_exchange_assoc]
          rfl
      _ = (αₗ c (J.obj m) (F.obj g)).hom ≫ (c ⊴ₗ J.obj m ⊴ₗ e.hom ≫
          c ⊴ₗ (fromGenerator J s G m).hom) ≫ μₗ G c m := by
          rw [μₗ_fromGenerator G hl]
          simp
      _ = _ := by
          rw [← MonoidalLeftAction.actionHomRight_comp, ← h,
            MonoidalLeftAction.actionHomRight_comp, Category.assoc]

end Generator

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]

/-- Let a module functor `J` to the acting category give every object back as `J m ⊙ₗ g`. Then a
module endofunctor whose value at `g` is `g ⊙ᵣ d` is the action of `d`. -/
theorem nonempty_iso_translation (J : M ⥤ C) [J.LeftLinear C] {g : M} (s : ∀ m, J.obj m ⊙ₗ g ≅ m)
    (hs : ∀ {m m' : M} (f : m ⟶ m'), J.map f ⊵ₗ g ≫ (s m').hom = (s m).hom ≫ f)
    (hl : ∀ (c : C) (m : M), μₗ J c m ⊵ₗ g ≫ (s (c ⊙ₗ m)).hom =
      (αₗ c (J.obj m) g).hom ≫ c ⊴ₗ (s m).hom)
    (F : CocontinuousModuleFunctor k C M M) {d : D}
    (e : F.obj.functor.obj g ≅ g ⊙ᵣ d) :
    Nonempty (F ≅ d ⊙ₗ CocontinuousModuleFunctor.idObj k C M) := by
  obtain ⟨θ, hθ⟩ := exists_iso_of_generator F.obj.functor hs hl
    (d ⊙ₗ CocontinuousModuleFunctor.idObj k C M).obj.functor e
  exact ⟨CocontinuousModuleFunctor.isoMk θ hθ⟩

end FurtherProofs.WittPowers
