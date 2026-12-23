/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryLinear
import Canon.Lemmas.LanglandsSatake.Fibre.SwapExchangeStep

/-!
# The maps of the fibres of two pairs read as morphisms of the objects

Classes out of a fixed object are a linear functor of their targets, and along a functor that is
bijective on them they are moved back.  When every map of the fibres at a point comes from a map
of the central fibres with which it exchanges the classes of two families, and every map of the
central fibres is that of a morphism `A ⊗ B ⟶ B ⊗ A` on bottom classes, every map of the fibres at
the point is that of such a morphism on the readings there.

## Main definitions

* `LanglandsSatake.classesFunctor`: all classes out of an object, as a functor of the target.
* `LanglandsSatake.movedBack`: classes moved back along a functor bijective on them.

## Main results

* `LanglandsSatake.exists_morphism_of_fibre_map`
-/

noncomputable section

universe t v v₀ v₀' v₁ v₁' u u₀ u₀' u₁ u₁'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory

namespace LanglandsSatake

variable (k : Type t) [Field k]

/-- All classes out of `O`, as a functor of the target. -/
def classesFunctor {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{t} D] (O : D) :
    D ⥤ ModuleCat.{t} k where
  obj X := ModuleCat.of k (∀ n, Ext.{t} O X n)
  map g := ModuleCat.ofHom
    { toFun := fun z => gradedPost z g
      map_add' := fun z z' => funext fun n => by simp [gradedPost, Ext.add_comp]
      map_smul' := fun r z => funext fun n => by simp [gradedPost, Ext.smul_comp] }
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun z => gradedPost_id z)
  map_comp g g' := ModuleCat.hom_ext (LinearMap.ext fun z => (gradedPost_gradedPost z g g').symm)

instance {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{t} D] (O : D) :
    (classesFunctor k O).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun z => gradedPost_hom_add z _ _)

instance {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{t} D] (O : D) :
    (classesFunctor k O).Linear k where
  map_smul _ r := ModuleCat.hom_ext (LinearMap.ext fun z => gradedPost_hom_smul r z _)

variable {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁] [Linear k D₁] [HasExt.{t} D₁]
  {D₁' : Type u₁'} [Category.{v₁'} D₁'] [Abelian D₁'] [Linear k D₁'] [HasExt.{t} D₁']
  (S : D₁' ⥤ D₁) [S.Additive] [S.Linear k] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  {O₁ : D₁} {O₁' : D₁'} (v₁ : O₁ ⟶ S.obj O₁')
  (hS : ∀ M n, Function.Bijective fun y : Ext.{t} O₁' M n =>
    (Ext.mk₀ v₁).comp (y.mapExactFunctor S) (zero_add n))

/-- Classes moved along `S` and preceded by `v₁`. -/
def movedForth (M : D₁') : (∀ n, Ext.{t} O₁' M n) ≃ₗ[k] ∀ n, Ext.{t} O₁ (S.obj M) n :=
  LinearEquiv.ofBijective
    { toFun := fun y => gradedPre v₁ (gradedMap S y)
      map_add' := fun y y' => by rw [gradedMap_add, gradedPre_add]
      map_smul' := fun r y => by rw [gradedMap_smul, gradedPre_smul, RingHom.id_apply] }
    ⟨fun y y' h => funext fun n => (hS M n).1 (congrFun h n),
      fun z => ⟨fun n => ((hS M n).2 (z n)).choose, funext fun n => ((hS M n).2 (z n)).choose_spec⟩⟩

/-- Classes moved back along a functor bijective on them. -/
def movedBack : S ⋙ classesFunctor k O₁ ⟶ classesFunctor k O₁' where
  app M := ModuleCat.ofHom (movedForth k S v₁ hS M).symm.toLinearMap
  naturality M M' g := ModuleCat.hom_ext (LinearMap.ext fun z => by
    obtain ⟨y, rfl⟩ := (movedForth k S v₁ hS M).surjective z
    change (movedForth k S v₁ hS M').symm (gradedPost (movedForth k S v₁ hS M y) (S.map g)) =
      gradedPost ((movedForth k S v₁ hS M).symm (movedForth k S v₁ hS M y)) g
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
    change gradedPost (gradedPre v₁ (gradedMap S y)) (S.map g) =
      gradedPre v₁ (gradedMap S (gradedPost y g))
    rw [gradedMap_gradedPost, gradedPre_gradedPost])

variable {C : Type*} [Category C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{t} k) {A B : C}
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [HasExt.{t} D₀]
  {D₀' : Type u₀'} [Category.{v₀'} D₀'] [Abelian D₀'] [HasExt.{t} D₀']
  (ψ : D₀' ⥤ D₀) [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ]
  {O₀ N : D₀} {O₀' N' : D₀'} (v₀ : O₀ ⟶ ψ.obj O₀')
  {X : D₁} {X' : D₁'} {E E' : ℕ → Type*}
  (R₀ : ∀ n, E n → Ext.{t} O₀ N n → Prop) (R₀' : ∀ n, E' n → Ext.{t} O₀' N' n → Prop)
  (R₁ : ∀ n, E n → Ext.{t} O₁ X n → Prop) (R₁' : ∀ n, E' n → Ext.{t} O₁' X' n → Prop)
  (hexchange : ∀ w : X ⟶ S.obj X', ∃ φ₀ : N ⟶ ψ.obj N', ∀ n (x : E n), ∃ x' : E' n,
    (∀ y y', R₀ n x y → R₀' n x' y' → y.comp (Ext.mk₀ φ₀) (add_zero n) =
      (Ext.mk₀ v₀).comp (y'.mapExactFunctor ψ) (zero_add n)) ∧
    ∀ y y', R₁ n x y → R₁' n x' y' → y.comp (Ext.mk₀ w) (add_zero n) =
      (Ext.mk₀ v₁).comp (y'.mapExactFunctor S) (zero_add n))
  -- the families of the two pairs and their readings
  (e : F.obj (A ⊗ B) → ∀ n, E n) (e' : F.obj (B ⊗ A) → ∀ n, E' n) (he' : Function.Surjective e')
  (bottom : F.obj (A ⊗ B) → ∀ n, Ext.{t} O₀ N n) (bottom' : F.obj (B ⊗ A) → ∀ n, Ext.{t} O₀' N' n)
  (hbottom' : Function.Injective bottom')
  (hr₀ : ∀ v n, R₀ n (e v n) (bottom v n)) (hr₀' : ∀ v n, R₀' n (e' v n) (bottom' v n))
  (κ : F.obj (A ⊗ B) → ∀ n, Ext.{t} O₁ X n) (κ' : F.obj (B ⊗ A) → ∀ n, Ext.{t} O₁' X' n)
  (hr₁ : ∀ v n, R₁ n (e v n) (κ v n)) (hr₁' : ∀ v n, R₁' n (e' v n) (κ' v n))
  (hmor : ∀ φ₀ : N ⟶ ψ.obj N', ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ v y',
    gradedPost (bottom v) φ₀ = gradedPre v₀ (gradedMap ψ y') → bottom' ((F.map f).hom v) = y')

include hexchange he' hbottom' hr₀ hr₀' hr₁ hr₁' hmor in
/-- **Every map of the fibres is that of a morphism on the readings.** -/
theorem exists_morphism_of_fibre_map (w : X ⟶ S.obj X') :
    ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ v, κ' ((F.map f).hom v) =
      ((movedBack k S v₁ hS).app X').hom (((classesFunctor k O₁).map w).hom (κ v)) := by
  obtain ⟨φ₀, hφ₀⟩ := hexchange w
  obtain ⟨f, hf⟩ := hmor φ₀
  refine ⟨f, fun v => ?_⟩
  choose x' h₀ h₁ using fun n => hφ₀ n (e v n)
  obtain ⟨v', hv'⟩ := he' x'
  obtain rfl : v' = (F.map f).hom v := hbottom' (hf v (bottom' v') <|
    funext fun n => h₀ n _ _ (hr₀ v n) (hv' ▸ hr₀' v' n)).symm
  refine ((movedForth k S v₁ hS X').symm_apply_eq.2 ?_).symm
  exact funext fun n => h₁ n _ _ (hr₁ v n) (hv' ▸ hr₁' _ n)

end LanglandsSatake

end
