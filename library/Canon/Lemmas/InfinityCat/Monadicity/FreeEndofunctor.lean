/-
The endofunctor of a monad as free functor followed by forgetful functor.
-/
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.Monadicity.ActionTransformation
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# The free-forgetful adjunction of a monad

If every object has a free module over a monad `T`, the forgetful functor has a left adjoint, and
`T` is naturally equivalent to the composite: the equivalence at `x` is `T` of the unit followed
by the action on the free module.

## Main results

* `InfinityCat.Monadicity.exists_freeAdjunction`

See more: Lurie, *Higher algebra*, Corollary 4.2.4.8.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.Monadicity

open Truncated (HomotopyCategory)
open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- Two composable homotopies have a composite, whose components are the composites. -/
theorem exists_component_comp {X Y : SSet.QCat.{u}} {f g k : X ⟶ Y}
    (a b : X.obj ⊗ Δ[1] ⟶ Y.obj) (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = g.hom)
    (b₀ : ι₀ ≫ b = g.hom) (b₁ : ι₁ ≫ b = k.hom) :
    ∃ (c : X.obj ⊗ Δ[1] ⟶ Y.obj) (c₀ : ι₀ ≫ c = f.hom) (c₁ : ι₁ ≫ c = k.hom), ∀ x,
      Nonempty (Edge.CompStruct (TwoCells.componentEdge a a₀ a₁ x) (TwoCells.componentEdge b b₀ b₁ x)
        (TwoCells.componentEdge c c₀ c₁ x)) := by
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq (twoCell a a₀ a₁ ≫ twoCell b b₀ b₁)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (twoCell_comp_twoCell_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 hc.symm
  exact ⟨c, c₀, c₁, fun x => nonempty_compStruct_componentEdge h₂ h₀ h₁ x⟩

/-- The component of a homotopy followed by a map. -/
theorem component_comp {X Y Z : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (F : Y ⟶ Z) (x : X _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h ≫ F) =
      F.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

/-- The component of a homotopy after a map. -/
theorem component_whisker {W X Y : SSet.{u}} (L : W ⟶ X) (h : X ⊗ Δ[1] ⟶ Y) (x : W _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ L ▷ Δ[1] ≫ h) =
      SSet.yonedaEquiv (lift (SSet.const (L.app _ x)) (𝟙 Δ[1]) ≫ h) := by
  rw [lift_whiskerRight_assoc, const_comp]

/-- An invertible transformation has an inverse whose components are inverse to its own. -/
theorem exists_inverse_components {X Y : SSet.QCat.{u}} {f g : X ⟶ Y} (a : X.obj ⊗ Δ[1] ⟶ Y.obj)
    (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = g.hom) (ha : IsInvertibleTransformation a) :
    ∃ (b : X.obj ⊗ Δ[1] ⟶ Y.obj) (b₀ : ι₀ ≫ b = g.hom) (b₁ : ι₁ ≫ b = f.hom), ∀ x,
      HomotopyCategory.homMk (TwoCells.componentEdge b b₀ b₁ x).toTruncated ≫
        HomotopyCategory.homMk (TwoCells.componentEdge a a₀ a₁ x).toTruncated = 𝟙 _ := by
  obtain ⟨b, b₀, b₁, hb, -⟩ := exists_twoCell_comp_eq_id a a₀ a₁ ha
  obtain ⟨σ, t₂, t₀, t₁⟩ := (twoCell_comp_twoCell_iff b a (fst X.obj Δ[1] ≫ g.hom) b₀ b₁ a₀ a₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (hb.trans (twoCell_fst g _ _).symm)
  refine ⟨b, b₀, b₁, fun x => ?_⟩
  have := Y.property
  obtain ⟨s⟩ := nonempty_compStruct_componentEdge (a₀ := b₀) (a₁ := b₁) (b₀ := a₀) (b₁ := a₁)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) t₂ t₀ t₁ x
  rw [TwoCells.componentEdge_fst] at s
  exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩).trans (HomotopyCategory.homMk_id _)

/-- Three composable homotopies with invertible composite components give a natural
equivalence. -/
theorem areNaturallyEquivalent_of_components {X Y : SSet.QCat.{u}} {f g h k : X ⟶ Y}
    (a b c : X.obj ⊗ Δ[1] ⟶ Y.obj) (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = g.hom)
    (b₀ : ι₀ ≫ b = g.hom) (b₁ : ι₁ ≫ b = h.hom) (c₀ : ι₀ ≫ c = h.hom) (c₁ : ι₁ ≫ c = k.hom)
    (hiso : ∀ x, IsIso (HomotopyCategory.homMk (TwoCells.componentEdge a a₀ a₁ x).toTruncated ≫
      HomotopyCategory.homMk (TwoCells.componentEdge b b₀ b₁ x).toTruncated ≫
        HomotopyCategory.homMk (TwoCells.componentEdge c c₀ c₁ x).toTruncated)) :
    AreNaturallyEquivalent f.hom k.hom := by
  have := Y.property
  obtain ⟨d, d₀, d₁, hd⟩ := exists_component_comp a b a₀ a₁ b₀ b₁
  obtain ⟨e, e₀, e₁, he⟩ := exists_component_comp d c d₀ d₁ c₀ c₁
  refine ⟨e, e₀, e₁, (isInvertibleTransformation_iff_isIso e e₀ e₁).2 fun x => ?_⟩
  rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 (he x),
    ← (TwoCells.nonempty_compStruct_iff _ _ _).1 (hd x), Category.assoc]
  exact hiso x

/-- A unit followed by an inverted equivalence and an action gives a natural equivalence to the
composite of the adjoints as soon as its components are invertible. -/
theorem areNaturallyEquivalent_of_unit {C M : SSet.QCat.{u}} {L : C ⟶ M} {U inner : M ⟶ C}
    {T : C ⟶ C} {u : C.obj ⊗ Δ[1] ⟶ C.obj} (hu : IsUnitTransformation L.hom U.hom u)
    (lam act : M.obj ⊗ Δ[1] ⟶ C.obj) (l₀ : ι₀ ≫ lam = inner.hom) (l₁ : ι₁ ≫ lam = U.hom)
    (hlam : IsInvertibleTransformation lam) (k₀ : ι₀ ≫ act = inner.hom ≫ T.hom)
    (k₁ : ι₁ ≫ act = U.hom)
    (hiso : ∀ (x : C.obj _⦋0⦌) (e : Edge x (U.hom.app _ (L.hom.app _ x))), IsUniversalArrow U.hom e →
      ∀ l : Edge (U.hom.app _ (L.hom.app _ x)) (inner.hom.app _ (L.hom.app _ x)),
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk
          (TwoCells.componentEdge lam l₀ l₁ (L.hom.app _ x)).toTruncated = 𝟙 _ →
      IsIso (HomotopyCategory.homMk (e.map T.hom).toTruncated ≫
        HomotopyCategory.homMk (l.map T.hom).toTruncated ≫
          HomotopyCategory.homMk (TwoCells.componentEdge (f := inner ≫ T) act k₀ k₁
            (L.hom.app _ x)).toTruncated)) :
    AreNaturallyEquivalent (L.hom ≫ U.hom) T.hom := by
  have := C.property
  obtain ⟨hu₀, hu₁, hu⟩ := hu
  obtain ⟨b, b₀, b₁, hb⟩ := exists_inverse_components lam l₀ l₁ hlam
  refine AreNaturallyEquivalent.symm (areNaturallyEquivalent_of_components (f := T)
    (g := L ≫ U ≫ T) (h := L ≫ inner ≫ T) (k := L ≫ U) (u ≫ T.hom) (L.hom ▷ Δ[1] ≫ b ≫ T.hom)
    (L.hom ▷ Δ[1] ≫ act) ?_ ?_ ?_ ?_ ?_ ?_ fun x => ?_)
  · rw [reassoc_of% hu₀]
  · rw [reassoc_of% hu₁]; rfl
  · rw [ι₀_comp_assoc, reassoc_of% b₀]; rfl
  · rw [ι₁_comp_assoc, reassoc_of% b₁]; rfl
  · rw [ι₀_comp_assoc, k₀]; rfl
  · rw [ι₁_comp_assoc, k₁]; rfl
  obtain ⟨e, he, hue⟩ := hu x
  refine (congrArg (fun q => IsIso q) ?_).mp
    (hiso x e hue (TwoCells.componentEdge b b₀ b₁ (L.hom.app _ x)) (hb _))
  refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_) <;>
    refine congrArg (fun e => HomotopyCategory.homMk e) (Truncated.Edge.ext ?_)
  · exact ((component_comp u T.hom x).trans (congrArg (T.hom.app _) he.symm)).symm
  · exact ((component_whisker L.hom (b ≫ T.hom) x).trans (component_comp b T.hom _)).symm
  · exact (component_whisker L.hom act x).symm

variable {C : SSet.QCat.{u}} {T : (monads C.obj) _⦋0⦌}

/-- The value at `[1]` of a module is its inner object. -/
theorem moduleInner_app_zero (v : (monadModules C.obj T) _⦋0⦌) :
    (moduleInner T).app _ v = moduleInnerObject T v := by
  rw [moduleInner_app]
  exact congrArg markedEntry ((congrArg (fun w => (evalVertex _ _).app _ w)
    ((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C.obj)).apply_symm_apply v.1.1).symm).trans
      (evalVertex_homVertexEquiv _ _))

/-- At a free module the unit, inverted and acted on, is invertible. -/
theorem isIso_map_comp_action {x : C.obj _⦋0⦌} {m n : (monadModules C.obj T) _⦋0⦌}
    {η : Edge x ((monadModulesForget C.obj T).app _ m)} {η₁ : Edge x (moduleInnerObject T m)}
    (hη : IsUniversalArrow (monadModulesForget C.obj T) η)
    (hc : Nonempty (Edge.CompStruct η₁ (moduleLast T m) η))
    (hiso : IsIso (HomotopyCategory.homMk (η₁.map (monadEndofunctor C.obj T)).toTruncated ≫
      HomotopyCategory.homMk (moduleAction T m).toTruncated))
    (hM : Quasicategory (monadModules C.obj T))
    {e : Edge x ((monadModulesForget C.obj T).app _ n)}
    (he : IsUniversalArrow (monadModulesForget C.obj T) e)
    (l : Edge ((monadModulesForget C.obj T).app _ n) (moduleInnerObject T n))
    (hl : HomotopyCategory.homMk l.toTruncated ≫
      HomotopyCategory.homMk (moduleLast T n).toTruncated = 𝟙 _)
    (hlast : IsIso (HomotopyCategory.homMk (moduleLast T n).toTruncated)) :
    IsIso (HomotopyCategory.homMk (e.map (monadEndofunctor C.obj T)).toTruncated ≫
      HomotopyCategory.homMk (l.map (monadEndofunctor C.obj T)).toTruncated ≫
        HomotopyCategory.homMk (moduleAction T n).toTruncated) := by
  have : Quasicategory C.obj := C.property
  obtain ⟨γ, hγ, hηγ⟩ := hη.exists_iso he
  obtain ⟨ψ, hlast', hact⟩ := exists_action_square γ
  rw [TwoCells.nonempty_compStruct_iff] at hc
  have hel : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk l.toTruncated =
      HomotopyCategory.homMk η₁.toTruncated ≫ HomotopyCategory.homMk ψ.toTruncated := by
    rw [← cancel_mono (HomotopyCategory.homMk (moduleLast T n).toTruncated), Category.assoc, hl,
      Category.comp_id, ← hηγ, ← hc, Category.assoc, Category.assoc, hlast']
  obtain ⟨q, hq⟩ := exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
    HomotopyCategory.homMk l.toTruncated)
  obtain ⟨sq⟩ := (TwoCells.nonempty_compStruct_iff e l q).2 hq.symm
  obtain ⟨sq'⟩ := (TwoCells.nonempty_compStruct_iff η₁ ψ q).2 (hel ▸ hq.symm)
  let T₁ := monadEndofunctor C.obj T
  have hT := ((TwoCells.nonempty_compStruct_iff (e.map T₁) (l.map T₁) (q.map T₁)).1
    ⟨sq.map T₁⟩).trans ((TwoCells.nonempty_compStruct_iff (η₁.map T₁) (ψ.map T₁) (q.map T₁)).1
      ⟨sq'.map T₁⟩).symm
  rw [← Category.assoc, hT, Category.assoc, ← hact, ← Category.assoc]
  have : IsIso (HomotopyCategory.homMk (γ.map (monadModulesForget C.obj T)).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hγ).map fun I => (I.map (monadModulesForget C.obj T)).ofEq rfl)
  infer_instance

/-- **The free-forgetful adjunction.**  Its composite is the endofunctor of the monad. -/
theorem exists_freeAdjunction (hM : Quasicategory (monadModules C.obj T))
    (hfree : ∀ x : C.obj _⦋0⦌, ∃ (m : (monadModules C.obj T) _⦋0⦌)
      (η : Edge x ((monadModulesForget C.obj T).app _ m)) (η₁ : Edge x (moduleInnerObject T m)),
      IsUniversalArrow (monadModulesForget C.obj T) η ∧
      Nonempty (Edge.CompStruct η₁ (moduleLast T m) η) ∧
      IsIso (HomotopyCategory.homMk (η₁.map (monadEndofunctor C.obj T)).toTruncated ≫
        HomotopyCategory.homMk (moduleAction T m).toTruncated)) :
    ∃ free : C ⟶ ⟨monadModules C.obj T, hM⟩,
      Nonempty (Adjunction free
        (ObjectProperty.homMk (monadModulesForget C.obj T) : ⟨monadModules C.obj T, hM⟩ ⟶ C)) ∧
      AreNaturallyEquivalent (free.hom ≫ monadModulesForget C.obj T)
        (monadEndofunctor C.obj T) := by
  have : Quasicategory C.obj := C.property
  let M : SSet.QCat.{u} := ⟨monadModules C.obj T, hM⟩
  let U : M ⟶ C := ObjectProperty.homMk (monadModulesForget C.obj T)
  let T₁ : C.obj ⟶ C.obj := monadEndofunctor C.obj T
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects U fun c => by
    obtain ⟨m, η, -, hη, -, -⟩ := hfree c
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow hη⟩
  refine ⟨L, hL.nonempty_adjunction, ?_⟩
  obtain ⟨u, hu⟩ := hL
  let I : M ⟶ C := ObjectProperty.homMk (moduleInner T)
  let E : C ⟶ C := ObjectProperty.homMk (monadEndofunctor C.obj T)
  refine @areNaturallyEquivalent_of_unit C M L U I E u hu
    (moduleTransformation T 0) (moduleTransformation T 1) rfl (ι₁_moduleTransformation T 0)
    (isInvertibleTransformation_moduleTransformation T) (ι₀_moduleTransformation_action T)
    (ι₁_moduleTransformation T 1) fun x e he l hl => ?_
  obtain ⟨m, η, η₁, hη, hc, hiso⟩ := hfree x
  have hlast := (isInvertibleTransformation_iff_isIso (f := ObjectProperty.homMk (moduleInner T))
    (g := U) (moduleTransformation T 0) rfl (ι₁_moduleTransformation T 0)).1
      (isInvertibleTransformation_moduleTransformation T) (L.hom.app _ x)
  have key : ∀ (A : C.obj _⦋0⦌) (_ : A = moduleInnerObject T (L.hom.app _ x))
      (lam : Edge A ((monadModulesForget C.obj T).app _ (L.hom.app _ x)))
      (_ : lam.edge = (moduleLast T (L.hom.app _ x)).edge)
      (act : Edge ((monadEndofunctor C.obj T).app _ A)
        ((monadModulesForget C.obj T).app _ (L.hom.app _ x)))
      (_ : act.edge = (moduleAction T (L.hom.app _ x)).edge)
      (l : Edge ((monadModulesForget C.obj T).app _ (L.hom.app _ x)) A),
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk lam.toTruncated = 𝟙 _ →
      IsIso (HomotopyCategory.homMk lam.toTruncated) →
      IsIso (HomotopyCategory.homMk (e.map (monadEndofunctor C.obj T)).toTruncated ≫
        HomotopyCategory.homMk (l.map (monadEndofunctor C.obj T)).toTruncated ≫
          HomotopyCategory.homMk act.toTruncated) := by
    intro A hA lam hlam act hact l hl hi
    subst hA
    obtain rfl : lam = moduleLast T _ := Edge.ext hlam
    obtain rfl : act = moduleAction T _ := Edge.ext hact
    exact isIso_map_comp_action hη hc hiso hM he l hl hi
  exact key _ (moduleInner_app_zero _)
    (TwoCells.componentEdge (f := I) (g := U) (moduleTransformation T 0) rfl
      (ι₁_moduleTransformation T 0) _) (yonedaEquiv_moduleTransformation T 0 _)
    (TwoCells.componentEdge (f := I ≫ E) (g := U) (moduleTransformation T 1)
      (ι₀_moduleTransformation_action T) (ι₁_moduleTransformation T 1) _)
    (yonedaEquiv_moduleTransformation T 1 _) l hl hlast

end InfinityCat.Monadicity
