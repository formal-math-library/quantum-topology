/-
Completed base changes by deloopings of super vector spaces.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Change
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Extension
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Unique
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.UniversalArrow
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Completion.Monads

/-!
# Completed base changes by deloopings

Let `V` be a delooping of `sVect`.

* `isBaseChange_extensionLeg`, `isMultifusion_extension`: the completed base change of a multifusion
  2-category is a base change and a multifusion 2-category.
* `isWeakEquivalence_extensionMap`: it preserves weak equivalences.
* `isWeakEquivalence_thickeningLeg`, `isWeakEquivalence_thickeningMap`: a multifusion 2-category
  over `sVect` is weakly equivalent to its completed product with `V`.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open FurtherProofs.GrayCategories (completed completedInclusion
  isDenseEmbedding_completedInclusion isIdempotentComplete_completion
  exists_monadSplitting_completion)

namespace FurtherProofs.MultifusionClassification

open RelativeProduct

variable {k : Type u} [Field k]

/-- The 1-morphisms of a multifusion 2-category have finite sums and summands. -/
theorem hasFiniteBiproducts_and_isIdempotentComplete {D : LinearGrayCat.{u, u} k (Fin 1)}
    (hD : D.IsMultifusion) (i j : Fin 1) (x y : D.hom i j) :
    Limits.HasFiniteBiproducts (x ⟶ y) ∧ IsIdempotentComplete (x ⟶ y) := by
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  have h := (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1
  exact ⟨h.toHasFiniteBiproducts, h.toIsIdempotentComplete⟩

/-! ### Completions -/

section

variable {Y W : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} {Φ : Y ⟶ W}
  (hΦ : IsDenseEmbedding Φ.functor) (hY : Y.toGrayCat.IsMultifusion)

include hΦ hY

/-- A multifusion 2-category is weakly equivalent to the completion of a linear Gray monoid in which
it is densely embedded. -/
theorem IsDenseEmbedding.isWeakEquivalence_completed :
    LinearGrayCat.Functor.IsWeakEquivalence (Φ ≫ completedInclusion.app W).functor :=
  (hΦ.comp (isDenseEmbedding_completedInclusion W)).isWeakEquivalence fun i j x y =>
    (hasFiniteBiproducts_and_isIdempotentComplete hY i j x y).2

/-- This completion is a multifusion 2-category. -/
theorem IsDenseEmbedding.isMultifusion_completed [IsAlgClosed k] [CharZero k] :
    (completed.obj W).toGrayCat.IsMultifusion :=
  (hΦ.comp (isDenseEmbedding_completedInclusion W)).isMultifusion hY
    (isIdempotentComplete_completion _) fun x p i hp =>
      exists_monadSplitting_completion W.toGrayCat (Φ.functor.obj 0 0 x) p (M := i) hp

end

variable [IsAlgClosed k]

/-- The completion of a base change of a multifusion 2-category is a multifusion 2-category. -/
theorem IsBaseChange.isMultifusion_completed [CharZero k] {E : Type (u + 1)} [Category.{u} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]
    {X : CentralCat.{u, u} k (Fin 1) E} {t : SuperFiberFunctor k E}
    {W : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} {Φ : X ⟶ restricted t.functor W}
    (hΦ : IsBaseChange Φ) (h : Function.Surjective (Φ.functor.obj 0 0))
    (hX : X.toGrayCat.IsMultifusion) : (completed.obj W).toGrayCat.IsMultifusion := by
  refine IsBaseChange.isMultifusion hX
    (hΦ.comp_isDenseEmbedding (isDenseEmbedding_completedInclusion W))
    (isIdempotentComplete_completion _)
    (fun x p i hp => exists_monadSplitting_completion W.toGrayCat (Φ.functor.obj 0 0 x) p
      (M := i) hp) fun y => ?_
  obtain ⟨z, l, r, e⟩ := (isDenseEmbedding_completedInclusion W).exists_retract_id y
  obtain ⟨x, rfl⟩ := h z
  exact ⟨x, l, r, e⟩

/-! ### Base changes -/

section

variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] [IsMultifusion k E] {X X' : CentralCat.{u, u} k (Fin 1) E}
  {t t' : SuperFiberFunctor k E} {V V' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- The completed relative tensor product with a delooping is a base change. -/
theorem isBaseChange_extensionLeg (hV : IsDelooping V) :
    IsBaseChange (t := t.functor) (Y := extension X t V) (extensionLeg X t V) :=
  (isBaseChange_alongLeg X t hV).comp_isDenseEmbedding (isDenseEmbedding_completedInclusion _)

/-- A comparison of two base changes of a linear Gray monoid is a weak equivalence. -/
theorem IsBaseChange.isWeakEquivalence_comparison
    {Y Z : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} (hY : Y.toGrayCat.IsMultifusion)
    {Φ : X ⟶ restricted t.functor Y} (hΦ : IsBaseChange Φ) {Ψ : Y ⟶ Z}
    (h : IsBaseChange (t := t.functor) (Y := Z) (Φ ≫ restrictHom t.functor Ψ)) :
    LinearGrayCat.Functor.IsWeakEquivalence Ψ.functor := by
  have := SuperVec.isFusion k
  have : ∀ a b : (SuperVec k).1, Module.Finite k (a ⟶ b) := IsLocallyFinite.finite_hom
  have : RigidCategory (SuperVec k).1 := (IsMultitensor.rigid (k := k)).some
  exact hΦ.isWeakEquivalence_of_comp (exists_isUniversalArrow (k := k) t.functor)
    (fun s => ⟨sᘁ, ⟨inferInstance⟩⟩) (hasFiniteBiproducts_and_isIdempotentComplete hY) h

variable [CharZero k]

theorem isMultifusion_extension (hX : X.toGrayCat.IsMultifusion) (hV : IsDelooping V) :
    (extension X t V).toGrayCat.IsMultifusion :=
  (isBaseChange_alongLeg X t hV).isMultifusion_completed (alongLeg_surjective X t hV) hX

/-- Completed base changes preserve weak equivalences. -/
theorem isWeakEquivalence_extensionMap (hX : X.toGrayCat.IsMultifusion) (hV : IsDelooping V)
    (hV' : IsDelooping V') {Φ : X ⟶ X'} (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.functor)
    (f : t ⟶ t') (Ψ : V ⟶ V') :
    LinearGrayCat.Functor.IsWeakEquivalence (extensionMap Φ f Ψ).functor := by
  refine IsBaseChange.isWeakEquivalence_comparison (isMultifusion_extension hX hV)
    (isBaseChange_extensionLeg (t := t) hV) ?_
  let g := Groupoid.inv f
  have h : (restrictAlong.map f).app (extension X' t' V') ≫ (restrictAlong.map g).app _ = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← restrictAlong.map_comp, Groupoid.comp_inv, restrictAlong.map_id]
    rfl
  have h' : extensionLeg X t V ≫ restrictHom t.functor (extensionMap Φ f Ψ) =
      Φ ≫ extensionLeg X' t' V' ≫ (restrictAlong.map g).app _ := by
    refine Eq.trans ?_ ((congrArg (· ≫ (restrictAlong.map g).app _)
      (extensionLeg_naturality Φ f Ψ)).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h.symm)
  rw [h']
  exact ((isBaseChange_extensionLeg hV').change g.iso).comp_left hΦ

end

/-! ### Products -/

section

variable {Y Y' V V' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- A multifusion 2-category is weakly equivalent to its completed product with a delooping. -/
theorem isWeakEquivalence_thickeningLeg (hY : Y.toGrayCat.IsMultifusion) (hV : IsDelooping V) :
    LinearGrayCat.Functor.IsWeakEquivalence (thickeningLeg Y V).functor :=
  (isDenseEmbedding_overLeg id Y hV.isCompletedDelooping).isWeakEquivalence_completed hY

theorem isEquivalence_lift_thickening (hY : Y.toGrayCat.IsMultifusion)
    (hY' : Y.central.lift.IsEquivalence) (hV : IsDelooping V) :
    (thickening Y V).central.lift.IsEquivalence :=
  isEquivalence_lift_of_isWeakEquivalence (thickeningLeg Y V)
    (isWeakEquivalence_thickeningLeg hY hV) hY'

variable [CharZero k]

theorem isMultifusion_thickening (hY : Y.toGrayCat.IsMultifusion) (hV : IsDelooping V) :
    (thickening Y V).toGrayCat.IsMultifusion :=
  (isDenseEmbedding_overLeg id Y hV.isCompletedDelooping).isMultifusion_completed hY

/-- Completed products preserve weak equivalences. -/
theorem isWeakEquivalence_thickeningMap (hY : Y.toGrayCat.IsMultifusion)
    (hY' : Y'.toGrayCat.IsMultifusion) (hV : IsDelooping V) (hV' : IsDelooping V') {Φ : Y ⟶ Y'}
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.functor) (Ψ : V ⟶ V') :
    LinearGrayCat.Functor.IsWeakEquivalence (thickeningMap Φ Ψ).functor := by
  refine isWeakEquivalence_of_comp
    (hasFiniteBiproducts_and_isIdempotentComplete (isMultifusion_thickening hY hV))
    (isWeakEquivalence_thickeningLeg hY hV) ?_
  have h : (thickeningLeg Y V).functor ≫ (thickeningMap Φ Ψ).functor =
      Φ.functor ≫ (thickeningLeg Y' V').functor :=
    congrArg CentralCat.Hom.functor (thickeningLeg_naturality Φ Ψ)
  rw [h]
  exact hΦ.comp (isWeakEquivalence_thickeningLeg hY' hV')

end

end FurtherProofs.MultifusionClassification
