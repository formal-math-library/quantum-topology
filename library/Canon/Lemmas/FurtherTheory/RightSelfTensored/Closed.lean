import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.FurtherTheory.RightSelfTensored.SelfAction
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre

/-!
# Closed monoidal infinity-categories, by the action on itself from the right

Let a monoidal infinity-category act on itself from the right, `(a, m) ↦ m ⊗ a`.  The functors of
`a` have right adjoints exactly when the monoidal infinity-category is left closed, so that it is
then enriched over itself, and the functors of `m` have right adjoints exactly when it is right
closed, so that it is then cotensored over itself.

See more: Lurie, *Higher algebra*, Example 4.2.1.32, for the action from the left.

## Main results

* `FurtherTheory.SelfAction.forall_exists_isLeftAdjoint_iff`
* `FurtherTheory.SelfAction.forall_exists_isLeftAdjoint_module_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet InfinityCat

noncomputable section

namespace FurtherTheory.SelfAction

/-- A functor that corresponds under equivalences to one with a right adjoint has a right
adjoint. -/
theorem exists_isLeftAdjoint_of_square {A B A' B' : SSet.{u}} {F : A ⟶ B} {F' : A' ⟶ B'}
    {φ : A ⟶ A'} {ψ : B ⟶ B'} (hφ : IsEquivalence φ) (hψ : IsEquivalence ψ)
    (e : AreNaturallyEquivalent (F ≫ ψ) (φ ≫ F')) (h : ∃ G, IsLeftAdjoint F' G) :
    ∃ G, IsLeftAdjoint F G := by
  obtain ⟨G, hG⟩ := h
  let C : QCat.{u} := ⟨A, hφ.1⟩
  let C' : QCat.{u} := ⟨A', hφ.2.1⟩
  let D : QCat.{u} := ⟨B, hψ.1⟩
  let D' : QCat.{u} := ⟨B', hψ.2.1⟩
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (C := C') (D := D')
    (F := ObjectProperty.homMk F') (G := ObjectProperty.homMk G) hG
  obtain ⟨K, ⟨adj'⟩⟩ := exists_rightAdjoint_of_equivalence (C := C) (D := D)
    (ObjectProperty.homMk F) adj (ΦC := ObjectProperty.homMk φ) (ΦD := ObjectProperty.homMk ψ)
    hφ hψ e
  exact ⟨K.hom, adj'.isLeftAdjoint⟩

/-- Functors that correspond under equivalences have right adjoints together. -/
theorem exists_isLeftAdjoint_iff_of_square {A B A' B' : SSet.{u}} {F : A ⟶ B} {F' : A' ⟶ B'}
    {φ : A ⟶ A'} {ψ : B ⟶ B'} (hφ : IsEquivalence φ) (hψ : IsEquivalence ψ)
    (e : AreNaturallyEquivalent (F ≫ ψ) (φ ≫ F')) :
    (∃ G, IsLeftAdjoint F G) ↔ ∃ G, IsLeftAdjoint F' G := by
  refine ⟨fun h => ?_, exists_isLeftAdjoint_of_square hφ hψ e⟩
  obtain ⟨hA, hA', φ', h₁, h₂⟩ := id hφ
  obtain ⟨hB, hB', ψ', h₃, h₄⟩ := id hψ
  refine exists_isLeftAdjoint_of_square (φ := φ') (ψ := ψ') ⟨hA', hA, φ, h₂.symm, h₁.symm⟩
    ⟨hB', hB, ψ, h₄.symm, h₃.symm⟩ ?_ h
  have k₁ := (e.comp_left φ').comp_right ψ'
  have k₂ := (h₂.comp_right (F' ≫ ψ'))
  have k₃ := h₃.comp_left (φ' ≫ F)
  simp only [Category.assoc, Category.comp_id, Category.id_comp] at k₁ k₂ k₃
  exact (k₃.trans (k₁.trans k₂)).symm

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
  {T : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⊗
      (tensoredUnderlying (reversedMonoidal p) (rightSelfTensored.toOperad p) : SSet.{u}) ⟶
    tensoredUnderlying (reversedMonoidal p) (rightSelfTensored.toOperad p)}
  {P : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}

/-- The functors of one variable of a tensor product at two equivalent objects have right adjoints
together. -/
theorem exists_isLeftAdjoint_const_iff {A B : SSet.{u}} (P : A ⊗ A ⟶ B) [Quasicategory A]
    [Quasicategory B] {c c' : A _⦋0⦌}
    (h : AreNaturallyEquivalent (SSet.const c : A ⟶ A) (SSet.const c')) :
    ((∃ G, IsLeftAdjoint (lift (SSet.const c) (𝟙 _) ≫ P) G) ↔
        ∃ G, IsLeftAdjoint (lift (SSet.const c') (𝟙 _) ≫ P) G) ∧
      ((∃ G, IsLeftAdjoint (lift (𝟙 _) (SSet.const c) ≫ P) G) ↔
        ∃ G, IsLeftAdjoint (lift (𝟙 _) (SSet.const c') ≫ P) G) := by
  constructor
  · refine exists_isLeftAdjoint_iff_of_square (isEquivalence_of_isIso (𝟙 A))
      (isEquivalence_of_isIso (𝟙 B)) ?_
    rw [Category.comp_id, Category.id_comp]
    exact (h.lift_left (𝟙 A)).comp_right P
  · refine exists_isLeftAdjoint_iff_of_square (isEquivalence_of_isIso (𝟙 A))
      (isEquivalence_of_isIso (𝟙 B)) ?_
    rw [Category.comp_id, Category.id_comp]
    exact (h.lift (𝟙 A)).comp_right P

/-- The two monoidal infinity-categories have the same underlying infinity-category. -/
theorem isIso_of_comp_ι {E : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶
      deltaUnderlying 1 p}
    (hE : E ≫ (deltaUnderlying 1 p).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι) : IsIso E := by
  obtain ⟨e, he⟩ : ∃ e : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ≅
      (deltaUnderlying 1 p : SSet.{u}), e.hom ≫ (deltaUnderlying 1 p).ι =
        (deltaUnderlying 1 (reversedMonoidal p)).ι ≫ 𝟙 C :=
    exists_fibre_iso_of_isPullback (isPullback_reversedMonoidal p)
      (NDelta.reverse_app_pt fun _ => ⦋1⦌)
  rw [Category.comp_id] at he
  obtain rfl : E = e.hom := (cancel_mono (deltaUnderlying 1 p).ι).1 (hE.trans he.symm)
  infer_instance

/-- **Enriched over itself is left closed**, for the action from the right: the functors
`a ↦ m ⊗ a` have right adjoints for all `m` acted on exactly when they do in the monoidal
infinity-category. -/
theorem forall_exists_isLeftAdjoint_iff (hp : IsDeltaMonoidal 1 p)
    (hT : IsActionFunctor (reversedMonoidal p) (rightSelfTensored.toOperad p) T)
    (hP : IsMonoidalProduct p P) :
    (∀ m, ∃ G, IsLeftAdjoint (lift (𝟙 _) (SSet.const m) ≫ T) G) ↔
      ∀ c, ∃ G, IsLeftAdjoint (lift (SSet.const c) (𝟙 _) ≫ P) G := by
  obtain ⟨E, R, hE, -, hR, h⟩ := exists_right_action hp
  have := isIso_of_comp_ι hE
  obtain ⟨_, _, -⟩ := id hR
  have := quasicategory_of_iso (asIso E).symm
  have key : ∀ m, (∃ G, IsLeftAdjoint (lift (𝟙 _) (SSet.const m) ≫ T) G) ↔
      ∃ G, IsLeftAdjoint (lift (SSet.const (R.app _ m)) (𝟙 _) ≫ P) G := fun m => by
    refine exists_isLeftAdjoint_iff_of_square (isEquivalence_of_isIso E) hR ?_
    have h' := (h T P hT hP).comp_left (lift (𝟙 _) (SSet.const m))
    simpa only [comp_lift_assoc, Category.assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp,
      Category.comp_id, SSet.const_comp, SSet.comp_const] using h'
  refine ⟨fun H c => ?_, fun H m => (key m).2 (H _)⟩
  obtain ⟨-, -, K, -, hK⟩ := hR
  have h' := hK.comp_left (SSet.const c : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p)
  rw [SSet.const_comp, SSet.const_comp] at h'
  exact (exists_isLeftAdjoint_const_iff P h').1.1 ((key (K.app _ c)).1 (H _))

/-- **Cotensored over itself is right closed**, for the action from the right: the functors
`m ↦ m ⊗ a` have right adjoints for all `a` that act exactly when they do in the monoidal
infinity-category. -/
theorem forall_exists_isLeftAdjoint_module_iff (hp : IsDeltaMonoidal 1 p)
    (hT : IsActionFunctor (reversedMonoidal p) (rightSelfTensored.toOperad p) T)
    (hP : IsMonoidalProduct p P) :
    (∀ a, ∃ G, IsLeftAdjoint (lift (SSet.const a) (𝟙 _) ≫ T) G) ↔
      ∀ c, ∃ G, IsLeftAdjoint (lift (𝟙 _) (SSet.const c) ≫ P) G := by
  obtain ⟨E, R, hE, -, hR, h⟩ := exists_right_action hp
  have := isIso_of_comp_ι hE
  have key : ∀ a, (∃ G, IsLeftAdjoint (lift (SSet.const a) (𝟙 _) ≫ T) G) ↔
      ∃ G, IsLeftAdjoint (lift (𝟙 _) (SSet.const (E.app _ a)) ≫ P) G := fun a => by
    refine exists_isLeftAdjoint_iff_of_square hR hR ?_
    have h' := (h T P hT hP).comp_left (lift (SSet.const a) (𝟙 _))
    simpa only [comp_lift_assoc, Category.assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp,
      Category.comp_id, SSet.const_comp, SSet.comp_const] using h'
  refine ⟨fun H c => ?_, fun H a => (key a).2 (H _)⟩
  have h' := (key ((inv E).app _ c)).1 (H _)
  rwa [← NatTrans.comp_app_apply, IsIso.inv_hom_id] at h'

end FurtherTheory.SelfAction
