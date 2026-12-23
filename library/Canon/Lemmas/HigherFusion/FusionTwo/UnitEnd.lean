/-
The endomorphisms of the unit of a fusion 2-category form a fusion category.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Action
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Endomorphisms of an object with simple identity

In a finite semisimple 2-category the category of 1-endomorphisms of an object is multifusion
under composition, and it is fusion, over an algebraically closed field, when the identity of
the object is simple. In particular the endomorphisms of the unit of a fusion 2-category form a
fusion category.

## Main results

* `HigherFusion.isMultifusion_end`: `a ⟶ a` is multifusion.
* `HigherFusion.isFusion_end`: `a ⟶ a` is fusion when `𝟙 a` is simple.
* `HigherFusion.isFusion_endUnit`: the endomorphisms of the unit of a fusion 2-category.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits Bicategory

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B]

/-- An adjunction of 1-endomorphisms is an exact pairing in their monoidal category. -/
@[reducible]
def exactPairingEnd {a : B} {f g : a ⟶ a} (adj : Bicategory.Adjunction f g) :
    ExactPairing (C := EndMonoidal a) f g where
  coevaluation' := adj.unit
  evaluation' := adj.counit
  coevaluation_evaluation' := by
    change g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv
    rw [← adj.right_triangle]
    bicategory
  evaluation_coevaluation' := by
    change adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv
    rw [← adj.left_triangle]
    bicategory

/-- The category of 1-endomorphisms of an object is rigid when they all have adjoints. -/
theorem nonempty_rigidCategory_end {a : B} (h : ∀ f : a ⟶ a, HasAdjoints f) :
    Nonempty (RigidCategory (EndMonoidal a)) := by
  have hr (X : EndMonoidal a) : Nonempty (HasRightDual X) := by
    obtain ⟨g, ⟨adj⟩⟩ := (h X).1
    exact ⟨@HasRightDual.mk _ _ _ X g (exactPairingEnd adj)⟩
  have hl (X : EndMonoidal a) : Nonempty (HasLeftDual X) := by
    obtain ⟨g, ⟨adj⟩⟩ := (h X).2
    exact ⟨@HasLeftDual.mk _ _ _ X g (exactPairingEnd adj)⟩
  exact ⟨{ rightDual := fun X => (hr X).some, leftDual := fun X => (hl X).some }⟩

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

section Linearity

variable (k) (a : B)

include k in
/-- Composition of 1-endomorphisms is additive in each variable. -/
theorem monoidalPreadditive_end : MonoidalPreadditive (EndMonoidal a) where
  whiskerLeft_add {X _ _} f g := LocallyLinear.whiskerLeft_add k X f g
  add_whiskerRight {X _ _} f g := LocallyLinear.add_whiskerRight k f g X
  whiskerLeft_zero {X Y Z} := by
    have h := LocallyLinear.whiskerLeft_smul X (0 : k) (0 : Y ⟶ Z)
    rw [zero_smul, zero_smul] at h
    exact h
  zero_whiskerRight {X Y Z} := by
    have h := LocallyLinear.smul_whiskerRight (0 : k) (0 : Y ⟶ Z) X
    rw [zero_smul, zero_smul] at h
    exact h

/-- Composition of 1-endomorphisms is bilinear. -/
theorem monoidalLinear_end :
    haveI := monoidalPreadditive_end k a
    MonoidalLinear k (EndMonoidal a) :=
  haveI := monoidalPreadditive_end k a
  { whiskerLeft_smul := fun X _ _ r f => LocallyLinear.whiskerLeft_smul X r f
    smul_whiskerRight := fun r {_ _} f X => LocallyLinear.smul_whiskerRight r f X }

end Linearity

/-- The category of 1-endomorphisms of an object is multifusion when it is finite semisimple and
they all have adjoints. -/
theorem isMultifusion_end {a : B} (h : Linear.IsFiniteSemisimple k (a ⟶ a))
    (hadj : ∀ f : a ⟶ a, HasAdjoints f) : TensorCat.IsMultifusion k (EndMonoidal a) := by
  classical
  have := h.1
  obtain ⟨s, hs⟩ := h.2.2
  refine SemisimpleAbelian.isMultifusion_of_schur k (fun X : a ⟶ a => Simple X)
    (fun hS hT t ht => ?_) (fun S T _ _ => h.2.1 S T) (fun X => ?_)
    (fun j => (s.equivFin.symm j).1) (fun A hA => Or.inr ?_)
    (nonempty_rigidCategory_end hadj) (monoidalPreadditive_end k a) (monoidalLinear_end k a)
  · have := hS; have := hT; exact h.isIso_of_ne_zero ht
  · obtain ⟨n, S, c, hS, hc, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, c, hS, hc, ⟨e.symm⟩⟩
  · obtain ⟨S, hS, ⟨e⟩⟩ := hs A hA
    exact ⟨s.equivFin ⟨S, hS⟩, ⟨e ≪≫ eqToIso (by rw [Equiv.symm_apply_apply])⟩⟩

/-- In a finite semisimple 2-category over an algebraically closed field the category of
1-endomorphisms of an object with simple identity is fusion. -/
theorem isFusion_end [IsAlgClosed k] (hB : IsFiniteSemisimpleTwoCategory B k) (a : B)
    [hs : Simple (𝟙 a)] : TensorCat.IsFusion k (EndMonoidal a) := by
  have h := hB.isFiniteSemisimple a a
  have hne : (𝟙 (𝟙 a) : 𝟙 a ⟶ 𝟙 a) ≠ 0 := id_nonzero _
  have : FiniteDimensional k (𝟙 a ⟶ 𝟙 a) := h.2.1 _ _
  have hiso (f : 𝟙 a ⟶ 𝟙 a) : IsIso f ↔ f ≠ 0 := by
    refine ⟨fun hf h0 => ?_, fun hf => h.isIso_of_ne_zero hf⟩
    subst h0
    exact hne (by rw [← IsIso.hom_inv_id (0 : 𝟙 a ⟶ 𝟙 a), zero_comp])
  have hscalar := (finrank_eq_one_iff_of_nonzero' (𝟙 (𝟙 a)) hne).mp
    (finrank_endomorphism_eq_one k hiso)
  refine
    { toIsMultifusion := isMultifusion_end h fun f => hB.hasAdjoints f
      unit_end := ⟨?_, fun f => ?_⟩ }
  · intro c d hcd
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hcd
    exact smul_left_injective k hne hcd
  · obtain ⟨c, hc⟩ := hscalar f
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc⟩

/-- The endomorphisms of the unit object of a fusion 2-category over an algebraically closed
field form a fusion category. -/
theorem isFusion_endUnit [IsAlgClosed k] {M : MonoidalBicategory B}
    (hM : IsFusionTwoCategory k M) : TensorCat.IsFusion k (EndMonoidal M.tensorUnit.unit) :=
  haveI := hM.simple_unit
  isFusion_end hM.isFiniteSemisimpleTwoCategory _

end HigherFusion
