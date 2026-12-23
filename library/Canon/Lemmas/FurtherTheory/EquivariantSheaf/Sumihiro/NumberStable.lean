import Canon.AlgebraicGeometry.Group.Action.LocallyLinear
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.GroupPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Opens that are stable under the numbers

Let the multiplicative group act on a scheme locally of finite type over the complex numbers. An
open that every non-zero number maps to itself is stable.

## Main results

* `FurtherTheory.EquivariantSheaf.isStableOpen_of_number`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SpecAction
open scoped MonObj

namespace FurtherTheory.EquivariantSheaf

variable {Y : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup Y]

/-- **An open that every number maps to itself is stable.** -/
theorem isStableOpen_of_number [LocallyOfFiniteType Y.hom] {V : Y.left.Opens}
    (h : ∀ t : ℂˣ, (numberPoint Y t • 𝟙 Y).left ⁻¹ᵁ V = V) :
    IsStableOpen multiplicativeGroup V := by
  have h1 : LocallyOfFiniteType multiplicativeGroup.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 inferInstance)
  have h2 : LocallyOfFiniteType (multiplicativeGroup ⊗ Y).hom := by
    rw [← Over.w (snd multiplicativeGroup Y), Over.snd_left]
    infer_instance
  have h3 : JacobsonSpace (multiplicativeGroup ⊗ Y).left :=
    LocallyOfFiniteType.jacobsonSpace (multiplicativeGroup ⊗ Y).hom
  let P : (multiplicativeGroup ⊗ Y).left.Opens := (snd multiplicativeGroup Y).left ⁻¹ᵁ V
  let Q : (multiplicativeGroup ⊗ Y).left.Opens :=
    (γ[multiplicativeGroup, Y] : multiplicativeGroup ⊗ Y ⟶ Y).left ⁻¹ᵁ V
  intro x hx
  by_contra hx'
  obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := nonempty_inter_closedPoints (Z := (P : Set _) ∩ (Q : Set _)ᶜ)
    ⟨x, hx, hx'⟩ (P.isOpen.isLocallyClosed.inter Q.isOpen.isClosed_compl.isLocallyClosed)
  let s : 𝟙_ (Over (Spec (.of ℂ))) ⟶ multiplicativeGroup ⊗ Y :=
    Over.homMk (pointOfClosedPoint (multiplicativeGroup ⊗ Y).hom z hz)
      (pointOfClosedPoint_comp (multiplicativeGroup ⊗ Y).hom z hz)
  obtain ⟨q, hq⟩ : ∃ q : (𝟙_ (Over (Spec (.of ℂ)))).left, s.left q = z :=
    ⟨IsLocalRing.closedPoint ℂ, pointOfClosedPoint_apply _ z hz _⟩
  obtain ⟨t, ht⟩ := numberPoint_surjective (s ≫ fst _ _)
  have h4 : (s ≫ snd _ _) ≫ (numberPoint Y t • 𝟙 Y) = s ≫ γ[multiplicativeGroup, Y] := by
    have h5 : (s ≫ snd _ _) ≫ numberPoint Y t = s ≫ fst _ _ := (comp_constantPoint _ _).trans ht
    rw [ModObj.comp_smul, Category.comp_id, h5, Hom.smul_def, ← comp_lift, lift_fst_snd,
      Category.comp_id]
  have h6 : (s ≫ snd _ _).left q ∈ (numberPoint Y t • 𝟙 Y).left ⁻¹ᵁ V := by
    rw [h t, Over.comp_left, Scheme.Hom.comp_apply, hq]
    exact hz1
  have h7 : ((s ≫ snd _ _) ≫ (numberPoint Y t • 𝟙 Y)).left q ∈ V := h6
  rw [h4, Over.comp_left, Scheme.Hom.comp_apply, hq] at h7
  exact hz2 h7

end FurtherTheory.EquivariantSheaf
