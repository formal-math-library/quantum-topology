/-
Semisimple symmetric categories of lines: one without duals, and one whose unit has more
endomorphisms than scalars.
-/
import Canon.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.HomSystemSymmetric
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Lines without duals, and the complex line over the real numbers

The lines with a degree in the natural numbers form a symmetric category that is semisimple, with
scalar endomorphisms, and in which the identity is a twist.  A line of positive degree has no dual.

The complex line forms a linear category over the real numbers, symmetric, semisimple and with
duals, whose endomorphisms are the complex numbers.

## Main results

* `FurtherTheory.RTDefect.isSplitSemisimple_naturalLines`
* `FurtherTheory.RTDefect.isEmpty_rightRigidCategory_naturalLines`
* `FurtherTheory.RTDefect.isSemisimple_complexLine`
* `FurtherTheory.RTDefect.not_isSplitSemisimple_complexLine`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

universe u v w

namespace FurtherTheory.RTDefect

/-- A nonzero morphism between the lines of a monoid over a field is an isomorphism. -/
theorem isIso_discrete_of_ne_zero {k : Type u} [CommRing k] {S : Type v} [Field S] [Algebra k S]
    {A : Type w} [AddMonoid A] {X Y : (HomSystem.discrete k S A).Cat} (f : X ⟶ Y) (h : f ≠ 0) :
    IsIso f := by
  have hXY : X.as = Y.as := by
    by_contra hXY
    exact h (HomSystem.eq_zero_of_ne f hXY)
  have hf : f.1 ≠ 0 := fun h0 => h (HomSystem.hom_ext h0)
  let g : Y ⟶ X := HomSystem.homMk f.1⁻¹
    (HomSystem.mem_discrete_iff.2 fun hYX => absurd hXY.symm hYX)
  exact ⟨g, HomSystem.hom_ext (mul_inv_cancel₀ hf), HomSystem.hom_ext (inv_mul_cancel₀ hf)⟩

/-- The lines of a monoid over a field are simple. -/
instance simple_discrete {k : Type u} [CommRing k] {S : Type v} [Field S] [Algebra k S]
    {A : Type w} [AddMonoid A] (X : (HomSystem.discrete k S A).Cat) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun _ h => ?_, isIso_discrete_of_ne_zero f⟩
    have hid : 𝟙 X = 0 :=
      (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h).trans Limits.comp_zero)
    exact one_ne_zero (α := S) (congrArg Subtype.val hid)

/-- The lines with a degree in the natural numbers. -/
abbrev NaturalLines : Type 1 :=
  (HomSystem.discrete ℚ ℚ (ULift.{1} ℕ)).Cat

/-- The lines are semisimple, with scalar endomorphisms and Schur's lemma. -/
theorem isSplitSemisimple_naturalLines : IsSplitSemisimple ℚ NaturalLines :=
  ⟨⟨fun X => IsSemisimpleObject.of_simple X⟩, fun X _ =>
    ⟨fun a b h => by
      have h' := congrArg (fun f : End X => (show X ⟶ X from f).1) h
      simpa [HomSystem.algebraMap_end_val] using h',
    fun f => ⟨(show X ⟶ X from f).1, HomSystem.hom_ext (by
      simp [HomSystem.algebraMap_end_val])⟩⟩, fun _ _ f _ _ hf => isIso_discrete_of_ne_zero f hf⟩

/-- The identity is a twist of the lines. -/
theorem isTwist_naturalLines : IsTwist (Iso.refl (𝟭 NaturalLines)) := fun _ _ =>
  HomSystem.hom_ext (by simp)

/-- The line of degree one has no dual, as its products with other lines have positive degree. -/
theorem isEmpty_rightRigidCategory_naturalLines : IsEmpty (RightRigidCategory NaturalLines) := by
  refine ⟨fun _ => ?_⟩
  let X : NaturalLines := ⟨⟨1⟩⟩
  have h : η_ X Xᘁ = 0 := HomSystem.eq_zero_of_ne _ fun h => by
    have h' : 0 = 1 + (Xᘁ).as.down := congrArg ULift.down h
    omega
  have h₁ := congrArg Subtype.val (ExactPairing.evaluation_coevaluation X Xᘁ)
  simp [h] at h₁

/-- The complex line, as a category that is linear over the real numbers. -/
abbrev ComplexLine : Type 1 :=
  (HomSystem.discrete ℝ ℂ PUnit.{2}).Cat

/-- The complex line is semisimple. -/
theorem isSemisimple_complexLine : IsSemisimple ComplexLine :=
  ⟨fun X => IsSemisimpleObject.of_simple X⟩

/-- The identity is a twist of the complex line. -/
theorem isTwist_complexLine : IsTwist (Iso.refl (𝟭 ComplexLine)) := fun _ _ =>
  HomSystem.hom_ext (by simp)

/-- The endomorphism `i` of the complex line is no real scalar. -/
theorem not_isSplitSemisimple_complexLine : ¬ IsSplitSemisimple ℝ ComplexLine := fun h => by
  let X : ComplexLine := ⟨PUnit.unit⟩
  let i : End X := (HomSystem.homMk Complex.I fun h => absurd rfl h : X ⟶ X)
  obtain ⟨r, hr⟩ := (h.2.1 X inferInstance).2 i
  have h₁ : (r : ℂ) = Complex.I :=
    (HomSystem.algebraMap_end_val r X).symm.trans
      (congrArg (fun f : End X => (show X ⟶ X from f).1) hr)
  simpa using congrArg Complex.im h₁

end FurtherTheory.RTDefect

end
