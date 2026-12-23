/-
The lines over the dual numbers with an odd generator, in which Schur's lemma fails.
-/
import Canon.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.HomSystemSymmetric
import Canon.TensorCat.Ribbon
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic

/-!
# Lines over the dual numbers with an odd generator

The free graded modules of rank one over the dual numbers `ℚ[ε]` with `ε` odd form a symmetric
category with duals.  Its two objects are simple with scalar endomorphisms, so the category is
semisimple.  Schur's lemma fails: `ε` is a morphism from one object to the other that is not zero
and not an isomorphism.

## Main results

* `FurtherTheory.RTDefect.isSemisimple_dualLines`
* `FurtherTheory.RTDefect.bijective_algebraMap_end_dualLines`
* `FurtherTheory.RTDefect.not_isSplitSemisimple_dualLines`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect
open scoped DualNumber

noncomputable section

namespace FurtherTheory.RTDefect

/-- A dual number is even when `p` holds and odd otherwise. -/
private def HasParity (p : Prop) (x : ℚ[ε]) : Prop :=
  (p → x.snd = 0) ∧ (¬ p → x.fst = 0)

private theorem HasParity.mul {p q r : Prop} {x y : ℚ[ε]} (hx : HasParity p x)
    (hy : HasParity q y) (h : r ↔ (p ↔ q)) : HasParity r (x * y) := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp_all [HasParity]

/-- The morphisms between the graded modules of rank one over the dual numbers with an odd
generator: the scalars between modules of the same degree, the multiples of `ε` otherwise. -/
def dualSystem : HomSystem ℚ ℚ[ε] (ULift.{1} (ZMod 2)) where
  hom a b :=
    { carrier := {x | HasParity (a = b) x}
      add_mem' := fun hx hy => ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by
        simp [hx.2 h, hy.2 h]⟩
      zero_mem' := by simp [HasParity]
      smul_mem' := fun c x hx => ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩ }
  one_mem a := by simp [HasParity]
  mul_mem {a b c x y} hx hy := HasParity.mul hx hy (by
    simp only [ULift.ext_iff]
    generalize a.down = a, b.down = b, c.down = c
    revert a b c
    decide)
  mul_mem_add {a b c d x y} hx hy := HasParity.mul hx hy (by
    simp only [ULift.ext_iff, ULift.add_down]
    generalize a.down = a, b.down = b, c.down = c, d.down = d
    revert a b c d
    decide)

/-- The graded modules of rank one over the dual numbers with an odd generator. -/
abbrev DualLines : Type 1 := dualSystem.Cat

theorem fst_eq_zero_of_ne {X Y : DualLines} (h : X.as ≠ Y.as) (f : X ⟶ Y) : f.1.fst = 0 :=
  f.2.2 h

theorem snd_eq_zero_of_eq {X Y : DualLines} (h : X.as = Y.as) (f : X ⟶ Y) : f.1.snd = 0 :=
  f.2.1 h

/-- The morphism `ε` between lines of different degrees. -/
def oddMap {X Y : DualLines} (h : X.as ≠ Y.as) : X ⟶ Y :=
  HomSystem.homMk ε ⟨fun h' => absurd h' h, fun _ => by simp⟩

theorem oddMap_ne_zero {X Y : DualLines} (h : X.as ≠ Y.as) : oddMap h ≠ 0 := fun h0 =>
  one_ne_zero (α := ℚ) (congrArg (fun f : X ⟶ Y => f.1.snd) h0)

/-- Two morphisms that change the degree have composite zero. -/
theorem comp_eq_zero_of_ne {X Y Z : DualLines} (h : X.as ≠ Y.as) (h' : Y.as ≠ Z.as) (f : X ⟶ Y)
    (g : Y ⟶ Z) : f ≫ g = 0 :=
  HomSystem.hom_ext (TrivSqZeroExt.ext (by simp [fst_eq_zero_of_ne h])
    (by simp [fst_eq_zero_of_ne h, fst_eq_zero_of_ne h']))

/-- A nonzero morphism between modules of the same degree is an isomorphism. -/
theorem isIso_dualLines {X Y : DualLines} (h : X.as = Y.as) {f : X ⟶ Y} (hf : f ≠ 0) :
    IsIso f := by
  have hs : f.1.snd = 0 := snd_eq_zero_of_eq h f
  have hr : f.1.fst ≠ 0 := fun h0 => hf (HomSystem.hom_ext (TrivSqZeroExt.ext h0 hs))
  have hf' : f.1 = TrivSqZeroExt.inl f.1.fst := TrivSqZeroExt.ext rfl hs
  let g : Y ⟶ X := HomSystem.homMk (TrivSqZeroExt.inl f.1.fst⁻¹)
    ⟨fun _ => by simp, fun h' => absurd h.symm h'⟩
  have hfg : f.1 * g.1 = 1 := by
    rw [hf']
    change TrivSqZeroExt.inl _ * TrivSqZeroExt.inl _ = _
    rw [← TrivSqZeroExt.inl_mul, mul_inv_cancel₀ hr]
    exact TrivSqZeroExt.inl_one _
  exact ⟨g, HomSystem.hom_ext hfg, HomSystem.hom_ext ((mul_comm _ _).trans hfg)⟩

instance simple_dualLines (X : DualLines) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun _ h => ?_, fun h => ?_⟩
    · have hid : 𝟙 X = 0 :=
        (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h).trans Limits.comp_zero)
      exact one_ne_zero (congrArg Subtype.val hid)
    · have hYX : Y.as = X.as := by
        by_contra hYX
        exact oddMap_ne_zero (Ne.symm hYX) (Limits.zero_of_comp_mono f
          (comp_eq_zero_of_ne (Ne.symm hYX) hYX _ _))
      exact isIso_dualLines hYX h

/-- The modules are semisimple. -/
theorem isSemisimple_dualLines : IsSemisimple DualLines :=
  ⟨fun X => IsSemisimpleObject.of_simple X⟩

/-- Their endomorphisms are the scalars. -/
theorem bijective_algebraMap_end_dualLines (X : DualLines) :
    Function.Bijective (algebraMap ℚ (End X)) := by
  refine ⟨fun a b h => ?_, fun f => ⟨(show X ⟶ X from f).1.fst, HomSystem.hom_ext ?_⟩⟩
  · have h' := congrArg (fun f : End X => (show X ⟶ X from f).1) h
    rw [HomSystem.algebraMap_end_val, HomSystem.algebraMap_end_val] at h'
    exact TrivSqZeroExt.inl_injective h'
  · rw [HomSystem.algebraMap_end_val]
    exact TrivSqZeroExt.ext rfl (snd_eq_zero_of_eq rfl (show X ⟶ X from f)).symm

/-- The morphism `ε` is not zero and not an isomorphism, although both modules are simple. -/
theorem not_isSplitSemisimple_dualLines : ¬ IsSplitSemisimple ℚ DualLines := fun h => by
  let X : DualLines := ⟨⟨0⟩⟩
  let Y : DualLines := ⟨⟨1⟩⟩
  have hXY : X.as ≠ Y.as := fun h => zero_ne_one (α := ZMod 2) (congrArg ULift.down h)
  have := h.2.2 X Y (oddMap hXY) inferInstance inferInstance (oddMap_ne_zero hXY)
  have h0 := (IsIso.hom_inv_id (oddMap hXY)).symm.trans (comp_eq_zero_of_ne hXY hXY.symm _ _)
  exact one_ne_zero (congrArg Subtype.val h0)

/-- The identity is a twist of the modules. -/
theorem isTwist_dualLines : IsTwist (Iso.refl (𝟭 DualLines)) := fun _ _ =>
  HomSystem.hom_ext (by simp)

end FurtherTheory.RTDefect
