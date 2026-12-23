/-
Lines in two copies are relative spherical.
-/
import Canon.Lemmas.FurtherNotions.RelativeSpherical.Lines
import Canon.Lemmas.RelativeModular.MarkedLine

/-!
# Lines in two copies

The marked lines, with the trivial pivotal structure, are relative spherical for every additive
degree.

## Main results

* `FurtherNotions.RelativeSpherical.MarkedLine.isRelativeSpherical`: it is relative spherical.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat RelativeModular

namespace FurtherNotions.RelativeSpherical

noncomputable section

namespace MarkedLine

attribute [local instance] parityPivotal

/-- The marked lines are relative spherical for every additive degree, all degrees being generic. -/
theorem isRelativeSpherical {G : Type} [AddCommGroup G] (π : ZMod 2 →+ G) :
    IsAmbidextrousSpherical ℚ (fun g (x : MarkedLine) => π x.1 = g) ∅ fun _ => 1 := by
  refine .of_ambidextrous (isSimple _) Example.isSmallSymmetric_empty
    { tensor_mem := fun hx hy => (map_add π _ _).trans (congrArg₂ (· + ·) hx hy)
      rightDual_mem := fun hx => (map_neg π _).trans (congrArg (- ·) hx)
      eq_zero_of_ne := fun hx hy h f => hom_eq_zero
        (fun e => h (hx.symm.trans ((congrArg π e).trans hy))) f }
    (map_zero π) (fun g _ x hx => ?_)
    (fun g _ x y _ _ _ _ he f => hom_eq_zero (fun h => he.false (isoOfEq h)) f)
    (fun _ _ => ⟨2, fun i => mk i 0, fun x _ _ => ⟨x.1, ⟨isoOfEq rfl⟩⟩⟩)
    (fun _ _ => one_ne_zero) (fun _ _ => rfl)
    fun x y _ _ f a b ha hb => ?_
  · obtain ⟨b, hb, hl⟩ := exists_bicone (Iso.refl x)
    exact ⟨1, fun _ => x, b, hb, hl, fun _ => ⟨hx, isSimple _⟩⟩
  · obtain ⟨h1, h2⟩ := scalar_partialTrace (κ := fun _ => 1) (fun _ _ => (one_mul 1).symm)
      (x := parityLine x.1) (y := parityLine y.1) f.hom
    rw [show partialTracePlus PivotalCategoryB.pivotalNatIso (X := parityLine x.1)
      (Y := parityLine y.1) f.hom = a • 𝟙 _ from congrArg (·.hom) ha] at h1
    rw [show partialTraceMinus PivotalCategoryB.pivotalNatIso (X := parityLine x.1)
      (Y := parityLine y.1) f.hom = b • 𝟙 _ from congrArg (·.hom) hb] at h2
    simpa using h1.trans (h2.trans (by simp)).symm

end MarkedLine

end

end FurtherNotions.RelativeSpherical
