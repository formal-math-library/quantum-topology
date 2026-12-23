import Canon.Lemmas.InfinityCat.Stable.Rotation
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign

/-!
# Transposition acts on the shift by `-1`

The sign of the transposition of suspension squares, stated for a shift whose first functor is
suspension (Lurie, *Higher algebra*, Lemma 1.1.2.10).

## Main results

* `InfinityCat.transposeActsByNeg`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ]
  [Preadditive (hoFunctor.obj C)]

/-- **In a stable quasicategory transposition of suspension squares acts by `-1`.** -/
theorem transposeActsByNeg (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) : TransposeActsByNeg φ := by
  intro s hs ht
  have e : (⟨_, ht⟩ : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) =
      (suspensionTransposition C).app _ ⟨_, hs⟩ := Subtype.ext (pre_app_diagramVertex _ s).symm
  have key : ∀ v : (suspensionDiagrams C : SSet.{u}) _⦋0⦌,
      v = (suspensionTransposition C).app _ ⟨_, hs⟩ → ∃ (p : _) (q : _),
        φ.hom.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) v) =
          (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom p) ≫
            (-φ.hom.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hs⟩)) ≫ eqToHom q := by
    rintro _ rfl
    refine ⟨congrArg hoObj (congrArg (fun f : (suspensionDiagrams C : SSet.{u}) ⟶ C => f.app _ ⟨_, hs⟩)
      suspensionTransposition_source),
      congrArg hoObj (congrArg (fun f : (suspensionDiagrams C : SSet.{u}) ⟶ C => f.app _ ⟨_, hs⟩)
      suspensionTransposition_target).symm, ?_⟩
    exact (suspensionIso_hom_app_transposition hC φ _).trans
      (congrArg (· ≫ _) (eqToHom_map _ _).symm)
  exact key _ e

end InfinityCat

end
