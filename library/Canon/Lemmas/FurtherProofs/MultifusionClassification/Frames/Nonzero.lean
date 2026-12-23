/-
Realised algebroids are nonzero.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Realized

/-!
# Realised algebroids are nonzero

The product of the dual of a frame with the frame is not zero, since the frame is a retract of a
product with it.  Hence the diagonal objects of realised algebroids are not zero.

## Main result

* `Algebroid.IsRealized.not_isZero`
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- The product of the dual of a frame with the frame is not zero. -/
theorem Frame.not_isZero_dual_tensor {k : Type w} [Field k] {ι : Type}
    {D : LinearGrayCat.{w, u} k ι} {a i : ι} (y : Frame D a i) :
    ¬ IsZero (𝟙 (D.tensor y.dual y.obj)) := fun h => y.2.2 <| by
  obtain ⟨ev, coev, -, -, ⟨e⟩⟩ := y.isEvaluation
  have h1 : IsZero coev := (LinearTwoCat.isZero_comp_left coev h).of_iso (ρ_ coev).symm
  have := ((D.left y.obj).linear (D.unit i) (D.tensor y.dual y.obj)).1
  exact IsZero.of_iso (LinearTwoCat.isZero_comp_left _ (LinearTwoCat.isZero_comp_right _
    (Functor.map_isZero _ h1))) e.symm

variable {k : Type u} [Field k] {G : Type u} {z : BimoduleContext k 0} {A : Algebroid (gray z) G}

/-- **Realised algebroids are nonzero.** -/
theorem Algebroid.IsRealized.not_isZero (h : IsRealized z A) (g : G) :
    ¬ IsZero (𝟙 (A.obj g g)) := by
  induction h with
  | ofFrames W y => exact (y g).not_isZero_dual_tensor
  | map θ _ ih =>
    refine fun h => ih ?_
    have := θ.2.isEquivalence 0 0
    refine isZero_of_isZero_map (θ.1.functor.fn 0 0) ?_
    rw [(θ.1.functor.fn 0 0).map_id]
    exact h
  | @of_map z z' θ _ A _ ih =>
    refine fun h => ih ?_
    have := ((θ.1.functor.fn 0 0).linear (A.obj g g) (A.obj g g)).1
    have h1 := Functor.map_isZero ((θ.1.functor.fn 0 0).map _ _) h
    rw [(θ.1.functor.fn 0 0).map_id] at h1
    exact h1

end FurtherProofs.MultifusionClassification
