/-
The gluing of an S-move with the two circles named in the other order.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing
import Canon.TensorCat.ExtendedModularFunctor

/-!
# The gluing of an S-move read from the other side

The identification of the second and third circles of the standard sphere with three holes is an
involution, so the torus is also glued with these circles named in the other order.  With the unit
on the remaining hole the labels are then read in the other order.

* `FurtherTheory.SMoveTorus.gluingFlip`: the gluing.
* `FurtherTheory.SMoveTorus.labels_gluing`, `labels_gluingFlip`: the labels.
* `FurtherTheory.SMoveTorus.word_gluing`, `word_gluingFlip`: their words.
-/

universe v u

open Set AlgebraicTopology
open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- Collapsing the two glued caps does not depend on their order. -/
def pinchedFlip (a b : threeHoled.index) : C(threeHoled.Pinched a b, threeHoled.Pinched b a) :=
  ⟨Quot.map id fun _ _ h => ⟨union_comm _ _ ▸ h.1, union_comm _ _ ▸ h.2⟩,
    continuous_quot_lift _ continuous_quot_mk⟩

/-- **The gluing with the two circles named in the other order.** -/
def gluingFlip :
    Gluing threeHoled (threeHoledStandard.order 2) (threeHoledStandard.order 1) oneHoled where
  ne := gluing.ne.symm
  keep := gluing.keep
  injective_keep := gluing.injective_keep
  range_keep := by rw [gluing.range_keep, pair_comm]
  toFun := gluing.toFun
  continuousOn_toFun := gluing.continuousOn_toFun
  image_body := gluing.image_body
  toFun_eq_iff x hx y hy := by
    have h : ∀ p q, threeHoled.Seam (threeHoledStandard.order 2) (threeHoledStandard.order 1) p q ↔
        threeHoled.Seam (threeHoledStandard.order 1) (threeHoledStandard.order 2) q p := by
      refine fun p q => ⟨?_, ?_⟩ <;>
      · rintro ⟨w, hw, rfl, rfl⟩
        exact ⟨-starRingEnd ℂ w, by simpa using hw, rfl, congrArg _ (by simp)⟩
    rw [gluing.toFun_eq_iff x hx y hy, h, h, or_comm (a := threeHoled.Seam _ _ y x)]
  toFun_disc := gluing.toFun_disc
  preserves := gluing.preserves
  collapse := (pinchedFlip _ _).comp gluing.collapse
  collapse_toFun x hx := by
    rw [ContinuousMap.comp_apply, gluing.collapse_toFun x hx]
    rfl
  collapse_disc j z hz := by
    rw [ContinuousMap.comp_apply, gluing.collapse_disc j z hz]
    rfl
  lagrangian_eq := by
    have hs : Function.Surjective (singularCohomologyB.map ℝ ℝ 1
        (pinchedFlip (threeHoledStandard.order 1) (threeHoledStandard.order 2))) := fun c =>
      ⟨singularCohomologyB.map ℝ ℝ 1 (pinchedFlip _ _) c, by
        rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
          show (pinchedFlip _ _).comp (pinchedFlip _ _) = ContinuousMap.id _ from
            ContinuousMap.ext fun x => by obtain ⟨y, rfl⟩ := Quot.exists_rep x; rfl,
          singularCohomologyB.map_id, LinearMap.id_apply]⟩
    rw [show threeHoled.pinch (threeHoledStandard.order 2) (threeHoledStandard.order 1) =
        (pinchedFlip _ _).comp (threeHoled.pinch _ _) from rfl, singularCohomologyB.map_comp,
      singularCohomologyB.map_comp, Submodule.comap_comp, Submodule.map_comp,
      Submodule.map_comap_eq_of_surjective hs, ← gluing.lagrangian_eq]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The letters of the sphere cut from the torus whose hole is labelled by the unit. -/
theorem labels_gluing (X Y : C) : gluing.labels X Y (fun _ => 𝟙_ C) = ![𝟙_ C, X, Y] := by
  classical
  have h0 : ∃ k, gluing.keep k = (0 : Fin 3) := ⟨(), rfl⟩
  have h1 : ¬∃ k, gluing.keep k = (1 : Fin 3) := fun ⟨_, h⟩ =>
    absurd h (show (0 : Fin 3) ≠ 1 by decide)
  have h2 : ¬∃ k, gluing.keep k = (2 : Fin 3) := fun ⟨_, h⟩ =>
    absurd h (show (0 : Fin 3) ≠ 2 by decide)
  funext k
  change Fin 3 at k
  fin_cases k <;> simp [Gluing.labels, Gluing.labelsAt, threeHoledStandard, h0, h1, h2]

/-- They are read the other way round for the other order of the circles. -/
theorem labels_gluingFlip (X Y : C) : gluingFlip.labels X Y (fun _ => 𝟙_ C) = ![𝟙_ C, Y, X] := by
  classical
  have h0 : ∃ k, gluingFlip.keep k = (0 : Fin 3) := ⟨(), rfl⟩
  have h1 : ¬∃ k, gluingFlip.keep k = (1 : Fin 3) := fun ⟨_, h⟩ =>
    absurd h (show (0 : Fin 3) ≠ 1 by decide)
  have h2 : ¬∃ k, gluingFlip.keep k = (2 : Fin 3) := fun ⟨_, h⟩ =>
    absurd h (show (0 : Fin 3) ≠ 2 by decide)
  funext k
  change Fin 3 at k
  fin_cases k <;> simp [Gluing.labels, Gluing.labelsAt, threeHoledStandard, h0, h1, h2]

/-- The word of the sphere cut from the torus whose hole is labelled by the unit. -/
theorem word_gluing (X Y : C) : [𝟙_ C, X, Y] = List.ofFn fun k =>
    gluing.labels X Y (fun _ => 𝟙_ C) (threeHoledStandard.order k) := by
  rw [labels_gluing]
  rfl

/-- The word for the other order of the circles. -/
theorem word_gluingFlip (X Y : C) : [𝟙_ C, Y, X] = List.ofFn fun k =>
    gluingFlip.labels X Y (fun _ => 𝟙_ C) (threeHoledStandard.order k) := by
  rw [labels_gluingFlip]
  rfl

end FurtherTheory.SMoveTorus

end
