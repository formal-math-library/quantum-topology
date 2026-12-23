/-
The crossing and the kink determine the ribbon structure of the framed HOMFLY-PT skein category.
-/
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.BraidingOnDuals

/-!
# The ribbon structure of the skein category

The framed HOMFLY-PT skein category has exactly one braiding for which two upward strands cross
positively.  With this braiding and the duals given by nested cups and caps, it has exactly one
ribbon structure for which the turn of an upward strand is the value of a positive kink.

## Main results

* `Homfly.SkeinCategory.eq_braidedCategory_iff`: the braiding.
* `Homfly.SkeinCategory.eq_twist_iff`: the twist, for this braiding and these duals.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace Homfly.SkeinCategory

variable {k : Type w} [Field k] (x v : kˣ) (z δ : k)

/-- A property of objects that holds for the two letters and the unit and is inherited by tensor
products holds for every object. -/
theorem obj_induction {P : SkeinCategory k x v z δ → Prop} (h1 : P (𝟙_ _))
    (h : ∀ s, P (obj x v z δ [s])) (ht : ∀ X Y, P X → P Y → P (X ⊗ Y))
    (X : SkeinCategory k x v z δ) : P X := by
  obtain ⟨⟨u⟩⟩ := X
  induction u with
  | nil => exact h1
  | cons s u hu => exact ht (obj x v z δ [s]) _ (h s) hu

/-- **The braiding of the skein category** is the only one for which the braiding of two upward
strands is the positive crossing. -/
theorem eq_braidedCategory_iff {b : BraidedCategory (SkeinCategory k x v z δ)} :
    b = braidedCategory x v z δ ↔
      (b.braiding (obj x v z δ [false]) (obj x v z δ [false])).hom =
        mk x v z δ ((β_ (FT.of [false]) (FT.of [false])).hom :
          FT.of [false, false] ⟶ FT.of [false, false]) := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  let c : BraidedCategory (SkeinCategory k x v z δ) := braidedCategory x v z δ
  have : ExactPairing (obj x v z δ [false]) (obj x v z δ [true]) :=
    inferInstanceAs (ExactPairing (obj x v z δ [false]) (obj x v z δ [false])ᘁ)
  have h0 (t : Bool) : b.braiding (obj x v z δ [false]) (obj x v z δ [t]) =
      c.braiding (obj x v z δ [false]) (obj x v z δ [t]) := by
    cases t
    · exact Iso.ext h
    · exact BraidedCategory.braiding_rightDual_eq' (X := obj x v z δ [false]) (Iso.ext h)
  have hl (s t : Bool) : b.braiding (obj x v z δ [s]) (obj x v z δ [t]) =
      c.braiding (obj x v z δ [s]) (obj x v z δ [t]) := by
    cases s
    · exact h0 t
    · exact BraidedCategory.braiding_rightDual_eq (X := obj x v z δ [false]) (h0 t)
  have key : b.braiding = c.braiding := by
    funext X Y
    induction X using obj_induction with
    | h1 => exact Iso.ext ((@braiding_tensorUnit_left _ _ _ b Y).trans
        (@braiding_tensorUnit_left _ _ _ c Y).symm)
    | ht X X' h h' => exact BraidedCategory.braiding_tensor_eq h h'
    | h s =>
      induction Y using obj_induction with
      | h1 => exact Iso.ext ((@braiding_tensorUnit_right _ _ _ b _).trans
          (@braiding_tensorUnit_right _ _ _ c _).symm)
      | ht Y Y' h h' => exact BraidedCategory.braiding_tensor_eq' h h'
      | h t => exact hl s t
  change b = c
  clear_value c
  cases b
  cases c
  congr

/-- **The ribbon structure of the skein category**: its twist is the only ribbon structure, for the
braiding by crossings and the duals by nested cups and caps, whose value at an upward strand is that
of a positive kink. -/
theorem eq_twist_iff {θ : 𝟭 (SkeinCategory k x v z δ) ≅ 𝟭 (SkeinCategory k x v z δ)} :
    θ = twist x v z δ ↔
      @TensorCat.IsRibbon _ _ _ (braidedCategory x v z δ) (rightRigidCategory x v z δ) θ ∧
        θ.hom.app (obj x v z δ [false]) = ((x : k) * (↑v⁻¹ : k)) • 𝟙 (obj x v z δ [false]) := by
  have hr := isRibbon_skeinTwist x v z δ
  have hk : (twist x v z δ).hom.app (obj x v z δ [false]) =
      ((x : k) * (↑v⁻¹ : k)) • 𝟙 (obj x v z δ [false]) := map_kink x v z δ
  refine ⟨fun h => h ▸ ⟨hr, hk⟩, fun ⟨h, hθ⟩ => ?_⟩
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  induction X using obj_induction with
  | h1 => exact h.1.app_unit.trans hr.1.app_unit.symm
  | ht X Y hX hY => rw [h.1 X Y, hr.1 X Y, hX, hY]
  | h s =>
    cases s
    · exact hθ.trans hk.symm
    · exact (h.2 (obj x v z δ [false])).symm.trans
        ((congrArg (fun f : obj x v z δ [false] ⟶ obj x v z δ [false] => fᘁ)
          (hθ.trans hk.symm)).trans (hr.2 (obj x v z δ [false])))

end Homfly.SkeinCategory

end
