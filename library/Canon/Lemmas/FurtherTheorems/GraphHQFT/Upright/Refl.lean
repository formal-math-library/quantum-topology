/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Elements

/-!
# The identity refinement

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.refl`: an upright graph refines itself.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.arcClass_refl`, `couponClass_refl`: its tracks are
  led by constant paths.
-/

open Set Function
open scoped unitInterval

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph.Refinement

variable {V : HQFT.Cobordism.{0} 2} (Γ : UprightGraph V)

/-- **An upright graph refines itself.** -/
def refl : Γ.Refinement Γ id where
  continuous := continuous_id
  injective := injective_id
  mapsTo_boundary := mapsTo_id _
  mapsTo_support := mapsTo_id _
  arc := id
  coupon := id
  injective_coupon := injective_id
  size_eq _ := rfl
  arc_leg _ _ _ := rfl
  coupon_eq _ _ _ := rfl
  arc_eq _ q hq := ⟨q.2.1, hq.2.1, rfl⟩
  size_inserted c hc := (hc ⟨c, rfl⟩).elim
  arc_inserted c hc := (hc ⟨c, rfl⟩).elim
  coupon_inserted c hc := (hc ⟨c, rfl⟩).elim

variable {Γ} {X : Type v'} [TopologicalSpace X] {x : X} {g : C(↥Γ.supportᶜ, X)}

theorem agree_refl : Agree id g g := fun _ _ h => congrArg g (Subtype.ext h)

theorem arcClass_refl (r : Γ.Arc) : (refl Γ).arcClass (agree_refl (g := g)) (r' := r) rfl =
    .refl _ :=
  (along_congr ((refl Γ).eq_height rfl) rfl _ _).trans (along_self _ _)

theorem couponClass_refl (c : Γ.Coupon) : (refl Γ).couponClass (agree_refl (g := g)) c = .refl _ :=
  along_self _ _

end FurtherTheorems.GraphHQFT.UprightGraph.Refinement

end
