/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Lasagna.Twist.Ignores
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.HandleValue

/-!
# Handles on parallels and dots

In `gl₂` Khovanov–Rozansky homology over a field of characteristic zero a handle on a parallel of a
cable of a framed link has twice the map of a dot there.

## Main results

* `FoamCat.KirbyColour.exists_isDot_forall_isHandledCylinder`
-/

open scoped Manifold

namespace FoamCat.KirbyColour

/-- **A handle is twice a dot.** In `gl₂` Khovanov–Rozansky homology over a field of characteristic
zero every cylinder over a cable with a handle on the parallel `a` has the same map, and half of it
is the map of a dot on `a`. -/
theorem exists_isDot_forall_isHandledCylinder {k : Type} [Field k] [CharZero k]
    {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo) : ∃ x, A.IsDot x ∧
      ∀ {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
        (m : Fin n → ℕ) (a : Parallel m)
        (S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m))
        (E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)),
        IsHandledCylinder T m a S → E.IsShellOver S →
          (1 / 2 : k) • A.totalMap E = parallelDot T A a x := by
  obtain ⟨x, hx, hcap⟩ := exists_isHandleValue hA
  refine ⟨x, hx, fun T m a S E hS hE => ?_⟩
  rw [totalMap_eq_parallelDot_of_handle A (hA.ignoresFraming _) x 2 hcap hS hE, smul_smul,
    one_div_mul_cancel two_ne_zero, one_smul]

end FoamCat.KirbyColour
