/-
Handled shells with the map of a dot.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.Existence
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.Value

/-!
# Handled shells with the map of a dot

A handled cylinder has a shell, and its map is that of the dot.

## Main results

* `FoamCat.KirbyColour.exists_handledShell_dot`: a handled shell with that map exists.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {k : Type} [CommRing k] {N : ℕ} {p : ℤ × ℤ}

/-- **A handled shell with the map of the dot.** -/
theorem exists_handledShell_dot (A : Lasagna.Theory.{0} k N)
    (hI : A.IgnoresFraming (framedCable T m)) (x : A.space Lasagna.roundUnknot p) (c : k)
    (hcap : ∀ U : Lasagna.Diagram (fun e : Empty => (e.elim : Lasagna.SphereLink))
        Lasagna.roundUnknot, U.surface.carrier = flatHandle →
      DirectSum.of (fun q => A.space Lasagna.roundUnknot q)
          (U.surface.degree N fun e : Empty => e.elim)
          (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
        c • DirectSum.of (fun q => A.space Lasagna.roundUnknot q) p x)
    (a : Parallel m) :
    ∃ S, ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
      IsHandledCylinder T m a S ∧ E.IsShellOver S ∧ A.totalMap E = c • parallelDot T A a x := by
  obtain ⟨S, E, hS, hE, -⟩ := exists_isHandledCylinder_shell T m a
  exact ⟨S, E, hS, hE, totalMap_eq_parallelDot_of_handle A hI x c hcap hS hE⟩

end FoamCat.KirbyColour

end
