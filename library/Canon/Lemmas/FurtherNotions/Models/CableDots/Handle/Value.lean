/-
The map of a handled cylinder in an algebra which ignores framings.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.RimBall
import Canon.Lemmas.FurtherNotions.Models.Twist.Shells.Core

/-!
# The map of a handled cylinder

In an algebra which ignores framings and gives every diagram of the standard handle the value
`c • x`, all shells over cylinders with a handle on a parallel have the map of `c` times the dot
`x` there.

## Main results

* `FoamCat.KirbyColour.totalMap_eq_parallelDot_of_handle`: the map of a handled shell.
* `FoamCat.KirbyColour.exists_totalMap_handle`: one map for all handled shells.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {k : Type} [CommRing k] {N : ℕ} {p : ℤ × ℤ}

/-- **The map of a handled shell.** -/
theorem totalMap_eq_parallelDot_of_handle (A : Lasagna.Theory.{0} k N)
    (hI : A.IgnoresFraming (framedCable T m)) {a : Parallel m}
    (x : A.space Lasagna.roundUnknot p) (c : k)
    (hcap : ∀ U : Lasagna.Diagram (fun e : Empty => (e.elim : Lasagna.SphereLink))
        Lasagna.roundUnknot, U.surface.carrier = flatHandle →
      DirectSum.of (fun q => A.space Lasagna.roundUnknot q)
          (U.surface.degree N fun e : Empty => e.elim)
          (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
        c • DirectSum.of (fun q => A.space Lasagna.roundUnknot q) p x)
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m)}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)}
    (hS : IsHandledCylinder T m a S) (hE : E.IsShellOver S) :
    A.totalMap E = c • parallelDot T A a x := by
  obtain ⟨b, E', hball, -, -, hiso, hb, hdis, hcross, hin, hdisc, hout, hsheet⟩ :=
    exists_rimBall hS hE
  rw [A.totalMap_eq_of_isIsotopicRel hiso]
  exact totalMap_eq_parallelDot_of_ball A hI x c hcap (by rw [hball]; exact hE.1) b hb
    hdis hcross hin hdisc hout hsheet

/-- **One map for the handled shells.** -/
theorem exists_totalMap_handle (A : Lasagna.Theory.{0} k N)
    (hI : A.IgnoresFraming (framedCable T m)) (x : A.space Lasagna.roundUnknot p) (c : k)
    (hcap : ∀ U : Lasagna.Diagram (fun e : Empty => (e.elim : Lasagna.SphereLink))
        Lasagna.roundUnknot, U.surface.carrier = flatHandle →
      DirectSum.of (fun q => A.space Lasagna.roundUnknot q)
          (U.surface.degree N fun e : Empty => e.elim)
          (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
        c • DirectSum.of (fun q => A.space Lasagna.roundUnknot q) p x)
    (a : Parallel m) :
    ∃ f, ∀ (S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m))
      (E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)),
      IsHandledCylinder T m a S → E.IsShellOver S → A.totalMap E = f :=
  ⟨_, fun _ _ hS hE => totalMap_eq_parallelDot_of_handle A hI x c hcap hS hE⟩

end FoamCat.KirbyColour

end
