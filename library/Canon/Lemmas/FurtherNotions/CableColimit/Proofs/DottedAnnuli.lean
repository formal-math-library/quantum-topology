/-
The dotted annulus cobordisms of cables.
-/
import Canon.Lasagna.CabledKhR
import Canon.Models.StatementNotions.Shapes.DottedAnnuli

/-!
# Dotted annulus cobordisms of cables

From every cable of a framed link an annulus is born along each component.  With the class of
`N - 1` dots as the label of its first ball, and with no other label, it is the dotted annulus
cobordism.
-/

namespace FurtherTheory

open Lasagna Metric
open scoped Manifold ContDiff

universe v w

/-- **Every cable has its dotted annuli**: an annulus is born along each component, and its dots are
any class of `N - 1` dots. -/
theorem exists_isDottedAnnulusCobordism_iff {R : Type w} [CommRing R] {N m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (A : Theory.{v} R N)
    (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)),
        ∀ x, IsDottedAnnulusCobordism A T i E x ↔ A.IsDot x := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
  exact ⟨E, fun x => and_iff_left hE⟩

end FurtherTheory
