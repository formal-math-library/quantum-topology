/-
Cylinders over framed links with any framing, and algebras that do not see their framings.
-/
import Canon.Lasagna.Theory

/-!
# Twisted cylinders

A cylinder over a framed link is a diagram with one centred ball and the segments over the points
of the link for surface.  Its framing is any field that extends those at the two ends, so it may
twist along any component.  An algebra ignores the framing of the link if all of these cylinders
act by the identity, as the radial one does.

## Main definitions

* `Lasagna.Diagram.IsCylinder E`: the cylinders.
* `Lasagna.Theory.IgnoresFraming A K`: they all act by the identity.
* `Lasagna.Theory.ActsBySigns A K`: they act by signs.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

universe v w

/-- The diagram is a cylinder over `K`: one ball of radius `r` about the origin and the segments
over the points of `K`, with any framing. -/
def Diagram.IsCylinder {K : SphereLink} (E : Diagram (fun _ : Unit => K) K) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (E.ball ()).toFun p = r • p) ∧
    E.surface.carrier =
      {x | ∃ p ∈ K.carrier, ∃ t ∈ Set.Icc r 1, x = t • (p : EuclideanSpace ℝ (Fin 4))}

theorem Diagram.IsRadial.isCylinder {K : SphereLink} {E : Diagram (fun _ : Unit => K) K}
    (h : E.IsRadial) : E.IsCylinder :=
  let ⟨r, h₀, h₁, hb, hc, _⟩ := h
  ⟨r, h₀, h₁, hb, hc⟩

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- Every cylinder over `K` acts by the identity, whatever its framing. -/
def IgnoresFraming (K : SphereLink) : Prop :=
  ∀ E : Diagram (fun _ : Unit => K) K, E.IsCylinder → ∀ (p : ℤ × ℤ) (x : A.space K p),
    DirectSum.of (fun q => A.space K q) (E.surface.degree N fun _ => p)
        (A.evaluate E (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => A.space K q) p x

/-- Every cylinder over `K` acts by one of the signs. -/
def ActsBySigns (K : SphereLink) : Prop :=
  ∀ E : Diagram (fun _ : Unit => K) K, E.IsCylinder → ∃ s : R, (s = 1 ∨ s = -1) ∧
    ∀ (p : ℤ × ℤ) (x : A.space K p),
      DirectSum.of (fun q => A.space K q) (E.surface.degree N fun _ => p)
          (A.evaluate E (fun _ => p) fun _ => x) =
        s • DirectSum.of (fun q => A.space K q) p x

theorem IgnoresFraming.actsBySigns {K : SphereLink} (h : A.IgnoresFraming K) :
    A.ActsBySigns K :=
  fun E hE => ⟨1, .inl rfl, fun p x => by rw [h E hE p x, one_smul]⟩

end Theory

end Lasagna

end
