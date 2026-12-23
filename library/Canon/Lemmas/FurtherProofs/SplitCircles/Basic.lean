/-
Connections with values in the quaternions over a torus times the line, off circles in a row.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Split circles in a torus times the line

A link in a three-manifold contains two circles off which the manifold is a torus times the line,
with two angles and a height as coordinates.  The other circles of the link are the boundaries of
discs in a row, on which the first angle is zero.

A connection for this link is a quaternion-valued one-form on a part of the space of the
coordinates.  After a turn of the first angle it repeats inside the discs, and up to `i` outside;
after a turn of the second angle it repeats up to `j`.

## Main definitions

* `FurtherProofs.SplitCircles.curvature`, `FurtherProofs.SplitCircles.curvatureDeriv`,
  `FurtherProofs.SplitCircles.Intertwines`: curvature and maps between connections.
* `FurtherProofs.SplitCircles.IsRow`: the centres of the discs.
* `FurtherProofs.SplitCircles.IsTwisted`, `FurtherProofs.SplitCircles.IsConnection`: twisted
  functions and connections.
* `FurtherProofs.SplitCircles.IsFrame`: frames which are parallel along the first angle.
* `FurtherProofs.SplitCircles.IsCritical`: connections whose curvature is given by the holonomies
  of the loops through the discs.
* `FurtherProofs.SplitCircles.IsFlatFrame`: frames which are parallel in all directions.
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.SplitCircles

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The curvature of the connection `d + A`. -/
def curvature (A : V → V →L[ℝ] ℍ[ℝ]) (x v w : V) : ℍ[ℝ] :=
  fderiv ℝ A x v w - fderiv ℝ A x w v + (A x v * A x w - A x w * A x v)

/-- The derivative of the curvature in the direction `a`. -/
def curvatureDeriv (A a : V → V →L[ℝ] ℍ[ℝ]) (x v w : V) : ℍ[ℝ] :=
  fderiv ℝ a x v w - fderiv ℝ a x w v + (A x v * a x w - a x w * A x v) -
    (A x w * a x v - a x v * A x w)

/-- On the set `s` the function `u` maps the connection `d + B` to the connection `d + A`: if `f` is
parallel for `B`, then `u * f` is parallel for `A`. -/
def Intertwines (s : Set V) (A B : V → V →L[ℝ] ℍ[ℝ]) (u : V → ℍ[ℝ]) : Prop :=
  ∀ x ∈ s, DifferentiableAt ℝ u x ∧ ∀ v, fderiv ℝ u x v = u x * B x v - A x v * u x

end Forms

/-- The disc of radius `r` with the centre `(c, 0)`. -/
def disc (c r : ℝ) : Set (ℝ × ℝ) := {x | (x.1 - c) ^ 2 + x.2 ^ 2 < r ^ 2}

/-- The square of side `2 * R` with the centre `(c, 0)`. -/
def square (c R : ℝ) : Set (ℝ × ℝ) := Ioo (c - R) (c + R) ×ˢ Ioo (-R) R

/-- The discs with the centres `K`. -/
def discs (K : Set ℝ) (r : ℝ) : Set (ℝ × ℝ) := ⋃ c ∈ K, disc c r

/-- The discs of radius `r` with the centres `K` lie in disjoint squares of side `2 * R`, and they
repeat after a turn. -/
structure IsRow (K : Set ℝ) (r R : ℝ) : Prop where
  pos : 0 < r
  lt : r < R
  le {c c' : ℝ} : c ∈ K → c' ∈ K → c ≠ c' → 2 * R ≤ |c - c'|
  add_mem_iff {c : ℝ} : c + 2 * Real.pi ∈ K ↔ c ∈ K

/-- The space between two turns of the first angle. -/
def slab : Set (ℝ × ℝ × ℝ) := Ioo 0 (2 * Real.pi) ×ˢ univ

/-- The points of the slab, and those which do not lie over the boundary of `D`. -/
def wide (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) := slab ∪ {p | p.2 ∉ frontier D}

/-- After a turn of the first angle the function `f` repeats over `D`, and up to `i` elsewhere.
After a turn of the second angle it repeats up to `j`. -/
structure IsTwisted (D : Set (ℝ × ℝ)) (f : ℝ × ℝ × ℝ → ℍ[ℝ]) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f (wide D)
  add_of_mem {t : ℝ} {x : ℝ × ℝ} : x ∈ D → f (t + 2 * Real.pi, x) = f (t, x)
  add_of_notMem {t : ℝ} {x : ℝ × ℝ} : x ∉ closure D →
    f (t + 2 * Real.pi, x) = star ⟨0, 1, 0, 0⟩ * f (t, x) * ⟨0, 1, 0, 0⟩
  turn {t y z : ℝ} : (t, y, z) ∈ wide D →
    f (t, y + 2 * Real.pi, z) = star ⟨0, 0, 1, 0⟩ * f (t, y, z) * ⟨0, 0, 1, 0⟩

/-- Twisted one-forms with imaginary values which can be integrated along the first angle, uniformly
over compact sets. -/
structure IsConnection (D : Set (ℝ × ℝ)) (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) : Prop where
  isTwisted (v : ℝ × ℝ × ℝ) : IsTwisted D fun p => A p v
  re {p : ℝ × ℝ × ℝ} : p ∈ wide D → ∀ v, (A p v).re = 0
  norm_le {C : Set (ℝ × ℝ)} : IsCompact C → ∃ M, ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ C,
    ‖A (t, x)‖ ≤ M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹)

/-- The connection on the plane in which the first angle is `π`. -/
def planar (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℍ[ℝ] :=
  A (Real.pi, x) ∘L .inr ℝ ℝ (ℝ × ℝ)

/-- Frames which are parallel along the first angle. -/
structure IsFrame (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) (w : ℝ × ℝ × ℝ → ℍ[ℝ]) : Prop where
  continuousOn : ContinuousOn w (Icc 0 (2 * Real.pi) ×ˢ univ)
  norm {t : ℝ} (x : ℝ × ℝ) : t ∈ Icc 0 (2 * Real.pi) → ‖w (t, x)‖ = 1
  hasDerivAt {t : ℝ} (x : ℝ × ℝ) : t ∈ Ioo 0 (2 * Real.pi) →
    HasDerivAt (fun s => w (s, x)) (-(A (t, x) (1, 0) * w (t, x))) t

/-- The holonomies of the loops through the discs, in a frame. -/
def holonomy (w : ℝ × ℝ × ℝ → ℍ[ℝ]) (x : ℝ × ℝ) : ℍ[ℝ] := star (w (0, x)) * w (2 * Real.pi, x)

/-- The holonomies of the loops past the discs, in a frame. -/
def twistedHolonomy (w : ℝ × ℝ × ℝ → ℍ[ℝ]) (x : ℝ × ℝ) : ℍ[ℝ] :=
  star (w (0, x)) * ⟨0, 1, 0, 0⟩ * w (2 * Real.pi, x)

/-- The curvature has no part along the first angle, and the other part is `ψ` times the imaginary
part of the holonomy. -/
structure IsCritical (D : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ)
    (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) : Prop extends IsConnection D A where
  curvature_eq_zero {p : ℝ × ℝ × ℝ} : p ∈ slab → ∀ v, curvature A p (1, 0) (0, v) = 0
  curvature_eq {w : ℝ × ℝ × ℝ → ℍ[ℝ]} {p : ℝ × ℝ × ℝ} : IsFrame A w → p ∈ slab →
    curvature A p (0, 1, 0) (0, 0, 1) = ψ p.2 • (w p * holonomy w p.2 * star (w p)).im

/-- Frames which are parallel in all directions, with the holonomies `i` and `j` past the discs. -/
structure IsFlatFrame (D : Set (ℝ × ℝ)) (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ])
    (w : ℝ × ℝ × ℝ → ℍ[ℝ]) : Prop extends IsFrame A w where
  intertwines : Intertwines slab A 0 w
  twistedHolonomy_eq {x : ℝ × ℝ} : x ∉ closure D → twistedHolonomy w x = ⟨0, 1, 0, 0⟩
  turn {t : ℝ} (y z : ℝ) : t ∈ Icc 0 (2 * Real.pi) →
    w (t, y + 2 * Real.pi, z) = star ⟨0, 0, 1, 0⟩ * w (t, y, z) * ⟨0, 0, 1, 0⟩

end FurtherProofs.SplitCircles
