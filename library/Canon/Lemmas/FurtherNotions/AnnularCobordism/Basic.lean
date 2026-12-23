/-
Dotted surfaces between plane curves, and the relations of Bar-Natan.
-/
import Canon.Lemmas.Jordan.PlaneCurve
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Dotted surfaces modulo the relations of Bar-Natan

Let `M` be an open subset of the plane, for instance the annulus `ℂ ∖ {0}`.  A curve in `M` is a
smooth closed curve, possibly with several components or empty.  A dotted surface from the curve
`C` to the curve `D` is a smooth surface in `M × ℝ` which agrees with the cylinder `C × ℝ` up to a
level above `0` and with the cylinder `D × ℝ` from a level below `1` on, together with finitely
many points on it, the dots, between the levels `0` and `1`.  Its part between these levels is an
embedded cobordism in `M × [0, 1]`.

The morphisms from `C` to `D` in the Bar-Natan category of `M` are the linear combinations of
dotted surfaces modulo isotopy and the local relations: dots move freely on a component, two dots
on one component give `0`, a neck may be cut, a sphere that bounds a ball off the rest of the
surface gives `0`, and with one dot it may be left out.

## Main definitions

* `FurtherNotions.AnnularCobordism.Curve M`: the smooth closed curves in `M`.
* `FurtherNotions.AnnularCobordism.DottedSurface C D`: the dotted surfaces from `C` to `D`.
* `FurtherNotions.AnnularCobordism.Relation`: the relations.
* `FurtherNotions.AnnularCobordism.Mor k C D`: the linear combinations modulo the relations.
-/

open Set TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- Near `p` the set `W` is a smooth surface in the space `ℂ × ℝ`: on some open set that contains
`p` it is the zero set of a smooth real function whose differential at `p` is not zero. -/
def IsSurfaceAt (W : Set (ℂ × ℝ)) (p : ℂ × ℝ) : Prop :=
  ∃ (U : Set (ℂ × ℝ)) (f : ℂ × ℝ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
    (∀ q ∈ U, q ∈ W ↔ f q = 0) ∧ fderiv ℝ f p ≠ 0

/-- The smooth closed curves, with any number of components, in the open set `M` of the plane. -/
@[ext]
structure Curve (M : Opens ℂ) where
  /-- The points of the curve. -/
  carrier : Set ℂ
  isCompact : IsCompact carrier
  subset : carrier ⊆ M
  isCurveAt : ∀ p ∈ carrier, PlaneCurve.IsCurveAt carrier p

variable {M : Opens ℂ}

/-- The dotted surfaces in `M × ℝ` from the curve `C` to the curve `D`: they are the cylinder over
`C` near and below the level `0`, the cylinder over `D` near and above the level `1`, and carry
finitely many dots between these levels. -/
@[ext]
structure DottedSurface (C D : Curve M) where
  /-- The points of the surface. -/
  carrier : Set (ℂ × ℝ)
  /-- The dots. -/
  dots : Set (ℂ × ℝ)
  isClosed : IsClosed carrier
  isSurfaceAt : ∀ p ∈ carrier, IsSurfaceAt carrier p
  exists_isCompact : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ M ∧ carrier ⊆ K ×ˢ univ
  exists_collar : ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
    (t < ε → ((z, t) ∈ carrier ↔ z ∈ C.carrier)) ∧
      (1 - ε < t → ((z, t) ∈ carrier ↔ z ∈ D.carrier))
  finite_dots : dots.Finite
  dots_subset : dots ⊆ carrier ∩ univ ×ˢ Ioo 0 1

/-- The open slab `M × (0, 1)`. -/
def slab (M : Opens ℂ) : Set (ℂ × ℝ) := (M : Set ℂ) ×ˢ Ioo 0 1

/-- A window in the open set `O`: a smooth parametrisation, by the whole space `ℂ × ℝ`, of an open
subset of `O`. -/
structure IsWindow (O : Set (ℂ × ℝ)) (e : ℂ × ℝ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ e
  injective : Function.Injective e
  bijective_fderiv : ∀ q, Function.Bijective (fderiv ℝ e q)
  range_subset : range e ⊆ O

/-- The infinite cylinder of radius `1`, a neck. -/
def neck : Set (ℂ × ℝ) := {q | ‖q.1‖ = 1}

/-- The squared radius, at the level `t`, of the two caps into which a neck is cut: it is `1` for
`1 / 2 ≤ |t|`, and `16 t ^ 2 - 1` for `|t| ≤ 3 / 8`. -/
def capProfile (t : ℝ) : ℝ :=
  1 + (1 - Real.smoothTransition ((64 * t ^ 2 - 9) / 7)) * (16 * t ^ 2 - 2)

/-- The two caps into which a neck is cut: a surface of revolution with no points near the level
`0`, which agrees with the neck from the levels `± 1 / 2` on. -/
def caps : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 = capProfile q.2}

/-- The unit sphere of `ℂ × ℝ`. -/
def sphere : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}

namespace DottedSurface

variable {C D : Curve M}

/-- In the window `e` the dotted surface `W` is the surface `A` with the dots `P`. -/
def LooksLike (e : ℂ × ℝ → ℂ × ℝ) (A P : Set (ℂ × ℝ)) (W : DottedSurface C D) : Prop :=
  e ⁻¹' W.carrier = A ∧ e ⁻¹' W.dots = P

/-- The dotted surfaces `W` and `W'` agree outside the window `e`. -/
def AgreeOff (e : ℂ × ℝ → ℂ × ℝ) (W W' : DottedSurface C D) : Prop :=
  W.carrier \ range e = W'.carrier \ range e ∧ W.dots \ range e = W'.dots \ range e

end DottedSurface

open DottedSurface

variable {C D : Curve M} (k : Type*) [CommRing k]

/-- The relations of Bar-Natan between dotted surfaces from `C` to `D`. -/
inductive Relation : (DottedSurface C D →₀ k) → Prop
  /-- Isotopic dotted surfaces are equal. -/
  | isotopy (W W' : DottedSurface C D) (Θ : ℝ → ℂ × ℝ → ℂ × ℝ)
      (hΘ : Manifold.IsSupportedFamily (slab M) Θ) (hW : Θ 1 '' W.carrier = W'.carrier)
      (hP : Θ 1 '' W.dots = W'.dots) : Relation (.single W 1 - .single W' 1)
  /-- A dot moves freely on its component. -/
  | dot (W W' : DottedSurface C D) (P : Set (ℂ × ℝ)) (p q : ℂ × ℝ) (h : W.carrier = W'.carrier)
      (hpq : JoinedIn W.carrier p q) (hp : p ∉ P) (hq : q ∉ P) (hW : W.dots = insert p P)
      (hW' : W'.dots = insert q P) : Relation (.single W 1 - .single W' 1)
  /-- Two dots on one component give `0`. -/
  | twoDots (W : DottedSurface C D) (p q : ℂ × ℝ) (hp : p ∈ W.dots) (hq : q ∈ W.dots)
      (hne : p ≠ q) (hpq : JoinedIn W.carrier p q) : Relation (.single W 1)
  /-- A neck is cut into two caps, one of which gets a dot. -/
  | neck (W W₁ W₂ : DottedSurface C D) (e : ℂ × ℝ → ℂ × ℝ) (he : IsWindow (slab M) e)
      (p q : ℂ × ℝ) (hp : 0 < p.2) (hq : q.2 < 0) (hW : W.LooksLike e neck ∅)
      (hW₁ : W₁.LooksLike e caps {p}) (hW₂ : W₂.LooksLike e caps {q}) (h₁ : W.AgreeOff e W₁)
      (h₂ : W.AgreeOff e W₂) : Relation (.single W 1 - .single W₁ 1 - .single W₂ 1)
  /-- A sphere that bounds a ball off the rest of the surface gives `0`. -/
  | sphere (W : DottedSurface C D) (e : ℂ × ℝ → ℂ × ℝ) (he : IsWindow (slab M) e)
      (hW : W.LooksLike e sphere ∅) : Relation (.single W 1)
  /-- Such a sphere with one dot may be left out. -/
  | dottedSphere (W W' : DottedSurface C D) (e : ℂ × ℝ → ℂ × ℝ) (he : IsWindow (slab M) e)
      (p : ℂ × ℝ) (hW : W.LooksLike e sphere {p}) (hW' : W'.LooksLike e ∅ ∅) (h : W.AgreeOff e W') :
      Relation (.single W 1 - .single W' 1)

/-- The morphisms from `C` to `D` in the Bar-Natan category of `M`: the linear combinations of
dotted surfaces modulo the relations. -/
abbrev Mor (C D : Curve M) : Type _ :=
  (DottedSurface C D →₀ k) ⧸ Submodule.span k {x | Relation k (C := C) (D := D) x}

end FurtherNotions.AnnularCobordism
