/-
The setting of the localisation of configuration space integrals at double points.
-/
import Canon.Jacobi.KnotIntegral
import Canon.Lemmas.Jacobi.Convergence.Form
import Canon.Lemmas.Vassiliev.Pushoff
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Localisation at double points: the setting

The resolutions of a singular knot are taken by push-offs of height proportional to the radius
`r` of the windows.  The curves so obtained satisfy bounds that are uniform in `r`, stated with
the scale `r + dist (t, P)`, where `P` is the set of the parameters of the double points.

## Main definitions

* `Jacobi.Universality.circleDist`, `Jacobi.Universality.scaleAt`: distance and scale on the
  circle of parameters.
* `Jacobi.Universality.CurveBounds`, `Jacobi.Universality.CentreBounds`: the uniform bounds.
* `Jacobi.Universality.pushCurve`: the pushed curves.
* `Jacobi.Universality.Tree`: an order of the vertices with a predecessor for each, with the
  weights of a configuration.
* `Jacobi.Universality.IsConfined`: legs assigned to different double points lie in different
  parts of a graph.
* `Jacobi.Universality.altSum`: the alternating sum over the resolutions.

This file contains auxiliary definitions only.
-/

open scoped ContDiff

noncomputable section

namespace Jacobi.Universality

/-- The Euclidean space of three dimensions. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The distance of two parameters on the circle of length `2π`. -/
def circleDist (u v : ℝ) : ℝ :=
  ‖((u - v : ℝ) : AddCircle (2 * Real.pi))‖

/-- The scale of a parameter: `r` plus its distance, cut off at `π`, from the parameters `P`. -/
def scaleAt (P : Finset ℝ) (r t : ℝ) : ℝ :=
  r + P.fold min Real.pi (circleDist t)

/-- The parameters within three radii of `a` on the circle. -/
def window (r a : ℝ) : Set ℝ :=
  {t | circleDist t a ≤ 3 * r}

/-- The bounds on a closed curve that are uniform in the radius `r`, with the constants `η` and
`C`: short chords are comparable to their parameters, long ones at least to the scales of their
ends, and the curvature is bounded by the inverse of the scale. -/
structure CurveBounds (γ : ℝ → Space) (P : Finset ℝ) (r η C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Function.Periodic γ (2 * Real.pi)
  r_pos : 0 < r
  r_le : r ≤ 1
  eta_pos : 0 < η
  eta_le : η ≤ Real.pi
  one_le : 1 ≤ C
  bounded : ∀ t, ‖γ t‖ ≤ C
  speed : ∀ t, ‖deriv γ t‖ ≤ C
  curvature : ∀ t, ‖deriv (deriv γ) t‖ * scaleAt P r t ≤ C
  short : ∀ u v, circleDist u v ≤ η → circleDist u v ≤ C * ‖γ u - γ v‖
  long : ∀ u v, min (circleDist u v) (scaleAt P r u + scaleAt P r v) ≤ C * ‖γ u - γ v‖

/-- The points `p` are apart by at least `η` and a point of the curve near one of them has a
parameter of small scale. -/
structure CentreBounds {k : ℕ} (γ : ℝ → Space) (P : Finset ℝ) (p : Fin k → Space) (r η C : ℝ) :
    Prop where
  bounded : ∀ j, ‖p j‖ ≤ C
  apart : ∀ i j, i ≠ j → η ≤ ‖p i - p j‖
  scale_le : ∀ j t, scaleAt P r t ≤ C * (‖γ t - p j‖ + r)

/-- The parameters of the double points. -/
def centres {k : ℕ} (a b : Fin k → ℝ) : Finset ℝ :=
  Finset.univ.image a ∪ Finset.univ.image b

/-- The curve `κ` with the branch through the parameter `a l` pushed along `e` by `μ r` on the
side `σ l`, in the window of radius `r`. -/
def pushCurve {k : ℕ} (κ : ℝ → Space) (e : Space) (a : Fin k → ℝ) (μ r : ℝ) (σ : Fin k → Bool)
    (t : ℝ) : Space :=
  κ t + (∑ l, (if σ l then 1 else -1) * (μ * r) * Vassiliev.Pushoff.bump r (a l) t) • e

/-- The alternating sum of the values at the `2 ^ k` resolutions. -/
def altSum {k : ℕ} {A : Type*} [AddCommGroup A] (F : (Fin k → Bool) → A) : A :=
  ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • F ε

/-- The legs `ℓ j` can be put in parts `j` of the graph that no edge leaves. -/
def IsConfined {t s k : ℕ} (D : Diagram (Fin t) (Fin s)) (ℓ : Fin k → Fin s) : Prop :=
  ∃ f : Fin t ⊕ Fin s → Option (Fin k),
    (∀ h, f (Diagram.vertexOf (D.pair h)) = f (Diagram.vertexOf h)) ∧
      ∀ j, f (Sum.inr (ℓ j)) = some j

/-- An order of the vertices with a predecessor for each. -/
structure Tree (t s : ℕ) where
  /-- The vertices in their order. -/
  order : Fin (t + s) ≃ Fin t ⊕ Fin s
  /-- The predecessor. -/
  par : Fin (t + s) → Fin (t + s)

namespace Tree

variable {t s : ℕ} (S : Tree t s)

/-- The position of a vertex in the order. -/
def index (v : Fin t ⊕ Fin s) : ℕ :=
  S.order.symm v

/-- The predecessor of a vertex. -/
def parent (v : Fin t ⊕ Fin s) : Fin t ⊕ Fin s :=
  S.order (S.par (S.order.symm v))

theorem index_injective : Function.Injective S.index := fun _ _ h =>
  S.order.symm.injective (Fin.ext h)

/-- The first vertex is a leg, every later one follows its predecessor, and legs follow legs. -/
structure Valid : Prop where
  root_leg : ∀ v, S.index v = 0 → v.isRight = true
  parent_lt : ∀ v, S.index v ≠ 0 → S.index (S.parent v) < S.index v
  parent_leg : ∀ v, S.index v ≠ 0 → v.isRight = true → (S.parent v).isRight = true

/-- In the configuration `c` every vertex with its predecessor is a closest pair so far. -/
def IsClosest (γ : ℝ → Space) (c : (Fin s → ℝ) × (Fin t → Space)) : Prop :=
  ∀ v, S.index v ≠ 0 → ∀ x y, S.index x < S.index y → S.index y ≤ S.index v →
    ‖Diagram.knotPosition γ c v - Diagram.knotPosition γ c (S.parent v)‖ ≤
      ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c y‖

/-- The weight of a vertex: for a trivalent one the distance from its predecessor, for a leg the
distance of parameters cut off at the scale of the leg, for the first leg that scale. -/
def weight (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ) (c : (Fin s → ℝ) × (Fin t → Space)) :
    Fin t ⊕ Fin s → ℝ
  | Sum.inl v => ‖c.2 v - Diagram.knotPosition γ c (S.parent (Sum.inl v))‖
  | Sum.inr l => if S.index (Sum.inr l) = 0 then scaleAt P r (c.1 l)
      else min (circleDist (c.1 l) (Sum.elim (fun _ => 0) c.1 (S.parent (Sum.inr l))))
        (scaleAt P r (c.1 l))

/-- The product of the weights, cubed at the trivalent vertices. -/
def volume (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ) (c : (Fin s → ℝ) × (Fin t → Space)) : ℝ :=
  (∏ v : Fin t, S.weight γ P r c (Sum.inl v) ^ 3) * ∏ l : Fin s, S.weight γ P r c (Sum.inr l)

/-- The factor by which the density is smaller than the inverse of the volume. -/
def gain (γ : ℝ → Space) (P : Finset ℝ) (r β : ℝ) (c : (Fin s → ℝ) × (Fin t → Space)) : ℝ :=
  ∏ v : Fin t ⊕ Fin s,
    (min 1 (S.weight γ P r c v / r) * min 1 (S.weight γ P r c v)⁻¹) ^ β

end Tree

end Jacobi.Universality
