/-
Data near those of a thin circle of latitude which is close to a vertex of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Plane
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSum

/-!
# Short paths of data

A cylinder and the projective plane are joined along a circle of latitude of one line.  If the
circle is close to a vertex of the plane, then the plane is pinched off, and metrics which are
changed far from the line opposite to the vertex are still pinched.

## Main definitions

* `FurtherProofs.InstantonKnot.LatitudeSum.line D j`: the line opposite to a vertex.
* `FurtherProofs.InstantonKnot.LatitudeSum.affinePart D j`: the part of the plane where the
  metrics may be changed.
* `FurtherProofs.InstantonKnot.LatitudeSum.partialTerm D r s c`: a part of the terms.
* `FurtherProofs.InstantonKnot.LatitudeSum.HasDiscs D j`: discs about the vertex whose boundaries
  lie far out on the ends.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsReflection D j r`: reflections in the opposite line.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Manifold Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LatitudeSum

open Circuit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} (D : LatitudeSum W)

/-- The line of the plane which is opposite to the vertex `j`. -/
def line (j : Fin 3) : Set M := D.sum.inner '' {p | p ∈ D.sum.inner.source ∧ share j p = 0}

/-- The plane without the line opposite to the vertex `j` and without the tube. -/
def affinePart (j : Fin 3) : Set M :=
  D.sum.inner '' {p | p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width} ∧ share j p ≠ 0}

/-- The fixed term and a part of the term in the tube. -/
def partialTerm (r s c : ℝ) (A : M → FormSpace) (x : M) : FormSpace :=
  D.fixedTerm.toFun A x + c • ((D.family r).term s A x - D.fixedTerm.toFun A x)

/-- There are families of discs off the set `K` and off the perturbation of the slices.  Their
boundaries lie far out on the side of the cylinder, are not long and run once along the knot. -/
def HasDiscsOff (K : Set M) : Prop :=
  ∃ a : ℝ, ∀ t, ∃ q : ℂ × ℂ → M, ContMDiff 𝓘(ℝ, ℂ × ℂ) I ∞ q ∧
    (∃ V, IsOpen V ∧ closedBall 0 1 ⊆ V ∧ InjOn q V ∧
      ∀ p ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) I q p)) ∧
    (∀ p ∈ closedBall (0 : ℂ × ℂ) 1, q p ∉ K ∧
      ∀ s y, (s, y) ∉ tubeBox D.sum.tube (D.sum.size 2) → D.sum.outer (s, y) = q p →
        ∃ z v, ‖v‖ < D.sum.size 2 ∧ D.sum.tube (z, v) = y) ∧
    ∀ w ∈ closedBall (0 : ℂ) 1,
      (∀ s, ∑ i, T.coeff i (rim q w s) (mfderiv 𝓘(ℝ) I (rim q w) s (1 : ℝ)) ^ 2 ≤ a ^ 2) ∧
      ∃ (t' ν : ℝ) (z : Circle) (v : ℝ → ℂ), t < |t'| ∧ |ν| = 1 ∧ ∀ s, ‖v s‖ < D.sum.size 2 ∧
        rim q w s = D.sum.outer (t', D.sum.tube (z * Circle.exp (2 * Real.pi * ν * s), v s))

/-- There are such discs off the line opposite to the vertex `j`. -/
def HasDiscs (j : Fin 3) : Prop := D.HasDiscsOff (D.line j)

/-- The map `r` is complex conjugation of the plane near the line opposite to the vertex `j`, and it
is the identity off a larger neighbourhood of this line, which does not meet the tube. -/
structure IsReflection (j : Fin 3) (r : M → M) : Prop where
  exists_isCompact : ∃ C : Set ProjectivePlane, IsCompact C ∧
    Disjoint C (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}) ∧ ∀ x ∉ D.sum.inner '' C, r x = x
  eventually_eq : ∀ᶠ p in 𝓝ˢ {p | share j p = 0}, r (D.sum.inner p) = D.sum.inner (conjugate p)

end FurtherProofs.InstantonKnot.LatitudeSum
