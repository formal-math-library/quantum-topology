/-
Four-orbifolds with ends over which flat connections are rigid off a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidParts
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticPart

/-!
# Rigid parts of four-orbifolds with a static part

A four-orbifold with cylindrical ends contains the product of the line and an open part of a closed
three-orbifold.  Off a closed part of this product it consists of disjoint open parts, over which
flat connections are rigid.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasRigidParts`
-/

open scoped Manifold Topology
open Set Function

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- Off the image of the closed part `K` of the slice the four-orbifold with the ends `W` consists
of the disjoint open parts `Z m`, over which flat connections are rigid.  They are so over the
pieces of the places where `Z m` meets the static part, and `Z m` joins these pieces on the end `k`.
-/
structure QuaternionBundle.Ends.HasRigidParts (W : F.Ends N ε) {Y : SliceDatum J}
    (j : OpenPartialHomeomorph (ℝ × Y.Slice) M) (K : Set Y.Slice) (k : κ) {μ : Type*}
    (Z : μ → Set M) : Prop where
  iUnion_eq : ⋃ m, Z m = (j '' (univ ×ˢ K))ᶜ
  pairwise_disjoint : Pairwise (Disjoint on Z)
  isRigidOver (m : μ) : F.IsRigidOver (Z m)
  exists_isRigidOver (m : μ) : ∃ Q, F.IsRigidOver Q ∧
    Q ⊆ Z m ∩ (W.endAt k).map '' {p | 1 < ε k * p.1} ∧ ∀ x ∈ Z m ∩ j.target,
      ∃ P, F.IsRigidOver P ∧ x ∈ P ∧ P ⊆ Z m ∩ j.target ∧ (P ∩ Q).Nonempty

end FurtherProofs.Orbifold
