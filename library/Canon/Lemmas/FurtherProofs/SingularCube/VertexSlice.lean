/-
The singular connections of a vertex of a cube of resolutions on a slice.
-/
import Canon.InstantonFloer.ResolutionCube
import Canon.Lemmas.FurtherProofs.SingularSigns.CarriedSlices

/-!
# The singular connections of a vertex

Each vertex of a cube of resolutions is a link with an arc and has an instanton complex.  The slices
of the orbifold of all changes have isomorphic bundles, and the complex of the vertex.

## Main definition

* `FurtherProofs.SingularCube.VertexSlice X K s`: the singular connections of the vertex `s` on
  the slice `K`.

## Main result

* `FurtherProofs.SingularCube.VertexSlice.exists_equiv`: **the chain group** of the vertex.
-/

open scoped Manifold Quaternion
open Set SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)

/-- **The singular connections of a vertex** on the slice `K`: the bundle of `K` is isomorphic to
theirs, and `K` has their equation.  If there are critical points, then `K` has the complex of these
connections. -/
structure VertexSlice (K : FloerSlice) (s : P.Crossing → Fin 2) where
  [compactSpace : CompactSpace (OrbifoldSpace.Cover (𝓡 3) K.Space)]
  /-- The bundle of the singular connections. -/
  bundle : QuaternionBundle K.frame
  /-- The isomorphism of the bundles. -/
  turn : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  /-- The difference of the reference connections. -/
  form : K.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]
  isTurn : K.bundle.IsTurn bundle turn form
  /-- The perturbation of the equation. -/
  term : SliceTerm bundle
  /-- The orientations of the linearised equations over the cylinder. -/
  signs : (K.datum.withBundle bundle term).Signs
  /-- The frames over the complement of the link and the arc. -/
  matrix : Gram
  /-- The points of the slice in the three-sphere. -/
  point : K.Space → ℍ[ℝ]
  mem_regular (y : OrbifoldSpace.Cover (𝓡 3) K.Space) :
    point (OrbifoldSpace.proj y) ∈ (X.ball s).arcLink.complement → y ∈ OrbifoldSpace.regular
  isCarriedFrom : K.IsCarriedFrom isTurn term signs (X.ball s).arcLink.complement (X.aux s).metric
    matrix (X.model s) point (X.aux s).perturbation
  exists_isCarriedComplexOf : (criticalSet (X.ball s).arcLink.complement (X.aux s).metric
      (X.model s) (X.aux s).perturbation).Nonempty → ∃ cls σ₀ σ,
    K.IsCarriedComplexOf isTurn term signs (X.ball s).arcLink.complement (X.aux s).metric matrix
      (X.model s) point (X.aux s).perturbation (unitField (X.aux s).metric (X.field s).toFun)
      (X.aux s).basepoint cls σ₀ σ

namespace VertexSlice

variable {X} {K : FloerSlice} {s : P.Crossing → Fin 2} (S : VertexSlice X K s)

/-- The slice with the bundle of the singular connections. -/
abbrev datum : SliceDatum (𝓡 3) := K.datum.withBundle S.bundle S.term

/-- The gauge classes of the critical points correspond. -/
def classes : S.datum.CriticalClass ≃ K.Generator :=
  S.isTurn.classes (N := S.datum) (P := K.datum.term) S.isCarriedFrom.function_eq

/-- **The chain group of the vertex** is that of the slice: an oriented critical point is its class
with a sign. -/
theorem exists_equiv : ∃ e : FloerChain (X.aux s) (X.field s) ≃+ K.Chain,
    (∀ x, e (floerDifferential (X.aux s) (X.field s) x) = K.boundary (e x)) ∧
    ((criticalSet (X.ball s).arcLink.complement (X.aux s).metric (X.model s)
        (X.aux s).perturbation).Nonempty → ∃ cls σ₀ σ,
      K.IsCarriedComplexOf S.isTurn S.term S.signs (X.ball s).arcLink.complement (X.aux s).metric
        S.matrix (X.model s) S.point (X.aux s).perturbation
        (unitField (X.aux s).metric (X.field s).toFun) (X.aux s).basepoint cls σ₀ σ ∧
      ∀ p : Generator _ _ _ _ _ _, e (QuotientAddGroup.mk (Finsupp.single p 1)) =
        Finsupp.single (cls p.1.1) (p.sign σ₀ fun β b =>
          (-InstantonKnot.lineSign) ^ (K.degree (cls β)).val * σ β b)) :=
  have := S.compactSpace
  S.isCarriedFrom.exists_equiv (X.isTame s) (X.field s) S.exists_isCarriedComplexOf

end VertexSlice

end FurtherProofs.SingularCube
