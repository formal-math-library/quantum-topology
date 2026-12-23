import Canon.Lemmas.FurtherTheory.PointDefects.Fill

/-!
# The algebra of point insertions on a stratum

Let `Z` be a defect theory on data without labels of points, and let `B` be the ball around a point
of a stratum.  The labels of points that the completion of `Z` puts on this stratum are the
invariant states on the boundary of `B`.  Two of them are multiplied by putting them at two points
of the stratum of `B`, and the unit is the ball without points.

## Main definitions

* `FurtherTheory.IsStratumBall B x`: the ball around a point of a stratum with the label `x`.
* `FurtherTheory.IsTwicePunctured β W`: the ball `β` without two smaller balls of the same kind.
* `FurtherTheory.IsPointAlgebra Z B f`: an algebra is that of point insertions.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
open scoped TensorProduct

noncomputable section

universe u v w

namespace FurtherTheory

variable {n : ℕ} {D : DefectData.{u} (n + 1)}

/-- The bordism `B` is the closed ball around a point of a stratum with the index and label `x`: the
cone on its boundary, whose apex lies inside and in such a stratum. -/
def IsStratumBall {S : DefectObj D} (B : DefectBordism (DefectObj.empty D) S)
    (x : Σ i, D.Label i) : Prop :=
  ∃ a ∉ B.outMap '' S.complex.vertices, IsConeAt B.complex a ∧ B.complex.label {a} = some x ∧
    ∀ s ∈ B.complex.faces, a ∉ s → ∃ t ∈ S.complex.faces, t.image B.outMap = s

/-- The bordism `W` is what remains of the ball `β` on the sphere `S` when two smaller balls of the
same kind are removed: with both glued in again it is the ball. -/
def IsTwicePunctured {S : DefectObj D} (β : 𝟙_ (DefectObj D) ⟶ S) (W : S ⊗ S ⟶ S) : Prop :=
  β ≫ fill β W = β

variable [IsEmpty (D.Label 0)] {k : Type w} [Field k]

/-- The algebra `A` is, by the linear map `f`, the **algebra of point insertions** on the stratum of
the ball `B` with boundary `S`, for the completion of the theory `Z` by points: its elements are the
invariant states on `S`, its unit is the state of the ball, and the state of a product is that of
the ball with the two factors at two points of its stratum.  On a stratum of dimension one the
product would depend on the order of the points, so this is meant for strata of dimension at least
two. -/
structure IsPointAlgebra (Z : DefectObj D ⥤ ModuleCat.{w} k) [Z.LaxMonoidal] {S : PointSphere D}
    (B : DefectBordism (DefectObj.empty D) S.1) {A : Type v} [Ring A] [Algebra k A]
    (f : A →ₗ[k] Z.obj S.1) : Prop where
  injective : Function.Injective f
  range_eq : LinearMap.range f = invariantStates Z S
  map_one : f 1 = stateOf Z B
  map_mul : ∀ W, IsTwicePunctured B.toHom W → ∀ a b,
    f (a * b) = (Functor.LaxMonoidal.μ Z S.1 S.1 ≫ Z.map W).hom (f a ⊗ₜ f b)

end FurtherTheory
