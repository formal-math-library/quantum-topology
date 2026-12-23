/-
The bundle of a model connection and that of a link on a marked ground are isomorphic.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedSlices
import Canon.Lemmas.FurtherProofs.SingularForms.MarkedLink
import Canon.Lemmas.FurtherProofs.SingularForms.MarkedSphere

/-!
# Model connections on a marked ground

The bundle of a model connection for a link with an arc is isomorphic to the bundle of the same link
on a ground in the 3-sphere which is marked by the arc: both are marked by the arc.

## Main result

* `FurtherProofs.Orbifold.Ground.IsLink.exists_isConjugation`
-/

open scoped Manifold Quaternion
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N]
  {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : G.Space → ℍ[ℝ]}
  {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {S : MetricFrame (𝓡 3) (ConeManifold C) 3} {B : QuaternionBundle S}
  {S' : MetricFrame (𝓡 3) N 3} {B' : QuaternionBundle S'}
  {q : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {n : ℕ}
  {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Gram} {R : Gram} {A : Form}
  {ζ : SimpleFunction} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}

/-- **The bundle of a model connection** for the link on a marked ground is isomorphic to that of
the ground, and the isomorphism fits to the lifts. -/
theorem Ground.IsLink.exists_isConjugation (h : G.IsLink B) (hG : G.base = sphereFrame)
    (hf : G.IsMarkedBy w f) (hq : ∀ x, S'.AgreesAt S q x ∧ B'.AgreesAt B.toMetricBundle q x)
    (hζ : IsDefiningFunction Γ ζ.toFun) (hA : IsSingularModel Γ A)
    (hF : IsSphere Γ.complement M A R F fun x => x.1) {j : ConeSphere ζ ≃ₜ N}
    (hj : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) j.toOpenPartialHomeomorph x e)
    (hjw : ∀ x, q (j x) ∈ w ↔ (toConeSphere ζ).symm x ∈ Γ.arc '' Icc 0 1) :
    ∃ g : ConeSphere ζ → ℍ[ℝ],
      F.IsConjugation B' j.toOpenPartialHomeomorph {x | x.1 ∈ Γ.complement} g ∧
        ∀ k, ContinuousOn (fun x => (G.liftFrame f S' q k (j x))⁻¹ * g x)
          (j ⁻¹' G.liftSet w q k) := by
  rw [← compl_singularSet_union_arc hζ]
  exact (hF.isMarked hζ hA).exists_isConjugation IsInvolutive.isLocallyDouble
    IsInvolutive.isSharp (isMarking_arc hζ) (h.isMarked hG hf hq) rfl hj hjw

end FurtherProofs.Orbifold
