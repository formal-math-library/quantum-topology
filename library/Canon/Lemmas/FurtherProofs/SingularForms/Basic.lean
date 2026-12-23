/-
Singular connections on the three-sphere as one-forms on a manifold over it.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Quaternion

/-!
# Forms on the complement of a link, read on a manifold over the sphere

The singular instanton homology of a link in the three-sphere speaks of one-forms on the complement
of the link and an arc, given by their components in the left-invariant frame.  On the double cover
of the sphere, branched along the link, the orbifold metric is smooth, and the components of these
forms in an orthonormal frame are one-forms with values in a bundle of quaternion algebras.

## Main definitions

* `FurtherProofs.InstantonKnot.IsReading`: over an open part of the sphere the frame of a manifold
  and the fibres of a bundle are the given ones.
* `FurtherProofs.InstantonKnot.readForm`, `FurtherProofs.InstantonKnot.readPair`: a one-form,
  and a pair of a function and a one-form, in the orthonormal frame.
-/

open scoped Manifold ContDiff Quaternion Matrix
open SingularInstanton Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3}

/-- Over the open part `V` of the three-sphere of unit quaternions the frame of the manifold `N` is
the left-invariant one, turned by the matrices `R` to an orthonormal frame for the metric with the
Gram matrices `G`, and the bundle is the trivial one with the connection form `A₀`. -/
structure IsReading (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (R : Gram) (F : QuaternionBundle T)
    (p : N → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p
  norm_eq_one (y : N) : ‖p y‖ = 1
  isOpen : IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V}
  smoothOn (i a : Fin 3) : SmoothOn (fun x => R x i a) V
  mul_mul_transpose {x : ℍ[ℝ]} : x ∈ V → R x * G x * (R x)ᵀ = 1
  det_pos {x : ℍ[ℝ]} : x ∈ V → 0 < (R x).det
  mfderiv_frame {y : N} (i : Fin 3) : p y ∈ V →
    mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y (T.frame i y) = ∑ a, R (p y) i a • (p y * imUnit a)
  exists_gauge {y : N} : p y ∈ V → ∃ k, y ∈ T.source k ∧ ∀ z ∈ T.source k, p z ∈ V ∧
    T.turn k z = 1 ∧ (∀ q, F.turn k z q = q) ∧
      ∀ i, F.potential k i z = ∑ a, R (p z) i a • A₀ a (p z)

/-- The one-form `b` in the orthonormal frame. -/
def readForm (R : Gram) (p : N → ℍ[ℝ]) (b : Form) (y : N) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => ∑ a, R (p y) i a • b a (p y)

/-- The pair `u` in the orthonormal frame. -/
def readPair (R : Gram) (p : N → ℍ[ℝ]) (u : Pair) (y : N) :
    WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
  WithLp.toLp 2 (u.1 (p y), readForm R p u.2 y)

end FurtherProofs.InstantonKnot
