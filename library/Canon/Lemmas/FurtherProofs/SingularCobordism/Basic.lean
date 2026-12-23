/-
Singular connections over a cobordism as one-forms on a manifold over it.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Quaternion

/-!
# Forms over a cobordism, read on a manifold over it

The maps which cobordisms induce on singular instanton homology are formed with one-forms on the
complement of a surface and a sheet in `ℝ × S³`, given by their components in the frame
`(∂/∂t, e₁, e₂, e₃)`.  On a manifold over `ℝ × S³` on which the metric is smooth, the components of
these forms in an orthonormal frame are one-forms with values in a bundle of quaternion algebras.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSmoothOver W f`: smooth functions over a part of `ℝ × S³`.
* `FurtherProofs.InstantonKnot.component`: the components of a one-form.
* `FurtherProofs.InstantonKnot.IsCobordismReading`: over an open part of `ℝ × S³` the frame of a
  manifold and the fibres of a bundle are the given ones.
* `FurtherProofs.InstantonKnot.readPath`: a one-form in the orthonormal frame.
* `FurtherProofs.InstantonKnot.readValue`: a pair of a function and a self-dual two-form in the
  orthonormal frame.
-/

open scoped Manifold ContDiff Quaternion Matrix
open SingularInstanton Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The function `f` is smooth over the part `{(t, x) | x ∈ W t}` of `ℝ × S³`. -/
def IsSmoothOver {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W : ℝ → Set ℍ[ℝ])
    (f : ℝ → ℍ[ℝ] → V) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) {q | ‖q.2‖⁻¹ • q.2 ∈ W q.1}

/-- The components of the one-form `γ dt + b` in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def component (u : PairPath) : Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ] :=
  Fin.cons (fun t => (u t).1) fun a t => (u t).2 a

/-- The one-form `u` in the frame of the matrices `R`. -/
def readPath {N : Type*} (R : Gram4) (p : N → ℝ × ℍ[ℝ]) (u : PairPath) (y : N) :
    PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 fun μ => ∑ ν, R (p y).1 (p y).2 μ ν • component u ν (p y).1 (p y).2

theorem component_add (u v : PairPath) (ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    component (u + v) ν t x = component u ν t x + component v ν t x := by
  refine Fin.cases ?_ (fun a => ?_) ν <;> rfl

theorem readPath_add {N : Type*} (R : Gram4) (p : N → ℝ × ℍ[ℝ]) (u v : PairPath) (y : N) :
    readPath R p (u + v) y = readPath R p u y + readPath R p v y :=
  PiLp.ext fun μ => by simp [readPath, component_add, Finset.sum_add_distrib]

/-- The pair `w` of a function and of the electric part of a self-dual two-form in the frame of the
matrices `R`, whose first vector is a multiple of `∂/∂t`. -/
def readValue {N : Type*} (R : Gram4) (p : N → ℝ × ℍ[ℝ]) (w : PairPath) (y : N) :
    PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 (Fin.cons ((w (p y).1).1 (p y).2) fun i => R (p y).1 (p y).2 0 0 •
    ∑ a : Fin 3, R (p y).1 (p y).2 i.succ a.succ • (w (p y).1).2 a (p y).2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 4}

/-- Over the open part `{(t, x) | x ∈ W t}` of `ℝ × S³` the frame of the manifold `N` is the frame
`(∂/∂t, e₁, e₂, e₃)`, turned by the matrices `R` to an orthonormal frame for the metric with the
Gram matrices `G` whose first vector is a multiple of `∂/∂t`, and the bundle is the trivial one with
the connection form `A₀`. -/
structure IsCobordismReading (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (A₀ : PairPath) (R : Gram4)
    (F : QuaternionBundle T) (p : N → ℝ × ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ p
  norm_eq_one (y : N) : ‖(p y).2‖ = 1
  isOpen : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1}
  isSmoothOver (μ ν : Fin 4) : IsSmoothOver W fun t x => R t x μ ν
  mul_mul_transpose {t : ℝ} {x : ℍ[ℝ]} : x ∈ W t → R t x * G t x * (R t x)ᵀ = 1
  det_pos {t : ℝ} {x : ℍ[ℝ]} : x ∈ W t → 0 < (R t x).det
  apply_zero_succ {t : ℝ} {x : ℍ[ℝ]} (a : Fin 3) : x ∈ W t → R t x 0 a.succ = 0
  mfderiv_frame {y : N} (μ : Fin 4) : (p y).2 ∈ W (p y).1 →
    mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p y (T.frame μ y) = (R (p y).1 (p y).2 μ 0,
      ∑ a : Fin 3, R (p y).1 (p y).2 μ a.succ • ((p y).2 * imUnit a))
  exists_gauge {y : N} : (p y).2 ∈ W (p y).1 → ∃ k, y ∈ T.source k ∧ ∀ z ∈ T.source k,
    (p z).2 ∈ W (p z).1 ∧ T.turn k z = 1 ∧ (∀ q, F.turn k z q = q) ∧
      ∀ μ, F.potential k μ z = readPath R p A₀ z μ

end FurtherProofs.InstantonKnot
