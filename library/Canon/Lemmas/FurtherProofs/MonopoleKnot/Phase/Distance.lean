/-
A distance of pairs of a form and a spinor which does not change under gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation

/-!
# The distance of pairs

A pair of a one-form and a spinor gives a connection on the spinors.  So it has first and second
covariant derivatives of its own.  The distance of two pairs is the norm in `L²` of the difference
of these derivatives.  Gauge transformations keep it, and near a bounded pair it is the distance in
`L²_2`.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.covariantJet`: a pair with its covariant derivatives.
* `FurtherProofs.MonopoleKnot.SpincBundle.distance`: the distance.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The imaginary unit acts on the spinor of a pair. -/
def unitPair : PairSpace →ₗ[ℝ] PairSpace where
  toFun p := toLp 2 (0, phase Complex.I p.snd)
  map_add' _ _ := ofLp_injective 2 (Prod.ext (add_zero _).symm (map_add _ _ _))
  map_smul' c _ := ofLp_injective 2 (Prod.ext (smul_zero c).symm (map_smul _ c _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The covariant derivative of a section for the connection given by the form `a`, if the imaginary
unit acts on the values by `L`. -/
def chargedGradient (F : MetricBundle T V) (L : V →ₗ[ℝ] V) (a : M → PiLp 2 fun _ : Fin 4 => ℝ)
    (f : M → V) (x : M) : PiLp 2 fun _ : Fin 4 => V :=
  F.gradient f x + toLp 2 fun i => a x i • L (f x)

namespace SpincBundle

variable [CompleteSpace E] (S : SpincBundle T)

/-- A pair with its first and second covariant derivatives, for the connection which it gives. -/
def covariantJet (u : M → PairSpace) (x : M) :
    WithLp 2 (PairSpace × WithLp 2 ((PiLp 2 fun _ : Fin 4 => PairSpace) ×
      PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PairSpace)) :=
  let a y := (u y).fst
  let D := chargedGradient S.pairs unitPair a u
  toLp 2 (u x, toLp 2 (D x, chargedGradient S.pairs.forms (mapForm 4 unitPair) a D x))

/-- **The distance of two pairs.** -/
def distance [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] (u v : M → PairSpace) : ℝ≥0∞ :=
  eLpNorm (fun x => S.covariantJet u x - S.covariantJet v x) 2 T.volume

end SpincBundle

end FurtherProofs.MonopoleKnot
