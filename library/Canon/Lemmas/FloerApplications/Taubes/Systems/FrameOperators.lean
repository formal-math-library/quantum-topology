/-
Linear equations on a punctured surface, read in the frame of the ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.SurfacePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.BorderedPieces

/-!
# Linear equations in the frame of the ends

A linear equation on a punctured surface with further unknowns and equations is read in the frame of
the ends.  The further unknowns and equations are given by square integrable functions again, and
the norms do not change.

## Main definition

* `FarFloer.Taubes.SurfaceEnds.vector W f`: a square integrable function, which is not turned.

## Main results

* `FarFloer.Taubes.SurfaceEnds.carried_operator`: the operator of a system.
* `FarFloer.Taubes.SurfaceEnds.norm_carried_apply`: its norms.
-/

universe u

open EmbeddedContact MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {l : v.Domain → ℤ} {Y : v.Domain → ℂ} {hY : IsSurfaceField v σ l Y}
  {R₀ : ℝ}

theorem squareVector_eq_of_ae {f : v.Domain → ℂ} {u : SquareField hY}
    (h : (fun z : surface v => f z) =ᵐ[(surfaceMetric hY).volume] u) : squareVector hY f = u := by
  have h1 := (memLp_congr_ae h).2 (Lp.memLp u)
  rw [squareVector, dif_pos h1]
  exact Lp.ext (h1.coeFn_toLp.trans h)

theorem ae_squareVector_eq_zero (f : v.Domain → ℂ) :
    ∀ᵐ z : surface v ∂(surfaceMetric hY).volume, f z = 0 → squareVector hY f z = 0 := by
  rw [squareVector]
  split_ifs with h
  · filter_upwards [h.coeFn_toLp] with z h1 h2 using h1.trans h2
  · filter_upwards [Lp.coeFn_zero ℂ 2 (surfaceMetric hY).volume] with z h1 _ using h1

namespace SurfaceEnds

variable (W : SurfaceEnds hY R₀)

/-- A square integrable function, which is not turned. -/
def vector (f : SquareField hY) : Lp ℂ 2 W.metric.volume :=
  MemLp.toLp f (by
    rw [W.volume_eq]
    exact Lp.memLp f)

theorem coeFn_vector (f : SquareField hY) : W.vector f =ᵐ[W.metric.volume] f := MemLp.coeFn_toLp _

theorem inner_vector (f : SquareField hY) (J : (MetricBundle.trivial W.metric ℂ).jets) :
    ⟪W.vector f, (MetricBundle.trivial W.metric ℂ).jetValue J⟫ =
      ⟪f, (MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue (W.jets.symm J)⟫ := by
  have h1 := W.jetValue_jets (W.jets.symm J)
  rw [W.jets.apply_symm_apply] at h1
  rw [L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans (congrArg (fun μ => ∫ z, ⟪f z,
    (MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue (W.jets.symm J) z⟫ ∂μ) W.volume_eq)
  filter_upwards [h1, W.coeFn_vector f] with z h1 h2
  rw [h1, h2]

/-- **The operator of a system**, read in the frame. -/
theorem carried_operator {S : SurfaceSystem v} (hB : IsBoundedTerm v S.term) :
    carried W.jets W.squares (S.operator hY hB) = borderedBy (W.read (termOperator hY hB))
      (fun i => W.squares (squareVector hY (S.border.unknown i)))
      (fun i => (innerSL ℝ (W.vector (squareVector hY (S.border.equation i)))).comp
        (MetricBundle.trivial W.metric ℂ).jetValue) 0 := by
  have h1 (i : Fin S.border.n) : squareForm hY (S.border.equation i) ∘L
      W.jets.symm.toContinuousLinearMap = (innerSL ℝ (W.vector (squareVector hY
        (S.border.equation i)))).comp (MetricBundle.trivial W.metric ℂ).jetValue :=
    ContinuousLinearMap.ext fun J => (W.inner_vector _ J).symm
  rw [SurfaceSystem.operator, carried_borderedBy]
  simp only [h1]
  rfl

theorem corner_carried_operator {S : SurfaceSystem v} (hB : IsBoundedTerm v S.term) :
    corner (carried W.jets W.squares (S.operator hY hB)) = W.read (termOperator hY hB) := by
  rw [corner_carried, SurfaceSystem.operator, corner_borderedBy]
  rfl

private theorem norm_eq_of_ae {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ ν : Measure X} (h : μ = ν) {f : Lp V 2 μ} {g : Lp V 2 ν} (hfg : ∀ᵐ z ∂μ, ‖f z‖ = ‖g z‖) :
    ‖f‖ = ‖g‖ := by
  subst h
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae hfg]

private theorem norm_squares (f : SquareField hY) : ‖W.squares f‖ = ‖f‖ :=
  norm_eq_of_ae W.volume_eq (by
    filter_upwards [W.squares_apply f] with z hz
    rw [hz, norm_mul, W.norm_turn, one_mul])

theorem norm_jets (K : SobolevField hY) : ‖W.jets K‖ = ‖K‖ := by
  have h1 := norm_eq_of_ae W.volume_eq ((W.jetValue_jets K).mono fun z hz => congrArg norm hz)
  have h2 := norm_eq_of_ae W.volume_eq (W.norm_jetGradient_jets K)
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  exact (WithLp.prod_norm_sq_eq_of_L2 _).trans ((congrArg₂ (fun a b => a ^ 2 + b ^ 2) h1 h2).trans
    (WithLp.prod_norm_sq_eq_of_L2 _).symm)

/-- **Operators do not grow or shrink** if they are read in the frame. -/
theorem norm_carried_apply {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (S : SobolevField hY × U →L[ℝ] SquareField hY × V)
    (x : SobolevField hY × U) : ‖carried W.jets W.squares S (W.jets x.1, x.2)‖ = ‖S x‖ := by
  have h1 : carried W.jets W.squares S (W.jets x.1, x.2) = (W.squares (S x).1, (S x).2) := by
    simp [carried, Prod.map]
  rw [h1, Prod.norm_mk, W.norm_squares]
  rfl

theorem continuous_read : Continuous W.read :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem read_add (L L' : SobolevField hY →L[ℝ] SquareField hY) :
    W.read (L + L') = W.read L + W.read L' :=
  ContinuousLinearMap.ext fun _ => map_add W.squares _ _

theorem read_sub (L L' : SobolevField hY →L[ℝ] SquareField hY) :
    W.read (L - L') = W.read L - W.read L' :=
  ContinuousLinearMap.ext fun _ => map_sub W.squares _ _

end SurfaceEnds

end FarFloer.Taubes
