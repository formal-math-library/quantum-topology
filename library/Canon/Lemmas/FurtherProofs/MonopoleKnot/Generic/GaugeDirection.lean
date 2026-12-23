/-
The linearised Seiberg-Witten equations in the direction of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation

/-!
# The linearised equations in gauge directions

A pair of a form and a spinor varies by `(-dξ, i ξ φ)` under the gauge transformations `exp (i ξ)`.
At a monopole only the gauge fixing sees these directions: there it is the operator `d^* d + |φ|²`.

## Main definition

* `FurtherProofs.MonopoleKnot.gaugeDirection`: the directions.

## Main results

* `FurtherProofs.MonopoleKnot.sum_valueSymbol_gradient`: the values of a gradient.
* `FurtherProofs.MonopoleKnot.linearisation_gaugeDirection`: the linearised equations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {u : M → PairSpace} {ξ : M → ℝ} {x : M}

/-- The direction of the gauge transformations `exp (i ξ)` at the pair `u`. -/
def gaugeDirection (T : MetricFrame I M 4) (ξ : M → ℝ) (u : M → PairSpace) (x : M) : PairSpace :=
  toLp 2 (-(MetricBundle.trivial T ℝ).gradient ξ x, ξ x • phase Complex.I (u x).snd)

theorem isSmooth_gaugeDirection (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (hu : S.pairs.IsSmooth u) :
    S.pairs.IsSmooth (gaugeDirection T ξ u) :=
  MetricBundle.isSmooth_prod.2
    ⟨(MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 hξ)).neg,
      (S.isParallel_plus.isSmooth (MetricBundle.isSmooth_prod.1 hu).2).smul hξ⟩

omit [FiniteDimensional ℝ E] in
theorem hasCompactSupport_gaugeDirection (hξ : HasCompactSupport ξ) :
    HasCompactSupport (gaugeDirection T ξ u) :=
  hξ.mono' fun x hx => by
    by_contra h
    refine hx (ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact neg_eq_zero.2 (MetricBundle.gradient_eq_zero_of_notMem_tsupport h)
    · exact (congrArg (· • phase Complex.I (u x).snd) (image_eq_zero_of_notMem_tsupport h)).trans
        (zero_smul _ _)

/-- The product of a spinor with its multiple by `i`. -/
private theorem spinorPairing_phase (p : ℍ[ℝ]) (c : ℝ) :
    spinorPairing p (c • phase Complex.I p) = toLp 2 (Fin.cons (‖p‖ ^ 2 * c) 0) := by
  have h1 (r : ℝ) : Quaternion.linearIsometryEquivTuple (r : ℍ[ℝ]) = toLp 2 ![r, 0, 0, 0] := rfl
  have h2 : Quaternion.normSq (Complex.I : ℍ[ℝ]) = 1 := by simp [Quaternion.normSq_def']
  rw [map_smul, spinorPairing_apply, Quaternion.self_mul_star, phase_apply, map_mul, h2, mul_one,
    h1, Quaternion.normSq_eq_norm_mul_self, ← sq, mul_comm]
  ext i
  fin_cases i
  exacts [rfl, mul_zero c, mul_zero c, mul_zero c]

/-- The symbol on the derivatives of a gradient. -/
theorem sum_valueSymbol_gradient [BoundarylessManifold I M] (hξ : ContMDiffAt I 𝓘(ℝ) ∞ ξ x) :
    ∑ k, valueSymbol ℝ k ((MetricBundle.trivial T ℝ).forms.deriv k
        ((MetricBundle.trivial T ℝ).gradient ξ) x) =
      toLp 2 (Fin.cons ((MetricBundle.trivial T ℝ).divergence
        ((MetricBundle.trivial T ℝ).gradient ξ) x) 0) := by
  have h1 := MetricBundle.isSmoothAt_trivial (T := T).2 hξ
  have h2 (i j : Fin 4) := MetricBundle.extDeriv_gradient h1 i j
  simp only [curvatureMap_trivial, zero_apply, MetricBundle.extDeriv, sub_eq_zero] at h2
  simp only [sum_valueSymbol]
  refine congrArg (toLp 2) (congrArg₂ Fin.cons rfl (funext fun i => ?_))
  simp [PropertyP.selfDual, h2]

/-- The Dirac operator in gauge directions. -/
private theorem dirac_gaugeDirection (hξ : MDifferentiableAt I 𝓘(ℝ) ξ x)
    (hu : S.pairs.IsDiffAt u x) :
    ∑ k, cliffordSymbol k (S.plus.deriv k (fun y => ξ y • phase Complex.I (u y).snd) x) +
        (clifford (u x).fst (phase Complex.I (ξ x • phase Complex.I (u x).snd)) +
          clifford (-(MetricBundle.trivial T ℝ).gradient ξ x) (phase Complex.I (u x).snd)) =
      ξ x • phase Complex.I (S.equation u x).snd := by
  have hφ := (MetricBundle.isDiffAt_prod.1 hu).2
  have h1 (k : Fin 4) : S.plus.deriv k (fun y => ξ y • phase Complex.I (u y).snd) x =
      frameDeriv T.frame k ξ x • phase Complex.I (u x).snd +
        ξ x • phase Complex.I (S.plus.deriv k (fun y => (u y).snd) x) := by
    rw [MetricBundle.deriv_smul hξ (S.isParallel_plus.isDiffAt hφ), S.isParallel_plus.deriv hφ]
  have h2 (k : Fin 4) (p : ℍ[ℝ]) :
      cliffordSymbol k (phase Complex.I p) = phase Complex.I (cliffordSymbol k p) :=
    clifford_phase _ _ _
  have h3 : (S.equation u x).snd = ∑ k, cliffordSymbol k (S.plus.deriv k (fun y => (u y).snd) x +
      (u x).fst k • phase Complex.I (u x).snd) := rfl
  rw [h3, clifford_eq_sum, clifford_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h4 : (-(MetricBundle.trivial T ℝ).gradient ξ x) k = -frameDeriv T.frame k ξ x := by
    rw [PiLp.neg_apply, MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
  rw [h1, h4]
  simp only [map_add, map_smul, h2, smul_add, neg_smul]
  rw [smul_comm (ξ x)]
  abel

/-- **The linearised Seiberg-Witten equations in gauge directions.** -/
theorem linearisation_gaugeDirection [BoundarylessManifold I M] (hξ : ContMDiffAt I 𝓘(ℝ) ∞ ξ x)
    (hu : S.pairs.IsSmoothAt u x) : S.linearisation u (gaugeDirection T ξ u) x =
      toLp 2 (toLp 2 (Fin.cons (‖(u x).snd‖ ^ 2 * ξ x - (MetricBundle.trivial T ℝ).divergence
        ((MetricBundle.trivial T ℝ).gradient ξ) x) 0),
          ξ x • phase Complex.I (S.equation u x).snd) := by
  have hφ := (MetricBundle.isDiffAt_prod.1 hu.isDiffAt).2
  have hξ1 := hξ.mdifferentiableAt (by simp)
  have h1 := (MetricBundle.isSmoothAt_trivial (T := T).2 hξ).gradient.isDiffAt
  have h2 : S.pairs.IsDiffAt (gaugeDirection T ξ u) x :=
    MetricBundle.isDiffAt_prod.2 ⟨h1.neg, (S.isParallel_plus.isDiffAt hφ).smul hξ1⟩
  refine (SpincBundle.linearisation_eq h2).trans
    (congrArg₂ (fun a b => toLp 2 (a, b)) ?_ (dirac_gaugeDirection hξ1 hu.isDiffAt))
  have h3 : ∑ k, valueSymbol ℝ k ((MetricBundle.trivial T ℝ).forms.deriv k
      (fun y => -(MetricBundle.trivial T ℝ).gradient ξ y) x) =
        -toLp 2 (Fin.cons ((MetricBundle.trivial T ℝ).divergence
          ((MetricBundle.trivial T ℝ).gradient ξ) x) 0) := by
    simp only [MetricBundle.deriv_neg h1, map_neg, Finset.sum_neg_distrib,
      sum_valueSymbol_gradient hξ]
  refine (congrArg₂ (· + ·) h3 (spinorPairing_phase _ _)).trans ?_
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact neg_add_eq_sub _ _
  · exact neg_add_cancel 0

end FurtherProofs.MonopoleKnot
