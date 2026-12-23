/-
The Seiberg-Witten equations in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SmoothEquation

/-!
# The Seiberg-Witten equations in a gauge

In a gauge the Seiberg-Witten equations with gauge fixing are a quadratic equation of first order of
Dirac type for functions.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.turn_equation_add_fixing`: the equations in a gauge.
* `FurtherProofs.MonopoleKnot.SpincBundle.turn_equation_zero`: the part of them which does not
  depend on the pair.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The square of the spinor zero. -/
private theorem spinorSquare_zero (i : Fin 3) : spinorSquare 0 i = 0 := by
  fin_cases i <;> simp [spinorSquare]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace E] {T : MetricFrame I M 4}

namespace SpincBundle

variable {S : SpincBundle T} {k : T.Index}

/-- **The equations with the gauge fixing in a gauge.** -/
theorem turn_equation_add_fixing {x : T.piece k} {u : M → PairSpace}
    (hu : S.pairs.IsDiffAt u x) : S.targets.turn k x (S.equation u x + fixing T 0 u x) =
      ∑ i, pairSymbol i (frameDeriv (T.gaugeFrame k) i (fun y => S.pairs.read k u y) x) +
        ∑ i, pairSymbol i (S.pairs.gaugeForm k i x (S.pairs.read k u x)) +
        (1 / 2 : ℝ) • pairProduct (S.pairs.read k u x) (S.pairs.read k u x) +
        S.targets.turn k x (S.equation 0 x) := by
  have h0 : S.pairs.IsDiffAt (0 : M → PairSpace) x := (S.pairs.isSmooth_zero).isDiffAt x
  have h1 := equation_add h0 hu
  have h2 : (fun y => (0 : M → PairSpace) y + u y) = u := funext fun y => zero_add (u y)
  have h3 : S.linearisation 0 u x = ∑ i, pairSymbol i (S.pairs.deriv i u x) := by
    rw [linearisation, Pi.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
  rw [h2, h3] at h1
  rw [h1, map_add, map_add, map_smul, S.isParallelPairing_pairProduct.turn x.2,
    MetricBundle.turn_sum_deriv (fun j p => S.isParallelSymbol_pairSymbol.turn x.2 j p) hu,
    add_comm (S.targets.turn k x (S.equation 0 x))]
  exact add_right_comm _ _ _

variable [BoundarylessManifold I M]

/-- **The equations for the pair zero.** -/
theorem equation_zero (x : M) : S.equation 0 x =
    toLp 2 (∑ i, valueSymbol ℝ i (toLp 2 fun j => S.lineCurvature i j x / 2), 0) := by
  have h (i j : Fin 4) :
      S.curvature (fun y => ((0 : M → PairSpace) y).fst) i j x = S.lineCurvature i j x := by
    have h1 (i : Fin 4) : (MetricBundle.trivial T ℝ).forms.deriv i
        (fun y => ((0 : M → PairSpace) y).fst) x = 0 :=
      MetricBundle.deriv_eq_zero_of_notMem_tsupport i
        (by rw [notMem_tsupport_iff_eventuallyEq]; rfl)
    rw [curvature, MetricBundle.extDeriv, h1, h1]
    simp
  have h' (i j : Fin 4) : S.lineCurvature i j x = -S.lineCurvature j i x := by
    rw [← h, ← h, S.curvature_swap]
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · rw [sum_valueSymbol]
    refine Fin.cases ?_ (fun i => ?_) i
    · have h3 (i : Fin 4) : S.lineCurvature i i x = 0 := by linarith [h' i i]
      show (0 : ℝ) = ∑ k, S.lineCurvature k k x / 2
      simp [h3]
    · show PropertyP.selfDual (fun j k => S.curvature (fun y => ((0 : M → PairSpace) y).fst) j k x)
        i + spinorSquare 0 i = PropertyP.selfDual (fun j k => S.lineCurvature j k x / 2 -
          S.lineCurvature k j x / 2) i
      simp only [PropertyP.selfDual, h, spinorSquare_zero, h' _ 0, h' (i + 2).succ]
      ring
  · have h3 (k : Fin 4) : S.covariant (fun y => ((0 : M → PairSpace) y).fst)
        (fun y => ((0 : M → PairSpace) y).snd) k x = 0 := by
      have h1 : S.plus.deriv k (fun y => ((0 : M → PairSpace) y).snd) x = 0 :=
        MetricBundle.deriv_eq_zero_of_notMem_tsupport k
          (by rw [notMem_tsupport_iff_eventuallyEq]; rfl)
      refine (congrArg (· + _) h1).trans ((zero_add _).trans (zero_smul ℝ _))
    show S.dirac (fun y => ((0 : M → PairSpace) y).fst)
      (fun y => ((0 : M → PairSpace) y).snd) x = 0
    exact Finset.sum_eq_zero fun k _ =>
      (congrArg (clifford (EuclideanSpace.single k 1)) (h3 k)).trans (map_zero _)

/-- **The equations for the pair zero** in a gauge. -/
theorem turn_equation_zero {x : M} (hk : x ∈ T.source k) :
    S.targets.turn k x (S.equation 0 x) = toLp 2 (∑ i, valueSymbol ℝ i (toLp 2 fun j =>
      -LinearMap.trace ℝ ℍ[ℝ] ((S.plus.gaugeCurvature k i j x : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ
        phase Complex.I) / 4 / 2), 0) := by
  let L (i : Fin 4) : PiLp 2 fun _ : Fin 4 => ℝ := toLp 2 fun j => S.lineCurvature i j x / 2
  have h2 : (MetricBundle.trivial T ℝ).values.turn k x (∑ i, valueSymbol ℝ i (L i)) =
      ∑ i, valueSymbol ℝ i (∑ a, T.turn k x i a •
        (MetricBundle.trivial T ℝ).forms.turn k x (L a)) := by
    simp only [map_sum, MetricBundle.values_turn_valueSymbol, map_smul]
    exact Finset.sum_comm
  have h3 (i : Fin 4) : (∑ a, T.turn k x i a • (MetricBundle.trivial T ℝ).forms.turn k x (L a)) =
      toLp 2 fun j => -LinearMap.trace ℝ ℍ[ℝ] ((S.plus.gaugeCurvature k i j x :
        ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I) / 4 / 2 := by
    have h3 (v : PiLp 2 fun _ : Fin 4 => ℝ) (j : Fin 4) :
        (MetricBundle.trivial T ℝ).forms.turn k x v j = ∑ b, T.turn k x j b * v b := rfl
    refine PiLp.ext fun j => ?_
    refine Eq.trans ?_ (congrArg (· / 2) (S.sum_turn_lineCurvature hk i j))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, h3, Finset.sum_div, smul_eq_mul,
      Finset.mul_sum, L, mul_div_assoc, mul_assoc]
  simp only [h3] at h2
  have h4 (p : PairSpace) : S.targets.turn k x p = toLp 2
    ((MetricBundle.trivial T ℝ).values.turn k x p.fst, S.minus.turn k x p.snd) := rfl
  rw [equation_zero, h4]
  exact congrArg₂ (fun a b => toLp 2 (a, b)) h2 (map_zero _)

end SpincBundle

end FurtherProofs.MonopoleKnot
