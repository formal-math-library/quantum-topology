/-
Solutions of the Seiberg-Witten equations which are bounded with their derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.CircleProduct

/-!
# Bounded solutions

A bounded solution of the Seiberg-Witten equations may stand in a gauge in which its derivative is
not bounded.  The solutions which are bounded with their derivatives form a space on which the gauge
transformations act whose form is bounded with its derivative, and the orbits are the classes of
gauge equivalence.

## Main definitions

* `FurtherProofs.MonopoleKnot.secondGaugeGroup T`: the group of these gauge transformations.
* `FurtherProofs.MonopoleKnot.boundedSolutions P K`: the space of these solutions in `K`.
* `FurtherProofs.MonopoleKnot.boundedPair z`: the parameter and the field of a solution.

## Main result

* `FurtherProofs.MonopoleKnot.exists_smul_eq_iff_boundedPair`: the orbits.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

private theorem gaugeForm_coe_mul (g h : boundedGaugeGroup T) :
    gaugeForm T (fun y => ((g * h).1 y : ℂ)) = fun x =>
      gaugeForm T (fun y => (g.1 y : ℂ)) x + gaugeForm T (fun y => (h.1 y : ℂ)) x :=
  funext fun x => gaugeForm_mul (g.2.1.mdifferentiableAt (by simp))
    (h.2.1.mdifferentiableAt (by simp)) (g.1 x).coe_ne_zero (h.1 x).coe_ne_zero

private theorem gaugeForm_coe_one :
    gaugeForm T (fun y => ((1 : boundedGaugeGroup T).1 y : ℂ)) = 0 :=
  funext gaugeForm_one

/-- The form of the inverse. -/
theorem gaugeForm_coe_inv (g : boundedGaugeGroup T) (x : M) :
    gaugeForm T (fun y => (g⁻¹.1 y : ℂ)) x = -gaugeForm T (fun y => (g.1 y : ℂ)) x := by
  have h := gaugeForm_coe_mul g⁻¹ g
  rw [inv_mul_cancel, gaugeForm_coe_one] at h
  exact eq_neg_of_add_eq_zero_left (congrFun h x).symm

/-- Bounded gauge transformations are bounded with their derivatives. -/
theorem isBounded_coe (g : boundedGaugeGroup T) :
    (MetricBundle.trivial T ℂ).IsBounded fun x => (g.1 x : ℂ) := by
  obtain ⟨C, hC⟩ := g.2.2
  refine ⟨MetricBundle.isSmooth_trivial.2 g.2.1, max 1 C, fun x => ⟨?_, ?_⟩⟩
  · exact (Circle.norm_coe _).trans_le (le_max_left _ _)
  · rw [norm_gradient_circle (g.2.1.mdifferentiable (by simp)) fun y => (g.1 y).norm_coe]
    exact (hC x).trans (le_max_right _ _)

variable [FiniteDimensional ℝ E]

variable (T) in
/-- The gauge transformations whose form is bounded with its derivative. -/
def secondGaugeGroup : Subgroup (boundedGaugeGroup T) where
  carrier := {g | (MetricBundle.trivial T ℝ).forms.IsBounded (gaugeForm T fun y => (g.1 y : ℂ))}
  one_mem' := (congrArg _ gaugeForm_coe_one).mpr MetricBundle.IsBounded.zero
  mul_mem' {g h} hg hh := (congrArg _ (gaugeForm_coe_mul g h)).mpr (hg.add hh)
  inv_mem' {g} hg := (congrArg _ (funext (gaugeForm_coe_inv g))).mpr hg.neg

variable {S : SpincBundle T}

/-- Gauge transformations carry bounded variations to bounded variations. -/
theorem isBounded_turnPair (g : boundedGaugeGroup T) {w : M → PairSpace}
    (hw : S.pairs.IsBounded w) : S.pairs.IsBounded fun x => turnPair (g.1 x) (w x) := by
  obtain ⟨h1, h2⟩ := MetricBundle.isBounded_prod.1 hw
  exact MetricBundle.isBounded_prod.2 ⟨h1,
    S.isParallelPairing_phase.isBounded (isBounded_coe g) h2⟩

section Solutions

variable {Λ Φ : Type*} [Zero Φ] (P : Problem S.theory Λ Φ) (K : Set (Λ × (M → PairSpace)))
  [P.IsInvariant K]

/-- The solutions in `K` which are bounded with their derivatives. -/
def boundedSolutions : SubMulAction (secondGaugeGroup T) (SolutionSpace P K) where
  carrier := {z | S.pairs.IsBounded z.field}
  smul_mem' g z hz := by
    obtain ⟨h1, h2⟩ := MetricBundle.isBounded_prod.1 (isBounded_turnPair g.1 hz)
    exact MetricBundle.isBounded_prod.2 ⟨h1.sub g.2, h2⟩

variable {P K}

/-- The parameter and the field of a bounded solution. -/
def boundedPair (z : boundedSolutions P K) : Λ × (M → PairSpace) := (z.1.parameter, z.1.field)

theorem range_boundedPair : range (boundedPair (P := P) (K := K)) =
    P.solutions (K ∩ {z | S.pairs.IsBounded z.2}) := by
  refine Subset.antisymm (range_subset_iff.2 fun z => ⟨z.1.isSolution, z.1.mem, z.2⟩) ?_
  exact fun z hz => ⟨⟨⟨z, hz.1, hz.2.1⟩, hz.2.2⟩, rfl⟩

/-- **The orbits are the classes of gauge equivalence.** -/
theorem exists_smul_eq_iff_boundedPair {z w : boundedSolutions P K} :
    (∃ g : secondGaugeGroup T, g • z = w) ↔ (boundedPair z).1 = (boundedPair w).1 ∧
      IsGaugeEquivalent T (boundedPair z).2 (boundedPair w).2 := by
  refine ⟨fun ⟨g, hg⟩ => SolutionSpace.exists_smul_eq_iff.1 ⟨g.1, congrArg Subtype.val hg⟩,
    fun h => ?_⟩
  obtain ⟨g, hg⟩ := SolutionSpace.exists_smul_eq_iff.2 h
  refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
  have h1 : gaugeForm T (fun y => (g.1 y : ℂ)) =
      fun x => (z.1.field x).fst - (w.1.field x).fst := by
    rw [← hg]
    exact funext fun x => (sub_sub_cancel _ _).symm
  exact (congrArg _ h1).mpr ((MetricBundle.isBounded_prod.1 z.2).1.sub
    (MetricBundle.isBounded_prod.1 w.2).1)

instance [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup Λ] : IsIsometricSMul (secondGaugeGroup T) (boundedSolutions P K) where
  isometry_smul g z w := isometry_smul (SolutionSpace P K) g.1 z.1 w.1

end Solutions

end FurtherProofs.MonopoleKnot
