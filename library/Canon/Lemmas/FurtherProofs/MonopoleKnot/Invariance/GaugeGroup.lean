/-
The group of the bounded gauge transformations of pairs of a form and a spinor.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Mathlib.Analysis.Complex.Circle

/-!
# Bounded gauge transformations

The maps to the unit circle with a bounded derivative carry bounded pairs of a one-form and a spinor
to bounded pairs.

## Main definitions

* `FurtherProofs.MonopoleKnot.boundedGaugeGroup T`: the group of these maps.
* `FurtherProofs.MonopoleKnot.turn g u`: the transform of a pair.
* `FurtherProofs.MonopoleKnot.turnPair z`: the action of a complex number on pairs at a point.

## Main result

* `FurtherProofs.MonopoleKnot.exists_turn_eq`: bounded pairs which are gauge equivalent.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The action of a complex number on the spinor of a pair. -/
def turnPair (z : ℂ) : PairSpace →L[ℝ] PairSpace :=
  LinearMap.toContinuousLinearMap
    { toFun p := toLp 2 (p.fst, phase z p.snd)
      map_add' _ _ := ofLp_injective 2 (Prod.ext rfl (map_add _ _ _))
      map_smul' c _ := ofLp_injective 2 (Prod.ext rfl (map_smul _ c _)) }

theorem turnPair_apply (z : ℂ) (p : PairSpace) : turnPair z p = toLp 2 (p.fst, phase z p.snd) := rfl

/-- Numbers of length one act by isometries. -/
theorem norm_turnPair_apply (z : Circle) (p : PairSpace) : ‖turnPair z p‖ = ‖p‖ := by
  have h : ‖phase z p.snd‖ = ‖p.snd‖ := by rw [norm_phase, Circle.norm_coe, mul_one]
  rw [prod_norm_eq_of_L2, prod_norm_eq_of_L2]
  exact congrArg (fun t => √(‖p.fst‖ ^ 2 + t ^ 2)) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The form of a constant map. -/
theorem gaugeForm_one (x : M) : gaugeForm T (fun _ => 1) x = 0 := by
  ext i
  simp [gaugeForm, frameDeriv_fun_const]

variable (T) in
/-- The smooth maps to the unit circle with a bounded form `g⁻¹ dg`. -/
def boundedGaugeGroup : Subgroup (M → Circle) where
  carrier := {g | ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (g x : ℂ)) ∧
    ∃ C : ℝ, ∀ x, ‖gaugeForm T (fun y => (g y : ℂ)) x‖ ≤ C}
  one_mem' := ⟨contMDiff_const, 0, fun x => (norm_eq_zero.2 (gaugeForm_one x)).le⟩
  mul_mem' := by
    rintro g h ⟨hg, C, hC⟩ ⟨hh, D, hD⟩
    refine ⟨contDiff_mul.comp_contMDiff (hg.prodMk_space hh), C + D, fun x => ?_⟩
    refine (congrArg norm (gaugeForm_mul (hg.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp)) (g x).coe_ne_zero (h x).coe_ne_zero)).trans_le ?_
    exact norm_add_le_of_le (hC x) (hD x)
  inv_mem' := by
    rintro g ⟨hg, C, hC⟩
    have h1 : (fun x => (g⁻¹ x : ℂ)) = fun x => (starRingEnd ℂ) (g x : ℂ) :=
      funext fun x => Circle.coe_inv_eq_conj (g x)
    have hi : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (g⁻¹ x : ℂ) :=
      h1 ▸ Complex.conjCLE.contDiff.contMDiff.comp hg
    refine ⟨hi, C, fun x => ?_⟩
    have h2 := gaugeForm_mul (T := T) (hi.mdifferentiableAt (by simp) (x := x))
      (hg.mdifferentiableAt (by simp)) (g⁻¹ x).coe_ne_zero (g x).coe_ne_zero
    have h3 : (fun y => (g⁻¹ y : ℂ) * (g y : ℂ)) = fun _ => 1 := funext fun y => by
      rw [← Circle.coe_mul, Pi.inv_apply, inv_mul_cancel, Circle.coe_one]
    rw [h3, gaugeForm_one, eq_comm] at h2
    rw [eq_neg_of_add_eq_zero_left h2, norm_neg]
    exact hC x

/-- The transform of a pair. -/
def turn (g : boundedGaugeGroup T) (u : M → PairSpace) : M → PairSpace :=
  gauge T (fun x => (g.1 x : ℂ)) u

theorem turn_apply (g : boundedGaugeGroup T) (u : M → PairSpace) (x : M) :
    turn g u x = turnPair (g.1 x) (u x) - toLp 2 (gaugeForm T (fun y => (g.1 y : ℂ)) x, 0) :=
  ofLp_injective 2 (Prod.ext rfl (sub_zero _).symm)

variable [FiniteDimensional ℝ E] {S : SpincBundle T} {u v : M → PairSpace}

/-- Transforms of smooth pairs are smooth. -/
theorem SpincBundle.isSmooth_gauge (hu : S.pairs.IsSmooth u) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1) : S.pairs.IsSmooth (gauge T g u) :=
  have ⟨h2, h3⟩ := MetricBundle.isSmooth_prod.1 hu
  MetricBundle.isSmooth_prod.2 ⟨h2.sub (isSmooth_gaugeForm hg h1),
    S.isParallelPairing_phase.isSmooth (MetricBundle.isSmooth_trivial.2 hg) h3⟩

/-- Transforms of bounded pairs are bounded. -/
theorem isField_turn (g : boundedGaugeGroup T) (hu : S.theory.IsField u) :
    S.theory.IsField (turn g u) := by
  obtain ⟨hu, C, hC⟩ := hu
  obtain ⟨D, hD⟩ := g.2.2
  refine ⟨SpincBundle.isSmooth_gauge hu g.2.1 fun x => (g.1 x).norm_coe, C + D, fun x => ?_⟩
  rw [turn_apply]
  refine norm_sub_le_of_le ((norm_turnPair_apply _ _).trans_le (hC x)) ?_
  exact (norm_toLp_fst 2 _ _ _).trans_le (hD x)

/-- **Gauge equivalent bounded pairs** are transforms under the group. -/
theorem exists_turn_eq (hu : S.theory.IsField u) (hv : S.theory.IsField v)
    (h : IsGaugeEquivalent T u v) : ∃ g : boundedGaugeGroup T, turn g u = v := by
  obtain ⟨g, hg, h1, rfl⟩ := h
  obtain ⟨C, hC⟩ := hu.2
  obtain ⟨D, hD⟩ := hv.2
  refine ⟨⟨fun x => ⟨g x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, hg, C + D, fun x => ?_⟩, rfl⟩
  have h2 : gaugeForm T g x = (u x).fst - (gauge T g u x).fst := (sub_sub_cancel _ _).symm
  exact (congrArg norm h2).trans_le (norm_sub_le_of_le ((WithLp.norm_fst_le _ (u x)).trans (hC x))
    ((WithLp.norm_fst_le _ (gauge T g u x)).trans (hD x)))

end FurtherProofs.MonopoleKnot
