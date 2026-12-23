/-
Functions on a manifold whose gradient is zero.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.SingularHomology.Betti
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

/-!
# Functions whose gradient is zero

The smooth functions whose gradient is zero are the locally constant functions.  Their number is the
number of components.  On a manifold with cylindrical ends, a square integrable function which is
constant far out on an end is zero there.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.locallyConstant`: the functions whose gradient is zero.
* `FurtherProofs.InstantonKnot.mem_locallyConstant_iff`: they are constant on the components.
* `FurtherProofs.InstantonKnot.finrank_locallyConstant`: their number.
* `FurtherProofs.InstantonKnot.MetricFrame.End.eq_zero_of_memLp`: square integrable functions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {q : M → ℝ}

/-- **A function is locally constant** if and only if it is smooth and its gradient is zero. -/
theorem isLocallyConstant_iff_gradient_eq_zero :
    IsLocallyConstant q ↔ ContMDiff I 𝓘(ℝ) ∞ q ∧ (trivial T ℝ).gradient q = 0 := by
  rw [IsLocallyConstant.iff_eventually_eq]
  refine ⟨fun h => ⟨fun x => contMDiffAt_const.congr_of_eventuallyEq (h x), funext fun x =>
    PiLp.ext fun i => ?_⟩, fun h => fun x => ?_⟩
  · refine (deriv_congr_of_eventuallyEq (h x) i).trans ((deriv_trivial i _ x).trans ?_)
    exact frameDeriv_fun_const ..
  · have h1 (x : M) (j : Fin n) : frameDeriv T.frame j q x = 0 :=
      (deriv_trivial j q x).symm.trans
        (congrArg (fun a : PiLp 2 fun _ : Fin n => ℝ => a j) (congrFun h.2 x))
    refine eventually_eq_of_mfderiv_eq_zero isOpen_univ
      (fun z _ => h.1.mdifferentiable (by simp) z) (fun z _ => ?_) (mem_univ x)
    refine ContinuousLinearMap.coe_injective
      (((T.isLocalFrameOn _).toBasisAt (T.mem_source_index z)).ext fun i => ?_)
    rw [IsLocalFrameOn.toBasisAt_coe, ContinuousLinearMap.coe_coe, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    exact (congrArg (fun v : ℝ => T.turn (T.index z) z i j • v) (h1 z j)).trans (smul_zero _)

/-- The smooth functions whose gradient is zero. -/
def MetricFrame.locallyConstant (T : MetricFrame I M n) : Submodule ℝ (M → ℝ) where
  carrier := {q | ContMDiff I 𝓘(ℝ) ∞ q ∧ (trivial T ℝ).gradient q = 0}
  add_mem' hp hq := isLocallyConstant_iff_gradient_eq_zero.1
    ((isLocallyConstant_iff_gradient_eq_zero.2 hp).add
      (isLocallyConstant_iff_gradient_eq_zero.2 hq))
  zero_mem' := isLocallyConstant_iff_gradient_eq_zero.1 (IsLocallyConstant.const 0)
  smul_mem' c _ hq := isLocallyConstant_iff_gradient_eq_zero.1
    ((isLocallyConstant_iff_gradient_eq_zero.2 hq).comp (c • ·))

/-- **The functions whose gradient is zero** are constant on the components. -/
theorem mem_locallyConstant_iff :
    q ∈ T.locallyConstant ↔ ∀ x, ∀ y ∈ connectedComponent x, q y = q x := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  refine isLocallyConstant_iff_gradient_eq_zero.symm.trans
    ⟨fun h x y hy => ?_, IsLocallyConstant.of_constant_on_connected_components⟩
  exact h.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent

/-- **The number of the functions whose gradient is zero** is the number of components. -/
theorem finrank_locallyConstant :
    finrank ℝ T.locallyConstant = (AlgebraicTopology.bettiNumber 0 M).toNat := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  rw [AlgebraicTopology.toNat_bettiNumber_zero_eq_card_zerothHomotopy,
    ← Nat.card_congr (connectedComponentsEquivZerothHomotopy (X := M))]
  set L := LinearMap.funLeft ℝ ℝ (ConnectedComponents.mk : M → ConnectedComponents M)
  have h1 : T.locallyConstant = LinearMap.range L := by
    ext q
    refine mem_locallyConstant_iff.trans ⟨fun h => ?_, ?_⟩
    · exact ⟨fun c => q (Quot.out c), funext fun x => h x _ (ConnectedComponents.coe_eq_coe'.1
        (Quot.out_eq _))⟩
    · rintro ⟨g, rfl⟩ x y hy
      exact congrArg g (ConnectedComponents.coe_eq_coe'.2 hy)
  rw [h1, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective ℝ ℝ _ ConnectedComponents.surjective_coe)]
  cases finite_or_infinite (ConnectedComponents M)
  · have := Fintype.ofFinite (ConnectedComponents M)
    rw [finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  · rw [finrank, rank_fun_infinite, Nat.card_eq_zero_of_infinite]
    exact Cardinal.toNat_apply_of_aleph0_le (Cardinal.aleph0_le_mk _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M (n + 1)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {e : T.End J}

/-- **A square integrable function which is constant far out on an end** is zero there. -/
theorem MetricFrame.End.eq_zero_of_memLp [Nonempty e.Slice] {V : Type*} [NormedAddCommGroup V]
    {f : M → V} (hf : MemLp f 2 T.volume) {R : ℝ} {c : V}
    (hc : ∀ p : ℝ × e.Slice, R < e.sign * p.1 → f (e.map p) = c) : c = 0 := by
  set U : Set ℝ := {t | max 0 R < e.sign * t}
  have hU : MeasurableSet (U ×ˢ (univ : Set e.Slice)) :=
    (measurableSet_lt measurable_const (measurable_const_mul _)).prod .univ
  have h1 : MemLp (fun _ => c) 2 (e.frame.cylinder.volume.restrict (U ×ˢ univ)) :=
    ((e.isIdentification.memLp_indicator_comp hf).restrict _).ae_eq
      ((ae_restrict_iff' hU).2 (ae_of_all _ fun p hp =>
        (indicator_of_mem ((e.mem_source_map p).2 ((le_max_left _ _).trans_lt hp.1)) _).trans
          (hc p ((le_max_right _ _).trans_lt hp.1))))
  refine ((memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 h1).resolve_right fun h => h.ne ?_
  have h2 : MeasureTheory.volume U = ⊤ := by
    obtain h | h := mul_self_eq_one_iff.1 e.sign_mul_self
    · exact (congrArg _ (by ext; simp [U, h])).trans (Real.volume_Ioi (a := max 0 R))
    · exact (congrArg _ (by ext; simp [U, h, lt_neg])).trans (Real.volume_Iio (a := -max 0 R))
  rw [Measure.restrict_apply_univ, MetricFrame.volume_cylinder, Measure.prod_prod, h2]
  exact ENNReal.top_mul (isOpen_univ.measure_ne_zero _ univ_nonempty)

end FurtherProofs.InstantonKnot
