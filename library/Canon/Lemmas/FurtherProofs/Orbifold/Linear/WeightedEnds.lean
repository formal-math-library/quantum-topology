/-
The derivatives of a perturbation which consists of weighted terms of the slices of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.WeightedDeriv

/-!
# Weighted terms of the slices on all ends

Let a perturbation over a four-dimensional orbifold with ends consist of terms of the slices, whose
weights are smooth functions of the time and vanish near the boundary of the ends.  Then it is
differentiable everywhere, and its derivative is bounded on each slice by the direction there.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.PreservesDecay`: perturbations with derivatives
  which decay in directions which decay.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasDerivAt_toFun_of_weighted`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.norm_deriv_le_of_weighted`: the derivatives.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.preservesDecay_of_weighted`: they decay.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} {S S' : ∀ k, SliceTerm (N k).bundle} {φ ψ : κ → ℝ → ℝ}
  {R : ℝ}

variable (W P) in
/-- The perturbation `P` is that of the slices far out on the ends, it has derivatives at zero
everywhere, and they decay in directions which decay. -/
structure PreservesDecay : Prop where
  exists_isSliceTermAfter (k : κ) : ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R
  hasDerivAt {b : M → FormSpace} (x : M) : F.IsConnection b →
    HasDerivAt (fun s : ℝ => P.toFun (s • b) x) (P.deriv 0 b x) 0
  exists_norm_deriv_le {b : M → FormSpace} {δ C : ℝ} : F.IsConnection b → 0 < δ →
    (∀ x, ‖b x‖ ≤ C * Real.exp (-δ * W.time x)) →
      ∃ C', ∀ x, ‖P.deriv 0 b x‖ ≤ C' * Real.exp (-δ * W.time x)

omit [J.Boundaryless] in
private theorem norm_deriv_le {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace J Y]
    [MeasurableSpace Y] [BorelSpace Y] {T : MetricFrame J Y 3} {B : QuaternionBundle T}
    (S : SliceTerm B) {A a : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : B.IsConnection A)
    (ha : B.IsConnection a) {c : ℝ} (hc : ∀ y, ‖a y‖ ≤ c) (y : Y) :
    ‖S.deriv A a y‖ ≤ S.bound * c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc y)
  have h2 := (S.enorm_deriv_le y hA ha).trans (S.majorant_le (c := c.toNNReal) (fun y => ?_) y)
  · rw [← ENNReal.coe_mul, enorm_le_coe] at h2
    refine (NNReal.coe_le_coe.2 h2).trans_eq ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hc0, mul_comm]
  · rw [enorm_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]
    exact hc y

variable (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
  (h : ∀ A, F.IsConnection A → ∀ k (p : ℝ × (N k).Slice), 0 < ε k * p.1 →
    P.toFun A ((W.endAt k).map p) = liftForm (φ k p.1 • (S k).toFun ((W.toEnd k).slice A p.1) p.2 +
      ψ k p.1 • (S' k).toFun ((W.toEnd k).slice A p.1) p.2))
  (hA : F.IsConnection A) (ha : F.IsConnection a)
include hφ hψ h hA ha

/-- **The derivative of weighted terms of the slices** on an end. -/
theorem deriv_eq_of_weighted {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    P.deriv A a ((W.endAt k).map p) = liftForm
      (φ k p.1 • (S k).deriv ((W.toEnd k).slice A p.1) ((W.toEnd k).slice a p.1) p.2 +
        ψ k p.1 • (S' k).deriv ((W.toEnd k).slice A p.1) ((W.toEnd k).slice a p.1) p.2) :=
  (W.toEnd k).deriv_eq_add (hφ k) (hψ k) (fun B hB t y ht => h B hB k (t, y) ht) hA ha hp p.2

/-- **Weighted terms of the slices are differentiable** everywhere. -/
theorem hasDerivAt_toFun_of_weighted (hR : 0 < R)
    (h0 : ∀ A, F.IsConnection A → ∀ x, W.time x < R → P.toFun A x = 0) (x : M) :
    HasDerivAt (fun s : ℝ => P.toFun (A + s • a) x) (P.deriv A a x) 0 := by
  have hs (s : ℝ) : F.IsConnection (A + s • a) := hA.add (ha.const_smul s)
  rcases lt_or_ge (W.time x) R with hx | hx
  · have h1 : EqOn (P.deriv A a) 0 {x | W.time x < R} := by
      refine MetricBundle.eqOn_of_ae_eq (F := F.values)
        (isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const)
        (fun x _ => (P.isSmooth_deriv hA ha).isSmoothAt x)
        (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_
      filter_upwards [P.ae_majorant_ne_top_of_isConnection ha] with x hx hx'
      exact (Perturbation.hasDerivAt_toFun hA ha x hx).unique ((hasDerivAt_const _ _)
        |>.congr_of_eventuallyEq (.of_forall fun s => h0 _ (hs s) x hx'))
    rw [h1 hx]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq (.of_forall fun s => h0 _ (hs s) x hx)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_le hx)
    have hp' : 0 < ε k * p.1 := ((W.endAt k).mem_source_map p).1 hp
    have hA' := (W.toEnd k).isConnection_slice hA hp'
    have ha' := (W.toEnd k).isConnection_slice ha hp'
    change HasDerivAt _ (P.deriv A a ((W.endAt k).map p)) 0
    rw [deriv_eq_of_weighted hφ hψ h hA ha hp']
    have h1 := (((S k).hasDerivAt_line hA' ha' p.2).const_smul (φ k p.1)).add
      (((S' k).hasDerivAt_line hA' ha' p.2).const_smul (ψ k p.1))
    refine ((InstantonKnot.headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      h1).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact h _ (hs s) k p hp'

omit ha in
/-- **The derivative of weighted terms of the slices** is bounded by the direction on the slice. -/
theorem norm_deriv_le_of_weighted (ha : F.IsConnection a) {k : κ} {p : ℝ × (N k).Slice}
    (hp : 0 < ε k * p.1) {c : ℝ} (hc : ∀ y, ‖a ((W.endAt k).map (p.1, y))‖ ≤ c) :
    ‖P.deriv A a ((W.endAt k).map p)‖ ≤
      (|φ k p.1| * (S k).bound + |ψ k p.1| * (S' k).bound) * c := by
  have h1 (S : SliceTerm (N k).bundle) : ‖S.deriv ((W.toEnd k).slice A p.1)
      ((W.toEnd k).slice a p.1) p.2‖ ≤ S.bound * c :=
    norm_deriv_le S ((W.toEnd k).isConnection_slice hA hp) ((W.toEnd k).isConnection_slice ha hp)
      (fun y => (InstantonKnot.norm_tailForm_le (a ((W.endAt k).map (p.1, y)))).trans (hc y)) p.2
  have h2 {u v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {b b' s t : ℝ} (hu : ‖u‖ ≤ b * c)
      (hv : ‖v‖ ≤ b' * c) : ‖liftForm (s • u + t • v)‖ ≤ (|s| * b + |t| * b') * c := by
    refine (InstantonKnot.norm_headForm (s • u + t • v)).trans_le ((norm_add_le _ _).trans ?_)
    rw [norm_smul, norm_smul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  rw [deriv_eq_of_weighted hφ hψ h hA ha hp]
  exact h2 (h1 _) (h1 _)

/-- **The derivative of weighted terms of the slices** decays in directions which decay. -/
theorem exists_norm_deriv_le_exp_of_weighted [Finite κ] {B : ℝ}
    (hB : ∀ k t, |φ k t| ≤ B ∧ |ψ k t| ≤ B) {δ C : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ x, ‖a x‖ ≤ C * Real.exp (-δ * W.time x)) :
    ∃ C', ∀ x, ‖P.deriv A a x‖ ≤ C' * Real.exp (-δ * W.time x) := by
  obtain ⟨D, hD⟩ := (W.isEndSystem.isCompact_le 0).exists_bound_of_continuousOn
    (P.isSmooth_deriv hA ha).continuous_norm.continuousOn
  obtain ⟨K, hK⟩ := (finite_range fun k => B * (S k).bound + B * (S' k).bound).bddAbove
  refine ⟨max D (K * C), fun x => ?_⟩
  rcases le_or_gt (W.time x) 0 with hx | hx
  · have h1 : 1 ≤ Real.exp (-δ * W.time x) := Real.one_le_exp (by nlinarith)
    have h2 : ‖P.deriv A a x‖ ≤ D := (norm_norm _).symm.trans_le (hD x hx)
    exact h2.trans ((le_max_left _ _).trans (le_mul_of_one_le_right
      ((norm_nonneg _).trans (h2.trans (le_max_left _ _))) h1))
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have hp' : 0 < ε k * p.1 := ((W.endAt k).mem_source_map p).1 hp
    have h1 (y : (N k).Slice) : ‖a ((W.endAt k).map (p.1, y))‖ ≤
        C * Real.exp (-δ * W.time ((W.endAt k).map p)) := by
      refine (hC _).trans_eq (congrArg (fun t => C * Real.exp (-δ * t)) ?_)
      exact (W.isEndSystem.apply_map k (p.1, y) (((W.endAt k).mem_source_map _).2 hp')).trans
        (W.isEndSystem.apply_map k p hp).symm
    refine (norm_deriv_le_of_weighted hφ hψ h hA ha hp' h1).trans ?_
    have h2 := (norm_nonneg _).trans (h1 p.2)
    have h3 : |φ k p.1| * (S k).bound + |ψ k p.1| * (S' k).bound ≤ K := le_trans
      (add_le_add (mul_le_mul_of_nonneg_right (hB k p.1).1 (S k).bound.coe_nonneg)
        (mul_le_mul_of_nonneg_right (hB k p.1).2 (S' k).bound.coe_nonneg)) (hK ⟨k, rfl⟩)
    refine (mul_le_mul_of_nonneg_right h3 h2).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

omit hφ hψ h hA ha in
/-- **Terms of the slices which are switched on** along the ends preserve decay. -/
theorem preservesDecay_of_weighted [Finite κ] (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
    (h : ∀ A, F.IsConnection A → ∀ k (p : ℝ × (N k).Slice), 0 < ε k * p.1 →
      P.toFun A ((W.endAt k).map p) = liftForm
        (φ k p.1 • (N k).term.toFun ((W.toEnd k).slice A p.1) p.2 +
          ψ k p.1 • (S k).toFun ((W.toEnd k).slice A p.1) p.2))
    {B : ℝ} (hB : ∀ k t, |φ k t| ≤ B ∧ |ψ k t| ≤ B) (hR : 0 < R)
    (h0 : ∀ A, F.IsConnection A → ∀ x, W.time x < R → P.toFun A x = 0) {R' : ℝ}
    (h1 : ∀ k t, R' ≤ ε k * t → φ k t = 1 ∧ ψ k t = 0) : W.PreservesDecay P where
  exists_isSliceTermAfter k := ⟨max 0 R', fun A hA t y ht => by
    have ht' : max 0 R' < ε k * t := ht
    refine (h A hA k (t, y) ((le_max_left _ _).trans_lt ht')).trans (congrArg liftForm ?_)
    obtain ⟨h2, h3⟩ := h1 k t ((le_max_right _ _).trans ht'.le)
    rw [h2, h3, one_smul, zero_smul, add_zero]
    rfl⟩
  hasDerivAt x hb := by
    simpa using hasDerivAt_toFun_of_weighted hφ hψ h isConnection_zero hb hR h0 x
  exists_norm_deriv_le hb hδ hC :=
    exists_norm_deriv_le_exp_of_weighted hφ hψ h isConnection_zero hb hB hδ.le hC

end FurtherProofs.Orbifold.QuaternionBundle.Ends
