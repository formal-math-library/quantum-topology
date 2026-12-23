/-
The degrees of the gauge transformations over a closed three-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.IntegralDifference
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.PerturbedFlow

/-!
# Degrees of gauge transformations

A gauge transformation over a closed three-dimensional orbifold changes the values of the
Chern-Simons function by a constant, and the spectral flow of the extended Hessians from a
connection to its transform is a constant too.  The gauge transformation has a degree if the first
constant is an integer and the second one is four times this integer.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.HasDegree F u m`: the gauge transformation `u` has the
  degree `m`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.HasDegree.mul`: degrees add up.
* `FurtherProofs.Orbifold.QuaternionBundle.hasDegree_zero`: gauge transformations which are joined
  to the identity.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_hasDegree`: quotients by involutions.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.InstantonKnot (inner_pairSymbol isDiracSymbol_pairSymbol pairSymbol)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {A B C : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u v : X → ℍ[ℝ]} {k l m : ℤ}

/-- The gauge transformation `u` has the degree `m`: it changes the values of the Chern-Simons
function by `m`, and the spectral flow of the extended Hessians to a transform is `4 * m`. -/
structure HasDegree (F : QuaternionBundle T) (u : X → ℍ[ℝ]) (m : ℤ) : Prop where
  mem_gaugeGroup : u ∈ F.gaugeGroup
  chernSimonsDifference_eq {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnection A →
    F.chernSimonsDifference A (F.gaugeTransform u A) = m
  isSliceFlow {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
    IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1)
      (F.hessian (hA.gaugeTransform mem_gaugeGroup).1) (4 * m)

/-! ### The spectral flow between connections -/

section Flow

variable (hA : F.IsConnection A) (hB : F.IsConnection B) (hC : F.IsConnection C)
include hA hB

/-- There is a spectral flow between any two connections. -/
private theorem exists_isSliceFlow : ∃ k, IsSliceFlow (F := F.imaginaryPairs) pairSymbol
    (F.hessian hA.1) (F.hessian hB.1) k := by
  obtain ⟨K, hK⟩ := exists_isExtension_hessian hA
  obtain ⟨L, hL⟩ := exists_isExtension_hessian hB
  exact ⟨_, K, L, hK, hL, rfl⟩

include hC in
/-- The spectral flows add up. -/
private theorem isSliceFlow_add
    (h : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1) (F.hessian hB.1) k)
    (h' : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hB.1) (F.hessian hC.1) l) :
    IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1) (F.hessian hC.1) (k + l) :=
  h.add F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol inner_pairSymbol
    (isSymmetric_hessian hA.1) (isSymmetric_hessian hB.1) (isSymmetric_hessian hC.1) h'

/-- The spectral flow to a transform does not depend on the connection. -/
private theorem isSliceFlow_gaugeTransform (hu : u ∈ F.gaugeGroup)
    (h : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1)
      (F.hessian (hA.gaugeTransform hu).1) k) :
    IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hB.1)
      (F.hessian (hB.gaugeTransform hu).1) k := by
  obtain ⟨l, hl⟩ := exists_isSliceFlow hB (hB.gaugeTransform hu)
  rwa [h.eq_of_map F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol inner_pairSymbol
    (isSymmetric_hessian hA.1) (isSymmetric_hessian hB.1)
    (isSymmetric_hessian (hA.gaugeTransform hu).1) (isSymmetric_hessian (hB.gaugeTransform hu).1) hl
    (conjPairs hu) (fun p => (hessian_gaugeTransform hA hu p).symm)
    fun p => (hessian_gaugeTransform hB hu p).symm]

end Flow

/-- The spectral flow from a connection to its transform. -/
private theorem exists_flow (hu : u ∈ F.gaugeGroup) : ∃ k : ℤ, ∀ (A : X → _)
    (hA : F.IsConnection A), IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1)
      (F.hessian (hA.gaugeTransform hu).1) k :=
  let ⟨k, hk⟩ := exists_isSliceFlow isConnection_zero (isConnection_zero.gaugeTransform hu)
  ⟨k, fun _ hA => isSliceFlow_gaugeTransform isConnection_zero hA hu hk⟩

/-- This flow as a number. -/
private def flow (u : F.gaugeGroup) : ℤ := (exists_flow u.2).choose

private theorem isSliceFlow_flow (u : F.gaugeGroup) (hA : F.IsConnection A) :
    IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1)
      (F.hessian (hA.gaugeTransform u.2).1) (flow u) :=
  (exists_flow u.2).choose_spec A hA

private theorem flow_eq (u : F.gaugeGroup) (hA : F.IsConnection A)
    (h : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1)
      (F.hessian (hA.gaugeTransform u.2).1) k) : flow u = k :=
  (isSliceFlow_flow u hA).unique h

private theorem flow_mul (u v : F.gaugeGroup) : flow (u * v) = flow u + flow v := by
  have hA := isConnection_zero (F := F)
  have h1 := isSliceFlow_add hA (hA.gaugeTransform u.2) ((hA.gaugeTransform u.2).gaugeTransform v.2)
    (isSliceFlow_flow u hA) (isSliceFlow_flow v (hA.gaugeTransform u.2))
  refine flow_eq _ hA ?_
  simp only [Submonoid.coe_mul, gaugeTransform_mul u.2 v.2]
  exact h1

/-- A quaternion of norm one which is not `-1` has a square root with this property. -/
private theorem mul_self_normalize {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (h : q ≠ -1) :
    ‖1 + q‖⁻¹ • (1 + q) * ‖1 + q‖⁻¹ • (1 + q) = q ∧ ‖1 + q‖⁻¹ • (1 + q) ≠ -1 := by
  have h0 : ‖1 + q‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => h (eq_neg_of_add_eq_zero_right h0)
  have h1 : q * star (1 + q) = 1 + q := by
    rw [star_add, star_one, mul_add, mul_one, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, hq, one_mul, Quaternion.coe_one, add_comm]
  refine ⟨?_, fun h3 => h0 ?_⟩
  · rw [smul_mul_smul_comm, ← mul_inv, inv_smul_eq_iff₀ (mul_ne_zero h0 h0)]
    nth_rw 1 [← h1]
    rw [mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      Quaternion.mul_coe_eq_smul]
  · have h4 : ‖q‖ = ‖(1 + ‖1 + q‖ : ℝ) • (-1 : ℍ[ℝ])‖ :=
      congrArg norm (by rw [add_smul, one_smul, ← (inv_smul_eq_iff₀ h0).1 h3, neg_add_cancel_left])
    rw [hq, norm_smul, norm_neg, norm_one, mul_one, Real.norm_of_nonneg (by positivity)] at h4
    exact left_eq_add.1 h4

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The normalised sum of a gauge transformation and the identity is a square root of it. -/
private theorem exists_mul_self (u : F.gaugeGroup) (h : ∀ x, u.1 x ≠ -1) :
    ∃ v : F.gaugeGroup, v * v = u ∧ ∀ x, v.1 x ≠ -1 := by
  have h0 (x : X) : 1 + u.1 x ≠ 0 := fun h0 => h x (eq_neg_of_add_eq_zero_right h0)
  have h1 : F.cylinder.IsSmooth fun p => ‖1 + u.1 p.2‖⁻¹ • (1 + u.1 p.2) :=
    MetricBundle.isSmooth_iff.2 fun p =>
      isSmoothAt_normalize ((isSmooth_one.add u.2.1.comp_snd).isSmoothAt p) (h0 p.2)
  exact ⟨⟨_, h1.slice 0, fun x => norm_smul_inv_norm (h0 x)⟩, Subtype.ext (funext fun x =>
    (mul_self_normalize (u.2.2 x) (h x)).1), fun x => (mul_self_normalize (u.2.2 x) (h x)).2⟩

/-- The flow to a transform vanishes if the gauge transformation has no value `-1`. -/
private theorem flow_eq_zero (u : F.gaugeGroup) (h : ∀ x, u.1 x ≠ -1) : flow u = 0 := by
  have h1 (n : ℕ) : ∀ u : F.gaugeGroup, (∀ x, u.1 x ≠ -1) → (2 : ℤ) ^ n ∣ flow u := by
    induction n with
    | zero => exact fun u _ => ⟨flow u, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      intro u hu
      obtain ⟨v, rfl, hv⟩ := exists_mul_self u hu
      rw [flow_mul, ← two_mul, pow_succ']
      exact mul_dvd_mul_left 2 (ih v hv)
  refine Int.eq_zero_of_abs_lt_dvd (h1 (flow u).natAbs u h) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_two_pow_self

/-- Gauge transformations which are close have the same flow. -/
private theorem flow_eq_of_norm_sub_le {u v : F.gaugeGroup} (h : ∀ x, ‖v.1 x - u.1 x‖ ≤ 1) :
    flow v = flow u := by
  have h1 : u * (⟨_, inv_mem_gaugeGroup u.2⟩ * v) = v := Subtype.ext <| funext fun x =>
    mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup u.2 x) (v.1 x)
  rw [← h1, flow_mul, flow_eq_zero (_ * v), add_zero]
  intro x hx
  have h2 : v.1 x = u.1 x * -1 := (inv_mul_eq_iff_eq_mul₀ (ne_zero_of_mem_gaugeGroup u.2 x)).1 hx
  have h3 := h x
  rw [h2, mul_neg_one, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, u.2.2 x] at h3
  norm_num at h3

/-- **One connection suffices.** -/
theorem hasDegree_of_isConnection (hu : u ∈ F.gaugeGroup) (hA : F.IsConnection A)
    (h : F.chernSimonsDifference A (F.gaugeTransform u A) = m)
    (h' : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1)
      (F.hessian (hA.gaugeTransform hu).1) (4 * m)) : F.HasDegree u m := by
  refine ⟨hu, fun hB => ?_, fun hB => isSliceFlow_gaugeTransform hA hB hu h'⟩
  have h1 := chernSimonsDifference_add hB hA (hA.gaugeTransform hu)
  have h2 := chernSimonsDifference_add hB (hB.gaugeTransform hu) (hA.gaugeTransform hu)
  rw [chernSimonsDifference_gaugeTransform hB hA hu] at h2
  linarith

/-- **Degrees add up.** -/
theorem HasDegree.mul (hu : F.HasDegree u m) (hv : F.HasDegree v l) :
    F.HasDegree (u * v) (m + l) := by
  have hA := isConnection_zero (F := F)
  have hA' := hA.gaugeTransform hu.1
  refine hasDegree_of_isConnection (mul_mem hu.1 hv.1) hA ?_ ?_
  · rw [gaugeTransform_mul hu.1 hv.1, ← chernSimonsDifference_add hA hA' (hA'.gaugeTransform hv.1),
      hu.2 hA, hv.2 hA', Int.cast_add]
  · simp only [gaugeTransform_mul hu.1 hv.1, mul_add]
    exact isSliceFlow_add hA hA' (hA'.gaugeTransform hv.1) (hu.3 hA) (hv.3 hA')

/-- **Gauge transformations which are joined to the identity** have the degree zero. -/
theorem hasDegree_zero {w : ℝ × X → ℍ[ℝ]} (hw : w ∈ F.cylinder.gaugeGroup)
    (h0 : ∀ t x, t ≤ 0 → w (t, x) = 1) (h1 : ∀ t x, 1 ≤ t → w (t, x) = u x) :
    F.HasDegree u 0 := by
  let g (t : ℝ) : F.gaugeGroup := ⟨fun x => w (t, x), hw.1.slice t, fun x => hw.2 (t, x)⟩
  have hA := isConnection_zero (F := F)
  have hA' := hA.path.isConnection_pathForm
  obtain rfl : (g 1).1 = u := funext fun x => h1 1 x le_rfl
  refine hasDegree_of_isConnection (g 1).2 hA ?_ ?_
  · rw [← charge_cylinder hA (hA.gaugeTransform (g 1).2) (hA'.gaugeTransform hw) (R := 1)
      (fun t x ht => ?_) fun t x ht => gaugeTransform_eq_liftForm (g 1).2.1 ?_ rfl, charge,
      integral_eq_zero_of_ae (ae_of_all _ fun p => ?_), mul_zero, Int.cast_zero]
    · exact (chargeDensity_gaugeTransform (hA'.1.isDiffAt p) (hw.1.isSmoothAt p)
        (ne_zero_of_mem_gaugeGroup hw p)).trans
          (hA.exists_energyDensity_pathForm_le.choose_spec.2 p).1
    · refine (gaugeTransform_eq_liftForm (u := 1) isSmooth_one ?_ rfl).trans
        (by rw [gaugeTransform_one])
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds ht] with q hq
        using h0 q.1 q.2 (lt_trans hq neg_one_lt_zero).le
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with q hq
        using h1 q.1 q.2 (le_of_lt hq)
  · have h2 : IsLocallyConstant fun t => flow (g t) := (IsLocallyConstant.iff_eventually_eq _).2
      fun t => (hw.1.eventually_norm_sub_le t one_pos).mono fun s hs => flow_eq_of_norm_sub_le hs
    have h3 : flow (g 1) = 0 := (h2.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 1)
      (mem_univ 0)).trans (flow_eq_zero _ fun x hx => ?_)
    · rw [mul_zero, ← h3]
      exact isSliceFlow_flow (g 1) hA
    · exact absurd (congrArg (·.re) ((h0 0 x le_rfl).symm.trans hx)) (by norm_num)

/-- **Quotients by involutions**: all gauge transformations have degrees. -/
theorem exists_hasDegree [IsInvolutive I X] (hu : u ∈ F.gaugeGroup) : ∃ m, F.HasDegree u m := by
  have hA := isConnection_zero (F := F)
  obtain ⟨k, hk⟩ := exists_isSliceFlow hA (hA.gaugeTransform hu)
  obtain ⟨m, hm⟩ := exists_int_chernSimonsDifference IsInvolutive.isLocallyDouble hA hu
  have h1 := hk.eq_four_mul hA hu
  rw [hm] at h1
  obtain rfl : k = 4 * m := by exact_mod_cast h1
  exact ⟨m, hasDegree_of_isConnection hu hA hm hk⟩

/-- **The degree of a square** gives the flow and the difference for the transformation itself. -/
theorem HasDegree.of_mul_self (h : F.HasDegree (u * u) m) (hu : u ∈ F.gaugeGroup)
    (hA : F.IsConnection A) : 2 * F.chernSimonsDifference A (F.gaugeTransform u A) = m ∧
      IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian hA.1)
        (F.hessian (hA.gaugeTransform hu).1) (2 * m) := by
  have hA' := hA.gaugeTransform hu
  constructor
  · rw [← h.2 hA, gaugeTransform_mul hu hu, ← chernSimonsDifference_add hA hA'
      (hA'.gaugeTransform hu), chernSimonsDifference_gaugeTransform hA hA' hu, two_mul]
  · have h1 := flow_eq ⟨u * u, h.1⟩ hA (h.3 hA)
    have h2 : flow ⟨u * u, h.1⟩ = _ := flow_mul ⟨u, hu⟩ ⟨u, hu⟩
    have h3 := isSliceFlow_flow ⟨u, hu⟩ hA
    rwa [show flow ⟨u, hu⟩ = 2 * m by lia] at h3

end FurtherProofs.Orbifold.QuaternionBundle
