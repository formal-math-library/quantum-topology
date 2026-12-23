/-
Flat connections for which two independent sections of a bundle are parallel.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.Quaternion.FourRotation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm

/-!
# Parallel frames

Over an open part of an orbifold let a bundle of quaternion algebras have two imaginary sections
which are independent everywhere.  They give two orthonormal sections `u` and `v`, and these are
parallel for the mean of the transforms of the reference connection by `1`, `u`, `v` and `u v`.  So
this connection is flat.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConnection_of_linearIndependent`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter
open FarTopology.InstantonClosed (eq_inner_smul_of_commute)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

/-- The mean of the transforms by the elements `1`, `u`, `v` and `u v` of a group of half turns does
not change the derivatives of `u` and `v`. -/
private theorem add_lie_eq_zero {u v p q : ℍ[ℝ]} (hu : u * u = -1) (hv : v * v = -1)
    (huv : v * u = -(u * v)) (hp : p * u = -(u * p)) (hq : q * v = -(v * q))
    (hpq : q * u = -(p * v + u * q + v * p)) :
    let b := (1 / 4 : ℝ) • (u⁻¹ * p + v⁻¹ * q + (u * v)⁻¹ * (p * v + u * q))
    p + ⁅b, u⁆ = 0 ∧ q + ⁅b, v⁆ = 0 := by
  have hu' (x : ℍ[ℝ]) : u * (u * x) = -x := by rw [← mul_assoc, hu, neg_one_mul]
  have hv' (x : ℍ[ℝ]) : v * (v * x) = -x := by rw [← mul_assoc, hv, neg_one_mul]
  have huv' (x : ℍ[ℝ]) : v * (u * x) = -(u * (v * x)) := by
    rw [← mul_assoc, huv, neg_mul, mul_assoc]
  have hp' (x : ℍ[ℝ]) : p * (u * x) = -(u * (p * x)) := by rw [← mul_assoc, hp, neg_mul, mul_assoc]
  have hq' (x : ℍ[ℝ]) : q * (v * x) = -(v * (q * x)) := by rw [← mul_assoc, hq, neg_mul, mul_assoc]
  have hi {w : ℍ[ℝ]} (hw : w * w = -1) : w⁻¹ = -w :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, hw, neg_neg])
  rw [mul_inv_rev, hi hu, hi hv]
  constructor
  · simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_add, add_mul, mul_assoc,
      mul_neg, neg_mul, huv, hp, hpq, hu', hv', huv', hp', neg_neg, neg_add_rev]
    module
  · simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_add, add_mul, mul_assoc,
      mul_neg, neg_mul, hv, huv, hq, hu', hv', huv', mul_one, neg_neg]
    module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T} {C O : Set X}
  {f g : X → ℍ[ℝ]}

/-- A section without zeros divided by its norm. -/
private theorem inv_norm_smul {x : X} (hf : F.IsSmoothAt f x) (h : (f x).re = 0) (h0 : f x ≠ 0) :
    F.IsSmoothAt (fun y => ‖f y‖⁻¹ • f y) x ∧ (‖f x‖⁻¹ • f x).re = 0 ∧ ‖‖f x‖⁻¹ • f x‖ = 1 :=
  ⟨(InstantonKnot.MetricBundle.IsSmoothAt.inv_norm_smul (F := F.onCover.toMetricBundle)
    (u := f ∘ proj) hf (by rwa [Function.comp_apply, proj_lift])).2, by simp [h],
      norm_smul_inv_norm (𝕜 := ℝ) h0⟩

/-- Two independent imaginary sections give two orthonormal ones. -/
private theorem exists_orthonormal (hf : ∀ x ∈ O, F.IsSmoothAt f x ∧ (f x).re = 0)
    (hg : ∀ x ∈ O, F.IsSmoothAt g x ∧ (g x).re = 0)
    (h : ∀ x ∈ O, LinearIndependent ℝ ![f x, g x]) : ∃ u v : X → ℍ[ℝ], ∀ x ∈ O,
      (F.IsSmoothAt u x ∧ (u x).re = 0 ∧ ‖u x‖ = 1) ∧
        (F.IsSmoothAt v x ∧ (v x).re = 0 ∧ ‖v x‖ = 1) ∧ v x * u x = -(u x * v x) := by
  set u : X → ℍ[ℝ] := fun x => ‖f x‖⁻¹ • f x
  set w : X → ℍ[ℝ] := fun x => u x * g x + (-1 : ℝ) • (g x * u x)
  refine ⟨u, fun x => ‖w x‖⁻¹ • w x, fun x hx => ?_⟩
  have h0 : f x ≠ 0 := (h x hx).ne_zero 0
  have hu := inv_norm_smul (hf x hx).1 (hf x hx).2 h0
  have hu2 : u x * u x = -1 := Quaternion.mul_self_eq_neg_one hu.2.1 hu.2.2
  have hw : w x * u x = -(u x * w x) := by
    simp only [w, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hu2]
    rw [← mul_assoc (u x) (u x), hu2]
    simp
  refine ⟨hu, inv_norm_smul ((isSmoothAt_mul hu.1 (hg x hx).1).add (.smul contMDiffAt_const
    (isSmoothAt_mul (hg x hx).1 hu.1))) ?_ fun h1 => ?_, ?_⟩
  · simp only [w, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_mul]
    ring
  · have h2 : g x * u x = u x * g x := by
      have h3 : u x * g x + (-1 : ℝ) • (g x * u x) = 0 := h1
      rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h3
      exact h3.symm
    have h3 : (⟪g x, u x⟫ * ‖f x‖⁻¹) • f x + (-1 : ℝ) • g x = 0 := by
      rw [mul_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
      exact (eq_inner_smul_of_commute (hg x hx).2 hu.2.1 hu.2.2 h2).symm
    exact neg_ne_zero.2 one_ne_zero (LinearIndependent.pair_iff.1 (h x hx) _ _ h3).2
  · rw [smul_mul_assoc, hw, mul_smul_comm, smul_neg]

/-- **Two independent imaginary sections** are parallel, up to an orthonormalisation, for a flat
connection. -/
theorem exists_isConnection_of_linearIndependent [I.Boundaryless] [T2Space X] (hO : IsOpen O)
    (hC : IsClosed C) (hCO : C ⊆ O) (hf : ∀ x ∈ O, F.IsSmoothAt f x ∧ (f x).re = 0)
    (hg : ∀ x ∈ O, F.IsSmoothAt g x ∧ (g x).re = 0)
    (h : ∀ x ∈ O, LinearIndependent ℝ ![f x, g x]) :
    ∃ (a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (u : X → ℍ[ℝ]), F.IsConnection a ∧ ∀ᶠ x in 𝓝ˢ C,
      (F.IsSmoothAt u x ∧ (u x).re = 0 ∧ u x ≠ 0 ∧ F.covForm a u x = 0) ∧
        ∀ i j, F.curvature a i j x = 0 := by
  obtain ⟨u, v, huv⟩ := exists_orthonormal hf hg h
  -- the mean of four connections
  set b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun x => (1 / 4 : ℝ) •
    (F.gaugeTransform u 0 x + F.gaugeTransform v 0 x + F.gaugeTransform (u * v) 0 x)
  have hb {x : X} (hx : x ∈ O) : F.forms.IsSmoothAt b x ∧ ∀ i, (b x i).re = 0 := by
    have hO' := hO.mem_nhds hx
    have h1 := isConnection_zero.isSmoothAt_gaugeTransform (F := F) (x := x) (u := u)
      (by filter_upwards [hO'] with y hy using ⟨(huv y hy).1.1, (huv y hy).1.2.2⟩)
    have h2 := isConnection_zero.isSmoothAt_gaugeTransform (F := F) (x := x) (u := v)
      (by filter_upwards [hO'] with y hy using ⟨(huv y hy).2.1.1, (huv y hy).2.1.2.2⟩)
    have h3 := isConnection_zero.isSmoothAt_gaugeTransform (F := F) (x := x) (u := u * v)
      (by filter_upwards [hO'] with y hy using ⟨isSmoothAt_mul (huv y hy).1.1 (huv y hy).2.1.1,
        by simp [(huv y hy).1.2.2, (huv y hy).2.1.2.2]⟩)
    exact ⟨.smul contMDiffAt_const ((h1.1.add h2.1).add h3.1), fun i => by
      simp [b, h1.2, h2.2, h3.2]⟩
  have hpar {x : X} (hx : x ∈ O) : F.covForm b u x = 0 ∧ F.covForm b v x = 0 := by
    obtain ⟨hu, hv, huv'⟩ := huv x hx
    have hO' := hO.mem_nhds hx
    have h1 {w : X → ℍ[ℝ]} (hw : F.IsDiffAt w x) (h2 : ∀ᶠ y in 𝓝 x, (w y).re = 0 ∧ ‖w y‖ = 1)
        (i : Fin n) : F.deriv i w x * w x = -(w x * F.deriv i w x) := by
      rw [← add_eq_zero_iff_eq_neg, ← deriv_mul hw hw, MetricBundle.deriv_congr_of_eventuallyEq
        (g := fun _ => -1) (h2.mono fun y hy => Quaternion.mul_self_eq_neg_one hy.1 hy.2),
        MetricBundle.deriv_neg (isSmooth_one.isDiffAt x), deriv_one, neg_zero]
    have h2 (i : Fin n) : F.deriv i u x + ⁅b x i, u x⁆ = 0 ∧ F.deriv i v x + ⁅b x i, v x⁆ = 0 := by
      have h3 : F.deriv i (fun y => v y * u y) x = -F.deriv i (fun y => u y * v y) x := by
        rw [← MetricBundle.deriv_neg (isDiffAt_mul hu.1.isDiffAt hv.1.isDiffAt)]
        exact MetricBundle.deriv_congr_of_eventuallyEq
          (eventually_of_mem hO' fun y hy => (huv y hy).2.2) i
      have h4 : F.deriv i (u * v) x = F.deriv i u x * v x + u x * F.deriv i v x :=
        deriv_mul hu.1.isDiffAt hv.1.isDiffAt
      rw [deriv_mul hv.1.isDiffAt hu.1.isDiffAt, deriv_mul hu.1.isDiffAt hv.1.isDiffAt] at h3
      have h5 := add_lie_eq_zero (Quaternion.mul_self_eq_neg_one hu.2.1 hu.2.2)
        (Quaternion.mul_self_eq_neg_one hv.2.1 hv.2.2) huv'
        (h1 hu.1.isDiffAt (eventually_of_mem hO' fun y hy => (huv y hy).1.2) i)
        (h1 hv.1.isDiffAt (eventually_of_mem hO' fun y hy => (huv y hy).2.1.2) i)
        (by rw [eq_sub_of_add_eq h3]; abel)
      simpa [b, gaugeTransform_apply, h4] using h5
    exact ⟨PiLp.ext fun i => (h2 i).1, PiLp.ext fun i => (h2 i).2⟩
  -- a cutoff
  obtain ⟨χ, hχ, hχ0, hχ1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hO.isClosed_compl hC
    (disjoint_compl_left_iff_subset.2 hCO)
  have ha : F.IsConnection fun x => χ x • b x := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩
    · by_cases hx : x ∈ O
      · exact (hb hx).1.smul (hχ.isSmoothFunctionAt x)
      · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq
          ((eventually_nhdsSet_iff_forall.1 hχ0 x hx).mono fun y hy => ?_)
        simp [hy]
    · by_cases hx : x ∈ O
      · simp [(hb hx).2 i]
      · simp [hχ0.self_of_nhdsSet x hx]
  refine ⟨_, u, ha, ?_⟩
  have h1 {w : X → ℍ[ℝ]} {y : X} (hy : χ y = 1) (hw : F.covForm b w y = 0) :
      F.covForm (fun x => χ x • b x) w y = 0 := by
    rw [← hw]
    exact PiLp.ext fun i => by simp [covForm_apply, hy]
  filter_upwards [hχ1.eventually_nhdsSet, hO.mem_nhdsSet.2 hCO] with x hx hxO
  obtain ⟨hu, hv, huv'⟩ := huv x hxO
  have hu0 : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu.2.2])
  refine ⟨⟨hu.1, hu.2.1, hu0, h1 hx.self_of_nhds (hpar hxO).1⟩, fun i j => ?_⟩
  -- the curvature commutes with the parallel sections
  have h2 {w : X → ℍ[ℝ]} (hw : F.IsSmoothAt w x) (hw' : ∀ y ∈ O, F.covForm b w y = 0) :
      F.curvature (fun x => χ x • b x) i j x * w x =
        w x * F.curvature (fun x => χ x • b x) i j x := by
    have h3 : F.covForm (fun x => χ x • b x) w =ᶠ[𝓝 x] 0 := by
      filter_upwards [hx, hO.mem_nhds hxO] with y hy hyO using h1 hy (hw' y hyO)
    have h4 := covExtDeriv_covForm (ha.1.isDiffAt x) hw i j
    have h5 := notMem_tsupport_iff_eventuallyEq.2 h3
    rw [covExtDeriv, MetricBundle.extDeriv, MetricBundle.deriv_eq_zero_of_notMem_tsupport i h5,
      MetricBundle.deriv_eq_zero_of_notMem_tsupport j h5, h3.self_of_nhds] at h4
    exact sub_eq_zero.1 (h4.symm.trans (by simp [Ring.lie_def]))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, F.curvature (fun x => χ x • b x) i j x = c • u x :=
    ⟨_, eq_inner_smul_of_commute (re_curvature ha.2 (ha.1.isDiffAt x) i j) hu.2.1 hu.2.2
      (h2 hu.1 fun y hy => (hpar hy).1)⟩
  have h3 := h2 hv.1 fun y hy => (hpar hy).2
  rw [hc, smul_mul_assoc, mul_smul_comm, huv', smul_neg, eq_neg_iff_add_eq_zero, ← two_smul ℝ,
    smul_smul, smul_eq_zero, mul_eq_zero, or_iff_right two_ne_zero] at h3
  rw [hc, h3.resolve_right (mul_ne_zero hu0 (norm_ne_zero_iff.1 (by simp [hv.2.2]))), zero_smul]

end FurtherProofs.Orbifold.QuaternionBundle
