/-
Solutions on a cylinder, replaced by a constant connection from some time on.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndlessGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceMean
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Interpolation
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.QuietCut

/-!
# Cutting solutions on a cylinder

Near some time let a solution of the equation of anti-self-duality with a slice term be slow and
close to a constant critical connection, in some gauge.  Then it is replaced by such a connection
from this time on.  The result solves the equation up to a small error.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsCritical.isSolutionOn`: constant solutions.
* `FurtherProofs.Orbifold.SliceTerm.IsSolutionOn.exists_cut`: the replacement.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

open InstantonKnot (contDiff_stopTime norm_tailForm_le pathVelocity stopTime stopTime_of_ge
  stopTime_of_le timeSlice)
open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : ℝ × N → FormSpace} {w : ℝ × N → ℍ[ℝ]} {σ c m : ℝ}

omit [T2Space N] [I.Boundaryless] in
/-- Slice terms between two connections which are close to each other. -/
private theorem norm_toFun_lineMap_sub_le {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {r : ℝ}
    (ha : F.IsConnection a) (hb : F.IsConnection b) (hm : ∀ y, ‖b y - a y‖ ≤ m) (hr : r ∈ Icc 0 1)
    (y : N) : ‖S.toFun (a + r • (b - a)) y - AffineMap.lineMap (S.toFun a y) (S.toFun b y) r‖ ≤
      2 * S.bound * m := by
  lift m to ℝ≥0 using (norm_nonneg _).trans (hm y)
  have key (s : ℝ) (hs : |s| ≤ 1) {a' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (ha' : F.IsConnection a') : ‖S.toFun (a' + s • (b - a)) y - S.toFun a' y‖ ≤
        S.bound * m := by
    have h1 := (enorm_toFun_add_sub_le (S := S) ha' ((hb.sub ha).const_smul s) y).trans
      (S.majorant_le (c := m) (fun z => ?_) y)
    · rw [← ENNReal.coe_mul, enorm_le_coe, mul_comm] at h1
      exact h1
    · rw [enorm_le_coe]
      exact (norm_smul_le s ((b - a) z)).trans ((mul_le_of_le_one_left (norm_nonneg _) hs).trans
        (hm z))
  have h1 := key r (abs_le.2 ⟨by linarith [hr.1], hr.2⟩) ha
  have h2 := key (r - 1) (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) hb
  rw [show b + (r - 1) • (b - a) = a + r • (b - a) by module] at h2
  have h3 : S.toFun (a + r • (b - a)) y - AffineMap.lineMap (S.toFun a y) (S.toFun b y) r =
      (1 - r) • (S.toFun (a + r • (b - a)) y - S.toFun a y) +
        r • (S.toFun (a + r • (b - a)) y - S.toFun b y) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
  nlinarith [hr.1, hr.2, norm_nonneg (S.toFun (a + r • (b - a)) y - S.toFun a y),
    norm_nonneg (S.toFun (a + r • (b - a)) y - S.toFun b y)]

omit [T2Space N] in
/-- The equation between two solutions which are close to each other. -/
private theorem norm_equation_lineMap_le {B : ℝ × N → FormSpace} {φ : ℝ × N → ℝ} {s : Set ℝ} {t : ℝ}
    {y : N} (hA : S.IsSolutionOn s A) (hB : S.IsSolutionOn s B) (ht : t ∈ s)
    (hφ : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) φ) (hφ01 : φ (t, y) ∈ Icc 0 1)
    (hφt : ∀ z, φ (t, z) = φ (t, y)) (hD : ∀ i, |T.cylinder.frameDeriv i φ (t, y)| ≤ 4)
    (hBA : ∀ z, ‖B (t, z) - A (t, z)‖ ≤ m) (hm : m ≤ 1) (i : Fin 3) :
    ‖F.cylinder.selfDualCurvature (fun p => AffineMap.lineMap (A p) (B p) (φ p)) i (t, y) +
        S.toFun (timeSlice (fun p => AffineMap.lineMap (A p) (B p) (φ p)) t) y i‖ ≤
      (20 + 2 * S.bound) * m := by
  have h1 := norm_selfDualCurvature_lineMap_sub_le (hA.isConnection.1.isDiffAt (t, y))
    (hB.isConnection.1.isDiffAt (t, y)) (hφ.isDiffFunctionAt _) hφ01 hD (hBA y) i
  have h0 (z : N) : ‖timeSlice B t z - timeSlice A t z‖ ≤ m := by
    have h := (norm_tailForm_le (B (t, z) - A (t, z))).trans (hBA z)
    rwa [map_sub] at h
  have h2 := norm_toFun_lineMap_sub_le (S := S)
    (hA.isConnection.isConnectionPath_timeSlice.isConnection t)
    (hB.isConnection.isConnectionPath_timeSlice.isConnection t) h0 hφ01 y
  have h3 : timeSlice A t + φ (t, y) • (timeSlice B t - timeSlice A t) =
      timeSlice (fun p => AffineMap.lineMap (A p) (B p) (φ p)) t := by
    refine funext fun z => PiLp.ext fun i => ?_
    show _ = AffineMap.lineMap (A (t, z)) (B (t, z)) (φ (t, z)) i.succ
    simp [AffineMap.lineMap_apply_module', timeSlice, add_comm, hφt z]
  rw [h3] at h2
  generalize timeSlice (fun p => AffineMap.lineMap (A p) (B p) (φ p)) t = C at h2 ⊢
  generalize F.cylinder.selfDualCurvature
    (fun p => AffineMap.lineMap (A p) (B p) (φ p)) i (t, y) = K at h1 ⊢
  have h4 := (PiLp.norm_apply_le _ i).trans h2
  have h5 := hA.selfDualCurvature_add t ht y i
  have h6 := hB.selfDualCurvature_add t ht y i
  have h7 : K + S.toFun C y i = (K - AffineMap.lineMap (F.cylinder.selfDualCurvature A i (t, y))
      (F.cylinder.selfDualCurvature B i (t, y)) (φ (t, y))) + (S.toFun C y - AffineMap.lineMap
        (S.toFun (timeSlice A t) y) (S.toFun (timeSlice B t) y) (φ (t, y))) i := by
    rw [eq_neg_of_add_eq_zero_left h5, eq_neg_of_add_eq_zero_left h6]
    simp only [AffineMap.lineMap_apply_module, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    module
  have h8 : 4 * (4 + m) * ‖B (t, y) - A (t, y)‖ ≤ 20 * m := by
    nlinarith [hBA y, norm_nonneg (B (t, y) - A (t, y))]
  have h9 := norm_add_le (K - AffineMap.lineMap (F.cylinder.selfDualCurvature A i (t, y))
      (F.cylinder.selfDualCurvature B i (t, y)) (φ (t, y))) ((S.toFun C y - AffineMap.lineMap
        (S.toFun (timeSlice A t) y) (S.toFun (timeSlice B t) y) (φ (t, y))) i)
  rw [← h7] at h9
  linarith

omit [T2Space N] in
/-- **Critical connections are constant solutions.** -/
theorem IsCritical.isSolutionOn (hX : S.IsCritical X) :
    S.IsSolutionOn univ fun p => liftForm (X p.2) := by
  have hc : F.cylinder.IsConnection fun p => liftForm (X p.2) := hX.1.path.isConnection_pathForm
  refine ⟨hc, fun t _ y i => ?_⟩
  have h1 : F.cylinder.curvature (fun p => liftForm (X p.2)) 0 i.succ (t, y) = 0 :=
    (hX.1.path.curvature_pathForm_zero (t, y) i).trans (by simp [pathVelocity])
  rw [selfDualCurvature, PropertyP.selfDual, h1, zero_add,
    curvature_cylinder_succ (hc.1.isDiffAt _)]
  exact hX.2 i y

/-- **Cutting at a calm place of a cylinder.**  A solution which is slow and close to a constant
solution at the times between `c` and `c + 1` is replaced by such a solution from there on. -/
theorem IsSolutionOn.exists_cut (hA : S.IsSolutionOn {t | σ * t ∈ Icc c (c + 1)} A)
    (hσ : σ * σ = 1) (hX : S.IsCritical X) (hw : w ∈ F.cylinder.gaugeGroup) (hm : m ≤ 1)
    (h : ∀ t ∈ Icc c (c + 1), ∀ y, ‖S.gradient (timeSlice A (σ * t)) y‖ ≤ m ∧
      ‖F.cylinder.gaugeTransform w A (σ * t, y) - liftForm (X y)‖ ≤ m) :
    ∃ A' X' u, F.cylinder.IsConnection A' ∧ S.IsCritical X' ∧ F.IsGaugeEquivalent X X' ∧
      u ∈ F.cylinder.gaugeGroup ∧ (∀ p, σ * p.1 ≤ c → A' p = A p ∧
        ‖F.cylinder.gaugeTransform u A' p - liftForm (X' p.2)‖ =
          ‖F.cylinder.gaugeTransform w A p - liftForm (X p.2)‖) ∧
      (∀ p, c + 1 ≤ σ * p.1 → A' p = liftForm (X' p.2) ∧
        F.cylinder.gaugeTransform u A' p = liftForm (X' p.2)) ∧
      ∀ t ∈ Icc c (c + 1), ∀ y,
        ‖F.cylinder.gaugeTransform u A' (σ * t, y) - liftForm (X' y)‖ ≤ m ∧ ∀ i,
          ‖F.cylinder.selfDualCurvature A' i (σ * t, y) + S.toFun (timeSlice A' (σ * t)) y i‖ ≤
            (20 + 2 * S.bound) * m ∧ ‖F.cylinder.curvature A' 0 i.succ (σ * t, y)‖ ≤ 11 * m := by
  have hσσ (t : ℝ) : σ * (σ * t) = t := by rw [← mul_assoc, hσ, one_mul]
  have hcont : Continuous fun p : ℝ × N => σ * p.1 := by fun_prop
  -- the gauge transformation, stopped in time
  set w₁ : ℝ × N → ℍ[ℝ] := fun p => w (σ * stopTime (c + 3 / 4) (1 / 8) (σ * p.1), p.2)
  have hw₁ : w₁ ∈ F.cylinder.gaugeGroup := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun p => ?_, fun p => hw.2 _⟩
    exact (hw.1.isSmoothAt _).comp_time (F := F.toMetricBundle)
      (contDiff_const.mul ((contDiff_stopTime _ _).comp (contDiff_const.mul contDiff_id)))
  set v : N → ℍ[ℝ] := fun y => (w (σ * (c + 3 / 4), y))⁻¹
  have hv : v ∈ F.gaugeGroup := inv_mem_gaugeGroup (slice_mem_gaugeGroup hw _)
  set u : ℝ × N → ℍ[ℝ] := w₁ * fun p => v p.2
  have hu : u ∈ F.cylinder.gaugeGroup := mul_mem hw₁ (static_mem_gaugeGroup hv)
  have huw {p : ℝ × N} (hp : σ * p.1 < c + 3 / 4) : u =ᶠ[𝓝 p] w * fun q => v q.2 := by
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hp] with q hq
    show w (σ * stopTime _ _ (σ * q.1), q.2) * _ = w q * _
    rw [stopTime_of_le (by norm_num) (le_of_lt hq), hσσ]
  have hu1 {p : ℝ × N} (hp : c + 7 / 8 < σ * p.1) : u =ᶠ[𝓝 p] 1 := by
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hp] with q hq
    show w (σ * stopTime _ _ (σ * q.1), q.2) * (w _)⁻¹ = 1
    rw [stopTime_of_ge (by norm_num) (by linarith [show c + 7 / 8 < σ * q.1 from hq]),
      mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hw _)]
  -- the constant solution, transformed back
  set X' := F.gaugeTransform v X
  have hX' : S.IsCritical X' := hX.gaugeTransform hv
  have hc' : F.cylinder.IsConnection fun p => liftForm (X' p.2) := hX'.isSolutionOn.isConnection
  have hui := inv_mem_gaugeGroup hu
  set B := F.cylinder.gaugeTransform (fun p => (u p)⁻¹) fun p => liftForm (X' p.2)
  have hB : S.IsSolutionOn univ B := hX'.isSolutionOn.gaugeTransform hui
  have huB : F.cylinder.gaugeTransform u B = fun p => liftForm (X' p.2) := by
    rw [← gaugeTransform_mul (F := F.cylinder) hui hu, show (fun p => (u p)⁻¹) * u = 1 from
      funext fun p => inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup (F := F.cylinder) hu p),
      gaugeTransform_one]
  have hB0 (p : ℝ × N) (i : Fin 3) : F.cylinder.curvature B 0 i.succ p = 0 := by
    rw [← norm_eq_zero, norm_curvature_gaugeTransform (hc'.1.isDiffAt p) (hui.1.isSmoothAt p)
      (ne_zero_of_mem_gaugeGroup hui p), norm_eq_zero]
    exact (hX'.1.path.curvature_pathForm_zero p i).trans (by simp [pathVelocity])
  have hpt {A B : ℝ × N → FormSpace} {p : ℝ × N} (h : A p = B p) :
      F.cylinder.gaugeTransform u A p = F.cylinder.gaugeTransform u B p :=
    PiLp.ext fun i => by rw [gaugeTransform_apply, gaugeTransform_apply, h]
  have huA {p : ℝ × N} (hp : σ * p.1 < c + 3 / 4) :
      ‖F.cylinder.gaugeTransform u A p - liftForm (X' p.2)‖ =
        ‖F.cylinder.gaugeTransform w A p - liftForm (X p.2)‖ := by
    rw [gaugeTransform_congr (huw hp), gaugeTransform_mul hw (static_mem_gaugeGroup hv)]
    exact norm_gaugeTransform_static_sub hv _ X p.1 p.2
  have hAB {p : ℝ × N} (hp : σ * p.1 < c + 3 / 4) :
      ‖B p - A p‖ = ‖F.cylinder.gaugeTransform w A p - liftForm (X p.2)‖ := by
    rw [← huA hp, ← norm_gaugeTransform_sub_gaugeTransform (F := F.cylinder) (hu.2 p), huB,
      norm_sub_rev]
  -- the cut-off
  set φ : ℝ × N → ℝ := fun p => Real.smoothTransition (2 * (σ * p.1 - c))
  have hφ : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) φ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_const.mul
      contDiff_id).sub contDiff_const))).contMDiff.comp contMDiff_fst
  have hφ01 (p : ℝ × N) : φ p ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφ0 {p : ℝ × N} (hp : σ * p.1 ≤ c) : φ p = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ1 {p : ℝ × N} (hp : c + 1 / 2 ≤ σ * p.1) : φ p = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hD (p : ℝ × N) (i : Fin 4) : |T.cylinder.frameDeriv i φ p| ≤ 4 := by
    have h0 : |σ| = 1 := by
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
    have h1 := HasDerivAt.comp p.1
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      ((((hasDerivAt_id p.1).const_mul σ).sub_const c).const_mul 2)
    refine T.abs_frameDeriv_comp_fst_le h1 ?_ i
    rw [abs_mul, abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg, abs_mul, abs_mul, h0]
    norm_num
    linarith [Real.deriv_smoothTransition_le_two (2 * (σ * p.1 - c))]
  set A' : ℝ × N → FormSpace := fun p => AffineMap.lineMap (A p) (B p) (φ p)
  have hA' : F.cylinder.IsConnection A' := hA.isConnection.lineMap hB.isConnection hφ
  have hA'0 {p : ℝ × N} (hp : σ * p.1 ≤ c) : A' p = A p := by simp [A', hφ0 hp]
  have hA'1 {p : ℝ × N} (hp : c + 1 / 2 ≤ σ * p.1) : A' p = B p := by simp [A', hφ1 hp]
  refine ⟨A', X', u, hA', hX', ⟨v, hv, rfl⟩, hu, fun p hp => ⟨hA'0 hp, ?_⟩, fun p hp => ?_,
    fun t ht y => ?_⟩
  · rw [hpt (hA'0 hp), huA (by linarith)]
  · have h1 : F.cylinder.gaugeTransform u A' p = liftForm (X' p.2) := by
      rw [hpt (hA'1 (by linarith)), huB]
    refine ⟨?_, h1⟩
    rwa [gaugeTransform_congr (hu1 (by linarith)), gaugeTransform_one] at h1
  have hp : σ * ((σ * t, y) : ℝ × N).1 = t := hσσ t
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (h t ht y).1
  have hts : σ * t ∈ {t | σ * t ∈ Icc c (c + 1)} := by rwa [mem_ofPred_eq, hσσ]
  rcases le_or_gt t (c + 1 / 2) with ht' | ht'
  · have hBA (z : N) : ‖B (σ * t, z) - A (σ * t, z)‖ ≤ m :=
      (hAB (p := (σ * t, z)) (by linarith [hσσ t])).trans_le (h t ht z).2
    have hφ01' := hφ01 (σ * t, y)
    have hdA := hA.isConnection.1.isDiffAt (σ * t, y)
    have hdB := hB.isConnection.1.isDiffAt (σ * t, y)
    have hdφ := hφ.isDiffFunctionAt (σ * t, y)
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · have h1 : A' (σ * t, y) - B (σ * t, y) =
          (1 - φ (σ * t, y)) • (A (σ * t, y) - B (σ * t, y)) := by
        simp only [A', AffineMap.lineMap_apply_module]
        module
      rw [← congrFun huB (σ * t, y), norm_gaugeTransform_sub_gaugeTransform (hu.2 _), h1,
        norm_smul, Real.norm_of_nonneg (by linarith [hφ01'.2]), norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hφ01'.1])).trans (hBA y)
    · exact norm_equation_lineMap_le hA (hB.mono (subset_univ _)) hts hφ hφ01' (fun _ => rfl) (hD _)
        hBA hm i
    · have h1 := norm_curvature_lineMap_sub_le hdA hdB hdφ hφ01' (hD _) (hBA y) 0 i.succ
      have h2 : ‖F.cylinder.curvature A 0 i.succ (σ * t, y)‖ ≤ m := by
        rw [hA.curvature_eq hts, norm_neg]
        exact (PiLp.norm_apply_le _ i).trans (h t ht y).1
      rw [hB0, AffineMap.lineMap_apply_module, smul_zero, add_zero] at h1
      refine (norm_le_norm_sub_add _ _).trans ((add_le_add h1 ((norm_smul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ?_))).trans ?_)
      · rw [Real.norm_of_nonneg (by linarith [hφ01'.2])]
        linarith [hφ01'.1]
      · nlinarith [hBA y, norm_nonneg (B (σ * t, y) - A (σ * t, y))]
  · have hev : A' =ᶠ[𝓝 (σ * t, y)] B := by
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
        (show c + 1 / 2 < σ * ((σ * t, y) : ℝ × N).1 by linarith)] with q hq
      exact hA'1 (le_of_lt hq)
    have hsl : timeSlice A' (σ * t) = timeSlice B (σ * t) := funext fun z => by
      rw [timeSlice, hA'1 (p := (σ * t, z)) (by linarith [hσσ t]), timeSlice]
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · rw [hpt hev.eq_of_nhds, congrFun huB (σ * t, y), sub_self, norm_zero]
      exact hm0
    · have h1 := hB.selfDualCurvature_add (σ * t) (mem_univ _) y i
      rw [hsl, show F.cylinder.selfDualCurvature A' i (σ * t, y) =
        F.cylinder.selfDualCurvature B i (σ * t, y) by
          simp only [selfDualCurvature, curvature_congr hev], h1, norm_zero]
      positivity
    · rw [curvature_congr hev, hB0, norm_zero]
      positivity

end FurtherProofs.Orbifold.SliceTerm
