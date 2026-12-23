/-
Automorphisms of a marked bifold bundle as gauge transformations of the quaternion bundle.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.BundleFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Curvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DeterminantOne

/-!
# Automorphisms and gauge transformations

The automorphisms of determinant one of a marked bundle act on the connections as the gauge
transformations of the quaternion bundle.

## Main definition

* `sectionTurn`: the rotations of the frames under a section of norm one.

## Main results

* `gaugeTransform_toForm`: automorphisms act by gauge transformations.
* `isBundleIso_sectionTurn`: sections of norm one are automorphisms.
* `isGaugeEquivalent_iff`: gauge equivalence of connections.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- The derivative of quaternions over rotations which carry one connection to another. -/
theorem fderiv_of_lifts {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {v : Z → ℍ[ℝ]} {z : Z}
    (hv : DifferentiableAt ℝ v z) {τ : Z → End3} (hl : ∀ᶠ r in 𝓝 z, LiftsRotation (v r) (τ r))
    {a b : End3} (ha : star a = -a) {w : Z}
    (h : b * τ z = τ z * a - fderiv ℝ τ z w) :
    fderiv ℝ v z w = v z * spinValue a - spinValue b * v z := by
  have h1 : ∀ᶠ r in 𝓝 z, ‖v r‖ = 1 := hl.mono fun r hr => hr.1
  have hz := hl.self_of_nhds
  have hu := unit_mul_star hz.1
  set β := (v z * spinValue a - fderiv ℝ v z w) * star (v z)
  have h2 : fderiv ℝ v z w = v z * spinValue a - β * v z := by
    rw [mul_assoc, hu.2, mul_one, sub_sub_cancel]
  have hβ : β.re = 0 := by
    have h3 := re_star_mul_fderiv hv h1 w
    have h4 (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
      rw [Quaternion.re_mul, Quaternion.re_mul]
      ring
    rw [h4, mul_sub, ← mul_assoc, hu.2, one_mul, Quaternion.re_sub, h3, spin_re, sub_zero]
  have h3 := fderiv_conjTurn hv (spin_re a) hβ h2
  have h4 : τ =ᶠ[𝓝 z] fun r => conjTurn (v r) := hl.mono fun r hr =>
    eq_of_lifts hr (liftsRotation_conjTurn hr.1)
  have h5 : conjTurn (v z) = τ z := h4.self_of_nhds.symm
  rw [← h4.fderiv_eq, h5, skewOf_spinValue ha] at h3
  have h6 : b * τ z = skewOf β * τ z := by rw [h, h3, sub_sub_cancel]
  have h7 : b = skewOf β := by
    have h8 := congrArg (· * star (τ z)) h6
    simpa only [mul_assoc, (lifts_star hz).2, mul_one] using h8
  rw [h2, h7, spinValue_skewOf, imQuaternion_vecPart hβ]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}
  [LindelofSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B B₁ B₂ : FrameOneForm A}
  {τ : FrameZeroForm A} {u : M → ℍ[ℝ]}

/-- **Automorphisms act by gauge transformations.** -/
theorem gaugeTransform_toForm (hB : P.IsConnection B) (hB₁ : P.IsConnection B₁)
    (hB₂ : P.IsConnection B₂) (hc : Carries τ B₁ B₂)
    (hu : (quaternionBundle (I := I) g ho hA hB).IsSmooth u)
    (hl : ∀ k : charts A, ∀ x ∈ A.chart k.1 '' A.domain k.1, LiftsRotation
      ((quaternionBundle (I := I) g ho hA hB).read k u x) (τ k.1 (inv A k.1 x))) :
    (quaternionBundle (I := I) g ho hA hB).gaugeTransform u (toForm (I := I) g ho hA (B₂ - B)) =
      toForm (I := I) g ho hA (B₁ - B) := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set F := quaternionBundle (I := I) g ho hA hB
  funext p
  set k := (frameCover (I := I) g ho hA).first p
  have hk : p ∈ T.piece k := mem_baseChart g ho hA p
  have h0 (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : F.ofLocalForm k (F.localForm k a) p = a p :=
    F.ofLocalForm_localForm (k := k) (A := a) ⟨p, hk⟩
  refine (h0 _).symm.trans ((congrArg (fun b => F.ofLocalForm k b p) ?_).trans (h0 _))
  funext i q
  have hq : (q : M) ∈ A.chart k.1 '' A.domain k.1 := q.2
  have hy := inv_spec hq
  set y := inv A k.1 (q : M)
  have hd := (A.isOpen_domain k.1).mem_nhds hy.1
  have hn : ‖u q‖ = 1 := by
    rw [← (F.turn k q).norm_map]
    exact (hl k q hq).1
  have hu0 : u q ≠ 0 := norm_ne_zero_iff.1 (by simp [hn])
  have hc0 := A.contMDiffAt_chart k.1 y hy.1 (isFree_of_mem_domain hy.1)
  set v : Coord n → ℍ[ℝ] := fun z => F.read k u (A.chart k.1 z)
  have hr : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k u) q :=
    (MetricBundle.isDiffAt_iff (k := k) hq).1 (hu.isDiffAt q)
  have hv : DifferentiableAt ℝ v y :=
    (MDifferentiableAt.comp (g := F.read k u) (f := A.chart k.1) (I' := I) y (by rwa [hy.2])
      (hc0.mdifferentiableAt (by simp))).differentiableAt
  have hlv : ∀ᶠ z in 𝓝 y, LiftsRotation (v z) (τ k.1 z) := by
    filter_upwards [hd] with z hz
    have h := hl k (A.chart k.1 z) ⟨z, hz, rfl⟩
    rwa [inv_of_chart_eq hA hz rfl] at h
  have h1 (μ : Fin n) : pderiv μ v y =
      v y * spinValue (B₁ k.1 y μ) - spinValue (B₂ k.1 y μ) * v y :=
    fderiv_of_lifts hv hlv (hB₁.2.2.1 k.1 y μ) (hc k.1 y hy.1 μ)
  have h2 : frameDeriv (T.gaugeFrame k) i (fun q : T.piece k => F.read k u q) q =
      ∑ μ, column g k.1 i y μ • pderiv μ v y := by
    have h3 : F.read k u =ᶠ[𝓝 (q : M)] fun x => v (inv A k.1 x) := by
      filter_upwards [(A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hq] with x hx
      exact congrArg (F.read k u) (inv_spec hx).2.symm
    refine (MetricFrame.frameDeriv_gaugeFrame_eq hr i).trans
      ((congrArg (fun f : TangentSpace I (q : M) →L[ℝ] ℍ[ℝ] => f (T.gauge k i q))
        h3.mfderiv_eq).trans ((frameDeriv_comp_inv hA (T.gauge k) i hq hv).trans ?_))
    rw [gauge_eq g ho hA hq, coordinates_chartFrame g (hA k.1) hq, fderiv_eq_sum_pderiv]
  have h3 : F.read k u q = v y := congrArg (F.read k u) hy.2.symm
  have h4 : v y ≠ 0 := by
    rw [← h3]
    exact (map_ne_zero_iff _ (F.turn k _).injective).2 hu0
  refine (QuaternionBundle.localForm_gaugeTransform (hu.isDiffAt q) hu0 i).trans ?_
  rw [PropertyP.gaugeTransform, h2, localForm_toForm g ho hA hB hB₂,
    localForm_toForm g ho hA hB hB₁, h3]
  simp only [h1, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, spinCLM_apply, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]
  exact add_sub_cancel _ _

variable (P u) in
/-- The rotations of the frames under a section of norm one of the quaternion bundle. -/
def sectionTurn : FrameZeroForm A := fun i x =>
  conjTurn (chartTurn (I := I) g ho hA P i (A.chart i x) (u (A.chart i x)))

/-- The section lies over its rotations. -/
theorem liftsRotation_sectionTurn (hB : P.IsConnection B) (hn : ∀ x, ‖u x‖ = 1) (k : charts A)
    {x : M} (hx : x ∈ A.chart k.1 '' A.domain k.1) :
    LiftsRotation ((quaternionBundle (I := I) g ho hA hB).read k u x)
      (sectionTurn (I := I) g ho hA P u k.1 (inv A k.1 x)) := by
  have h : (quaternionBundle (I := I) g ho hA hB).read k u x =
      chartTurn (I := I) g ho hA P k.1 x (u x) := turn_eq_chartTurn g ho hA hB hx _
  rw [sectionTurn, (inv_spec hx).2, h]
  exact liftsRotation_conjTurn (((chartTurn g ho hA P k.1 x).norm_map _).trans (hn x))

/-- **A section of norm one is an automorphism.** -/
theorem isBundleIso_sectionTurn (hB : P.IsConnection B)
    (hu : u ∈ (quaternionBundle (I := I) g ho hA hB).gaugeGroup) :
    P.IsBundleIso P (sectionTurn (I := I) g ho hA P u) := by
  have hl (i : A.Index) (x : Coord n) : LiftsRotation
      (chartTurn (I := I) g ho hA P i (A.chart i x) (u (A.chart i x)))
      (sectionTurn (I := I) g ho hA P u i x) :=
    liftsRotation_conjTurn (((chartTurn g ho hA P i _).norm_map _).trans (hu.2 _))
  refine ⟨fun i x hx => ?_, fun i x _ => isRotation_of_lifts (hl i x),
    fun i j x y hx hy h => ?_⟩
  · set k := (frameCover (I := I) g ho hA).first (A.chart i x)
    have hk : A.chart i x ∈ A.chart k.1 '' A.domain k.1 := mem_baseChart g ho hA _
    have hc := A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)
    have hr := (hu.1 k).contMDiffAt ((A.isOpen_image k.1 _ (A.isOpen_domain k.1)
      Subset.rfl).mem_nhds hk)
    have h1 := (contMDiffAt_change P hA ⟨x, hx, rfl⟩ hk).comp x hc
    have h2 := contDiff_conjTurn.contMDiff.contMDiffAt.comp x (hr.comp x hc)
    have h3 := (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contMDiff.contMDiffAt.comp x h1
    refine ((h1.clm_comp (h2.clm_comp h3)).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(A.isOpen_domain i).mem_nhds hx, hc.continuousAt.preimage_mem_nhds
      ((A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk)] with y hy hyk
    have hq := isRotation_change (I := I) P hA ⟨y, hy, rfl⟩ hyk
    have h4 : ‖(quaternionBundle (I := I) g ho hA hB).read k u (A.chart i y)‖ = 1 :=
      (((quaternionBundle (I := I) g ho hA hB).turn k _).norm_map _).trans (hu.2 _)
    have h5 := liftsRotation_quaternionTurn hq (liftsRotation_conjTurn h4)
    rw [mul_assoc] at h5
    have h6 : (quaternionBundle (I := I) g ho hA hB).read k u (A.chart i y) =
        chartTurn (I := I) g ho hA P k.1 (A.chart i y) (u (A.chart i y)) :=
      turn_eq_chartTurn g ho hA hB hyk _
    refine eq_of_lifts (hl i y) (Eq.subst (motive := fun q => LiftsRotation q _) ?_ h5)
    rw [h6, quaternionTurn_chartTurn g ho hA ⟨y, hy, rfl⟩ hyk]
  · have hxj : A.chart i x ∈ A.chart j '' A.domain j := ⟨y, hy.1, h.symm⟩
    have hxi : A.chart i x ∈ A.chart i '' A.domain i := ⟨x, hx.1, rfl⟩
    rw [← change_chart (I := I) P hA hx.1 hy.1 h.symm]
    have hq := isRotation_change (I := I) P hA hxj hxi
    have h1 := liftsRotation_quaternionTurn hq (hl i x)
    rw [quaternionTurn_chartTurn g ho hA hxj hxi] at h1
    have h2 := hl j y
    rw [← h] at h2
    rw [eq_of_lifts h2 h1, mul_assoc, hq.1, mul_one]

/-- **Gauge equivalence.**  Connections of a marked bundle over a closed manifold are carried to
each other by automorphisms of determinant one if and only if their differences from a fixed one
are gauge equivalent. -/
theorem isGaugeEquivalent_iff {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y] [T2Space Y]
    [BoundarylessManifold J Y] [CompactSpace Y] {A : BifoldAtlas 3 J Y (∅ : Set Y)}
    (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {θ : Y → ℂ}
    {w : Set Y} (hw : InstantonFloer.Admissible.IsTransverseCurve J θ w)
    (c : MarkedConnection A univ w) {B₁ B₂ : FrameOneForm A} (hB₁ : c.bundle.IsConnection B₁)
    (hB₂ : c.bundle.IsConnection B₂) :
    (quaternionBundle (I := J) g ho hA c.isConnection).IsGaugeEquivalent
        (toForm (I := J) g ho hA (B₂ - c.form)) (toForm (I := J) g ho hA (B₁ - c.form)) ↔
      ∃ τ, c.bundle.IsBundleIso c.bundle τ ∧ Carries τ B₁ B₂ ∧
        c.spin.IsCompatible c.spin (univ \ (∅ ∪ w)) τ := by
  refine ⟨fun ⟨u, hu, h⟩ => ?_, fun ⟨τ, hτ, hc, hs⟩ => ?_⟩
  · have hτ := isBundleIso_sectionTurn g ho hA c.isConnection hu
    have hl (k : charts A) (x : Y) (hx : x ∈ A.chart k.1 '' A.domain k.1) :=
      liftsRotation_sectionTurn (I := J) g ho hA c.isConnection hu.2 k hx
    have hB := isConnection_carriedForm hτ hB₁
    have h1 := gaugeTransform_toForm g ho hA c.isConnection hB₁ hB (carries_carriedForm hτ) hu.1 hl
    refine ⟨_, hτ, ?_, isCompatible_of_isSmooth g ho hA c.isConnection c.spin _ hτ hu.1 hl⟩
    have h2 : toForm (I := J) g ho hA (carriedForm (sectionTurn (I := J) g ho hA c.bundle u) B₁ -
        c.form) = toForm (I := J) g ho hA (B₂ - c.form) := by
      funext x
      ext i : 1
      have hu0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x
      have h3 := congrArg (fun a : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a x i) (h1.trans h.symm)
      simp only [QuaternionBundle.gaugeTransform_apply, add_left_inj] at h3
      exact mul_left_cancel₀ (inv_ne_zero hu0) (mul_right_cancel₀ hu0 h3)
    have h3 := congrArg (ofForm (I := J) g ho hA c.bundle) h2
    rw [ofForm_toForm g ho hA c.isConnection (isOneForm_sub hB c.isConnection),
      ofForm_toForm g ho hA c.isConnection (isOneForm_sub hB₂ c.isConnection), sub_left_inj] at h3
    exact h3 ▸ carries_carriedForm hτ
  · obtain ⟨u, hu, hl⟩ := (isCompatible_iff_exists_isSmooth g ho hA hw c hτ).1 hs
    refine ⟨u, ⟨hu, fun x => ?_⟩,
      gaugeTransform_toForm g ho hA c.isConnection hB₁ hB₂ hc hu hl⟩
    exact (((quaternionBundle (I := J) g ho hA c.isConnection).turn
      ((frameCover (I := J) g ho hA).first x) x).norm_map _).symm.trans
        (hl _ x (mem_baseChart g ho hA x)).1

end FurtherProofs.InstantonKnot.Official
