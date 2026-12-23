/-
The charge of connections on a cylinder over a closed three-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.ChernSimons
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FiniteEnergy

/-!
# Charges on a cylinder and the Chern-Simons function over orbifolds

A connection on the cylinder over a closed three-dimensional orbifold which does not depend on the
time far out has the charge by which the values of the Chern-Simons function at its limits differ.
So these differences add up, and they do not change when both connections are transformed.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.charge_cylinder`: charges on cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.chernSimonsDifference_add`: differences add up.
* `FurtherProofs.Orbifold.QuaternionBundle.chernSimonsDifference_gaugeTransform`: gauge
  transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (liftForm pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {a b c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]}

/-- The transform of a connection which does not depend on the time. -/
theorem gaugeTransform_eq_liftForm (hu : F.IsSmooth u) {v : ℝ × X → ℍ[ℝ]} {p : ℝ × X}
    (hv : v =ᶠ[𝓝 p] fun q => u q.2) {B : ℝ × X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hB : B p = liftForm (a p.2)) :
    F.cylinder.gaugeTransform v B p = liftForm (F.gaugeTransform u a p.2) := by
  have h1 := hu.comp_snd
  rw [gaugeTransform_congr hv]
  ext i : 1
  rw [gaugeTransform_apply, hB]
  refine Fin.cases ?_ (fun i => ?_) i
  · have h2 : F.cylinder.deriv 0 (fun q => u q.2) p = 0 :=
      (MetricBundle.cylinder_deriv_zero (h1.isDiffAt p)).trans (deriv_const p.1 (u p.2))
    rw [h2]
    simp [liftForm]
  · exact congrArg (fun v => (u p.2)⁻¹ * a p.2 i * u p.2 + (u p.2)⁻¹ * v)
      (MetricBundle.cylinder_deriv_succ (h1.isDiffAt p) i)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

theorem chernSimonsDifference_self (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    F.chernSimonsDifference a a = 0 := by
  have h (x : X) : F.cylinder.transgression (pathForm fun _ => a) (pathForm fun _ => a) (0, x) 0 =
      0 := by
    have h1 := F.cylinder.abs_transgression_le (pathForm fun _ => a) (pathForm fun _ => a) (0, x) 0
    exact abs_nonpos_iff.1 (h1.trans_eq (by simp))
  simp only [chernSimonsDifference, h, integral_zero, mul_zero]

variable [I.Boundaryless] [CompactSpace X] [T2Space X] (ha : F.IsConnection a)
  (hb : F.IsConnection b)
include ha hb

/-- The charge on a cylinder, with any reference connection `c`. -/
private theorem charge_cylinder_eq_sub (hc : F.IsConnection c)
    {B : ℝ × X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hB : F.cylinder.IsConnection B) {R : ℝ}
    (hBa : ∀ t x, t < -R → B (t, x) = liftForm (a x))
    (hBb : ∀ t x, R < t → B (t, x) = liftForm (b x)) :
    F.cylinder.charge B = F.chernSimonsDifference c b - F.chernSimonsDifference c a := by
  have hBa' {p : ℝ × X} (hp : p.1 < -R) : B =ᶠ[𝓝 p] pathForm fun _ => a := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
      using hBa q.1 q.2 hq
  have hBb' {p : ℝ × X} (hp : R < p.1) : B =ᶠ[𝓝 p] pathForm fun _ => b := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
      using hBb q.1 q.2 hq
  have h0 {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) (p : ℝ × X) :
      F.cylinder.chargeDensity (pathForm fun _ => b) p = 0 :=
    (hb.exists_energyDensity_pathForm_le.choose_spec.2 p).1
  -- the density of the charge has compact support
  have hi : Integrable (F.cylinder.chargeDensity B) T.cylinder.volume := by
    refine (continuous_chargeDensity hB).integrable_of_hasCompactSupport
      (.intro ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun p hp => ?_)
    rcases lt_or_ge p.1 (-R) with h | h
    · exact (chargeDensity_congr (hBa' h)).trans (h0 ha p)
    · exact (chargeDensity_congr (hBb' (not_le.1 fun h' => hp ⟨⟨h, h'⟩, mem_univ _⟩))).trans
        (h0 hb p)
  rw [T.volume_cylinder] at hi
  have h1 (t : ℝ) := hasDerivAt_integral_slice
    (isSmooth_transgression hc.path.isConnection_pathForm hB) t
  simp only [divergence_transgression hc.path.isConnection_pathForm hB, h0 hc, sub_zero] at h1
  have h2 {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) {t : ℝ}
      (h : ∀ x, B =ᶠ[𝓝 (t, x)] pathForm fun _ => b) :
      ∫ x, F.cylinder.transgression (pathForm fun _ => c) (pathForm fun _ => b) (0, x) 0
        ∂T.volume = ∫ x, F.cylinder.transgression (pathForm fun _ => c) B (t, x) 0 ∂T.volume := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h3 {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) (s : ℝ) (i j : Fin 3) :
        F.cylinder.curvature (pathForm fun _ => b) i.succ j.succ (s, x) = F.curvature b i j x :=
      F.curvature_cylinder_succ (hb.path.isConnection_pathForm.1.isDiffAt _) i j
    simp only [transgression, PropertyP.wedgeField, Fin.cons_zero, (h x).self_of_nhds,
      curvature_congr (h x), h3 hc, h3 hb]
    rfl
  rw [charge, T.volume_cylinder, integral_prod _ hi, integral_of_hasDerivAt_of_tendsto h1
    hi.integral_prod_left (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_),
    mul_sub, chernSimonsDifference, chernSimonsDifference]
  · filter_upwards [eventually_lt_atBot (-R)] with t ht using h2 ha fun x => hBa' ht
  · filter_upwards [eventually_gt_atTop R] with t ht using h2 hb fun x => hBb' ht

/-- **The charge on a cylinder** of a connection which does not depend on the time far out is the
difference of the values of the Chern-Simons function at its limits. -/
theorem charge_cylinder {B : ℝ × X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hB : F.cylinder.IsConnection B)
    {R : ℝ} (hBa : ∀ t x, t < -R → B (t, x) = liftForm (a x))
    (hBb : ∀ t x, R < t → B (t, x) = liftForm (b x)) :
    F.cylinder.charge B = F.chernSimonsDifference a b := by
  rw [charge_cylinder_eq_sub ha hb ha hB hBa hBb, chernSimonsDifference_self, sub_zero]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [T2Space X] in
/-- Connections on a cylinder with given limits. -/
private theorem exists_isConnection_cylinder : ∃ B, F.cylinder.IsConnection B ∧
    (∀ t x, t < -1 → B (t, x) = liftForm (a x)) ∧ ∀ t x, 1 < t → B (t, x) = liftForm (b x) := by
  have h : F.IsConnectionPath fun t x => a x + Real.smoothTransition t • (b x - a x) :=
    ⟨ha.1.comp_snd.add ((hb.sub ha).1.comp_snd.smul
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst)), fun t x i => by
        simp [ha.2 x i, hb.2 x i]⟩
  refine ⟨_, h.isConnection_pathForm, fun t x ht => ?_, fun t x ht => ?_⟩
  · simp [pathForm, liftForm, Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0)]
  · simp [pathForm, liftForm, Real.smoothTransition.one_of_one_le ht.le]

/-- **The differences** of the values of the Chern-Simons function add up. -/
theorem chernSimonsDifference_add (hc : F.IsConnection c) :
    F.chernSimonsDifference a b + F.chernSimonsDifference b c = F.chernSimonsDifference a c := by
  obtain ⟨B, hB, h0, h1⟩ := exists_isConnection_cylinder hb hc
  rw [← charge_cylinder hb hc hB h0 h1, charge_cylinder_eq_sub hb hc ha hB h0 h1, add_sub_cancel]

/-- **Gauge transformations** do not change the differences of the values of the Chern-Simons
function. -/
theorem chernSimonsDifference_gaugeTransform (hu : u ∈ F.gaugeGroup) :
    F.chernSimonsDifference (F.gaugeTransform u a) (F.gaugeTransform u b) =
      F.chernSimonsDifference a b := by
  obtain ⟨B, hB, h0, h1⟩ := exists_isConnection_cylinder ha hb
  have hv : (fun p : ℝ × X => u p.2) ∈ F.cylinder.gaugeGroup := ⟨hu.1.comp_snd, fun p => hu.2 p.2⟩
  rw [← charge_cylinder ha hb hB h0 h1, ← charge_cylinder (ha.gaugeTransform hu)
    (hb.gaugeTransform hu) (hB.gaugeTransform hv)
      (fun t x ht => gaugeTransform_eq_liftForm hu.1 .rfl (h0 t x ht))
      fun t x ht => gaugeTransform_eq_liftForm hu.1 .rfl (h1 t x ht), charge, charge]
  exact congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun p => chargeDensity_gaugeTransform
    (hB.1.isDiffAt p) (hv.1.isSmoothAt p) (ne_zero_of_mem_gaugeGroup hv p)))

end FurtherProofs.Orbifold.QuaternionBundle
