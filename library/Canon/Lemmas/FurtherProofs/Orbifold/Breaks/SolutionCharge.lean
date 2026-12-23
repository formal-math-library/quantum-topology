/-
The charge densities of solutions with non-degenerate limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Quiet
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitEnergy
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Charges of solutions

The gradient of a solution with a non-degenerate limit at a cylindrical end decays exponentially.
So the density of the charge is integrable.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_gradient_le_of_hasLimit`: the gradient.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.integrable_chargeDensity`: the charge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (timeSlice)

open FurtherProofs.Orbifold.QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **The gradient of a solution with a non-degenerate limit** decays exponentially. -/
theorem SliceDatum.exists_gradient_le_of_hasLimit {N : SliceDatum J} [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) {ε r : ℝ} {A : ℝ × N.Slice → FormSpace}
    {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.term.HasLimit ε r A B) :
    ∃ R, ∃ δ > 0, ∃ C, ∀ t y, R ≤ ε * t →
      ‖N.term.gradient (timeSlice A t) y‖ ≤ C * Real.exp (-δ * (ε * t)) := by
  obtain ⟨e, he, δ, hδ, C, hC, h1⟩ := exists_gradient_le hN
  have h2 : Tendsto (fun n : ℕ => ∫ t in {t | r + n ≤ ε * t}, N.bundle.sliceEnergy A t) atTop
      (𝓝 0) := by
    have h2 : ⋂ n : ℕ, {t | r + n ≤ ε * t} = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (ε * t - r)
      have h3 : r + n ≤ ε * t := mem_iInter.1 ht n
      linarith
    have h3 := tendsto_setIntegral_of_antitone (f := N.bundle.sliceEnergy A) (μ := volume)
      (s := fun n : ℕ => {t | r + n ≤ ε * t})
      (fun n => measurableSet_le measurable_const (measurable_const_mul ε))
      (fun m n hmn t (ht : r + n ≤ ε * t) => by
        have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
        show r + m ≤ ε * t
        linarith) ⟨0, by simpa using h.integrableOn_sliceEnergy⟩
    rwa [h2, setIntegral_empty] at h3
  obtain ⟨n, hn⟩ := (h2.eventually_le_const (pow_pos he 2)).exists
  set R := r + n
  have h3 {a b t : ℝ} (hab : ∀ s ∈ Ioo a b, R ≤ ε * s) (ht : t ∈ Icc (a + 1) (b - 1))
      (hm : ε * t - R ≤ min (t - a) (b - t)) (y : N.Slice) :
      ‖N.term.gradient (timeSlice A t) y‖ ≤ C * e * Real.exp (δ * R) * Real.exp (-δ * (ε * t)) := by
    have h3 : Ioo a b ⊆ {t | r ≤ ε * t} := fun s hs =>
      (le_add_of_nonneg_right n.cast_nonneg).trans (hab s hs)
    refine (h1 A a b e (h.toIsSolutionOn.mono h3) he.le le_rfl ((setIntegral_mono_set
      (h.integrableOn_sliceEnergy.mono_set fun s (hs : R ≤ ε * s) =>
        (le_add_of_nonneg_right n.cast_nonneg).trans hs) (ae_of_all _ (sliceEnergy_nonneg _))
      (LE.le.eventuallyLE hab)).trans hn) t ht y).trans ?_
    rw [mul_assoc (C * e), ← Real.exp_add]
    have h4 := mul_le_mul_of_nonneg_left hm hδ.le
    gcongr
    linarith
  refine ⟨R + 1, δ, hδ, C * e * Real.exp (δ * R), fun t y ht => ?_⟩
  rcases mul_self_eq_one_iff.1 h.mul_self with rfl | rfl
  · refine h3 (a := R) (b := 2 * t - R + 1) (fun s hs => by linarith [hs.1])
      ⟨by linarith, by linarith⟩ (le_min (by linarith) (by linarith)) y
  · refine h3 (a := 2 * t + R - 1) (b := -R) (fun s hs => by linarith [hs.2])
      ⟨by linarith, by linarith⟩ (le_min (by linarith) (by linarith)) y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

omit [I.Boundaryless] in
/-- Exponential functions of the time are integrable on an end. -/
private theorem integrableOn_exp {n : ℕ} {T : MetricFrame I M (n + 1)} (e : T.End J) {δ : ℝ}
    (hδ : 0 < δ) (r : ℝ) : IntegrableOn (fun p => Real.exp (-δ * (e.sign * p.1)))
      {p | r < e.sign * p.1} e.frame.cylinder.volume := by
  have := OrbifoldSpace.secondCountableTopology_quotient J e.Slice
  have h1 : IntegrableOn (fun t => Real.exp (-δ * (e.sign * t))) {t | r < e.sign * t} := by
    rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h <;> rw [h]
    · simp only [one_mul]
      exact exp_neg_integrableOn_Ioi r hδ
    · have h1 : {t : ℝ | r < -1 * t} ⊆ Iic (-r) := fun t (ht : r < -1 * t) => by
        show t ≤ -r
        linarith
      refine ((integrableOn_exp_mul_Iic hδ (-r)).mono_set h1).congr_fun (fun t _ => ?_)
        (measurableSet_lt measurable_const (measurable_const_mul _))
      simp
  have h2 : {p : ℝ × e.Slice | r < e.sign * p.1} = {t | r < e.sign * t} ×ˢ univ := by
    ext
    simp
  rw [h2, IntegrableOn, MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
  exact h1.comp_fst _

variable [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}

omit [T2Space M] in
/-- The charge density of a solution whose gradient is small. -/
private theorem abs_chargeDensity_le (e : F.End J) {R r t : ℝ} (h : e.IsSolutionAfter A R)
    (hA : F.IsConnection A) {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    {D : ℝ × e.toEnd.Slice → FormSpace} (hD : e.term.IsSolutionOn {t | r ≤ e.toEnd.sign * t} D)
    {y : e.toEnd.Slice} (hDA : D =ᶠ[𝓝 (t, y)] F.gaugeTransform u A ∘ e.toEnd.map)
    (h0 : 0 < e.toEnd.sign * t) (hR : R < e.toEnd.sign * t) (hr : r ≤ e.toEnd.sign * t) {m : ℝ}
    (hm : ‖e.term.gradient (timeSlice D t) y‖ ≤ m) :
    |F.chargeDensity A (e.toEnd.map (t, y))| ≤ 3 * (m * (m + e.term.bound)) := by
  have h1 (i : Fin 3) : ‖F.curvature A 0 i.succ (e.toEnd.map (t, y))‖ ≤ m := by
    refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans hm)
    rw [← norm_neg (e.term.gradient _ _ _), ← hD.curvature_eq hr, curvature_congr hDA,
      curvature_comp (F' := e.bundle.cylinder) e.isIdentification
        ((e.toEnd.mem_source_map _).2 h0) ((hA.gaugeTransform hu).1.isDiffAt _),
      norm_curvature_gaugeTransform (hA.1.isDiffAt _) (hu.1.isSmoothAt _)
        (ne_zero_of_mem_gaugeGroup hu _)]
  have h2 (i : Fin 3) : ‖F.curvature A (i + 1).succ (i + 2).succ (e.toEnd.map (t, y))‖ ≤
      m + e.term.bound := by
    have h3 := h t y hR i
    rw [selfDualCurvature, PropertyP.selfDual, add_right_comm] at h3
    rw [← neg_eq_of_add_eq_zero_right h3, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add (h1 i) ((PiLp.norm_apply_le _ i).trans ?_))
    have h4 := e.term.enorm_le y (e.isConnection_slice hA h0)
    rwa [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm] at h4
  refine (abs_neg _).trans_le ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (h1 i) (h2 i) (norm_nonneg _) ((norm_nonneg _).trans (h1 i)))).trans_eq ?_))
  simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Functions which are integrable on the ends** are integrable. -/
theorem IsEndSystem.integrable_of_integrableOn {n : ℕ} {T : MetricFrame I M (n + 1)} {κ : Type*}
    [Finite κ] {Φ : κ → T.End J} {τ : M → ℝ} (h : IsEndSystem τ Φ) {f : M → ℝ} (hf : Continuous f)
    {s : ℝ} (hs : 0 ≤ s) (hk : ∀ k, IntegrableOn (fun p => f ((Φ k).map p))
      {p | s < (Φ k).sign * p.1} (Φ k).frame.cylinder.volume) : Integrable f T.volume := by
  have hm : MeasurableSet {x | s < τ x} :=
    measurableSet_lt measurable_const h.contMDiff.continuous.measurable
  have h1 (k : κ) : IntegrableOn ({x | s < τ x}.indicator f) (Φ k).map.target T.volume := by
    have hf' := hf.aestronglyMeasurable.indicator (μ := T.volume) hm
    rw [← integrable_indicator_iff (Φ k).map.open_target.measurableSet, ← memLp_one_iff_integrable]
    refine ⟨hf'.indicator (Φ k).map.open_target.measurableSet, ?_⟩
    rw [← (Φ k).isIdentification.eLpNorm_indicator_comp hf']
    refine lt_of_eq_of_lt (congrArg (eLpNorm · 1 _) (funext fun p => ?_))
      ((memLp_one_iff_integrable.2 ((hk k).integrable_indicator ?_)).2)
    · by_cases hp : p ∈ (Φ k).map.source
      · rw [indicator_of_mem hp, Function.comp_apply]
        have h2 := h.apply_map k p hp
        by_cases hp' : s < (Φ k).sign * p.1
        · rw [indicator_of_mem (show p ∈ {p | s < (Φ k).sign * p.1} from hp'), indicator_of_mem]
          exact hp'.trans_eq h2.symm
        · rw [indicator_of_notMem (show p ∉ {p | s < (Φ k).sign * p.1} from hp'),
            indicator_of_notMem]
          exact fun h3 => hp' (lt_of_lt_of_eq h3 h2)
      · rw [indicator_of_notMem hp, indicator_of_notMem]
        exact fun h3 => hp (((Φ k).mem_source_map p).2 (hs.trans_lt h3))
    · exact measurableSet_lt measurable_const (measurable_fst.const_mul _)
  have h2 : {x | s < τ x} ⊆ ⋃ k, (Φ k).map.target := fun x hx => by
    rw [h.iUnion_target]
    exact hs.trans_lt hx
  rw [← integrableOn_univ, ← union_compl_self {x | s < τ x}]
  refine IntegrableOn.union ?_ ?_
  · have h3 := ((integrableOn_finite_iUnion.2 h1).mono_set h2).congr_fun
      (fun x hx => indicator_of_mem hx f) hm
    exact h3
  · have h3 : {x | s < τ x}ᶜ = {x | τ x ≤ s} := ext fun x => by simp
    rw [h3]
    exact hf.continuousOn.integrableOn_compact (h.isCompact_le s)

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {A : M → FormSpace}
  {x : ∀ k, (N k).CriticalClass}

omit [T2Space M] in
/-- The charge density of a solution whose gradient decays is integrable on the end. -/
private theorem integrableOn_chargeDensity (e : F.End J) {A₀ : M → FormSpace}
    {x : e.term.CriticalClass} {R R₀ : ℝ} (h : e.IsSolutionAfter A R) (hA : F.IsConnection A)
    (hn : F.InClass A₀ A) (hx : e.IsConstantAfter A₀ x R₀)
    (hS : ∀ {ε r D B}, e.term.HasLimit ε r D B → ∃ R, ∃ δ > 0, ∃ C, ∀ t y, R ≤ ε * t →
      ‖e.term.gradient (timeSlice D t) y‖ ≤ C * Real.exp (-δ * (ε * t))) :
    ∃ s, ∀ r ≥ s, IntegrableOn (fun p => F.chargeDensity A (e.toEnd.map p))
      {p | r < e.toEnd.sign * p.1} e.toEnd.frame.cylinder.volume := by
  set r := max (max R R₀) 0 + 1
  have h0 := le_max_left (max R R₀) 0
  have h0' := le_max_right (max R R₀) 0
  have hRr : R < r := by linarith [le_max_left R R₀]
  obtain ⟨u, hu, D, B, -, hD, hDA⟩ := h.exists_hasLimit (r := r) hA hn hx hRr
    (by linarith [le_max_right R R₀]) (by linarith)
  obtain ⟨s, δ, hδ, C, h1⟩ := hS hD
  refine ⟨max r s, fun r' hr' => ?_⟩
  have hm : MeasurableSet {p : ℝ × e.toEnd.Slice | r' < e.toEnd.sign * p.1} :=
    measurableSet_lt measurable_const (measurable_fst.const_mul _)
  refine ((integrableOn_exp e.toEnd hδ r').const_mul (3 * |C| * (|C| + e.term.bound))).mono'
    ((((continuous_chargeDensity hA).comp_continuousOn (e.toEnd.map.continuousOn.mono
      fun p hp => (e.toEnd.mem_source_map _).2 (lt_trans ?_ hp))).aestronglyMeasurable hm))
      (ae_restrict_of_forall_mem hm fun ⟨t, y⟩ hp => ?_)
  · linarith [le_max_left r s]
  · have ht : r' < e.toEnd.sign * t := hp
    have hr : r ≤ e.toEnd.sign * t := (le_max_left _ _).trans (hr'.trans ht.le)
    refine (abs_chargeDensity_le e h hA hu hD.toIsSolutionOn (hDA (t, y) hr) (by linarith)
      (hRr.trans_le hr) hr ((h1 t y ((le_max_right _ _).trans (hr'.trans ht.le))).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))).trans ?_
    have h2 : Real.exp (-δ * (e.toEnd.sign * t)) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have h3 := mul_le_of_le_one_right (abs_nonneg C) h2
    rw [mul_right_comm (3 * |C|), mul_assoc 3, mul_assoc 3]
    gcongr

variable {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {x : ∀ k, (N k).CriticalClass}

/-- **The charge density of a solution with non-degenerate limits** is integrable. -/
theorem QuaternionBundle.Ends.integrable_chargeDensity [∀ k, ConnectedSpace (N k).Slice]
    (hN : ∀ k, (N k).term.IsRegular) (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
    (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) : Integrable (F.chargeDensity A) T.volume := by
  obtain ⟨A₀, R₀, -, hn, hx⟩ := hx
  choose R hR using h
  choose s hs using fun k => integrableOn_chargeDensity (W.toEnd k) (hR k) hA hn (hx k)
    ((N k).exists_gradient_le_of_hasLimit (hN k))
  obtain ⟨S, hS⟩ := (finite_range s).bddAbove
  exact W.isEndSystem.integrable_of_integrableOn (continuous_chargeDensity hA) (le_max_right S 0)
    fun k => hs k _ ((hS ⟨k, rfl⟩).trans (le_max_left _ _))

end FurtherProofs.Orbifold
