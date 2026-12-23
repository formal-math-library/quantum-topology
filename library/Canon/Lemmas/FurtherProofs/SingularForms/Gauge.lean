/-
Gauge transformations of connections on the complement of a link as gauge transformations over the
orbifold.
-/
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Calculus
import Canon.Lemmas.InstantonFloer.HopfModel.Stabiliser
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.SingularForms.Descent
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# Gauge transformations of singular connections

The three-sphere with an orbifold metric along a link is an orbifold.  Gauge transformations on the
complement of the link and an arc which carry one singular connection to another are the gauge
transformations over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_mem_gaugeGroup`,
  `FurtherProofs.Orbifold.IsSphere.exists_gaugeTransform_eq`: gauge transformations.
* `FurtherProofs.Orbifold.IsSphere.isGaugeEquivalent_toForm_iff`: gauge equivalence.
* `FurtherProofs.Orbifold.IsSphere.isIrreducible_of_hasInjectiveHessian`: non-degenerate critical
  points are irreducible.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter
open FurtherProofs.InstantonKnot (IsReading IsThin readForm readPair)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ B B' : Form} {R : Gram} {r : X → ℍ[ℝ]} {a a' : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {x : X}
  {u : X → ℍ[ℝ]} {g : ℍ[ℝ] → ℍ[ℝ]} [MeasurableSpace E] [BorelSpace E]

namespace IsSphere

omit [MeasurableSpace E] [BorelSpace E] in
/-- The covariant derivative of a gauge transformation between two connections. -/
private theorem covDeriv_eq {q : ℍ[ℝ]} {i : Fin 3} (h0 : g q ≠ 0)
    (e : gaugeTransform g B i q = B' i q) :
    covDeriv A₀ g i q = g q * (B' - A₀) i q - (B - A₀) i q * g q := by
  rw [covDeriv, Ring.lie_def, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, ← e,
    gaugeTransform, mul_sub, mul_add, mul_assoc, mul_inv_cancel_left₀ h0, mul_inv_cancel_left₀ h0,
    sub_mul]
  abel

/-- The part `V` of the sphere is open in it. -/
theorem eq_inter_sphere (h : IsSphere V G A₀ R F r) :
    V = {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V} ∩ Metric.sphere 0 1 := by
  ext q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨x, rfl⟩ := h.subset_range hq
    have h1 : ‖r x‖ = 1 := by simpa [proj_lift] using h.isReading.norm_eq_one (lift x)
    exact ⟨by simpa [h1] using hq, mem_sphere_zero_iff_norm.2 h1⟩
  · simpa [mem_sphere_zero_iff_norm.1 hq.2] using hq.1

/-- The one-form on the sphere depends on the values over `V`. -/
theorem ofForm_congr (h : IsSphere V G A₀ R F r) (e : ∀ x, r x ∈ V → a x = a' x) :
    ofForm V R r a = ofForm V R r a' := by
  funext i q
  by_cases hq : q ∈ V
  · obtain ⟨x, rfl⟩ := h.subset_range hq
    simp only [ofForm, indicator_of_mem hq, h.injective.extend_apply, e x hq]
  · simp only [ofForm, indicator_of_notMem hq]

/-- **Transforms over `V`.** -/
theorem gaugeTransform_toForm (h : IsSphere V G A₀ R F r) (hg : g ∈ gaugeGroup V)
    (hu : ∀ x, r x ∈ V → u x = g (r x)) (b : Form) (hx : r x ∈ V) :
    F.gaugeTransform u (toForm V R r F b) x =
      readForm R r (gaugeTransform g (A₀ + b) - A₀) x := by
  have hp : (r ∘ proj) (lift x : Cover I X) ∈ V := by rwa [Function.comp_apply, proj_lift]
  have h1 : u ∘ proj =ᶠ[𝓝 (lift x : Cover I X)] g ∘ r ∘ proj := by
    filter_upwards [h.isThin.isClosed.isOpen_compl.mem_nhds (not_not.2 hp)] with y hy
    exact hu _ (not_not.1 hy)
  have h2 (c : Form) : readForm R (r ∘ proj) c (lift x : Cover I X) = readForm R r c x := by
    simp only [readForm, Function.comp_apply, proj_lift]
  rw [← h2, ← h.isReading.gaugeTransform_readForm hg hp]
  refine PiLp.ext fun i => ?_
  rw [QuaternionBundle.gaugeTransform_apply, InstantonKnot.QuaternionBundle.gaugeTransform_apply,
    h2, toForm_apply b hx, hu x hx, Function.comp_apply, Function.comp_apply, proj_lift]
  exact congrArg (_ + (g (r x))⁻¹ * ·)
    (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1 i)

variable [I.Boundaryless]

/-- Connections which agree over `V` are equal. -/
theorem eq_of_isConnection (h : IsSphere V G A₀ R F r) (ha : F.IsConnection a)
    (ha' : F.IsConnection a') (e : ∀ x, r x ∈ V → a x = a' x) : a = a' := by
  rw [← h.toForm_ofForm ha, ← h.toForm_ofForm ha', h.ofForm_congr e]

/-- **Gauge transformations over the orbifold** are gauge transformations on the complement. -/
theorem exists_gaugeTransform_eq (h : IsSphere V G A₀ R F r) (hu : u ∈ F.gaugeGroup) :
    ∃ g ∈ gaugeGroup V, (∀ x, r x ∈ V → g (r x) = u x) ∧ ∀ B ∈ configurationSpace V G A₀, ∀ i,
      ∀ q ∈ V, gaugeTransform g B i q =
        (A₀ + ofForm V R r (F.gaugeTransform u (toForm V R r F (B - A₀)))) i q := by
  have h1 (x : X) : Function.extend r u 1 (r x) = u x := h.injective.extend_apply u 1 x
  have hg : Function.extend r u 1 ∈ gaugeGroup V := by
    refine ⟨h.isReading.smoothOn_of_isSmoothAt (fun q hq => ?_) fun y _ => ?_, fun q hq => ?_⟩
    · obtain ⟨x, rfl⟩ := h.subset_range hq
      exact ⟨lift x, congrArg r (proj_lift x)⟩
    · have h2 : Function.extend r u 1 ∘ r ∘ proj = u ∘ (proj : Cover I X → X) :=
        funext fun y => h1 (proj y)
      rw [h2]
      exact InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hu.1 y
    · obtain ⟨x, rfl⟩ := h.subset_range hq
      rw [h1, hu.2]
  refine ⟨_, hg, fun x _ => h1 x, fun B hB i q hq => ?_⟩
  have h2 (x : X) (hx : r x ∈ V) := (h.gaugeTransform_toForm hg (fun x _ => (h1 x).symm)
    (B - A₀) hx).trans (toForm_apply (F := F) _ hx).symm
  rw [h.ofForm_congr h2, Pi.add_apply, Pi.add_apply, h.ofForm_toForm _ _ hq, add_sub_cancel,
    Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

variable [CompactSpace (Cover I X)]

/-- **Gauge transformations over the complement** which carry one singular connection to another
are smooth over the orbifold. -/
theorem exists_mem_gaugeGroup (h : IsSphere V G A₀ R F r) (hB : B ∈ configurationSpace V G A₀)
    (hB' : B' ∈ configurationSpace V G A₀) (hg : g ∈ gaugeGroup V)
    (e : ∀ i, ∀ q ∈ V, gaugeTransform g B i q = B' i q) : ∃ u ∈ F.gaugeGroup,
      (∀ x, r x ∈ V → u x = g (r x)) ∧
        F.gaugeTransform u (toForm V R r F (B - A₀)) = toForm V R r F (B' - A₀) := by
  have hb := h.isConnection_toForm hB
  have hb' := h.isConnection_toForm hB'
  have h0 (q : ℍ[ℝ]) (hq : q ∈ V) : g q ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 q hq])
  obtain ⟨g', hg', h1⟩ := h.isThin.exists_isSmooth_of_deriv_eq (F := F.onCover) hb.1 hb'.1
    (g := g ∘ r ∘ proj) (fun y hy => h.isReading.isSmoothAt_comp hg.1 (not_not.1 hy))
    (fun y hy => hg.2 _ (not_not.1 hy)) fun i y hy => by
      have hy : r (proj y) ∈ V := not_not.1 hy
      have h2 := h.isReading.deriv_comp (y := y) hg.1 hy i
      simp only [Function.comp_apply, covDeriv_eq (h0 _ hy) (e _ _ hy)] at h2
      rw [Function.comp_apply (f := toForm V R r F (B' - A₀)),
        Function.comp_apply (f := toForm V R r F (B - A₀)), toForm_apply _ hy, toForm_apply _ hy]
      simpa only [Function.comp_apply, readForm, Finset.mul_sum, Finset.sum_mul, smul_sub,
        ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc] using h2
  obtain ⟨u, hu, rfl⟩ := MetricBundle.exists_isSmooth_of_dense (F := F.toMetricBundle) h.dense hg'
    fun w hw z hz => by
      have hz' : z ∈ (r ∘ proj) ⁻¹' V := by rwa [mem_preimage, Function.comp_apply, ← hz]
      rw [h1 w (not_not.2 hw), h1 z (not_not.2 hz'), Function.comp_apply, Function.comp_apply,
        Function.comp_apply, Function.comp_apply, hz]
  have hu1 (x : X) (hx : r x ∈ V) : u x = g (r x) := by
    simpa [proj_lift] using h1 (lift x) (not_not.2 (by simpa [proj_lift] using hx))
  have hu2 : u ∈ F.gaugeGroup := by
    refine ⟨hu, fun x => ?_⟩
    have h3 := hg'.continuous_norm.ext_on h.dense continuous_const fun y hy =>
      (congrArg norm (h1 y (not_not.2 hy))).trans (hg.2 _ hy)
    simpa [proj_lift] using congrFun h3 (lift x)
  refine ⟨u, hu2, hu1, h.eq_of_isConnection (hb.gaugeTransform hu2) hb' fun x hx => ?_⟩
  rw [h.gaugeTransform_toForm hg hu1 _ hx, toForm_apply _ hx, add_sub_cancel]
  simp only [readForm, Pi.sub_apply, e _ _ hx]

/-- **Gauge equivalence** of singular connections is gauge equivalence over the orbifold. -/
theorem isGaugeEquivalent_toForm_iff (h : IsSphere V G A₀ R F r)
    (hB : B ∈ configurationSpace V G A₀) (hB' : B' ∈ configurationSpace V G A₀) :
    F.IsGaugeEquivalent (toForm V R r F (B - A₀)) (toForm V R r F (B' - A₀)) ↔
      ∃ g ∈ gaugeGroup V, ∀ i, ∀ q ∈ V, gaugeTransform g B i q = B' i q := by
  constructor
  · rintro ⟨u, hu, e⟩
    obtain ⟨g, hg, -, h1⟩ := h.exists_gaugeTransform_eq hu
    refine ⟨g, hg, fun i q hq => ?_⟩
    rw [h1 B hB i q hq, e, Pi.add_apply, Pi.add_apply, h.ofForm_toForm _ _ hq, Pi.sub_apply,
      Pi.sub_apply, add_sub_cancel]
  · rintro ⟨g, hg, e⟩
    obtain ⟨u, hu, -, h1⟩ := h.exists_mem_gaugeGroup hB hB' hg e
    exact ⟨u, hu, h1⟩

/-- **Non-degenerate critical points are irreducible.** -/
theorem isIrreducible_of_hasInjectiveHessian [ConnectedSpace X] (h : IsSphere V G A₀ R F r)
    {f : Form → ℝ} (hB : B ∈ configurationSpace V G A₀) (hi : HasInjectiveHessian V G A₀ f B) :
    IsIrreducible V B := by
  intro g hg e
  obtain ⟨u, hu, hu1, -⟩ := h.exists_mem_gaugeGroup hB hB hg e
  -- the imaginary part of the transformation is parallel, so it vanishes
  let w (x : X) : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
    WithLp.toLp 2 (u x - star (u x), 0)
  have hw : (F.prod F.forms).IsSmooth w := MetricBundle.isSmooth_prod.2
    ⟨hu.1.sub (QuaternionBundle.isSmooth_star hu.1), MetricBundle.isSmooth_zero⟩
  have hw2 : (ofSection V R r w).2 = 0 := by
    have h1 : Function.extend r (fun _ => (0 : ℍ[ℝ])) 0 = 0 := Function.extend_zero r
    funext i
    simp [ofSection, ofForm, w, h1]
  have hw1 (q : ℍ[ℝ]) (hq : q ∈ V) : (ofSection V R r w).1 q = g q - star (g q) := by
    obtain ⟨x, rfl⟩ := h.subset_range hq
    simp [ofSection, hq, h.injective.extend_apply, w, hu1 x hq]
  have h1 (q : ℍ[ℝ]) (hq : q ∈ V) (i : Fin 3) : covDeriv B (ofSection V R r w).1 i q = 0 := by
    have h2 := GaugeAnalysis.HopfHessian.hasDerivAt_frame h.isReading.isOpen h.eq_inter_sphere hg.1 i hq
    rw [covDeriv, frameDeriv_congr_of_eqOn h.isReading.isOpen h.eq_inter_sphere i hw1 hq, hw1 q hq,
      frameDeriv, (h2.fun_sub (hasDerivAt_star h2)).deriv, frameDeriv_eq_of_gaugeTransform_eq
        (norm_ne_zero_iff.1 (by simp [hg.2 q hq])) (e i q hq), Ring.lie_def]
    ext <;> simp <;> ring
  have h1 := hi _ (h.isOrbifoldSmooth_ofSection hw fun x => by simp [w]) fun q hq => by
    rw [show ofSection V R r w = ((ofSection V R r w).1, 0) from Prod.ext rfl hw2]
    have h2 (j : Fin 3) : frameDeriv j (0 : ℍ[ℝ] → ℍ[ℝ]) = 0 :=
      funext fun y => frameDeriv_const j 0 y
    have h3 : covCurl B 0 = 0 := by
      funext j y
      simp [covCurl, h2, Ring.lie_def]
    have h4 : starTwo G (fun _ _ => 0) = 0 := starTwo_zero G
    simp [perturbedHessian, extendedHessian, starOne_zero, covDiv, h2, h3, h4, starTwo_zero,
      h1 q hq, Ring.lie_def]
  have h2 (q : ℍ[ℝ]) (hq : q ∈ V) : g q = 1 ∨ g q = -1 := by
    have h3 := Quaternion.star_eq_self.1 (sub_eq_zero.1 ((hw1 q hq).symm.trans (h1 q hq).1)).symm
    have h4 := hg.2 q hq
    rw [h3, Quaternion.norm_coe, Real.norm_eq_abs, abs_eq zero_le_one] at h4
    exact h4.imp (fun h4 => by rw [h3, h4, Quaternion.coe_one])
      fun h4 => by rw [h3, h4, Quaternion.coe_neg, Quaternion.coe_one]
  -- it is constant
  have h3 : Continuous fun x => ‖u x - 1‖ :=
    (hu.1.sub QuaternionBundle.isSmooth_one).continuous_norm
  have h4 (x : X) : ‖u x - 1‖ ∈ ({0, 2} : Set ℝ) := by
    have h5 : IsClosed {y : Cover I X | ‖u (proj y) - 1‖ ∈ ({0, 2} : Set ℝ)} :=
      (toFinite _).isClosed.preimage (h3.comp continuous_proj)
    have h6 := h5.closure_subset_iff.2 (fun y hy => ?_) (h.dense (lift x))
    · simpa only [mem_ofPred_eq, proj_lift] using h6
    · have h7 : u (proj y) = 1 ∨ u (proj y) = -1 := by rw [hu1 _ hy]; exact h2 _ hy
      rcases h7 with h7 | h7
      · simp [h7]
      · right
        rw [h7, mem_singleton_iff, ← neg_add', norm_neg, one_add_one_eq_two]
        exact (Quaternion.norm_coe 2).trans Real.norm_two
  by_cases hq : ∃ q ∈ V, g q = 1
  · obtain ⟨q, hq, h5⟩ := hq
    obtain ⟨x, rfl⟩ := h.subset_range hq
    refine Or.inl fun q' hq' => ?_
    obtain ⟨x', rfl⟩ := h.subset_range hq'
    have h6 := isPreconnected_univ.constant_of_mapsTo (toFinite _).isDiscrete h3.continuousOn
      (fun x _ => h4 x) (mem_univ x') (mem_univ x)
    rwa [hu1 x hq, h5, sub_self, norm_zero, norm_eq_zero, sub_eq_zero, hu1 x' hq'] at h6
  · exact Or.inr fun q hq' => (h2 q hq').resolve_left fun h5 => hq ⟨q, hq', h5⟩

end IsSphere

end FurtherProofs.Orbifold
