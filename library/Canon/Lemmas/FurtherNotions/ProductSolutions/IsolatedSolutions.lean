/-
Isolated solutions over the product cobordism without a perturbation.
-/
import Canon.Lemmas.InstantonFloer.EndOperator
import Canon.Lemmas.FurtherNotions.ProductSolutions.ConstantSolution
import Canon.Lemmas.FurtherNotions.ProductSolutions.GaugeTransforms
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitSlices
import Canon.Lemmas.FurtherProofs.SingularForms.FlowLines
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge

/-!
# Isolated solutions over the product cobordism

The solutions over the product cobordism of a link with an arc are instantons over the cylinder over
an orbifold.  Without a perturbation an isolated one is a constant path of flat connections, up to a
gauge transformation, so it joins a flat connection to an equivalent one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isGaugeEquivalent_of_constant`: limits.
* `FurtherProofs.Orbifold.IsSphere.mem_cobordismGaugeOrbit_constant`: **isolated solutions**.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open MeasureTheory Filter SingularInstanton
open Set (univ)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (pathForm readForm readPath timeSlice component)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T}

/-- Connections that are gauge equivalent to a constant path have equivalent limits. -/
theorem QuaternionBundle.isGaugeEquivalent_of_constant {A : ℝ × X → FormSpace}
    {b B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : F.cylinder.IsGaugeEquivalent A (pathForm fun _ => b)) (hb : F.forms.IsSmooth b)
    (hB : F.forms.IsSmooth B) (hA : ∀ δ : ℝ, 0 < δ → ∃ t, ∀ x, ‖timeSlice A t x - B x‖ ≤ δ) :
    F.IsGaugeEquivalent b B := by
  obtain ⟨u, hu, rfl⟩ := h.symm
  refine isGaugeEquivalent_of_forall_exists hb hB fun η hη => ?_
  set c : ℝ≥0∞ := T.volume univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hc : c ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (measure_ne_top _ _)
  obtain ⟨t, ht⟩ := hA (η / (c.toReal + 1)) (div_pos hη (by positivity))
  rw [timeSlice_gaugeTransform hu.1] at ht
  refine ⟨fun y => u (t, y), ⟨hu.1.slice t, fun y => hu.2 (t, y)⟩,
    (eLpNorm_le_of_ae_bound (.of_forall ht)).trans ?_⟩
  have h1 : c * ENNReal.ofReal (η / (c.toReal + 1)) =
      ENNReal.ofReal (c.toReal * (η / (c.toReal + 1))) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  refine h1.trans_le ((ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [η.2, (ENNReal.toReal_nonneg : 0 ≤ c.toReal)]

variable {V : Set ℍ[ℝ]} {G R : Gram} {M β₁ β₀ : Form} {r : X → ℍ[ℝ]} {A : PairPath}
  {B : ℝ × X → FormSpace} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The norm of the one-form on a slice is at most that over the cylinder. -/
private theorem pairNorm_le_formNorm {x : ℍ[ℝ]} (hG : IsUnit (G x).det) (u : PairPath) (t : ℝ) :
    pairNorm G (0, (u t).2) x ≤ formNorm (fun _ x => productGram (G x)) u t x := by
  simp only [pairNorm, formNorm, (EndFraming.inv_det_symbol_productGram hG).1]
  refine Real.sqrt_le_sqrt ?_
  simp [productGram]

/-- A solution that is a constant path, up to a gauge transformation, has equivalent limits. -/
theorem IsSphere.isGaugeEquivalent_limits [CompactSpace (OrbifoldSpace.Cover I X)]
    (h : IsSphere V G M R F r)
    (h₁ : β₁ ∈ configurationSpace V G M) (h₀ : β₀ ∈ configurationSpace V G M)
    (hA : IsDecaying (fun _ => V) (formNorm fun _ x => productGram (G x))
      fun t => restrict V (A t - reference (fun _ => (0, M)) M M β₁ β₀ t))
    (hB : F.cylinder.IsConnection B) (hBA : ∀ p, r p.2 ∈ V → B p =
      readPath (fun _ x => productGram (R x)) (Prod.map id r) (A - fun _ => (0, M)) p)
    (hb : F.forms.IsSmooth b) (e : F.cylinder.IsGaugeEquivalent B (pathForm fun _ => b)) :
    F.IsGaugeEquivalent b (toForm V R r F (β₁ - M)) ∧
      F.IsGaugeEquivalent b (toForm V R r F (β₀ - M)) := by
  obtain ⟨κ, hκ, C, hC⟩ := hA
  have key {β : Form} (hβ : β ∈ configurationSpace V G M) {ε : ℝ} (hε : |ε| = 1)
      (hr : ∀ t, 2 ≤ t → reference (fun _ => (0, M)) M M β₁ β₀ (ε * t) = (0, β)) :
      F.IsGaugeEquivalent b (toForm V R r F (β - M)) := by
    have hs := (h.isConnection_toForm hβ).1
    refine QuaternionBundle.isGaugeEquivalent_of_constant e hb hs fun δ hδ => ?_
    have h1 : Tendsto (fun t : ℝ => C * Real.exp (-κ * t)) atTop (nhds (C * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul C
    rw [mul_zero] at h1
    obtain ⟨t, ht2, ht⟩ := ((eventually_ge_atTop 2).and (h1.eventually_le_const hδ)).exists
    have hs' := (hB.isConnectionPath_timeSlice.isConnection (ε * t)).1.sub hs
    refine ⟨ε * t, h.norm_le_of_forall hs' fun x hx => ?_⟩
    have h2 := hC (ε * t) (r x) hx
    rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)] at h2
    have h3 : timeSlice B (ε * t) x - toForm V R r F (β - M) x =
        readForm R r (restrict V
          (A (ε * t) - reference (fun _ => (0, M)) M M β₁ β₀ (ε * t))).2 x := by
      rw [hr t ht2, toForm_apply _ hx]
      refine PiLp.ext fun i => ?_
      simp [timeSlice, hBA (ε * t, x) hx, readPath, readForm, Fin.sum_univ_succ, productGram,
        component, restrict, hx, smul_sub]
    rw [h3, h.norm_readForm _ hx]
    have h4 : IsUnit (G (r x)).det := isUnit_iff_ne_zero.2 (Real.sqrt_pos.1
      (h.isReading.sqrt_det hx ▸ inv_pos.2 (h.isReading.det_pos hx))).ne'
    exact (pairNorm_le_formNorm h4 (fun t => restrict V
      (A t - reference (fun _ => (0, M)) M M β₁ β₀ t)) (ε * t)).trans (h2.trans ht)
  refine ⟨key h₁ (ε := -1) (by simp) fun t ht => ?_, key h₀ (ε := 1) (by simp) fun t ht => ?_⟩
  · simp [reference, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t),
      Real.smoothTransition.zero_of_nonpos (by linarith : -t - 1 ≤ 0)]
  · simp [reference, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : -t ≤ 0)]

/-- **Isolated solutions over the product cobordism** without a perturbation are constant in time,
up to a gauge transformation. -/
theorem IsSphere.mem_cobordismGaugeOrbit_constant {N : SliceDatum I} [ConnectedSpace N.Slice]
    [CompactSpace (OrbifoldSpace.Cover I N.Slice)] {r : N.Slice → ℍ[ℝ]}
    {B : ℝ × N.Slice → FormSpace} (h : IsSphere V G M R N.bundle r)
    (h₁ : β₁ ∈ configurationSpace V G M) (h₀ : β₀ ∈ configurationSpace V G M)
    (hA : IsDecaying (fun _ => V) (formNorm fun _ x => productGram (G x))
      fun t => restrict V (A t - reference (fun _ => (0, M)) M M β₁ β₀ t))
    (h0 : N.term = 0) (hN : N.term.IsRegular) (hB : N.term.IsInstanton B)
    (hb : ∃ K, ∀ p, ‖B p‖ ≤ K) (hBA : ∀ p, r p.2 ∈ V → B p =
      readPath (fun _ x => productGram (R x)) (Prod.map id r) (A - fun _ => (0, M)) p)
    (hD : Function.Bijective (N.bundle.cylinder.deformationOperator hB.isConnection hb)) :
    (fun _ => (0, β₁)) ∈ cobordismGaugeOrbit (fun _ => V) A ∧
      ∃ g ∈ gaugeGroup V, ∀ i, ∀ q ∈ V, gaugeTransform g β₁ i q = β₀ i q := by
  obtain ⟨b, hb', e⟩ := hB.exists_critical h0 hN hb hD
  obtain ⟨e₁, e₀⟩ := h.isGaugeEquivalent_limits h₁ h₀ hA hB.isConnection hBA hb'.1.1 e
  refine ⟨h.mem_cobordismGaugeOrbit hBA (fun p hp => ?_)
    (e.trans (SliceDatum.isGaugeEquivalent_constant e₁)),
      (h.isGaugeEquivalent_toForm_iff h₁ h₀).1 (e₁.symm.trans e₀)⟩
  refine PiLp.ext fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp [pathForm, readPath, component, productGram, Fin.sum_univ_succ]
  | succ i =>
    refine (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (toForm_apply _ hp)).trans ?_
    simp [readPath, readForm, component, productGram, Fin.sum_univ_succ]

end FurtherProofs.Orbifold
