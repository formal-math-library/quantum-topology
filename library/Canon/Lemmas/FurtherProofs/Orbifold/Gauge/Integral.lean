/-
The divergence theorem for orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Divergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local

/-!
# Integration by parts over orbifolds

A form with small support over an orbifold is a form over the manifold, for which the divergence
theorem is known.  A partition of unity carries it over to all forms with compact support, and the
Leibniz rule gives integration by parts for the sections of a metric bundle.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.integral_divergence_trivial`: the divergence theorem.
* `FurtherProofs.Orbifold.MetricBundle.integral_inner_divergence`: integration by parts.
-/

open Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (innerForm)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}

private theorem integrable_divergence {w : X → PiLp 2 fun _ : Fin n => ℝ}
    (hw : (trivial T ℝ).forms.IsSmooth w) (hc : HasCompactSupport w) :
    Integrable ((trivial T ℝ).divergence w) T.volume :=
  integrable_finsetSum _ fun i _ => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).integrable_comp
    (memLp_one_iff_integrable.1 (hw.memLp_deriv 1 hc i))

/-- The divergence theorem for forms with small support. -/
private theorem integral_divergence_of_isUniformized {w : X → PiLp 2 fun _ : Fin n => ℝ}
    (hw : (trivial T ℝ).forms.IsSmooth w) (hc : HasCompactSupport w) {W : Set (Cover I X)}
    {s : Finset (Move I X)} (h : IsUniformized W s) (hs : tsupport w ⊆ proj '' W) :
    ∫ x, (trivial T ℝ).divergence w x ∂T.volume = 0 := by
  have h1 := (InstantonKnot.MetricBundle.integral_divergence_trivial
    (hw.indicator_comp_proj hc h hs) (h.hasCompactSupport_indicator_comp_proj hc hs)).2
  have h2 : (InstantonKnot.MetricBundle.trivial T.cover ℝ).divergence (W.indicator (w ∘ proj)) =
      W.indicator ((trivial T ℝ).divergence w ∘ proj) := by
    funext y
    refine (Finset.sum_congr rfl fun i _ => congrArg (fun p : PiLp 2 fun _ : Fin n => ℝ => p i)
      (congrFun (hw.deriv_indicator_comp_proj hc h hs i) y)).trans ?_
    by_cases hy : y ∈ W
    · simp only [indicator_of_mem hy]
      rfl
    · simp only [indicator_of_notMem hy]
      exact Finset.sum_const_zero
  have h3 (x : X) (hx : x ∉ proj '' W) : (trivial T ℝ).divergence w x = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [deriv_eq_zero_of_notMem_tsupport i fun hx' => hx (hs hx')]; rfl
  rw [h2, integral_indicator h.isOpen.measurableSet] at h1
  have h4 := (T.setIntegral_comp_proj h (integrable_divergence hw hc).1).symm.trans h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h3] at h4
  rcases W.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp [h3]
  · obtain ⟨m, hm, -⟩ := h.surjOn hu ⟨hu, rfl⟩
    exact (smul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm))

/-- **The divergence theorem.** -/
theorem integral_divergence_trivial {w : X → PiLp 2 fun _ : Fin n => ℝ}
    (hw : (trivial T ℝ).forms.IsSmooth w) (hc : HasCompactSupport w) :
    Integrable ((trivial T ℝ).divergence w) T.volume ∧
      ∫ x, (trivial T ℝ).divergence w x ∂T.volume = 0 := by
  classical
  refine ⟨integrable_divergence hw hc, ?_⟩
  obtain ⟨t, W, s, ρ, hW, hρ, hρc, hρW, -, h1⟩ := exists_partition_isUniformized (I := I) hc
  have h2 : (fun x => (∑ i ∈ t, ρ i x) • w x) = w := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [h1 x hx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have h3 (t : Finset X) : IsSmoothFunction I fun x => ∑ i ∈ t, ρ i x :=
    ContMDiff.sum fun i _ => hρ i
  have h4 (t : Finset X) :
      ∫ x, (trivial T ℝ).divergence (fun x => (∑ i ∈ t, ρ i x) • w x) x ∂T.volume = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_smul]
      exact integral_eq_zero_of_ae (.of_forall fun x => Finset.sum_eq_zero fun i _ => by
        rw [deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport])]; rfl)
    | insert i t hi ih =>
      have h5 : (trivial T ℝ).forms.IsSmooth fun x => ρ i x • w x := hw.smul (hρ i)
      have h6 : (trivial T ℝ).forms.IsSmooth fun x => (∑ i ∈ t, ρ i x) • w x := hw.smul (h3 t)
      have h7 (x : X) : (trivial T ℝ).divergence (fun x => (∑ i ∈ insert i t, ρ i x) • w x) x =
          (trivial T ℝ).divergence (fun x => ρ i x • w x) x +
            (trivial T ℝ).divergence (fun x => (∑ i ∈ t, ρ i x) • w x) x := by
        simp only [Finset.sum_insert hi, add_smul, divergence,
          deriv_add (h5.isDiffAt x) (h6.isDiffAt x), PiLp.add_apply, Finset.sum_add_distrib]
      simp only [h7]
      rw [integral_add (integrable_divergence h5 (hc.smul_left (f := ρ i)))
        (integrable_divergence h6 (hc.smul_left (f := fun x => ∑ i ∈ t, ρ i x))), ih, add_zero]
      exact integral_divergence_of_isUniformized h5 (hc.smul_left (f := ρ i)) (hW i)
        ((tsupport_smul_subset_left (ρ i) w).trans (hρW i))
  have h5 := h4 t
  rwa [h2] at h5

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Integration by parts.** -/
theorem integral_inner_divergence (F : MetricBundle T V) {f : X → V}
    {a : X → PiLp 2 fun _ : Fin n => V} (hf : F.IsSmooth f) (ha : F.forms.IsSmooth a)
    (hc : HasCompactSupport f ∨ HasCompactSupport a) :
    ∫ x, ⟪f x, F.divergence a x⟫ ∂T.volume = -∫ x, ⟪F.gradient f x, a x⟫ ∂T.volume := by
  obtain ⟨K, hK, h0⟩ : ∃ K, IsCompact K ∧ ∀ x ∉ K, F.gradient f x = 0 ∧ f x = 0 ∨ a x = 0 :=
    hc.elim (fun h => ⟨_, h, fun x hx => .inl ⟨gradient_eq_zero_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport hx⟩⟩)
      fun h => ⟨_, h, fun x hx => .inr (image_eq_zero_of_notMem_tsupport hx)⟩
  have h := integral_divergence_trivial (F.isParallelPairing_innerForm.isSmooth hf ha)
    (HasCompactSupport.intro hK fun x hx => (h0 x hx).elim
      (fun h => by rw [h.2, map_zero, LinearMap.zero_apply]) fun h => by rw [h, map_zero])
  have hi : Integrable (fun x => ⟪F.gradient f x, a x⟫) T.volume :=
    Continuous.integrable_of_hasCompactSupport
      ((isSmooth_gradient hf).contMDiff_inner ha).continuous
      (HasCompactSupport.intro hK fun x hx => (h0 x hx).elim
        (fun h => by rw [h.1, inner_zero_left]) fun h => by rw [h, inner_zero_right])
  have e : ∀ x, ⟪f x, F.divergence a x⟫ =
      (trivial T ℝ).divergence (fun y => innerForm n V (f y) (a y)) x -
        ⟪F.gradient f x, a x⟫ := fun x => by
    rw [F.divergence_innerForm (hf.isDiffAt x) (ha.isDiffAt x)]
    exact (add_sub_cancel_left _ _).symm
  simp only [e]
  rw [integral_sub h.1 hi, h.2, zero_sub]

end FurtherProofs.Orbifold.MetricBundle
