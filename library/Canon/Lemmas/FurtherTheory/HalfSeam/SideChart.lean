/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.PointPush.Centre
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Charts of the pieces beside a seam crossing

A seam system reads the component beside a crossing as the plane without `0` and `1`, with the
seams on the real axis.  The chart is normalised here so that the crossed curve is at `0` and its
seam runs from `0` to `1`.
-/

open Filter Set Topology

noncomputable section

namespace Teichmuller.FurtherTheory

variable {S : Type*} [TopologicalSpace S]

/-- A smaller crossing chart avoids a closed set away from the crossing. -/
theorem exists_crossing_avoiding {A C K : Set S} (hK : IsClosed K) {φ : ℝ × ℝ → S}
    (hφ : IsOpenEmbedding φ) (h0 : φ (0, 0) ∉ K) (hA : φ ⁻¹' A = {p | p.2 = 0})
    (hC : φ ⁻¹' C = {p | p.1 = 0}) :
    ∃ φ' : ℝ × ℝ → S, IsOpenEmbedding φ' ∧ φ' (0, 0) = φ (0, 0) ∧ φ' ⁻¹' A = {p | p.2 = 0} ∧
      φ' ⁻¹' (C ∪ K) = {p | p.1 = 0} := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((hK.isOpen_compl.preimage hφ.continuous).mem_nhds h0)
  let u := OpenPartialHomeomorph.univBall (0 : ℝ) δ
  have hu : IsOpenEmbedding u := u.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hu0 : u 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hu_iff : ∀ t, u t = 0 ↔ t = 0 := fun t =>
    ⟨fun h => hu.injective (h.trans hu0.symm), fun h => h ▸ hu0⟩
  have hub : ∀ t, u t ∈ Metric.ball (0 : ℝ) δ := fun t => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ]
    exact u.map_source (by simp [u])
  refine ⟨fun p => φ (u p.1, u p.2), hφ.comp (hu.prodMap hu), by simp [hu0], ?_, ?_⟩
  · ext p
    have := Set.ext_iff.1 hA (u p.1, u p.2)
    simpa [hu_iff] using this
  · ext p
    have h1 := Set.ext_iff.1 hC (u p.1, u p.2)
    have h2 : φ (u p.1, u p.2) ∉ K := hball (by
      rw [← ball_prod_same]
      exact ⟨hub _, hub _⟩)
    simpa [hu_iff, h2] using h1

/-- A homeomorphism of the plane without `0` and `1` onto an open set is a chart. -/
theorem exists_chart_of_homeomorph {P : Set S} (hP : IsOpen P)
    (e : ({0, 1}ᶜ : Set ℂ) ≃ₜ P) :
    ∃ χ : OpenPartialHomeomorph S ℂ, χ.source = P ∧ χ.target = {0, 1}ᶜ ∧
      ∀ z : ({0, 1}ᶜ : Set ℂ), χ.symm z = e z := by
  have hO : IsOpen ({0, 1}ᶜ : Set ℂ) := (toFinite _).isClosed.isOpen_compl
  have hne : Nonempty ({0, 1}ᶜ : Set ℂ) := ⟨⟨2, by norm_num⟩⟩
  have h1 : IsOpenEmbedding fun w : ({0, 1}ᶜ : Set ℂ) => (e w : S) :=
    hP.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have h2 : IsOpenEmbedding ((↑) : ({0, 1}ᶜ : Set ℂ) → ℂ) := hO.isOpenEmbedding_subtypeVal
  refine ⟨(h1.toOpenPartialHomeomorph _).symm.trans' (h2.toOpenPartialHomeomorph _) (by simp),
    ?_, ?_, fun z => ?_⟩
  · rw [OpenPartialHomeomorph.trans'_source]
    simp only [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  · rw [OpenPartialHomeomorph.trans'_target, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      Subtype.range_coe]
  · rw [OpenPartialHomeomorph.trans'_symm_apply]
    simp only [OpenPartialHomeomorph.symm_symm, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    rw [h2.toOpenPartialHomeomorph_left_inv]

/-- The chart `χ` reads an open set as the plane without `0` and `1`, the set `A` in it as the real
axis. -/
structure IsSeamChart (A P : Set S) (χ : OpenPartialHomeomorph S ℂ) : Prop where
  source_eq : χ.source = P
  target_eq : χ.target = {0, 1}ᶜ
  mem_iff : ∀ x ∈ χ.source, x ∈ A ↔ (χ x).im = 0

variable {A P : Set S} {χ : OpenPartialHomeomorph S ℂ}

/-- Real involutions of the plane without `0` and `1` change seam charts. -/
theorem IsSeamChart.exists_comp (h : IsSeamChart A P χ) {f : ℂ → ℂ}
    (hf : ∀ w, w ≠ 0 → w ≠ 1 → f w ≠ 0 ∧ f w ≠ 1) (hff : ∀ w, f (f w) = w)
    (hc : ContinuousOn f {0, 1}ᶜ) (him : ∀ w, (f w).im = 0 ↔ w.im = 0) :
    ∃ χ', IsSeamChart A P χ' ∧ ∀ x, χ' x = f (χ x) := by
  have hO : IsOpen ({0, 1}ᶜ : Set ℂ) := (toFinite _).isClosed.isOpen_compl
  have hmaps : MapsTo f {0, 1}ᶜ {0, 1}ᶜ := fun w hw => by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw ⊢
    exact hf w hw.1 hw.2
  let θ : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := f
      invFun := f
      source := {0, 1}ᶜ
      target := {0, 1}ᶜ
      map_source' := hmaps
      map_target' := hmaps
      left_inv' := fun w _ => hff w
      right_inv' := fun w _ => hff w
      open_source := hO
      open_target := hO
      continuousOn_toFun := hc
      continuousOn_invFun := hc }
  refine ⟨χ.trans' θ h.target_eq, ⟨h.source_eq, rfl, fun x hx => ?_⟩, fun x => rfl⟩
  rw [h.mem_iff x hx]
  exact (him _).symm

/-- The seam chart `χ` has the crossed curve at `0`, its seam between `0` and `1`, and the upper
side of the seam above. -/
structure IsSideChart (A P : Set S) (φ : ℝ × ℝ → S) (χ : OpenPartialHomeomorph S ℂ) : Prop
    extends IsSeamChart A P χ where
  im_pos : ∀ t s, 0 < t → 0 < s → 0 < (χ (φ (t, s))).im
  im_neg : ∀ t s, 0 < t → s < 0 → (χ (φ (t, s))).im < 0
  re_mem : ∀ t, 0 < t → (χ (φ (t, 0))).re ∈ Ioo (0 : ℝ) 1
  tendsto : Tendsto (fun t => χ (φ (t, 0))) (𝓝[>] 0) (𝓝 0)

variable {φ : ℝ × ℝ → S} (hφ : IsOpenEmbedding φ) (hA : φ ⁻¹' A = {p | p.2 = 0})
  (hP : ∀ t s, 0 < t → φ (t, s) ∈ P)

include hφ hA hP

/-- The seam in a chart is a real function. -/
theorem IsSeamChart.exists_seam (h : IsSeamChart A P χ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Function.Injective f ∧ (∀ u, f u ≠ 0 ∧ f u ≠ 1) ∧
      ∀ u, χ (φ (Real.exp u, 0)) = f u := by
  have hs : ∀ u, φ (Real.exp u, 0) ∈ χ.source := fun u => h.source_eq ▸ hP _ _ (Real.exp_pos u)
  have hre : ∀ u, χ (φ (Real.exp u, 0)) = ((χ (φ (Real.exp u, 0))).re : ℂ) := fun u =>
    Complex.ext (by simp) (by
      rw [Complex.ofReal_im]
      exact (h.mem_iff _ (hs u)).1 (hA.symm.subset (show (Real.exp u, (0 : ℝ)).2 = 0 from rfl)))
  refine ⟨fun u => (χ (φ (Real.exp u, 0))).re, ?_, fun u v huv => ?_, fun u => ?_, hre⟩
  · exact Complex.continuous_re.comp (χ.continuousOn.comp_continuous
      (hφ.continuous.comp (by fun_prop)) hs)
  · have e : χ (φ (Real.exp u, 0)) = χ (φ (Real.exp v, 0)) := by
      rw [hre u, hre v]
      exact congrArg _ huv
    exact Real.exp_injective (congrArg Prod.fst (hφ.injective (χ.injOn (hs u) (hs v) e)))
  · have ht := χ.map_source (hs u)
    rw [h.target_eq, hre u] at ht
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ht
    exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩

omit hφ hA hP in
/-- The real involutions used. -/
theorem IsSeamChart.exists_one_sub (h : IsSeamChart A P χ) :
    ∃ χ', IsSeamChart A P χ' ∧ ∀ x, χ' x = 1 - χ x :=
  h.exists_comp (f := fun w => 1 - w)
    (fun w h0 h1 => ⟨sub_ne_zero.2 (Ne.symm h1), fun e => h0 (by linear_combination -e)⟩)
    (fun w => by ring) (by fun_prop) (fun w => by simp)

omit hφ hA hP in
theorem IsSeamChart.exists_inv (h : IsSeamChart A P χ) :
    ∃ χ', IsSeamChart A P χ' ∧ ∀ x, χ' x = (χ x)⁻¹ :=
  h.exists_comp (f := fun w => w⁻¹) (fun w h0 h1 => ⟨inv_ne_zero h0, by simpa using h1⟩)
    (fun w => inv_inv w) (continuousOn_inv₀.mono fun w hw => by simp_all) (fun w => by
      rw [Complex.inv_im, div_eq_zero_iff, neg_eq_zero, Complex.normSq_eq_zero, or_iff_left_iff_imp]
      rintro rfl
      rfl)

omit hφ hA hP in
theorem IsSeamChart.exists_conj (h : IsSeamChart A P χ) :
    ∃ χ', IsSeamChart A P χ' ∧ ∀ x, χ' x = (starRingEnd ℂ) (χ x) :=
  h.exists_comp (f := starRingEnd ℂ) (fun w h0 h1 => ⟨by simpa using h0, fun e => h1 (by
      simpa using congrArg (starRingEnd ℂ) e)⟩)
    (fun w => by simp) (Complex.continuous_conj.continuousOn) (fun w => by simp)

/-- Some chart has the seam between `0` and `1`. -/
theorem IsSeamChart.exists_between (h : IsSeamChart A P χ) :
    ∃ (χ' : OpenPartialHomeomorph S ℂ) (f : ℝ → ℝ), IsSeamChart A P χ' ∧ Continuous f ∧
      Function.Injective f ∧ (∀ u, f u ∈ Ioo (0 : ℝ) 1) ∧ ∀ u, χ' (φ (Real.exp u, 0)) = f u := by
  obtain ⟨f, hf, hfi, hf01, hχ⟩ := h.exists_seam hφ hA hP
  have hlt : ∀ a, (∀ u, f u ≠ a) → (∀ u, f u < a) ∨ ∀ u, a < f u := fun a ha => by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨u, hu⟩, v, hv⟩ := hcon
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨v, hv⟩ ⟨u, hu⟩
    exact ha w hw
  rcases hlt 0 fun u => (hf01 u).1 with h0 | h0
  · obtain ⟨χ₁, h₁, e₁⟩ := h.exists_one_sub
    obtain ⟨χ₂, h₂, e₂⟩ := h₁.exists_inv
    refine ⟨χ₂, fun u => (1 - f u)⁻¹, h₂,
      (by fun_prop : Continuous fun u => 1 - f u).inv₀ fun u => by linarith [h0 u],
      fun u v huv => hfi (by have := inv_injective huv; linarith), fun u => ⟨?_, ?_⟩, fun u => ?_⟩
    · exact inv_pos.2 (by linarith [h0 u])
    · exact inv_lt_one_of_one_lt₀ (by linarith [h0 u])
    · rw [e₂, e₁, hχ]
      push_cast
      ring
  rcases hlt 1 fun u => (hf01 u).2 with h1 | h1
  · exact ⟨χ, f, h, hf, hfi, fun u => ⟨h0 u, h1 u⟩, hχ⟩
  · obtain ⟨χ₂, h₂, e₂⟩ := h.exists_inv
    refine ⟨χ₂, fun u => (f u)⁻¹, h₂, hf.inv₀ fun u => (hf01 u).1,
      fun u v huv => hfi (inv_injective huv), fun u => ⟨inv_pos.2 (h0 u),
      inv_lt_one_of_one_lt₀ (h1 u)⟩, fun u => ?_⟩
    rw [e₂, hχ]
    push_cast
    ring

/-- Some chart has the seam from `0` to `1`. -/
theorem IsSeamChart.exists_tendsto [T2Space S] (h : IsSeamChart A P χ) (h0 : φ (0, 0) ∉ P) :
    ∃ χ' : OpenPartialHomeomorph S ℂ, IsSeamChart A P χ' ∧
      (∀ t, 0 < t → (χ' (φ (t, 0))).re ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto (fun t => χ' (φ (t, 0))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨χ₁, f, h₁, hf, hfi, hf01, hχ⟩ := h.exists_between hφ hA hP
  obtain ⟨L, hL⟩ : ∃ L, Tendsto f atBot (𝓝 L) := by
    rcases hf.strictMono_of_inj hfi with hm | hm
    · exact ⟨_, tendsto_atBot_ciInf hm.monotone ⟨0, by rintro _ ⟨u, rfl⟩; exact (hf01 u).1.le⟩⟩
    · exact ⟨_, tendsto_atBot_ciSup hm.antitone ⟨1, by rintro _ ⟨u, rfl⟩; exact (hf01 u).2.le⟩⟩
  have hL01 : L = 0 ∨ L = 1 := by
    by_contra hcon
    push Not at hcon
    have hmem : (L : ℂ) ∈ χ₁.target := by
      rw [h₁.target_eq]
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact_mod_cast hcon
    have h1 : Tendsto (fun u => χ₁.symm (f u)) atBot (𝓝 (χ₁.symm L)) :=
      (χ₁.continuousAt_symm hmem).tendsto.comp ((Complex.continuous_ofReal.tendsto L).comp hL)
    have h2 : Tendsto (fun u => φ (Real.exp u, 0)) atBot (𝓝 (φ (0, 0))) :=
      (hφ.continuous.tendsto _).comp (Real.tendsto_exp_atBot.prodMk_nhds tendsto_const_nhds)
    have e := tendsto_nhds_unique (h2.congr fun u => by
      rw [← hχ, χ₁.left_inv (h₁.source_eq ▸ hP _ _ (Real.exp_pos u))]) h1
    exact h0 (e ▸ h₁.source_eq ▸ χ₁.map_target hmem)
  have key : ∀ {χ' : OpenPartialHomeomorph S ℂ} {f' : ℝ → ℝ},
      (∀ u, f' u ∈ Ioo (0 : ℝ) 1) → (∀ u, χ' (φ (Real.exp u, 0)) = f' u) →
      Tendsto f' atBot (𝓝 0) → (∀ t, 0 < t → (χ' (φ (t, 0))).re ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto (fun t => χ' (φ (t, 0))) (𝓝[>] 0) (𝓝 0) := by
    intro χ' f' h1 h2 h3
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [← Real.exp_log ht, h2, Complex.ofReal_re]
      exact h1 _
    · rw [← Real.map_exp_atBot, tendsto_map'_iff]
      have := (Complex.continuous_ofReal.tendsto 0).comp h3
      rw [Complex.ofReal_zero] at this
      exact this.congr fun u => (h2 u).symm
  rcases hL01 with rfl | rfl
  · exact ⟨χ₁, h₁, key hf01 hχ hL⟩
  · obtain ⟨χ₂, h₂, e₂⟩ := h₁.exists_one_sub
    refine ⟨χ₂, h₂, key (f' := fun u => 1 - f u) (fun u => ⟨by linarith [(hf01 u).2],
      by linarith [(hf01 u).1]⟩) (fun u => ?_) ?_⟩
    · rw [e₂, hχ]
      push_cast
      ring
    · simpa using hL.const_sub 1

/-- **The normalised chart** of the piece beside a crossing. -/
theorem IsSeamChart.exists_isSideChart [T2Space S] (h : IsSeamChart A P χ) (h0 : φ (0, 0) ∉ P) :
    ∃ χ', IsSideChart A P φ χ' := by
  obtain ⟨χ₁, h₁, hre, hlim⟩ := h.exists_tendsto hφ hA hP h0
  have hs : ∀ t s, 0 < t → φ (t, s) ∈ χ₁.source := fun t s ht => h₁.source_eq ▸ hP t s ht
  have hne : ∀ t s, 0 < t → s ≠ 0 → (χ₁ (φ (t, s))).im ≠ 0 := fun t s ht hs0 e =>
    hs0 (hA.subset ((h₁.mem_iff _ (hs t s ht)).2 e))
  have hcont : ∀ K ⊆ {p : ℝ × ℝ | 0 < p.1}, ContinuousOn (fun p => (χ₁ (φ p)).im) K :=
    fun K hK => Complex.continuous_im.comp_continuousOn
      (χ₁.continuousOn.comp hφ.continuous.continuousOn fun p hp => hs p.1 p.2 (hK hp))
  -- the sign on one side of the seam
  have hside : ∀ K ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ≠ 0}, IsPreconnected K →
      (∀ p ∈ K, 0 < (χ₁ (φ p)).im) ∨ ∀ p ∈ K, (χ₁ (φ p)).im < 0 := by
    intro K hK hKp
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨p, hp, hp0⟩ := hKp.intermediate_value ha hb (hcont K fun p hp => (hK hp).1) ⟨ha', hb'⟩
    exact hne p.1 p.2 (hK hp).1 (hK hp).2 hp0
  have hconv : ∀ {I : Set ℝ}, Convex ℝ I → IsPreconnected (Ioi (0 : ℝ) ×ˢ I) := fun hI =>
    ((convex_Ioi 0).prod hI).isPreconnected
  have hup := hside (Ioi 0 ×ˢ Ioi 0) (fun p hp => ⟨hp.1, hp.2.ne'⟩) (hconv (convex_Ioi 0))
  have hdn := hside (Ioi 0 ×ˢ Iio 0) (fun p hp => ⟨hp.1, hp.2.ne⟩) (hconv (convex_Iio 0))
  -- the image of the side is open, so both signs occur
  have hopen : ∀ σ : ℝ, |σ| = 1 → ∃ t s, 0 < t ∧ 0 < σ * (χ₁ (φ (t, s))).im := by
    intro σ hσ
    have hO : IsOpen (χ₁ '' (φ '' {p | 0 < p.1})) := by
      refine χ₁.isOpen_image_of_subset_source
        (hφ.isOpenMap _ (isOpen_lt continuous_const continuous_fst)) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hs p.1 p.2 hp
    have h1 : χ₁ (φ (1, 0)) ∈ χ₁ '' (φ '' {p | 0 < p.1}) :=
      mem_image_of_mem _ (mem_image_of_mem _ (show (0 : ℝ) < 1 from one_pos))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ h1
    have him : (χ₁ (φ (1, 0))).im = 0 := (h₁.mem_iff _ (hs 1 0 one_pos)).1 (hA.symm.subset rfl)
    have hmem : χ₁ (φ (1, 0)) + ((ε / 2 * σ : ℝ) : ℂ) * Complex.I ∈
        Metric.ball (χ₁ (φ (1, 0))) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, norm_mul, Real.norm_eq_abs σ, hσ, mul_one,
        Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    obtain ⟨-, ⟨p, hp, rfl⟩, e⟩ := hball hmem
    refine ⟨p.1, p.2, hp, ?_⟩
    have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    rw [e, Complex.add_im, him, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      mul_left_comm, hσσ, mul_one]
    exact half_pos hε
  have hzero : ∀ t, 0 < t → (χ₁ (φ (t, 0))).im = 0 := fun t ht =>
    (h₁.mem_iff _ (hs t 0 ht)).1 (hA.symm.subset rfl)
  have hboth : ∀ σ : ℝ, |σ| = 1 → (∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), σ * (χ₁ (φ p)).im < 0) →
      (∀ p ∈ Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ), σ * (χ₁ (φ p)).im < 0) → False := by
    intro σ hσ h1 h2
    obtain ⟨t, s, ht, hts⟩ := hopen σ hσ
    rcases lt_trichotomy s 0 with hs0 | rfl | hs0
    · exact lt_asymm hts (h2 (t, s) ⟨ht, hs0⟩)
    · rw [hzero t ht, mul_zero] at hts
      exact lt_irrefl _ hts
    · exact lt_asymm hts (h1 (t, s) ⟨ht, hs0⟩)
  rcases hup with hup | hup <;> rcases hdn with hdn | hdn
  · exact (hboth (-1) (by simp) (fun p hp => by linarith [hup p hp])
      fun p hp => by linarith [hdn p hp]).elim
  · exact ⟨χ₁, h₁, fun t s ht hs => hup (t, s) ⟨ht, hs⟩, fun t s ht hs => hdn (t, s) ⟨ht, hs⟩, hre,
      hlim⟩
  · obtain ⟨χ₂, h₂, e₂⟩ := h₁.exists_conj
    refine ⟨χ₂, h₂, fun t s ht hs => ?_, fun t s ht hs => ?_, fun t ht => ?_, ?_⟩
    · rw [e₂, Complex.conj_im]
      linarith [hup (t, s) ⟨ht, hs⟩]
    · rw [e₂, Complex.conj_im]
      linarith [hdn (t, s) ⟨ht, hs⟩]
    · rw [e₂, Complex.conj_re]
      exact hre t ht
    · simp only [e₂]
      have := (Complex.continuous_conj.tendsto 0).comp hlim
      rwa [map_zero] at this
  · exact (hboth 1 abs_one (fun p hp => by linarith [hup p hp])
      fun p hp => by linarith [hdn p hp]).elim

end Teichmuller.FurtherTheory
