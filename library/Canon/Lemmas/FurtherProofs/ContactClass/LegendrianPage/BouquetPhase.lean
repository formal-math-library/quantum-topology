/-
Phases and distances on a bouquet of Legendrian loops.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.LegendrianBouquet
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.CurvePhase
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Phases on a bouquet

On a bouquet of Legendrian loops whose rays leave the common point in different directions of a
smooth disc, the phases of two points agree to third order in their distance, but for points on
different rays, which are as far from each other as from the common point.

## Main results

* `FurtherProofs.ContactClass.IsLegendrianBouquet.exists_phase_le`: the estimate.
-/

open scoped ContDiff Topology
open Set Filter ContactOpenBook ContactOpenBook.Ambient

noncomputable section

namespace FurtherProofs.ContactClass

/-- An immersion spreads nearby points. -/
theorem exists_le_norm_sub_of_injective {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] {X : F → E} {z₀ : F}
    (hX : ContDiffAt ℝ ∞ X z₀) (hX' : Function.Injective (fderiv ℝ X z₀)) :
    ∃ ε > 0, ∀ᶠ p : F × F in 𝓝 (z₀, z₀), ε * ‖p.1 - p.2‖ ≤ ‖X p.1 - X p.2‖ := by
  obtain ⟨K, hK, h⟩ := (fderiv ℝ X z₀ : F →ₗ[ℝ] E).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hX')
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(2 * K)⁻¹, by positivity, ?_⟩
  have h1 := (hX.hasStrictFDerivAt (by simp)).isLittleO.def (c := (2 * (K : ℝ))⁻¹) (by positivity)
  filter_upwards [h1] with p hp
  have h2 := h.le_mul_dist p.1 p.2
  rw [dist_eq_norm, dist_eq_norm, ← map_sub] at h2
  have h3 : ‖p.1 - p.2‖ ≤ K * ‖fderiv ℝ X z₀ (p.1 - p.2)‖ := h2
  have h4 := norm_le_norm_sub_add (fderiv ℝ X z₀ (p.1 - p.2)) (X p.1 - X p.2)
  rw [norm_sub_rev] at h4
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hp
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Points on two rays are as far from each other as from the origin. -/
theorem exists_le_norm_sub_ray {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ∃ ε > 0, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ε * (s + t) ≤ ‖(s : ℂ) * a - t * b‖ := by
  have h0 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  refine ⟨‖a - b‖ / 2, by positivity, fun s t hs ht => ?_⟩
  have h1 : ‖(s : ℂ) * a - t * b‖ ^ 2 = (s - t) ^ 2 + s * t * ‖a - b‖ ^ 2 := by
    have ha2 : a.re ^ 2 + a.im ^ 2 = 1 := by
      rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq, ha, one_pow]
    have hb2 : b.re ^ 2 + b.im ^ 2 = 1 := by
      rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq, hb, one_pow]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination (s ^ 2 - s * t) * ha2 + (t ^ 2 - s * t) * hb2
  have h2 : ‖a - b‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [ha, hb]; norm_num)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1]
  have h3 : ‖a - b‖ ^ 2 ≤ 4 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (s - t)) (sub_nonneg.2 h3)]

/-- A property that becomes weaker with a constant, and has a constant near each point of a compact
set, has one constant. -/
theorem exists_forall_of_locally {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {P : ℝ → X → Prop} (hmono : ∀ D D' x, D ≤ D' → P D x → P D' x)
    (hloc : ∀ x ∈ s, ∃ D, ∀ᶠ y in 𝓝[s] x, P D y) : ∃ D, ∀ x ∈ s, P D x := by
  refine hs.induction_on (p := fun t => ∃ D, ∀ x ∈ t, P D x) ⟨0, fun x hx => hx.elim⟩
    (fun t t' htt' ⟨D, hD⟩ => ⟨D, fun x hx => hD x (htt' hx)⟩)
    (fun t t' ⟨D, hD⟩ ⟨D', hD'⟩ => ⟨max D D', fun x hx => ?_⟩)
    fun x hx => ?_
  · rcases hx with h | h
    exacts [hmono _ _ x (le_max_left _ _) (hD x h), hmono _ _ x (le_max_right _ _) (hD' x h)]
  · obtain ⟨D, hD⟩ := hloc x hx
    exact ⟨_, hD, D, fun y hy => hy⟩

variable {N : ℕ} {A : Ambient N} {C δ : ℝ}

/-- **Phases on a bouquet.**  The phases of two points of a bouquet of Legendrian loops agree to
third order, or the two points are as far from each other as from the common point. -/
theorem IsLegendrianBouquet.exists_phase_le (hB : A.Bounds C δ) {κ : Type*} [Finite κ] [Nonempty κ]
    {c : κ → ℝ → Space N} {w : Space N} {X : ℂ → Space N} {a : κ × Bool → ℂ}
    (h : IsLegendrianBouquet A c w X a) :
    ∃ D, 1 ≤ D ∧ (∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |A.phase (c i u) (c k v)| ≤ D * ‖c k v - c i u‖ ^ 3 ∨
        ‖c i u - w‖ + ‖c k v - w‖ ≤ D * ‖c k v - c i u‖) ∧
      ∀ k, ∀ v ∈ Icc (0 : ℝ) 1, |A.phase w (c k v)| ≤ D * ‖c k v - w‖ ^ 3 := by
  have hcc : ∀ i, Continuous (c i) := fun i => (h.contDiff i).continuous
  have hphc : ∀ i k, Continuous fun p : ℝ × ℝ => A.phase (c i p.1) (c k p.2) := fun i k => by
    have e1 : Continuous fun u => A.a (c i u) := A.contDiffOn_a.continuousOn.comp_continuous (hcc i)
      fun u => A.subset_dom (h.mem_carrier i u)
    have e2 : Continuous fun u => fderiv ℝ A.a (c i u) :=
      (A.contDiffOn_a.continuousOn_fderiv_of_isOpen A.isOpen_dom (by simp)).comp_continuous (hcc i)
        fun u => A.subset_dom (h.mem_carrier i u)
    have e3 : Continuous fun p : ℝ × ℝ => c k p.2 - c i p.1 :=
      ((hcc k).comp continuous_snd).sub ((hcc i).comp continuous_fst)
    exact ((e1.comp continuous_fst).clm_apply e3).add
      ((((e2.comp continuous_fst).clm_apply e3).clm_apply e3).div_const 2)
  have hdc : ∀ i k, Continuous fun p : ℝ × ℝ => ‖c k p.2 - c i p.1‖ := fun i k =>
    (((hcc k).comp continuous_snd).sub ((hcc i).comp continuous_fst)).norm
  -- points of one loop with near parameters
  have hsame : ∀ i, ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ D, 0 ≤ D ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝[Icc 0 1 ×ˢ Icc 0 1] (u₀, u₀),
        |A.phase (c i p.1) (c i p.2)| ≤ D * ‖c i p.2 - c i p.1‖ ^ 3 := fun i u₀ hu₀ => by
    obtain ⟨D, r, hD, hr, h1⟩ :=
      exists_abs_phase_le hB (h.contDiff i) (h.mem_carrier i) (h.a_deriv i)
    obtain ⟨ε, hε, h2⟩ := exists_le_norm_sub_of_injective (h.contDiff i).contDiffAt (z₀ := u₀)
      (h.injective_fderiv_apply i hu₀)
    refine ⟨D / ε ^ 3, by positivity, ?_⟩
    have h3 := (show Continuous fun p : ℝ × ℝ => |p.2 - p.1| by
      fun_prop).continuousAt.eventually_lt_const (show |(u₀, u₀).2 - (u₀, u₀).1| < r by simpa)
    filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3, self_mem_nhdsWithin]
      with p hp hpr hpI
    refine (h1 p.1 hpI.1 p.2 hpI.2 hpr.le).trans ?_
    rw [norm_sub_rev, Real.norm_eq_abs, norm_sub_rev] at hp
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by positivity) hp 3
  -- different points
  have hfar : ∀ i k (u₀ v₀ : ℝ), c i u₀ ≠ c k v₀ → ∃ D, ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, v₀),
      |A.phase (c i p.1) (c k p.2)| ≤ D * ‖c k p.2 - c i p.1‖ ^ 3 := fun i k u₀ v₀ hne => by
    have h2 : 0 < ‖c k v₀ - c i u₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    refine ⟨(|A.phase (c i u₀) (c k v₀)| + 1) / (‖c k v₀ - c i u₀‖ / 2) ^ 3, ?_⟩
    filter_upwards [(hphc i k).abs.continuousAt.eventually_lt_const (lt_add_one _),
      (hdc i k).continuousAt.eventually_const_lt (half_lt_self h2)] with p hp hp'
    refine hp.le.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp'.le 3) (by positivity)
  -- the rays
  let e : Bool → ℝ := fun b => if b then 1 else 0
  let σ : Bool → ℝ → ℝ := fun b u => if b then 1 - u else u
  have he : ∀ u : ℝ, u = 0 ∨ u = 1 → ∃ b, u = e b := by
    rintro u (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hσ : ∀ b, Continuous (σ b) ∧ σ b (e b) = 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ σ b u := fun b => by
    cases b
    · exact ⟨continuous_id, rfl, fun u hu => hu.1⟩
    · exact ⟨continuous_sub_left 1, sub_self 1, fun u hu => sub_nonneg.2 hu.2⟩
  have hray' : ∀ i b, ∀ᶠ u in 𝓝 (e b), c i u = X (σ b u * a (i, b)) := fun i b => by
    cases b
    · exact (h.eq_ray i).mono fun u hu => hu.1
    · have h2 : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
        simpa using (continuous_sub_left (1 : ℝ)).tendsto 1
      filter_upwards [h2.eventually (h.eq_ray i)] with u hu
      simpa [σ] using hu.2
  have hrays : ∀ i k b b', (i, b) ≠ (k, b') → ∃ D,
      ∀ᶠ p : ℝ × ℝ in 𝓝[Icc 0 1 ×ˢ Icc 0 1] (e b, e b'),
        ‖c i p.1 - w‖ + ‖c k p.2 - w‖ ≤ D * ‖c k p.2 - c i p.1‖ := fun i k b b' hne => by
    have hX := h.contDiffAt.self_of_nhds
    obtain ⟨ε, hε, h2⟩ := exists_le_norm_sub_of_injective hX h.injective_fderiv
    obtain ⟨ε', hε', h3⟩ := exists_le_norm_sub_ray (h.norm_eq (i, b)) (h.norm_eq (k, b'))
      (h.injective.ne hne)
    obtain ⟨K, hK, h4⟩ := (hX.differentiableAt (by simp)).isBigO_sub.exists_pos
    have h4' := h4.bound
    have t1 : Tendsto (fun u : ℝ => (σ b u : ℂ) * a (i, b)) (𝓝 (e b)) (𝓝 0) := by
      have := ((Complex.continuous_ofReal.comp (hσ b).1).mul_const (a (i, b))).tendsto (e b)
      simpa [(hσ b).2.1] using this
    have t2 : Tendsto (fun u : ℝ => (σ b' u : ℂ) * a (k, b')) (𝓝 (e b')) (𝓝 0) := by
      have := ((Complex.continuous_ofReal.comp (hσ b').1).mul_const (a (k, b'))).tendsto (e b')
      simpa [(hσ b').2.1] using this
    refine ⟨K / (ε * ε'), ?_⟩
    have t3 : Tendsto (fun p : ℝ × ℝ => ((σ b p.1 : ℂ) * a (i, b), (σ b' p.2 : ℂ) * a (k, b')))
        (𝓝 (e b, e b')) (𝓝 (0, 0)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact t1.prodMap t2
    filter_upwards [nhdsWithin_le_nhds (t3.eventually h2),
      nhdsWithin_le_nhds ((continuous_fst.tendsto (e b, e b')).eventually (hray' i b)),
      nhdsWithin_le_nhds ((continuous_snd.tendsto (e b, e b')).eventually (hray' k b')),
      nhdsWithin_le_nhds ((continuous_fst.tendsto (e b, e b')).eventually (t1.eventually h4')),
      nhdsWithin_le_nhds ((continuous_snd.tendsto (e b, e b')).eventually (t2.eventually h4')),
      self_mem_nhdsWithin] with p hp1 hp2 hp3 hp4 hp5 hpI
    have hs := (hσ b).2.2 _ hpI.1
    have ht := (hσ b').2.2 _ hpI.2
    rw [h.disc_zero, sub_zero, norm_mul, h.norm_eq, mul_one, Complex.norm_real,
      Real.norm_of_nonneg] at hp4 hp5
    · rw [hp2, hp3, norm_sub_rev (X (σ b' p.2 * a (k, b'))) (X (σ b p.1 * a (i, b)))]
      have h5 := h3 _ _ hs ht
      have h6 := mul_le_mul_of_nonneg_left h5 hε.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc _ ≤ K * (σ b p.1 + σ b' p.2) * (ε * ε') :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = K * (ε * (ε' * (σ b p.1 + σ b' p.2))) := by ring
        _ ≤ K * _ := mul_le_mul_of_nonneg_left (h6.trans hp1) hK.le
    all_goals assumption
  have hmain : ∀ i k, ∃ D, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |A.phase (c i p.1) (c k p.2)| ≤ D * ‖c k p.2 - c i p.1‖ ^ 3 ∨
        ‖c i p.1 - w‖ + ‖c k p.2 - w‖ ≤ D * ‖c k p.2 - c i p.1‖ := fun i k => by
    refine exists_forall_of_locally (isCompact_Icc.prod isCompact_Icc) (fun D D' p hDD' h1 =>
      h1.imp (fun h1 => h1.trans (mul_le_mul_of_nonneg_right hDD' (by positivity)))
        fun h1 => h1.trans (mul_le_mul_of_nonneg_right hDD' (norm_nonneg _))) ?_
    rintro ⟨u₀, v₀⟩ ⟨hu₀, hv₀⟩
    by_cases h1 : c i u₀ = c k v₀
    · by_cases h2 : i = k ∧ u₀ = v₀
      · obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨D, -, hD⟩ := hsame i u₀ hu₀
        exact ⟨D, hD.mono fun p hp => Or.inl hp⟩
      · have hu : u₀ = 0 ∨ u₀ = 1 := by
          by_contra! h3
          exact h2 (h.eq_of_eq i k u₀ ⟨hu₀.1.lt_of_ne' h3.1, hu₀.2.lt_of_ne h3.2⟩ v₀ hv₀ h1)
        have hu' : c i u₀ = w := by rcases hu with rfl | rfl; exacts [h.apply_zero i, h.apply_one i]
        obtain ⟨b, rfl⟩ := he u₀ hu
        obtain ⟨b', rfl⟩ := he v₀ (h.eq_zero_or_one hv₀ (h1.symm.trans hu'))
        obtain ⟨D, hD⟩ := hrays i k b b' fun h3 => h2 (by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          exact ⟨rfl, rfl⟩)
        exact ⟨D, hD.mono fun p hp => Or.inr hp⟩
    · obtain ⟨D, hD⟩ := hfar i k u₀ v₀ h1
      exact ⟨D, nhdsWithin_le_nhds (hD.mono fun p hp => Or.inl hp)⟩
  have hmain' : ∀ k, ∃ D, ∀ v ∈ Icc (0 : ℝ) 1,
      |A.phase w (c k v)| ≤ D * ‖c k v - w‖ ^ 3 := fun k => by
    refine exists_forall_of_locally isCompact_Icc (fun D D' p hDD' h1 =>
      h1.trans (mul_le_mul_of_nonneg_right hDD' (by positivity))) fun v₀ hv₀ => ?_
    by_cases h1 : c k v₀ = w
    · obtain ⟨D, -, hD⟩ := hsame k v₀ hv₀
      have h2 : Tendsto (fun v : ℝ => (v₀, v)) (𝓝[Icc 0 1] v₀)
          (𝓝[Icc 0 1 ×ˢ Icc 0 1] (v₀, v₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) v₀).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun v hv => ⟨hv₀, hv⟩⟩
      refine ⟨D, (h2.eventually hD).mono fun v hv => ?_⟩
      rwa [h1] at hv
    · obtain ⟨D, hD⟩ := hfar k k 0 v₀ (by rw [h.apply_zero]; exact Ne.symm h1)
      refine ⟨D, nhdsWithin_le_nhds ?_⟩
      have h2 : Tendsto (fun v : ℝ => ((0 : ℝ), v)) (𝓝 v₀) (𝓝 (0, v₀)) :=
        Continuous.tendsto (by fun_prop) v₀
      filter_upwards [h2.eventually hD] with v hv
      rwa [h.apply_zero] at hv
  choose D hD using hmain
  choose D' hD' using hmain'
  obtain ⟨E, hE⟩ := Finite.exists_le fun p : κ × κ => D p.1 p.2
  obtain ⟨E', hE'⟩ := Finite.exists_le D'
  refine ⟨max 1 (max E E'), le_max_left _ _, fun i k u hu v hv => ?_, fun k v hv => ?_⟩
  · have h2 : D i k ≤ max 1 (max E E') :=
      (hE (i, k)).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (hD i k (u, v) ⟨hu, hv⟩).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
      fun h => h.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  · exact (hD' k v hv).trans (mul_le_mul_of_nonneg_right
      ((hE' k).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity))

end FurtherProofs.ContactClass
