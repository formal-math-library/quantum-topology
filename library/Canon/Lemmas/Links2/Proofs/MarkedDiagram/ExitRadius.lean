import Canon.Lemmas.Manifold.RadialGraph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Discs left once by finitely many curves

A smooth curve may leave the closed unit ball tangentially and then meet every slightly larger
round ball many times.  There are however star-shaped neighbourhoods of the ball, as close to it as
one likes, which finitely many given curves leave exactly once, and a diffeomorphism of the space
carries them back to the unit ball.

This is used to compare the moves of marked diagrams: the official ones take place in any disc that
contains nothing but the arcs of the move, those of the proofs in discs which the arcs enter and
leave once.

## Main definitions and results

* `Published2.Links.MarkedDiagram.IsExit`: a curve which leaves the closed unit ball.
* `Published2.Links.MarkedDiagram.exists_isExit`: smooth curves leave the ball in this sense.
* `Published2.Links.MarkedDiagram.exists_adapted_family`: the diffeomorphism.
-/

open Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Published2.Links.MarkedDiagram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The direction of a point. -/
noncomputable def direction (x : V) : V := ‖x‖⁻¹ • x

/-- Near a direction which a curve does not take on a compact set of times, the curve takes no
direction on this set. -/
theorem eventually_direction_ne {c : ℝ → V} {K : Set ℝ} (hK : IsCompact K) (hc : ContinuousOn c K)
    (h0 : ∀ t ∈ K, c t ≠ 0) {u₀ : V} (hu : ∀ t ∈ K, direction (c t) ≠ u₀) :
    ∀ᶠ u in 𝓝 u₀, ∀ t ∈ K, direction (c t) ≠ u := by
  have hd : ContinuousOn (fun t => direction (c t)) K :=
    (hc.norm.inv₀ fun t ht => norm_ne_zero_iff.2 (h0 t ht)).smul hc
  have hcl := (hK.image_of_continuousOn hd).isClosed
  have hu₀ : u₀ ∉ (fun t => direction (c t)) '' K := by
    rintro ⟨t, ht, e⟩
    exact hu t ht e
  filter_upwards [hcl.isOpen_compl.mem_nhds hu₀] with u hu' t ht e
  exact hu' ⟨t, ht, e⟩

/-- The curve `c` leaves the closed unit ball at the time `0`, for good until the time `η`, and the
function `‖x‖ + ℓ x` increases along it. -/
structure IsExit (c : ℝ → V) (ℓ : V →L[ℝ] ℝ) (η : ℝ) : Prop where
  continuousOn : ContinuousOn c (Icc 0 η)
  norm_zero : ‖c 0‖ = 1
  one_lt_norm : ∀ t ∈ Ioc 0 η, 1 < ‖c t‖
  norm_lt : ‖ℓ‖ < 1
  strictMonoOn : StrictMonoOn (fun t => ‖c t‖ + ℓ (c t)) (Icc 0 η)

/-- The radii in the direction `u` which separate the times before `τ` from those after `τ`. -/
def separatingRadii (c : ℝ → V) (η τ : ℝ) (u : V) : Set ℝ :=
  {v | ∀ t ∈ Icc 0 η, direction (c t) = u →
    (t < τ → ‖c t‖ < v) ∧ (t = τ → ‖c t‖ = v) ∧ (τ < t → v < ‖c t‖)}

namespace IsExit

variable {c : ℝ → V} {ℓ : V →L[ℝ] ℝ} {η τ δ : ℝ}

/-- The curve stays outside the open unit ball. -/
theorem one_le_norm (h : IsExit c ℓ η) {t : ℝ} (ht : t ∈ Icc 0 η) : 1 ≤ ‖c t‖ := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact h.norm_zero.ge
  · exact (h.one_lt_norm t ⟨h0, ht.2⟩).le

/-- A functional of norm less than one adds little to the distance from the origin. -/
theorem one_add_pos (h : IsExit c ℓ η) {u : V} (hu : ‖u‖ = 1) : 0 < 1 + ℓ u := by
  have h1 := ℓ.le_opNorm u
  rw [hu, mul_one, Real.norm_eq_abs] at h1
  linarith [neg_abs_le (ℓ u), h.norm_lt]

/-- A direction is a unit vector. -/
theorem norm_direction {x : V} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- A point is the multiple of its direction by its distance from the origin. -/
theorem norm_smul_direction {x : V} (hx : x ≠ 0) : ‖x‖ • direction x = x := by
  rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- The curve avoids the origin. -/
theorem ne_zero (h : IsExit c ℓ η) {t : ℝ} (ht : t ∈ Icc 0 η) : c t ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans_le (h.one_le_norm ht))

/-- The increasing function in terms of the distance and the direction. -/
theorem norm_add_eq {x : V} (hx : x ≠ 0) : ‖x‖ + ℓ x = ‖x‖ * (1 + ℓ (direction x)) := by
  conv_lhs => rw [← norm_smul_direction hx]
  rw [map_smul, norm_smul, norm_norm, norm_direction hx, smul_eq_mul]
  ring

/-- Two times with the same direction are ordered as the distances from the origin. -/
theorem norm_lt_norm (h : IsExit c ℓ η) {s t : ℝ} (hs : s ∈ Icc 0 η) (ht : t ∈ Icc 0 η)
    (hd : direction (c s) = direction (c t)) (hst : s < t) : ‖c s‖ < ‖c t‖ := by
  have key := h.strictMonoOn hs ht hst
  simp only at key
  rw [norm_add_eq (h.ne_zero hs), norm_add_eq (h.ne_zero ht), hd] at key
  exact lt_of_mul_lt_mul_right key (h.one_add_pos (norm_direction (h.ne_zero ht))).le

/-- Locally a radius separates the times before `τ` from those after `τ`. -/
theorem exists_local_radius (h : IsExit c ℓ η) (hτ : τ ∈ Ioo 0 η)
    (hδ : ∀ t ∈ Icc 0 τ, ‖c t‖ < 1 + δ) {u₀ : V} (hu₀ : ‖u₀‖ = 1) :
    ∃ U ∈ 𝓝 u₀, ∃ g : V → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ u ∈ U, ‖u‖ = 1 →
      g u ∈ Ioo 1 (1 + δ) ∧ g u ∈ separatingRadii c η τ u := by
  have hτI : τ ∈ Icc 0 η := Ioo_subset_Icc_self hτ
  by_cases hd : direction (c τ) = u₀
  · -- the level set of the increasing function
    let g : V → ℝ := fun u => (‖c τ‖ + ℓ (c τ)) / (1 + ℓ u)
    have hgd : ∀ u, 1 + ℓ u ≠ 0 → ContDiffAt ℝ ∞ g u := fun u hu =>
      contDiffAt_const.div (contDiffAt_const.add ℓ.contDiff.contDiffAt) hu
    have h1 : 0 < 1 + ℓ u₀ := h.one_add_pos hu₀
    have hg₀ : g u₀ = ‖c τ‖ := by
      simp only [g]
      rw [norm_add_eq (h.ne_zero hτI), hd, mul_div_cancel_right₀ _ h1.ne']
    have hev : ∀ᶠ u in 𝓝 u₀, 0 < 1 + ℓ u ∧ g u ∈ Ioo 1 (1 + δ) :=
      ((continuous_const.add ℓ.continuous).continuousAt.eventually (lt_mem_nhds h1)).and
        ((hgd u₀ h1.ne').continuousAt.eventually (isOpen_Ioo.mem_nhds (by
          rw [hg₀]
          exact ⟨h.one_lt_norm τ ⟨hτ.1, hτ.2.le⟩, hδ τ ⟨hτ.1.le, le_rfl⟩⟩)))
    refine ⟨_, hev, g, fun u hu => (hgd u hu.1.ne').contDiffWithinAt, fun u hu hu1 =>
      ⟨hu.2, fun t ht e => ?_⟩⟩
    have key : ‖c t‖ = (‖c t‖ + ℓ (c t)) / (1 + ℓ u) := by
      rw [norm_add_eq (h.ne_zero ht), e, mul_div_cancel_right₀ _ hu.1.ne']
    refine ⟨fun hlt => ?_, fun heq => ?_, fun hlt => ?_⟩
    · rw [key]
      exact div_lt_div_of_pos_right (h.strictMonoOn ht hτI hlt) hu.1
    · rw [key, heq]
    · rw [key]
      exact div_lt_div_of_pos_right (h.strictMonoOn hτI ht hlt) hu.1
  · -- a constant radius
    have hsub₁ : Icc 0 τ ⊆ Icc 0 η := Icc_subset_Icc_right hτ.2.le
    have hsub₂ : Icc τ η ⊆ Icc 0 η := Icc_subset_Icc_left hτ.1.le
    have hcl : ∀ {a b : ℝ}, Icc a b ⊆ Icc 0 η → ∀ {t : Set V}, IsClosed t →
        IsCompact (Icc a b ∩ c ⁻¹' t) := fun hab t ht =>
      isCompact_Icc.of_isClosed_subset ((h.continuousOn.mono hab).preimage_isClosed_of_isClosed
        isClosed_Icc ht) inter_subset_left
    have hray : IsClosed {x : V | x = ‖x‖ • u₀} :=
      isClosed_eq continuous_id (continuous_norm.smul continuous_const)
    have hmem : ∀ {t}, t ∈ Icc 0 η → (direction (c t) = u₀ ↔ c t ∈ {x : V | x = ‖x‖ • u₀}) := by
      intro t ht
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [mem_ofPred_eq, ← e, norm_smul_direction (h.ne_zero ht)]
      · rw [mem_ofPred_eq] at e
        rw [direction]
        conv_lhs => rw [e]
        rw [smul_smul, norm_smul, hu₀, norm_norm, mul_one,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.ne_zero ht)), one_smul]
    obtain ⟨v, hv, hv₁, hv₂⟩ : ∃ v ∈ Ioo 1 (1 + δ),
        (∀ t ∈ Icc 0 τ, direction (c t) = u₀ → ‖c t‖ < v) ∧
          ∀ t ∈ Icc τ η, direction (c t) = u₀ → v < ‖c t‖ := by
      have hS : ∀ {a b : ℝ}, Icc a b ⊆ Icc 0 η → ∀ r : ℝ,
          IsCompact (insert r ((fun t => ‖c t‖) '' (Icc a b ∩ c ⁻¹' {x : V | x = ‖x‖ • u₀}))) :=
        fun hab r => ((hcl hab hray).image_of_continuousOn
          (h.continuousOn.norm.mono (inter_subset_left.trans hab))).insert r
      obtain ⟨a, ha, ha'⟩ := (hS hsub₁ 1).exists_isGreatest (insert_nonempty _ _)
      obtain ⟨b, hb, hb'⟩ := (hS hsub₂ (1 + δ)).exists_isLeast (insert_nonempty _ _)
      have hab : a < b := by
        rcases ha with rfl | ⟨s, hs, rfl⟩ <;> rcases hb with rfl | ⟨t, ht, rfl⟩
        · simpa [h.norm_zero] using hδ 0 ⟨le_rfl, hτ.1.le⟩
        · exact h.one_lt_norm t ⟨hτ.1.trans_le ht.1.1, ht.1.2⟩
        · exact hδ s hs.1
        · have hs' := (hmem (hsub₁ hs.1)).2 hs.2
          refine h.norm_lt_norm (hsub₁ hs.1) (hsub₂ ht.1)
            (hs'.trans ((hmem (hsub₂ ht.1)).2 ht.2).symm)
            ((lt_of_le_of_ne hs.1.2 ?_).trans_le ht.1.1)
          rintro rfl
          exact hd hs'
      have h1 : 1 ≤ a := ha' (mem_insert _ _)
      have h2 : b ≤ 1 + δ := hb' (mem_insert _ _)
      refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, fun t ht e => ?_, fun t ht e => ?_⟩
      · have : ‖c t‖ ≤ a := ha' (mem_insert_of_mem _ ⟨t, ⟨ht, (hmem (hsub₁ ht)).1 e⟩, rfl⟩)
        linarith
      · have : b ≤ ‖c t‖ := hb' (mem_insert_of_mem _ ⟨t, ⟨ht, (hmem (hsub₂ ht)).1 e⟩, rfl⟩)
        linarith
    have hK₁ := eventually_direction_ne (c := c) (u₀ := u₀)
      (hcl hsub₁ (isClosed_le continuous_const continuous_norm : IsClosed {x : V | v ≤ ‖x‖}))
      (h.continuousOn.mono (inter_subset_left.trans hsub₁)) (fun t ht => h.ne_zero (hsub₁ ht.1))
      fun t ht e => (hv₁ t ht.1 e).not_ge ht.2
    have hK₂ := eventually_direction_ne (c := c) (u₀ := u₀)
      (hcl hsub₂ (isClosed_le continuous_norm continuous_const : IsClosed {x : V | ‖x‖ ≤ v}))
      (h.continuousOn.mono (inter_subset_left.trans hsub₂)) (fun t ht => h.ne_zero (hsub₂ ht.1))
      fun t ht e => (hv₂ t ht.1 e).not_ge ht.2
    refine ⟨_, hK₁.and hK₂, fun _ => v, contDiffOn_const, fun u hu _ => ⟨hv, fun t ht e => ?_⟩⟩
    have k₁ : t ≤ τ → ‖c t‖ < v := fun htτ => not_le.1 fun hle => hu.1 t ⟨⟨ht.1, htτ⟩, hle⟩ e
    have k₂ : τ ≤ t → v < ‖c t‖ := fun htτ => not_le.1 fun hle => hu.2 t ⟨⟨htτ, ht.2⟩, hle⟩ e
    exact ⟨fun h => k₁ h.le, fun h => absurd (k₁ h.le) (k₂ h.ge).not_gt, fun h => k₂ h.le⟩

end IsExit

/-- The separating radii form an interval. -/
theorem ordConnected_separatingRadii (c : ℝ → V) (η τ : ℝ) (u : V) :
    (separatingRadii c η τ u).OrdConnected :=
  ⟨fun _ ha _ hb _ hv t ht e => ⟨fun h => ((ha t ht e).1 h).trans_le hv.1,
    fun h => le_antisymm (((ha t ht e).2.1 h).trans_le hv.1) (hv.2.trans ((hb t ht e).2.1 h).ge),
    fun h => hv.2.trans_lt ((hb t ht e).2.2 h)⟩⟩

/-- **A star-shaped disc left once by finitely many curves.**  Finitely many curves which leave the
unit ball in different directions leave a suitable star-shaped neighbourhood of it exactly once, at
given times; its radius is a smooth function of the direction, as close to one as one likes. -/
theorem exists_radius [FiniteDimensional ℝ V] {ι : Type*} [Finite ι] {c : ι → ℝ → V}
    {ℓ : ι → V →L[ℝ] ℝ} {η δ : ℝ} {τ : ι → ℝ} (h : ∀ k, IsExit (c k) (ℓ k) η)
    (hdir : ∀ k l, k ≠ l → ∀ s ∈ Icc 0 η, ∀ t ∈ Icc 0 η, direction (c k s) ≠ direction (c l t))
    (hτ : ∀ k, τ k ∈ Ioo 0 η) (hδ0 : 0 < δ) (hδ : ∀ k, ∀ t ∈ Icc 0 (τ k), ‖c k t‖ < 1 + δ) :
    ∃ r : V → ℝ, ContDiff ℝ ∞ r ∧ ∀ u, ‖u‖ = 1 → r u ∈ Ioo 1 (1 + δ) ∧
      ∀ k, r u ∈ separatingRadii (c k) η (τ k) u := by
  suffices H : ∃ r : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯, ∀ u, r u ∈ {v : ℝ | ‖u‖ = 1 →
      v ∈ Ioo 1 (1 + δ) ∧ ∀ k, v ∈ separatingRadii (c k) η (τ k) u} by
    obtain ⟨r, hr⟩ := H
    exact ⟨r, r.contMDiff.contDiff, hr⟩
  refine exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, V) (fun u => ?_) fun u₀ => ?_
  · refine Set.OrdConnected.convex ⟨fun a ha b hb v hv hu => ⟨?_, fun k => ?_⟩⟩
    · exact ordConnected_Ioo.out (ha hu).1 (hb hu).1 hv
    · exact (ordConnected_separatingRadii _ _ _ _).out ((ha hu).2 k) ((hb hu).2 k) hv
  · by_cases hu₀ : ‖u₀‖ = 1
    swap
    · exact ⟨{u | ‖u‖ ≠ 1}, (isOpen_ne_fun continuous_norm continuous_const).mem_nhds hu₀,
        fun _ => 0, contMDiffOn_const, fun u hu hu1 => absurd hu1 hu⟩
    have hav : ∀ k, (∀ t ∈ Icc 0 η, direction (c k t) ≠ u₀) →
        ∀ᶠ u in 𝓝 u₀, ∀ v, v ∈ separatingRadii (c k) η (τ k) u := fun k hk => by
      filter_upwards [eventually_direction_ne isCompact_Icc (h k).continuousOn
        (fun t ht => (h k).ne_zero ht) hk] with u hu v t ht e
      exact absurd e (hu t ht)
    by_cases hk : ∃ k, ∃ t ∈ Icc 0 η, direction (c k t) = u₀
    · obtain ⟨k, t, ht, e⟩ := hk
      obtain ⟨U, hU, g, hg, hgU⟩ := (h k).exists_local_radius (hτ k) (hδ k) hu₀
      have hall : ∀ᶠ u in 𝓝 u₀, ∀ l, l ≠ k → ∀ v, v ∈ separatingRadii (c l) η (τ l) u :=
        eventually_all.2 fun l => by
          by_cases hl : l = k
          · exact Eventually.of_forall fun _ h => absurd hl h
          · filter_upwards [hav l fun s hs e' => hdir l k hl s hs t ht (e'.trans e.symm)]
              with u hu _ using hu
      refine ⟨_, inter_mem hU hall, g, (hg.mono inter_subset_left).contMDiffOn, fun u hu hu1 =>
        ⟨(hgU u hu.1 hu1).1, fun l => ?_⟩⟩
      by_cases hl : l = k
      · rw [hl]
        exact (hgU u hu.1 hu1).2
      · exact hu.2 l hl _
    · push Not at hk
      exact ⟨_, eventually_all.2 fun k => hav k (hk k), fun _ => 1 + δ / 2, contMDiffOn_const,
        fun u hu _ => ⟨⟨by linarith, by linarith⟩, fun k => hu k _⟩⟩

/-- A smooth curve with non-zero velocity which leaves the closed unit ball does so in the sense of
`IsExit`, for a short time. -/
theorem exists_isExit {c : ℝ → V} (hc : ContDiffAt ℝ 1 c 0) (h0 : ‖c 0‖ = 1)
    (h1 : ∀ᶠ t in 𝓝[>] 0, 1 < ‖c t‖) (hd : deriv c 0 ≠ 0) :
    ∃ ℓ : V →L[ℝ] ℝ, ∃ ε > 0, ∀ η ∈ Ioc 0 ε, IsExit c ℓ η := by
  have hv : 0 < ‖deriv c 0‖ := norm_pos_iff.2 hd
  let ℓ : V →L[ℝ] ℝ := (2 * ‖deriv c 0‖)⁻¹ • innerSL ℝ (deriv c 0)
  have hℓ : ‖ℓ‖ = 1 / 2 := by
    simp only [ℓ]
    rw [norm_smul, innerSL_apply_norm, norm_inv, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hℓv : ℓ (deriv c 0) = ‖deriv c 0‖ / 2 := by
    simp only [ℓ, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul]
    field_simp
  have hc0 : c 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [h0]; exact one_ne_zero)
  have hn : ContDiffAt ℝ 1 (fun t => ‖c t‖) 0 := hc.norm ℝ hc0
  let G : ℝ → ℝ := fun t => ‖c t‖ + ℓ (c t)
  have hG : ContDiffAt ℝ 1 G 0 := hn.add (ℓ.contDiff.contDiffAt.comp 0 hc)
  have hG0 : 0 < deriv G 0 := by
    have h2 : 0 ≤ deriv (fun t => ‖c t‖) 0 := by
      have h3 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
        ((hn.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt (s := Ioi 0))
      refine ge_of_tendsto h3 ?_
      filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
      rw [slope_def_field, h0, sub_zero]
      exact div_nonneg (by linarith) (mem_Ioi.1 ht0).le
    have h3 : deriv G 0 = deriv (fun t => ‖c t‖) 0 + ℓ (deriv c 0) :=
      ((hn.differentiableAt (by simp)).hasDerivAt.add
        (ℓ.hasFDerivAt.comp_hasDerivAt 0 (hc.differentiableAt (by simp)).hasDerivAt)).deriv
    rw [h3, hℓv]
    linarith
  have hG' : ContinuousAt (deriv G) 0 :=
    ((hG.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const :
      ContinuousAt (fun t => fderiv ℝ G t 1) 0)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv G t ∧ ContDiffAt ℝ 1 c t ∧ ContDiffAt ℝ 1 G t ∧
      (0 < t → 1 < ‖c t‖) :=
    (hG'.eventually (lt_mem_nhds hG0)).and ((hc.eventually (by simp)).and
      ((hG.eventually (by simp)).and (eventually_nhdsWithin_iff.1 h1)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hI : ∀ {η t : ℝ}, η ∈ Ioc 0 (ε / 2) → t ∈ Icc 0 η → dist t 0 < ε := fun hη ht => by
    rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2, hη.2]
  refine ⟨ℓ, ε / 2, half_pos hε, fun η hη => ⟨fun t ht => ?_, h0, fun t ht => ?_, ?_, ?_⟩⟩
  · exact (hball (hI hη ht)).2.1.continuousAt.continuousWithinAt
  · exact (hball (hI hη ⟨ht.1.le, ht.2⟩)).2.2.2 ht.1
  · rw [hℓ]
    norm_num
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht =>
      (hball (hI hη ht)).2.2.1.continuousAt.continuousWithinAt) fun t ht => ?_
    exact (hball (hI hη (interior_subset ht))).1

/-- An injective continuous map of the space which keeps the rays is increasing along them. -/
theorem norm_lt_norm_iff_of_ray {Φ : V → V} (hc : Continuous Φ) (hi : Injective Φ)
    (hray : ∀ y, ∃ a : ℝ, 0 < a ∧ Φ y = a • y) {u : V} (hu : ‖u‖ = 1) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : ‖Φ (s • u)‖ < ‖Φ (t • u)‖ ↔ s < t := by
  choose a ha hΦ using hray
  let H : ℝ → ℝ := fun s => a (s • u) * s
  have hH : ∀ s, Φ (s • u) = H s • u := fun s => by rw [hΦ, smul_smul]
  have hHc : Continuous H := by
    have h1 : H = fun s => innerSL ℝ u (Φ (s • u)) := funext fun s => by
      rw [hH, map_smul, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu]
      simp
    rw [h1]
    exact (innerSL ℝ u).continuous.comp (hc.comp (continuous_id.smul continuous_const))
  have hHi : Injective H := fun s t e => by
    have h1 := hi ((hH s).trans ((congrArg (· • u) e).trans (hH t).symm))
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    exact smul_left_injective ℝ hu0 h1
  have hmono : StrictMono H := by
    rcases hHc.strictMono_of_inj hHi with h | h
    · exact h
    · have h1 := h one_pos
      simp only [H, mul_zero, mul_one] at h1
      exact absurd (ha _) h1.not_gt
  have hn : ∀ {s}, 0 ≤ s → ‖Φ (s • u)‖ = H s := fun {s} hs => by
    rw [hH, norm_smul, hu, mul_one, Real.norm_of_nonneg (mul_nonneg (ha _).le hs)]
  rw [hn hs, hn ht]
  exact hmono.lt_iff_lt

/-- **A disc left once by finitely many curves.**  Let finitely many curves leave the closed unit
ball in different directions.  Then a diffeomorphism of the space, the identity far from the ball
and isotopic to the identity, carries the closed unit ball into the open one and lets every curve
leave the ball exactly once, at a given time. -/
theorem exists_adapted_family [FiniteDimensional ℝ V] {ι : Type*} [Finite ι] {c : ι → ℝ → V}
    {ℓ : ι → V →L[ℝ] ℝ} {η δ : ℝ} {τ : ι → ℝ} (h : ∀ k, IsExit (c k) (ℓ k) η)
    (hdir : ∀ k l, k ≠ l → ∀ s ∈ Icc 0 η, ∀ t ∈ Icc 0 η, direction (c k s) ≠ direction (c l t))
    (hτ : ∀ k, τ k ∈ Ioo 0 η) (hδ0 : 0 < δ) (hδ : ∀ k, ∀ t ∈ Icc 0 (τ k), ‖c k t‖ < 1 + δ) :
    ∃ Θ : ℝ → V → V, Manifold.IsSupportedFamily (ball 0 (1 + δ)) Θ ∧
      (∀ x, ‖x‖ ≤ 1 → ‖Θ 1 x‖ < 1) ∧ ∀ k, ∀ t ∈ Icc 0 η,
        (‖Θ 1 (c k t)‖ < 1 ↔ t < τ k) ∧ (‖Θ 1 (c k t)‖ ≤ 1 ↔ t ≤ τ k) := by
  obtain ⟨r, hr, hru⟩ := exists_radius h hdir hτ hδ0 hδ
  have hdirc : ∀ (y : V) (a : ℝ), 0 < a → direction (a • y) = direction y := fun y a ha => by
    rw [direction, norm_smul, Real.norm_of_nonneg ha.le, smul_smul, direction]
    congr 1
    field_simp
  have hdir1 : ∀ {u : V}, ‖u‖ = 1 → direction u = u := fun {u} hu => by
    rw [direction, hu, inv_one, one_smul]
  obtain ⟨Φ, hΦ, hray, hsph, -⟩ := Manifold.exists_supportedFamily_radialGraph (E := V) one_pos
    (show (1 : ℝ) < 1 + δ by linarith) (τ := fun y => r (direction y))
    (fun y hy => hr.contDiffAt.comp y (((contDiffAt_norm ℝ hy).inv
      (norm_ne_zero_iff.2 hy)).smul contDiffAt_id))
    (fun y a ha => by rw [hdirc y a ha]) fun y hy => (hru _ (IsExit.norm_direction hy)).1
  obtain ⟨Θ, hΘ, hinv⟩ := hΦ.exists_inverse
  have key : ∀ x, x ≠ 0 → (‖Θ 1 x‖ < 1 ↔ ‖x‖ < r (direction x)) ∧
      (1 < ‖Θ 1 x‖ ↔ r (direction x) < ‖x‖) := fun x hx => by
    obtain ⟨a, ha, e⟩ := hray 1 (Θ 1 x)
    rw [(hinv 1 x).2] at e
    have hy : Θ 1 x ≠ 0 := fun h0 => hx (by rw [e, h0, smul_zero])
    have hu := IsExit.norm_direction hy
    have hd : direction x = direction (Θ 1 x) := by
      conv_lhs => rw [e]
      exact hdirc _ _ ha
    have h1 : ‖Φ 1 ((1 : ℝ) • direction (Θ 1 x))‖ = r (direction x) := by
      rw [one_smul, hsph _ hu, hdir1 hu, norm_smul, hu, mul_one, div_one, hd,
        Real.norm_of_nonneg (one_pos.trans (hru _ hu).1.1).le]
    have h2 : ‖Φ 1 (‖Θ 1 x‖ • direction (Θ 1 x))‖ = ‖x‖ := by
      rw [IsExit.norm_smul_direction hy, (hinv 1 x).2]
    have h3 := fun {s t : ℝ} => norm_lt_norm_iff_of_ray (s := s) (t := t)
      (hΦ.contDiff 1).continuous (hΦ.bijective 1).1 (hray 1) hu
    refine ⟨?_, ?_⟩
    · rw [← h3 (norm_nonneg _) zero_le_one, h1, h2]
    · rw [← h3 zero_le_one (norm_nonneg _), h1, h2]
  refine ⟨Θ, hΘ, fun x hx => ?_, fun k t ht => ?_⟩
  · by_cases hx0 : x = 0
    · obtain ⟨a, -, e⟩ := hray 1 0
      rw [smul_zero] at e
      rw [hx0, ← e, (hinv 1 0).1, norm_zero]
      exact one_pos
    · exact (key x hx0).1.2 (hx.trans_lt (hru _ (IsExit.norm_direction hx0)).1.1)
  · have hne := (h k).ne_zero ht
    obtain ⟨k₁, k₂, k₃⟩ := (hru _ (IsExit.norm_direction hne)).2 k t ht rfl
    rw [← not_lt (a := (1 : ℝ)), (key _ hne).1, (key _ hne).2]
    rcases lt_trichotomy t (τ k) with hlt | heq | hlt
    · have := k₁ hlt
      exact ⟨iff_of_true this hlt, iff_of_true this.not_gt hlt.le⟩
    · have := k₂ heq
      exact ⟨iff_of_false this.not_lt heq.not_lt, iff_of_true this.not_gt heq.le⟩
    · have := k₃ hlt
      exact ⟨iff_of_false this.not_gt hlt.not_gt, iff_of_false (not_not.2 this) hlt.not_ge⟩

end Published2.Links.MarkedDiagram
