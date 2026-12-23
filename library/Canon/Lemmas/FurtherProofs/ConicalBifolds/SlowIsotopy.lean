/-
Isotopies near a closed set are slowed down.
-/
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StatementNotions.Tubes.Displacement

/-!
# Isotopies near a closed set

An isotopy that fixes a closed set is bi-Lipschitz near it but perhaps not smooth there.  Let each
point run through the isotopy for a time which depends on its distance from the set, slowly on a
logarithmic scale.  This is a homeomorphism which is the end of the isotopy near the set and moves
no other points.

## Main results

* `FoamBifolds.exists_slow_cutoff`: cut-offs that fall slowly.
* `FoamBifolds.exists_homeomorph_slow`
-/

open scoped ContDiff Topology Manifold
open Set Filter Metric

noncomputable section

namespace FoamBifolds

/-- There are smooth cut-offs which fall slowly on a logarithmic scale. -/
theorem exists_slow_cutoff {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ (χ : ℝ → ℝ) (σ : ℝ), 0 < σ ∧
    ContDiff ℝ ∞ χ ∧ (∀ a, χ a ∈ Icc 0 1) ∧ (∀ a ∈ Icc 0 σ, χ a = 1) ∧ (∀ a, ε ≤ a → χ a = 0) ∧
      ∀ a b, 0 ≤ b → b ≤ a → |χ a - χ b| * b ≤ η * (a - b) := by
  let L := 22 / η
  have hL : 0 < L := by positivity
  obtain ⟨σ, hσ, hσL⟩ : ∃ σ : ℝ, 0 < σ ∧ 2 * σ = ε * Real.exp (-L) :=
    ⟨ε * Real.exp (-L) / 2, by positivity, by ring⟩
  let f : ℝ → ℝ := fun a => (Real.log (ε ^ 2) - Real.log (a ^ 2 + σ ^ 2)) / (2 * L)
  have hp (a : ℝ) : 0 < a ^ 2 + σ ^ 2 := by positivity
  have hf : ContDiff ℝ ∞ f := (contDiff_const.sub
    (((contDiff_id.pow 2).add contDiff_const).log fun a => (hp a).ne')).div_const _
  refine ⟨fun a => Real.smoothTransition (f a), σ, hσ, Real.smoothTransition.contDiff.comp hf,
    fun a => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun a ha => ?_,
    fun a ha => ?_, fun a b hb hab => ?_⟩
  · refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 ?_)
    have h1 : a ^ 2 + σ ^ 2 ≤ ε ^ 2 * Real.exp (-(2 * L)) := by
      have h2 : ε ^ 2 * Real.exp (-(2 * L)) = (2 * σ) ^ 2 := by
        rw [hσL, show -(2 * L) = -L + -L by ring, Real.exp_add]
        ring
      rw [h2]
      nlinarith [ha.1, ha.2]
    have h2 := Real.log_le_log (hp a) h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    exact sub_nonpos.2 (Real.log_le_log (by positivity) (by nlinarith [sq_nonneg σ]))
  · rcases hb.eq_or_lt with rfl | hb
    · rw [mul_zero]
      exact mul_nonneg hη.le (sub_nonneg.2 hab)
    have ha : 0 < a := hb.trans_le hab
    have h1 := Real.smoothTransition.lipschitzWith.dist_le_mul (f a) (f b)
    have h2 : |f a - f b| ≤ (a - b) / b / L := by
      have h3 : f a - f b = -(Real.log ((a ^ 2 + σ ^ 2) / (b ^ 2 + σ ^ 2)) / (2 * L)) := by
        rw [Real.log_div (hp a).ne' (hp b).ne']
        simp only [f]
        ring
      have h4 : 1 ≤ (a ^ 2 + σ ^ 2) / (b ^ 2 + σ ^ 2) := (one_le_div (hp b)).2 (by nlinarith)
      have h5 : (a ^ 2 + σ ^ 2) / (b ^ 2 + σ ^ 2) ≤ (a / b) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (hp b) (by positivity)]
        nlinarith [sq_nonneg σ, mul_self_le_mul_self hb.le hab]
      have h6 := Real.log_le_log (zero_lt_one.trans_le h4) h5
      have h7 := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_pow] at h6
      rw [h3, abs_neg, abs_of_nonneg (div_nonneg (Real.log_nonneg h4) (by positivity)),
        div_le_div_iff₀ (by positivity) hL]
      have h8 : (a - b) / b = a / b - 1 := by rw [sub_div, div_self hb.ne']
      rw [h8]
      push_cast at h6
      nlinarith
    rw [Real.dist_eq, Real.dist_eq] at h1
    calc |Real.smoothTransition (f a) - Real.smoothTransition (f b)| * b
        ≤ 22 * ((a - b) / b / L) * b := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) hb.le
          exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = η * (a - b) := by
          simp only [L]
          field_simp

/-- **An isotopy near a closed set is slowed down.**  The maps `h t` for `0 ≤ t ≤ 1` start at the
identity, fix `Z` and are uniformly bi-Lipschitz near it; they move a point at most as fast as its
distance `r` from `Z`.  Then `h 1` near `Z` extends to a homeomorphism which moves only points close
to `Z` and applies one of the maps `h t` to each of them. -/
theorem exists_homeomorph_slow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Z K O : Set V} {r : V → ℝ} {h : ℝ → V → V} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : Z ∩ K ⊆ O) (hr : Continuous r) (hr0 : ∀ x, 0 ≤ r x)
    (hrZ : ∀ x, r x = 0 ↔ x ∈ Z) (h0 : ∀ x ∈ O, h 0 x = x)
    (hid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, x ∉ K → h t x = x)
    (hs : ∀ x ∈ O, x ∉ Z → ContDiffAt ℝ ∞ r x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun q : ℝ × V => h q.1 q.2) (t, x))
    (hb : ∀ z ∈ Z ∩ K, ∃ c : ℝ, ∃ N ∈ 𝓝 z, ∀ x ∈ N, ∀ y ∈ N, |r x - r y| ≤ c * ‖x - y‖ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖x - y‖ ≤ c * ‖h t x - h t y‖ ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ‖h t x - h u x‖ ≤ c * |t - u| * r x) :
    ∃ H : V ≃ₜ V, (∀ z ∈ Z ∩ K, ∀ᶠ x in 𝓝 z, H x = h 1 x) ∧ (∀ x, x ∉ O ∩ K → H x = x) ∧
      (∀ x ∈ O, ∃ t ∈ Icc (0 : ℝ) 1, H x = h t x) ∧
      ∀ x ∉ Z, IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ H x := by
  classical
  have hZ : IsClosed Z := by
    have h1 : r ⁻¹' {0} = Z := ext hrZ
    exact h1 ▸ isClosed_singleton.preimage hr
  have hZK : IsCompact (Z ∩ K) := hK.inter_left hZ
  -- uniform constants
  obtain ⟨c, δ, hc, hδ, hcδ⟩ : ∃ c δ : ℝ, 1 ≤ c ∧ 0 < δ ∧ ∀ z ∈ Z ∩ K, ∀ x ∈ ball z δ, x ∈ O ∧
      ∀ y ∈ ball z δ, |r x - r y| ≤ c * ‖x - y‖ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ‖x - y‖ ≤ c * ‖h t x - h t y‖ ∧
          ∀ u ∈ Icc (0 : ℝ) 1, ‖h t x - h u x‖ ≤ c * |t - u| * r x := by
    choose c N hN hcN using hb
    obtain ⟨s, hs⟩ := hZK.elim_nhds_subcover' (fun z hz => interior (N z hz ∩ O)) fun z hz =>
      interior_mem_nhds.2 (inter_mem (hN z hz) (hO.mem_nhds (hKO hz)))
    obtain ⟨δ, hδ, hs'⟩ := lebesgue_number_lemma_of_metric
      (c := fun z : s => interior (N z.1.1 z.1.2 ∩ O)) hZK (fun _ => isOpen_interior)
      fun z hz => by
        obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hs hz)
        exact mem_iUnion.2 ⟨⟨w, hw⟩, hzw⟩
    refine ⟨1 + ∑ z ∈ s, |c z.1 z.2|, δ, le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _), hδ, fun z hz x hx => ?_⟩
    obtain ⟨w, hw⟩ := hs' z hz
    have h1 := interior_subset (hw hx)
    refine ⟨h1.2, fun y hy => ?_⟩
    have h2 : c w.1.1 w.1.2 ≤ 1 + ∑ z ∈ s, |c z.1 z.2| :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := fun z : ↥(Z ∩ K) => |c z.1 z.2|)
        (fun _ _ => abs_nonneg _) w.2).trans (le_add_of_nonneg_left zero_le_one))
    obtain ⟨h3, h4⟩ := hcN w.1.1 w.1.2 x h1.1 y (interior_subset (hw hy)).1
    refine ⟨h3.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)), fun t ht =>
      ⟨(h4 t ht).1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)), fun u hu =>
        ((h4 t ht).2 u hu).trans ?_⟩⟩
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (abs_nonneg _) (hr0 x))
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  -- the zone where points are moved
  obtain ⟨ε, hε, hεδ, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ c * ε ≤ δ / 8 ∧
      ∀ x ∈ K, r x ≤ ε → ∃ z ∈ Z ∩ K, x ∈ ball z (δ / 2) := by
    obtain ⟨ε, hε, h1⟩ := (hK.diff (isOpen_thickening (δ := δ / 2) (E := Z ∩ K))).exists_forall_le'
      hr.continuousOn (a := 0) fun x hx => (hr0 x).lt_of_ne' fun e => hx.2
        (self_subset_thickening (half_pos hδ) _ ⟨(hrZ x).1 e, hx.1⟩)
    refine ⟨min (ε / 2) (δ / (8 * c)), lt_min (half_pos hε) (by positivity), ?_, fun x hx hxr => ?_⟩
    · calc c * min (ε / 2) (δ / (8 * c)) ≤ c * (δ / (8 * c)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hc0.le
        _ = δ / 8 := by field_simp
    · by_contra h2
      have h3 := h1 x ⟨hx, fun h => h2 (mem_thickening_iff.1 h)⟩
      linarith [hxr.trans (min_le_left _ _)]
  obtain ⟨χ, σ, hσ, hχ, hχI, hχ1, hχ0, hχs⟩ := exists_slow_cutoff hε (η := 1 / (2 * c ^ 3))
    (by positivity)
  let H : V → V := fun x => if x ∈ O then h (χ (r x)) x else x
  have hHO {x : V} (hx : x ∈ O) : H x = h (χ (r x)) x := if_pos hx
  have hH {x : V} (hx : x ∈ K → ε ≤ r x) : H x = x := by
    by_cases hxO : x ∈ O
    · rw [hHO hxO]
      by_cases hxK : x ∈ K
      · rw [hχ0 _ (hx hxK), h0 x hxO]
      · exact hid _ (hχI _) x hxO hxK
    · exact if_neg hxO
  have hHr (x : V) : ‖H x - x‖ ≤ c * r x := by
    by_cases hx : x ∈ K → ε ≤ r x
    · rw [hH hx, sub_self, norm_zero]
      exact mul_nonneg hc0.le (hr0 x)
    push Not at hx
    obtain ⟨z, hz, hxz⟩ := hεK x hx.1 hx.2.le
    have h1 := hcδ z hz x (ball_subset_ball (by linarith) hxz)
    have h2 := ((h1.2 x (ball_subset_ball (by linarith) hxz)).2 _ (hχI (r x))).2 0 (by simp)
    rw [h0 x h1.1, sub_zero, abs_of_nonneg (hχI _).1] at h2
    rw [hHO h1.1]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (hr0 x))
    exact mul_le_of_le_one_right hc0.le (hχI _).2
  have hHδ (x : V) : ‖H x - x‖ ≤ δ / 8 := by
    by_cases hx : x ∈ K → ε ≤ r x
    · rw [hH hx, sub_self, norm_zero]
      positivity
    push Not at hx
    exact (hHr x).trans ((mul_le_mul_of_nonneg_left hx.2.le hc0.le).trans hεδ)
  -- the map does not contract much
  have hz {z x y : V} (hz : z ∈ Z ∩ K) (hx : x ∈ ball z δ) (hy : y ∈ ball z δ) (hxy : r y ≤ r x) :
      ‖x - y‖ ≤ 2 * c * ‖H x - H y‖ := by
    obtain ⟨hxO, h1⟩ := hcδ z hz x hx
    obtain ⟨hyO, h2⟩ := hcδ z hz y hy
    have h3 := ((h1 y hy).2 _ (hχI (r x))).1
    have h4 := ((h2 y hy).2 _ (hχI (r x))).2 _ (hχI (r y))
    have h5 := hχs (r x) (r y) (hr0 y) hxy
    have h6 := (le_abs_self _).trans (h1 y hy).1
    have h7 := norm_sub_le_norm_sub_add_norm_sub (h (χ (r x)) x) (h (χ (r y)) y) (h (χ (r x)) y)
    rw [norm_sub_rev (h (χ (r y)) y)] at h7
    rw [hHO hxO, hHO hyO]
    have h8 : c * (c * |χ (r x) - χ (r y)| * r y) ≤ ‖x - y‖ / 2 := by
      calc c * (c * |χ (r x) - χ (r y)| * r y) = c ^ 2 * (|χ (r x) - χ (r y)| * r y) := by ring
        _ ≤ c ^ 2 * (1 / (2 * c ^ 3) * (c * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))
              (by positivity)
        _ = ‖x - y‖ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h7 hc0.le, mul_le_mul_of_nonneg_left h4 hc0.le]
  have hanti (x y : V) : ‖x - y‖ ≤ 2 * c * ‖H x - H y‖ := by
    have h1 {x y : V} (hx : x ∈ K) (hxr : r x ≤ ε) (hxy : ‖x - y‖ < δ / 2) :
        ‖x - y‖ ≤ 2 * c * ‖H x - H y‖ := by
      obtain ⟨z, hzZ, hxz⟩ := hεK x hx hxr
      have h2 : x ∈ ball z δ := ball_subset_ball (by linarith) hxz
      have h3 : y ∈ ball z δ := by
        rw [mem_ball] at hxz ⊢
        have h4 := dist_triangle_left y z x
        rw [dist_eq_norm x y] at h4
        linarith
      rcases le_total (r y) (r x) with h4 | h4
      · exact hz hzZ h2 h3 h4
      · rw [norm_sub_rev, norm_sub_rev (H x)]
        exact hz hzZ h3 h2 h4
    by_cases hxy : ‖x - y‖ < δ / 2
    · by_cases hx : x ∈ K → ε ≤ r x
      · by_cases hy : y ∈ K → ε ≤ r y
        · rw [hH hx, hH hy]
          exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
        push Not at hy
        rw [norm_sub_rev] at hxy ⊢
        rw [norm_sub_rev (H x)]
        exact h1 hy.1 hy.2.le hxy
      push Not at hx
      exact h1 hx.1 hx.2.le hxy
    · have h2 : ‖x - y‖ ≤ ‖H x - x‖ + ‖H x - H y‖ + ‖H y - y‖ := by
        have h3 : x - y = -(H x - x) + (H x - H y) + (H y - y) := by abel
        rw [h3]
        exact (norm_add₃_le).trans (by rw [norm_neg])
      nlinarith [hHδ x, hHδ y, norm_nonneg (H x - H y)]
  -- off `Z` the map is smooth
  have hsm {x : V} (hx : x ∉ Z) : ContDiffAt ℝ ∞ H x := by
    by_cases hxO : x ∈ O
    · obtain ⟨h1, h2⟩ := hs x hxO hx
      have h3 : ContDiffAt ℝ ∞ (fun y => h (χ (r y)) y) x :=
        ContDiffAt.comp (f := fun y => (χ (r y), y)) x (h2 _ (hχI (r x)))
          ((hχ.contDiffAt.comp x h1).prodMk contDiffAt_id)
      exact h3.congr_of_eventuallyEq (by filter_upwards [hO.mem_nhds hxO] with y hy using hHO hy)
    · have h1 : IsClosed (K ∩ r ⁻¹' Iic ε) := hK.isClosed.inter (isClosed_Iic.preimage hr)
      have h2 : x ∉ K ∩ r ⁻¹' Iic ε := fun h2 => by
        obtain ⟨z, hzZ, hxz⟩ := hεK x h2.1 h2.2
        exact hxO (hcδ z hzZ x (ball_subset_ball (by linarith) hxz)).1
      refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [h1.isOpen_compl.mem_nhds h2] with y hy
      exact hH fun hyK => le_of_not_ge fun h3 => hy ⟨hyK, h3⟩
  have hcont : Continuous H := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ Z
    · have h1 : Tendsto (fun y => H y - y) (𝓝 x) (𝓝 0) := by
        refine squeeze_zero_norm hHr ?_
        have h2 := (hr.tendsto x).const_mul c
        rwa [(hrZ x).2 hx, mul_zero] at h2
      have h2 : H x = x := by
        have h3 := hHr x
        rw [(hrZ x).2 hx, mul_zero] at h3
        exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
      have h3 := h1.add (tendsto_id (α := V) (x := 𝓝 x))
      rw [ContinuousAt, h2]
      simpa using h3
    · exact (hsm hx).continuousAt
  have hinj : Function.Injective H := fun x y e => by
    have h1 := hanti x y
    rw [e, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  obtain ⟨e, he⟩ := StatementNotions.Tubes.exists_homeomorph_of_norm_sub_le hcont hinj hHδ
  refine ⟨e, fun z hzK => ?_, fun x hx => ?_, fun x hx => ⟨_, hχI (r x), by rw [he, hHO hx]⟩,
    fun x hx => ?_⟩
  · have h1 : ∀ᶠ x in 𝓝 z, r x < σ := hr.continuousAt.eventually_lt continuousAt_const
      (by rwa [(hrZ z).2 hzK.1])
    filter_upwards [h1, hO.mem_nhds (hKO hzK)] with x hx hxO
    rw [he, hHO hxO, hχ1 _ ⟨hr0 x, hx.le⟩]
  · rw [he]
    by_cases hxO : x ∈ O
    · exact (hHO hxO).trans (hid _ (hχI _) x hxO fun hxK => hx ⟨hxO, hxK⟩)
    · exact if_neg hxO
  · rw [he]
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hZ.isOpen_compl.mem_nhds hx] with y hy using (hsm hy).contMDiffAt
    rw [mfderiv_eq_fderiv]
    have h1 : Function.Injective (fderiv ℝ H x) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h2 := ((hsm hx).differentiableAt (by simp)).hasFDerivAt.lim v tendsto_norm_atTop_atTop
      have h3 : ∀ᶠ a : ℝ in atTop, ‖v‖ / (2 * c) ≤ ‖a • (H (x + a⁻¹ • v) - H x)‖ := by
        filter_upwards [eventually_gt_atTop 0] with a ha
        have h4 := hanti (x + a⁻¹ • v) x
        rw [add_sub_cancel_left, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ha.ne')] at h4
        rw [norm_smul, div_le_iff₀ (by positivity)]
        linarith
      have h5 := ge_of_tendsto h2.norm h3
      rw [hv, norm_zero, div_le_iff₀ (by positivity), zero_mul] at h5
      exact norm_le_zero_iff.1 h5
    exact ⟨h1, (LinearMap.injective_iff_surjective (f := (fderiv ℝ H x).toLinearMap)).1 h1⟩

end FoamBifolds
