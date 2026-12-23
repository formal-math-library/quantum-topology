/-
Short and long covectors between the levels of a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FarBelow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Overlap
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndLengths

/-!
# Covectors between the levels

When discs converge to a building of two levels, half circles separate the levels.  Between the
levels the covectors are short, compared with those of the upper disc, and long, compared with those
of the lower ones.

## Main results

* `KnotContact.Compactness.TendstoStar.eventually_norm_lower_lt`: the covectors inside.
* `KnotContact.Compactness.TendstoStar.eventually_lt_norm_top`: the covectors outside.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

open Gluing (IsConicMap)

/-- Every point of discs that converge has a point of the limit near it, which is as far from the
punctures. -/
theorem TendstoDisc.exists_near {κ : Type*} [Finite κ] {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ}
    {u : ℕ → ℂ → Phase} {b : κ → ℝ} {w : ℂ → Phase} (h : TendstoDisc D a u b w)
    (hb : Function.Injective b) : ∃ d > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ D n, ∃ y : ℝ, |y| ≤ 1 ∧
      (∀ i, min d ‖z - a n i‖ ≤ ‖z + y - b i‖) ∧ relDist (u n z) (w (z + y)) ≤ ε := by
  obtain ⟨t, ht, h1⟩ := h.near_point
  obtain ⟨d, ⟨hdt, hdb⟩, hd⟩ :
      ∃ d : ℝ, (2 * d ≤ t ∧ ∀ i j, i ≠ j → 3 * d ≤ |b i - b j|) ∧ 0 < d := by
    have h2 {c x : ℝ} (hx : 0 < x) : ∀ᶠ d : ℝ in 𝓝[>] 0, c * d ≤ x := by
      have h3 : Tendsto (fun d : ℝ => c * d) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
      exact h3.eventually_le_const hx
    refine (((h2 ht).and (eventually_all.2 fun i => eventually_all.2 fun j => ?_)).and
      self_mem_nhdsWithin).exists
    by_cases hij : i = j
    · exact .of_forall fun d h => absurd hij h
    · exact (h2 (abs_pos.2 (sub_ne_zero.2 fun h => hij (hb h)))).mono fun d hd _ => hd
  refine ⟨d, hd, fun ε hε => ?_⟩
  have h2 : ∀ᶠ n in atTop, ∀ i, |b i - a n i| < min d 1 := eventually_all.2 fun i => by
    have h3 := ((h.tendsto_point i).const_sub (b i)).abs
    rw [sub_self, abs_zero] at h3
    exact h3.eventually_lt_const (by positivity)
  filter_upwards [h.near d hd ε hε, h1 ε hε, h2] with n h3 h4 h5 z hz
  by_cases hi : ∃ i, ‖z - b i‖ < d
  · obtain ⟨i, hi⟩ := hi
    have h6 : ‖z - a n i‖ ≤ 2 * d := by
      have := norm_sub_le_norm_sub_add_norm_sub z (b i : ℂ) (a n i)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
      linarith [(h5 i).trans_le (min_le_left _ _)]
    have h7 : z + (b i - a n i : ℝ) = z - a n i + b i := by
      push_cast
      ring
    refine ⟨b i - a n i, ((h5 i).trans_le (min_le_right _ _)).le, fun j => ?_, ?_⟩
    · obtain rfl | hij := eq_or_ne i j
      · rw [h7, add_sub_cancel_right]
        exact min_le_right _ _
      · refine (min_le_left _ _).trans ?_
        have := norm_sub_norm_le (b i - b j : ℂ) (a n i - z)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev _ z,
          show ((b i - b j : ℝ) : ℂ) - (a n i - z) = z + (b i - a n i : ℝ) - b j by
            push_cast; ring] at this
        linarith [hdb i j hij]
    · rw [h7]
      exact h4 i z hz (h6.trans hdt)
  · push Not at hi
    exact ⟨0, by simp, fun i => by simpa using .inl (hi i), by simpa using h3 z hz hi⟩

namespace TendstoStar

variable {L : Set Phase} {R : ℝ} {ν κ κ₁ : Type*} {V : Cylinders ν} {α : ν → ℝ} {f : κ → κ₁}
  {A : Set κ₁} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ₁ → ℝ} {w : ℂ → Phase} {b' : κ → ℝ}
  {w' : κ₁ → ℂ → Phase} {q t s r : ℕ → κ₁ → ℝ} {T' : Target} {T'' : κ₁ → Target} {c : ν}
  {e₁ : κ₁ → ν} {e : κ → ν}

/-- **Short covectors.**  Inside a half circle between the levels the covectors tend to zero, if
those of the lower disc do so at its finite punctures. -/
theorem eventually_norm_lower_lt (h : TendstoStar f A a u b w b' w' q t s r)
    (hw : IsEndDisc T' L R V b c e₁ w) {i : κ₁} (hi : i ∈ A)
    (hw' : IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    (hα : ∀ i, IsConicMap L (V.map i) (α i)) (h0 : 0 < α (e₁ i)) (h1 : ∀ j, f j = i → 0 < α (e j))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, (∀ j, f j = i → z ≠ a n j) →
      ‖z - q n i‖ ≤ r n i → ‖(u n z).2‖ < ε := by
  have hV := hα (e₁ i)
  obtain ⟨C, hC, h2⟩ := h.exists_tendsto_factor_mul hw hi hw' hV.map_mul
    (hV.fibre_ne_zero _ (by simp [upperHalf]) Complex.I_ne_zero)
  have := hw'.finite
  obtain ⟨d, hd, h3⟩ := (h.lower i hi).exists_near hw'.1
  obtain ⟨-, Z, e', hZ, he', hc⟩ := hw'
  obtain ⟨m, hm, h4⟩ := hc.exists_norm_le hα fun x hx => by
    obtain ⟨⟨j, hj⟩, rfl⟩ := hZ.ge hx
    rw [he']
    exact h1 j hj
  have h5 : Tendsto (fun n => 2 * 2 ^ α (e₁ i) / m * (r n i ^ α (e₁ i) /
      (s n i * t n i ^ α (e₁ i)))) atTop (𝓝 0) := by
    have := (((h.tendsto_radius i hi).1.rpow_const (.inr h0.le)).div h2 hC.ne').const_mul
      (2 * 2 ^ α (e₁ i) / m)
    rwa [Real.zero_rpow h0.ne', zero_div, mul_zero] at this
  filter_upwards [h3 1 one_pos, h5.eventually_lt_const hε,
    (h.tendsto_radius i hi).2.eventually_ge_atTop 1] with n h3 h5 h6 z hz hza hzr
  obtain ⟨ht, hs, hr⟩ := h.pos n i hi
  have ht' := Complex.ofReal_ne_zero.2 ht.ne'
  have h7 : q n i + t n i * ((z - q n i) / t n i) = z := by
    rw [mul_div_cancel₀ _ ht', add_sub_cancel]
  have h8 : ‖(z - q n i) / t n i‖ = ‖z - q n i‖ / t n i := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h9 : (z - q n i) / t n i ∈ upperHalf := by
    change 0 ≤ ((z - q n i) / t n i).im
    rw [Complex.div_ofReal_im]
    exact div_nonneg (by simpa [upperHalf] using hz) ht.le
  obtain ⟨y, hy, hyd, hyw⟩ := h3 ((z - q n i) / t n i) ⟨h9, by rwa [h8, mul_div_cancel₀ _ ht.ne'],
    fun j hj => by rw [h7]; exact hza j hj⟩
  rw [h7] at hyw
  have h10 : (z - q n i) / t n i + y ∈ upperHalf := by simpa [upperHalf] using h9
  have h11 : ∀ x ∈ Z, (z - q n i) / t n i + y ≠ (x : ℂ) := fun x hx h0 => by
    obtain ⟨j, rfl⟩ := hZ.ge hx
    have h12 := hyd j
    rw [h0, sub_self, norm_zero] at h12
    have h13 := (min_le_iff.1 h12).resolve_left hd.not_ge
    refine hza j j.2 ?_
    rw [← h7, sub_eq_zero.1 (norm_le_zero_iff.1 h13), Complex.ofReal_div, Complex.ofReal_sub,
      mul_div_cancel₀ _ ht', add_sub_cancel]
  have h12 : ‖(scaleFibre (s n i) (u n z)).2‖ ≤ 2 * ‖(w' i ((z - q n i) / t n i + y)).2‖ := by
    have h13 := norm_snd_sub_le (hc.mapsTo ⟨h11, h10⟩) (scaleFibre (s n i) (u n z))
    have h14 := norm_sub_norm_le (scaleFibre (s n i) (u n z)).2 (w' i ((z - q n i) / t n i + y)).2
    nlinarith [norm_nonneg (w' i ((z - q n i) / t n i + y)).2]
  rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le] at h12
  have h13 : ‖(z - q n i) / t n i + y‖ ≤ 2 * (r n i / t n i) := by
    have h14 := norm_add_le ((z - q n i) / t n i) (y : ℂ)
    rw [h8, Complex.norm_real, Real.norm_eq_abs] at h14
    linarith [div_le_div_of_nonneg_right hzr ht.le]
  have h14 : m * ‖(w' i ((z - q n i) / t n i + y)).2‖ ≤ (2 * (r n i / t n i)) ^ α (e₁ i) :=
    (h4 _ h10 h11).elim (fun h => h.trans (Real.one_le_rpow (by linarith) h0.le))
      fun h => h.trans (Real.rpow_le_rpow (norm_nonneg _) h13 h0.le)
  refine lt_of_le_of_lt ?_ h5
  rw [Real.mul_rpow two_pos.le (div_pos hr ht).le, Real.div_rpow hr.le ht.le] at h14
  have h15 := Real.rpow_pos_of_pos ht (α (e₁ i))
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  calc ‖(u n z).2‖ * (m * (s n i * t n i ^ α (e₁ i)))
      = m * (s n i * ‖(u n z).2‖) * t n i ^ α (e₁ i) := by ring
    _ ≤ m * (2 * ‖(w' i ((z - q n i) / t n i + y)).2‖) * t n i ^ α (e₁ i) := by gcongr
    _ = 2 * (m * ‖(w' i ((z - q n i) / t n i + y)).2‖) * t n i ^ α (e₁ i) := by ring
    _ ≤ 2 * (2 ^ α (e₁ i) * (r n i ^ α (e₁ i) / t n i ^ α (e₁ i))) * t n i ^ α (e₁ i) := by gcongr
    _ = 2 * 2 ^ α (e₁ i) * r n i ^ α (e₁ i) := by field_simp

/-- **Long covectors.**  Outside the half circles between the levels the covectors, multiplied by
the factor `S n` of the lower discs, tend to infinity, if those of the upper disc do so at its free
punctures. -/
theorem eventually_lt_norm_top (h : TendstoStar f A a u b w b' w' q t s r)
    (hw : IsEndDisc T' L R V b c e₁ w)
    (hw' : ∀ i ∈ A, IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j)
      (w' i)) (hα : ∀ i, IsConicMap L (V.map i) (α i)) (hc : 0 < α c) (h0 : ∀ i ∈ A, 0 < α (e₁ i))
    (h1 : ∀ i ∉ A, α (e₁ i) < 0) {S : ℕ → ℝ} (hS : Tendsto S atTop atTop)
    (hsS : ∀ n, ∀ i ∈ A, s n i = S n) (M : ℝ) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, (∀ i, z ≠ q n i) →
      (∀ i ∈ A, r n i ≤ ‖z - q n i‖) → M < S n * ‖(u n z).2‖ := by
  have := hw.finite
  obtain ⟨d, hd, h2⟩ := h.top.exists_near hw.1
  have hw₀ := hw
  obtain ⟨-, Z, e', hZ, he', hw₀⟩ := hw₀
  obtain ⟨m, hm, h3⟩ := hw₀.exists_le_norm hα hc
  have h4 : ∀ᶠ n in atTop, ∀ i ∈ A, r n i ≤ d ∧ 2 * M / m < S n * r n i ^ α (e₁ i) := by
    refine (eventually_all_finite (toFinite A)).2 fun i hi => ?_
    have hV := hα (e₁ i)
    obtain ⟨C, hC, h5⟩ := h.exists_tendsto_factor_mul hw hi (hw' i hi) hV.map_mul
      (hV.fibre_ne_zero _ (by simp [upperHalf]) Complex.I_ne_zero)
    have h6 := h5.pos_mul_atTop hC ((tendsto_rpow_atTop (h0 i hi)).comp (h.tendsto_radius i hi).2)
    filter_upwards [(h.tendsto_radius i hi).1.eventually_le_const hd,
      h6.eventually_gt_atTop (2 * M / m)] with n h7 h8
    obtain ⟨ht, hs, hr⟩ := h.pos n i hi
    refine ⟨h7, h8.trans_eq ?_⟩
    have h9 := Real.rpow_pos_of_pos ht (α (e₁ i))
    simp only [Function.comp_apply, hsS n i hi, Real.div_rpow hr.le ht.le]
    field_simp
  filter_upwards [h2 (1 / 2) one_half_pos, h4, hS.eventually_gt_atTop (2 * M / m),
    hS.eventually_gt_atTop 0] with n h2 h4 h5 h6 z hz hza hzr
  obtain ⟨y, -, hyd, hyw⟩ := h2 z ⟨hz, fun i => ⟨hza i, by
    by_cases hi : i ∈ A
    · exact hzr i hi
    · obtain ⟨j, rfl, -⟩ := h.existsUnique i hi
      exact (h.free j hi n).2.trans_le (norm_nonneg _)⟩⟩
  have h7 : z + y ∈ upperHalf := by simpa [upperHalf] using hz
  have h8 : ∀ x ∈ Z, z + y ≠ (x : ℂ) := fun x hx h0 => by
    obtain ⟨j, rfl⟩ := hZ.ge hx
    have h9 := hyd j
    rw [h0, sub_self, norm_zero] at h9
    exact hza j (sub_eq_zero.1 (norm_le_zero_iff.1 ((min_le_iff.1 h9).resolve_left hd.not_ge)))
  have h9 : ‖(w (z + y)).2‖ ≤ 2 * ‖(u n z).2‖ := by
    have h10 := norm_snd_sub_le (hw₀.mapsTo ⟨h8, h7⟩) (u n z)
    have h11 := norm_sub_norm_le (w (z + y)).2 (u n z).2
    rw [norm_sub_rev] at h11
    nlinarith [norm_nonneg (w (z + y)).2]
  have h10 {x : ℝ} (hx : 2 * M / m < S n * x) (hxw : m * x ≤ ‖(w (z + y)).2‖) :
      M < S n * ‖(u n z).2‖ := by
    rw [div_lt_iff₀ hm] at hx
    nlinarith [mul_le_mul_of_nonneg_left (hxw.trans h9) h6.le]
  obtain h11 | ⟨x, hx, hx0, h11⟩ := h3 _ h7 h8
  · exact h10 (x := 1) (by rwa [mul_one]) (by rwa [mul_one])
  · obtain ⟨j, rfl⟩ := hZ.ge hx
    rw [he'] at hx0 h11
    have hj : j ∈ A := by_contra fun hj => (h1 j hj).not_gt hx0
    have h12 := (h.pos n j hj).2.2
    refine h10 (h4 j hj).2 (h11.trans' ?_)
    gcongr
    exact (le_min (h4 j hj).1 (hzr j hj)).trans (hyd j)

end TendstoStar

end KnotContact.Compactness
