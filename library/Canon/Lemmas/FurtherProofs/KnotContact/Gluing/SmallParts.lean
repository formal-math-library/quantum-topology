/-
Motions whose slopes are small.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearDiscs

/-!
# Motions with small parts

The parameters of the motions of the punctures are bounded by the parts, which determine the slopes.
Maps that are near one map after motions which tend to the identity converge to it at all points.

## Main results

* `KnotContact.Gluing.norm_le_of_endMotion`, `KnotContact.Gluing.norm_le_of_discMotion`: the bounds.
* `KnotContact.Gluing.tendstoDisc_of_motion`: convergence.
-/

open Set Filter Topology

namespace KnotContact.Gluing

open Compactness (TendstoDisc relDist relDist_le)

section Parts

variable {k : ℕ} {x : Fin k → ℝ} {ρ R ε : ℝ}

/-- Where the cutoff is one the motion along fields has derivatives given by its part. -/
theorem norm_ofFields_sub_le {U : Type*} [Fintype U] {X : U → ℂ → ℂ} {χ : ℂ → ℝ}
    (hX : ∀ j, Differentiable ℝ (X j)) {q : U → ℝ}
    (hq : ∀ z, ‖(Motion.ofFields X χ).part z q‖ ≤ ε) {a b : ℝ} (h : ∀ t ∈ Icc a b, χ t = 1)
    (hab : a ≤ b) : ‖(Motion.ofFields X χ).map q b - (Motion.ofFields X χ).map q a - (b - a)‖ ≤
      ε * (b - a) := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => ∑ j, q j • X j t) (∑ j, q j • fderiv ℝ (X j) t 1) t :=
    .fun_sum fun j _ => ((hX j t).hasFDerivAt.comp_hasDerivAt t
      Complex.ofRealCLM.hasDerivAt).const_smul (q j)
  have h2 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε)
    (fun t _ => (h1 t).hasDerivWithinAt) (fun t ht => ?_) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  · rw [Real.norm_of_nonneg (sub_nonneg.2 hab)] at h2
    refine (congrArg norm ?_).trans_le h2
    show b + ∑ j, q j • X j b - (a + ∑ j, q j • X j a) - (b - a) = _
    ring
  · refine (norm_fst_le ((Motion.ofFields X χ).part t q)).trans' (le_of_eq ?_) |>.trans (hq t)
    simp [Motion.ofFields, h t ht, Prod.fst_sum]

/-- The parameters of a motion that moves the point `x i`, if its derivatives are near the identity
between the distances `ρ` and `2 ρ` from this point. -/
theorem abs_le_of_map_endMotion (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|)
    {q : Fin k × Fin 2 → ℝ} {φ : ℂ → ℂ} {i : Fin k}
    (hφ : ∀ t : ℝ, |t - x i| ≤ 2 * ρ → φ t = (endMotion x ρ).map q t)
    (h : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, ρ ≤ |t - x i| ∧ |t - x i| ≤ 2 * ρ) →
      ‖φ b - φ a - (b - a)‖ ≤ ε * (b - a)) (j : Fin 2) : |q (i, j)| ≤ ε := by
  have hr (t : ℝ) : ‖(t : ℂ) - x i‖ = |t - x i| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hfar {t : ℝ} (ht : |t - x i| = 2 * ρ) : φ t = t := by
    rw [hφ t ht.le]
    refine endMotion_map_of_le hρ q fun j => ?_
    obtain rfl | hj := eq_or_ne j i
    · rw [hr, ht]
    · exact le_norm_sub_of_ne hx (by rw [hr, ht]) hj
  have hnear {t : ℝ} (ht : |t - x i| = ρ) :
      φ t = x i + ρ * q (i, 0) + (1 + q (i, 1)) * (t - x i) := by
    rw [hφ t (by linarith), endMotion_map_eq hρ hx q (by rw [hr, ht])]
  have h1 := h (x i + ρ) (x i + 2 * ρ) (by linarith) fun t ht => by
    rw [abs_of_nonneg (by linarith [ht.1])]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 := h (x i - 2 * ρ) (x i - ρ) (by linarith) fun t ht => by
    rw [abs_of_nonpos (by linarith [ht.2])]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hfar (by simp [abs_of_pos hρ]), hnear (by simp [abs_of_pos hρ])] at h1
  rw [hnear (by simp [abs_of_pos hρ]), hfar (by simp [abs_of_pos hρ])] at h2
  have h3 : |q (i, 0) + q (i, 1)| ≤ ε := by
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h1.trans_eq (by ring))) hρ
    rw [← abs_of_pos hρ, ← abs_mul, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_neg]
    congr 1
    rw [abs_of_pos hρ]
    push_cast
    ring
  have h4 : |q (i, 0) - q (i, 1)| ≤ ε := by
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h2.trans_eq (by ring))) hρ
    rw [← abs_of_pos hρ, ← abs_mul, ← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    rw [abs_of_pos hρ]
    push_cast
    ring
  rw [abs_le] at h3 h4 ⊢
  fin_cases j
  · exact ⟨by simp only [Fin.zero_eta]; linarith [h3.1, h4.1], by
      simp only [Fin.zero_eta]; linarith [h3.2, h4.2]⟩
  · exact ⟨by simp only [Fin.mk_one]; linarith [h3.1, h4.2], by
      simp only [Fin.mk_one]; linarith [h3.2, h4.1]⟩

theorem sum_bump_ofReal {i : Fin k} (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) {t : ℝ}
    (ht : ρ ≤ |t - x i|) (ht' : |t - x i| ≤ 2 * ρ) : ∑ j, bump (x j) (ρ / 2) t = 0 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at ht ht'
  refine sum_bump_eq_zero hρ fun j => ?_
  obtain rfl | hj := eq_or_ne j i
  · exact ht
  · linarith [le_norm_sub_of_ne hx ht' hj]

/-- The parameters of a motion of the punctures are bounded by its part. -/
theorem norm_le_of_endMotion (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (hε : 0 ≤ ε)
    {q : Fin k × Fin 2 → ℝ} (hq : ∀ z, ‖(endMotion x ρ).part z q‖ ≤ ε) : ‖q‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg hε).2 fun j => abs_le_of_map_endMotion hρ hx
    (φ := (endMotion x ρ).map q) (fun _ _ => rfl) (fun a b hab h => ?_) j.2
  exact norm_ofFields_sub_le (fun j => (contDiff_endField hρ j).differentiable (by simp)) hq
    (fun t ht => by rw [sum_bump_ofReal hρ hx (h t ht).1 (h t ht).2, sub_zero]) hab

/-- The parameters of a motion of the punctures and of infinity are bounded by its part. -/
theorem norm_le_of_discMotion (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (hR : 0 < R)
    (hxR : ∀ i, |x i| + 2 * ρ < R) (hε : 0 ≤ ε) {q : Fin k × Fin 2 ⊕ Unit → ℝ}
    (hq : ∀ z, ‖(discMotion x ρ R).part z q‖ ≤ ε) : ‖q‖ ≤ ε := by
  have hd : ∀ j, Differentiable ℝ ((Sum.elim (endField x ρ) fun _ z => (1 - bump 0 R z) • z :
      Fin k × Fin 2 ⊕ Unit → ℂ → ℂ) j) :=
    Sum.rec (fun j => (contDiff_endField hρ j).differentiable (by simp)) fun _ =>
      ((contDiff_const.sub (contDiff_bump hR)).smul contDiff_id).differentiable (by simp)
  have hone {t : ℝ} (ht : |t| ≤ 2 * R) : bump 0 (2 * R) t = 1 :=
    bump_eq_one (by positivity) (by simpa using ht)
  refine (pi_norm_le_iff_of_nonneg hε).2 (Sum.rec (fun j => ?_) fun _ => ?_)
  · have hjR := hxR j.1
    have hle {t : ℝ} (ht : |t - x j.1| ≤ 2 * ρ) : |t| ≤ R := by
      linarith [abs_sub_abs_le_abs_sub t (x j.1)]
    refine abs_le_of_map_endMotion hρ hx (q := fun j => q (.inl j))
      (φ := (discMotion x ρ R).map q) (fun t ht => ?_) (fun a b hab h => ?_) j.2
    · rw [discMotion_map_eq, bump_eq_one hR (by simpa using hle ht)]
      simp
    · exact norm_ofFields_sub_le hd hq (fun t ht => by
        rw [sum_bump_ofReal hρ hx (h t ht).1 (h t ht).2, sub_zero,
          hone (by linarith [hle (h t ht).2])]) hab
  · have hfar {t : ℝ} (ht : R ≤ t) (i : Fin k) : 2 * ρ ≤ ‖(t : ℂ) - x i‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact (by linarith [hxR i, le_abs_self (x i)] : 2 * ρ ≤ t - x i).trans (le_abs_self _)
    have h1 := norm_ofFields_sub_le hd hq (a := R) (b := 2 * R) (fun t ht => by
      rw [hone (by rw [abs_of_nonneg (hR.le.trans ht.1)]; exact ht.2), sum_bump_eq_zero hρ
        fun i => by linarith [hfar ht.1 i], sub_zero]) (by linarith)
    change ‖(discMotion x ρ R).map q (2 * R : ℝ) - (discMotion x ρ R).map q R - _‖ ≤ _ at h1
    rw [discMotion_map_eq, discMotion_map_eq, endMotion_map_of_le hρ _ (hfar (by linarith)),
      endMotion_map_of_le hρ _ (hfar le_rfl), bump_eq_zero hR (by simp [abs_of_pos hR]),
      bump_eq_one hR (by simp [abs_of_pos hR])] at h1
    have h2 : ‖((q (.inr ()) * (2 * R) : ℝ) : ℂ)‖ ≤ ε * R := by
      refine (congrArg norm ?_).trans_le (h1.trans_eq (by ring))
      push_cast
      ring
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * R)] at h2
    nlinarith [norm_nonneg (q (.inr ()))]

end Parts

/-- **Convergence at all points** of maps that are near `w` after motions which tend to the identity
and carry the punctures of `w` to theirs. -/
theorem tendstoDisc_of_motion {κ : Type*} [Finite κ] {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ}
    {u : ℕ → ℂ → Phase} {b : κ → ℝ} {w : ℂ → Phase} (hb : Function.Injective b)
    (hD : ∀ n, D n ⊆ upperHalf) {L : Set Phase} {X : Finset ℂ} {C : ℝ} (hX : X.Nonempty)
    (hXb : ∀ x ∈ X, x.im < 0 ∨ ∃ i, x = b i) (hw : IsBoundedMap L X C w) {φ : ℕ → ℂ → ℂ}
    (hφ : ∀ η > 0, ∀ᶠ n in atTop, (∀ z z', ‖φ n z - φ n z' - (z - z')‖ ≤ η * ‖z - z'‖) ∧
      ‖φ n 0‖ ≤ η ∧ ∀ i, φ n (b i) = a n i)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ D n, ∃ z ∈ upperHalf \ X, φ n z = y ∧
      relDist (u n y) (w z) ≤ ε) : TendstoDisc D a u b w := by
  obtain ⟨t₀, ht₀, hscale⟩ := exists_le_scale hb hX hXb
  have hid {η : ℝ} (hη : η ≤ 1 / 2) {φ : ℂ → ℂ}
      (h1 : ∀ z z', ‖φ z - φ z' - (z - z')‖ ≤ η * ‖z - z'‖) (h2 : ‖φ 0‖ ≤ η) (z : ℂ) :
      ‖z - φ z‖ ≤ η * (1 + ‖z‖) ∧ ‖z - φ z‖ ≤ 2 * η * (1 + ‖φ z‖) := by
    have h3 := h1 z 0
    rw [sub_zero] at h3
    have h4 : ‖z - φ z‖ ≤ η * (1 + ‖z‖) := by
      have h5 := norm_add_le (φ z - φ 0 - z) (φ 0)
      rw [show φ z - φ 0 - z + φ 0 = -(z - φ z) by ring, norm_neg] at h5
      linarith
    have h5 := norm_sub_norm_le z (φ z)
    have h6 : 1 + ‖z‖ ≤ 2 * (1 + ‖φ z‖) := by nlinarith [norm_nonneg z]
    exact ⟨h4, h4.trans ((mul_le_mul_of_nonneg_left h6 ((norm_nonneg _).trans h2)).trans_eq
      (by ring))⟩
  have hsum {ε ε₁ : ℝ} (h1 : ε₁ ≤ 1) (h2 : 5 * ε₁ ≤ ε) {x y z : Phase} (hy : y.2 ≠ 0)
      (hz : z.2 ≠ 0) (hxy : relDist x y ≤ ε₁) (hyz : relDist y z ≤ 2 * ε₁) : relDist x z ≤ ε := by
    refine (relDist_le hy hz x).trans ?_
    have h3 := Compactness.relDist_nonneg x y
    have h4 := Compactness.relDist_nonneg y z
    nlinarith
  refine ⟨fun i => ?_, fun t ht ε hε => ?_, t₀ / 2, half_pos ht₀, fun ε hε => ?_⟩
  · refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    obtain ⟨η, hη, hη'⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ η * (1 + ‖(b i : ℂ)‖) < ε := by
      refine ⟨min (1 / 2) (ε / (2 * (1 + ‖(b i : ℂ)‖))), by positivity, min_le_left _ _, ?_⟩
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (b i : ℂ)]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ η hη)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn.le
    have h4 := (hid hη'.1 h1 h2 (b i)).1
    rw [h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h4
    exact h4.trans_lt hη'.2
  · obtain ⟨m, hm, -, hfar⟩ := hscale (min t₀ (t / 2)) ⟨by positivity, min_le_left _ _⟩
    have hε₁ : 0 < min 1 (ε / 5) := by positivity
    obtain ⟨η, hη, hη'⟩ := IsBoundedMap.exists_relDist_le C hε₁
    filter_upwards [h _ hε₁, hφ (min (1 / 2) (η * m / 2)) (by positivity)] with n hn hφn y hy hyt
    obtain ⟨z, hz, rfl, hzw⟩ := hn y hy
    have hyX : φ n z ∉ (X : Set ℂ) := fun hyX => by
      rcases hXb _ hyX with h1 | ⟨i, h1⟩
      · exact absurd (hD n hy) (not_le.2 h1)
      · have h2 := hyt i
        rw [h1, sub_self, norm_zero] at h2
        exact ht.not_ge h2
    have h1 := hη' hX hw _ ⟨hD n hy, hyX⟩ z hz.1 <| by
      refine (hid (min_le_left _ _) hφn.1 hφn.2.1 z).2.trans ?_
      have h2 := hfar _ ⟨hD n hy, hyX⟩ fun i => by
        linarith [hyt i, min_le_right t₀ (t / 2)]
      have h3 := min_le_right (1 / 2) (η * m / 2)
      nlinarith [norm_nonneg (φ n z)]
    exact hsum (min_le_left _ _) (by linarith [min_le_right 1 (ε / 5)]) (hw.fibre_ne_zero z hz)
      (hw.fibre_ne_zero _ ⟨hD n hy, hyX⟩) hzw (by linarith [h1.2])
  · obtain ⟨m, hm, hnear, -⟩ := hscale t₀ ⟨ht₀, le_rfl⟩
    have hε₁ : 0 < min (1 / 2) (ε / 5) := by positivity
    obtain ⟨η, hη, hη'⟩ := IsBoundedMap.exists_relDist_le C hε₁
    filter_upwards [h _ hε₁, hφ (min (1 / 2) (η * m)) (by positivity)] with n hn hφn i y hy hyt
    obtain ⟨z, hz, rfl, hzw⟩ := hn y hy
    have h1 := hφn.1 z (b i)
    rw [hφn.2.2 i] at h1
    have h2 : ‖z - b i‖ ≤ t₀ := by
      have h3 := norm_sub_norm_le (z - b i) (φ n z - a n i)
      rw [norm_sub_rev (z - b i : ℂ)] at h3
      nlinarith [min_le_left (1 / 2) (η * m), norm_nonneg (z - b i)]
    have hyu : φ n z - a n i + b i ∈ upperHalf := by simpa [upperHalf] using hD n hy
    obtain ⟨h3, h4⟩ := hη' hX hw z hz (φ n z - a n i + b i) hyu <| by
      rw [show φ n z - a n i + b i - z = φ n z - a n i - (z - b i) by ring]
      refine h1.trans ?_
      have h3 := hnear z hz i h2
      have h4 := min_le_right (1 / 2) (η * m)
      nlinarith [norm_nonneg (z - b i)]
    have h5 := hw.fibre_ne_zero _ ⟨hyu, h3⟩
    exact hsum ((min_le_left _ _).trans (by norm_num)) (by linarith [min_le_right (1 / 2) (ε / 5)])
      (hw.fibre_ne_zero z hz) h5 hzw ((Compactness.relDist_le_two_mul h5 (hw.fibre_ne_zero z hz)
        (h4.trans (min_le_left _ _))).trans (by linarith))

end KnotContact.Gluing
