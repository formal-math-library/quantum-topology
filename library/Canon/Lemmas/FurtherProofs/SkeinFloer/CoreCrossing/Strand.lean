/-
Moving one strand of a framed link across the core of a tube.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.DentCurve

/-!
# Moving one strand across the core of a tube

A strand of a framed link which crosses the annulus between the core of a tube and a parallel circle
is made straight, and then moved to a dent in front of the core and to a dent behind it.  The two
framed links form a core crossing.

## Main definitions and results

* `FurtherProofs.SkeinFloer.IsStraightStrand`: a straight strand in front of the core, with clear
  space about it.
* `FurtherProofs.SkeinFloer.IsDented`: the strand moved to a dent.
* `FurtherProofs.SkeinFloer.exists_crossed_strand`: the strand moved across the core.
-/

open Set TopologicalSpace Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function is strictly monotone on an interval, up to the sign `ε`, if its derivative has this
sign. -/
theorem strictMonoOn_mul_of_deriv_pos {Y : ℝ → ℝ} (hY : Continuous Y) {ε a b : ℝ}
    (h : ∀ τ ∈ Icc a b, 0 < ε * deriv Y τ) : StrictMonoOn (fun τ => ε * Y τ) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_const.mul hY).continuousOn
    fun τ hτ => ?_
  rw [deriv_const_mul_field]
  exact h τ (interior_subset hτ)

/-- The band `b i₀` runs, along the window of half length `r` about `s₀`, as the strip of half width
`w` about the curve `P` of the tube `π`, flat in the direction of the core; the last coordinate of
the curve is monotone, with the sign `ε`, and vanishes at `s₀`.  The other parts of the bands stay
away, by the distance `d`, from the core of the tube and from the segment which joins it to the
point `P s₀`, and `e` is small against `d` and `r`. -/
structure IsStraightStrand (I : ModelWithCorners ℝ E H) (π : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) (i₀ : Fin n) (P : ℝ → EuclideanSpace ℝ (Fin 3))
    (s₀ r ρ ε d e w : ℝ) : Prop where
  isBandFamily : IsBandFamily I b
  contDiff : ContDiff ℝ ∞ P
  abs_sign : |ε| = 1
  rho_pos : 0 < ρ
  rho_lt : ρ < r
  r_lt : r < 1 / 4
  e_pos : 0 < e
  e_le : e ≤ 1 / 8
  four_e_le : 4 * e ≤ d
  w_pos : 0 < w
  w_le : w ≤ e
  apply_one_pos : 0 < P s₀ 1
  apply_two : P s₀ 2 = 0
  deriv_pos : ∀ τ ∈ Icc (s₀ - r) (s₀ + r), 0 < ε * deriv (fun τ => P τ 2) τ
  eq_strip : ∀ τ ∈ Icc (s₀ - r) (s₀ + r), ∀ s,
    b i₀ (τ, s) = π (P τ + (w * StripSurgery.clamp s) • EuclideanSpace.single 0 1)
  le_abs : ∀ τ ∈ Icc (s₀ - r) (s₀ + r), τ ∉ Icc (s₀ - ρ) (s₀ + ρ) → 4 * e ≤ |P τ 2|
  near : ∀ τ ∈ Icc (s₀ - ρ) (s₀ + ρ), ∀ k, |P τ k - P s₀ k| ≤ d / 2
  far_box : ∀ (i : Fin n) (τ s : ℝ), |s| ≤ 1 →
    (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo (s₀ - r) (s₀ + r)) → ∀ p : EuclideanSpace ℝ (Fin 3),
      |p 0 - P s₀ 0| ≤ d → p 1 ∈ Icc (-d) (P s₀ 1 + d) → |p 2| ≤ d → b i (τ, s) ≠ π p
  far_tube : ∀ (i : Fin n) (τ s : ℝ), |s| ≤ 1 →
    (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo (s₀ - r) (s₀ + r)) → ∀ p : EuclideanSpace ℝ (Fin 3),
      |p 1| ≤ d → |p 2| ≤ d → b i (τ, s) ≠ π p

/-- The bands `K` are the bands `b`, with the straight strand moved by the amount `u` towards the
dent of depth `a`. -/
structure IsDented (I : ModelWithCorners ℝ E H) (π : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) (i₀ : Fin n) (P : ℝ → EuclideanSpace ℝ (Fin 3)) (s₀ r e w a u : ℝ)
    (K : Fin n → ℝ × ℝ → M) : Prop where
  isBandFamily : IsBandFamily I K
  eq_strip : ∀ τ ∈ Ioo (s₀ - r) (s₀ + r), ∀ s, K i₀ (τ, s) =
    π (dentCurve P (P s₀ 0) e a u τ + (w * StripSurgery.clamp s) • EuclideanSpace.single 0 1)
  eq_far : ∀ (i : Fin n) (τ : ℝ), (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo (s₀ - r) (s₀ + r)) →
    ∀ s, K i =ᶠ[𝓝 (τ, s)] b i

namespace IsStraightStrand

variable {I : ModelWithCorners ℝ E H} {π : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {P : ℝ → EuclideanSpace ℝ (Fin 3)} {s₀ r ρ ε d e w : ℝ}

/-- The last coordinate of the strand is smooth. -/
theorem contDiff_apply_two (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w) :
    ContDiff ℝ ∞ fun τ => P τ 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp h.contDiff

/-- The last coordinate of the strand is monotone, with the sign `ε`. -/
theorem strictMonoOn (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w) :
    StrictMonoOn (fun τ => ε * P τ 2) (Icc (s₀ - r) (s₀ + r)) :=
  strictMonoOn_mul_of_deriv_pos h.contDiff_apply_two.continuous h.deriv_pos

/-- The last coordinate is a coordinate along the strand. -/
theorem injOn (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w) :
    InjOn (fun τ => P τ 2) (Icc (s₀ - r) (s₀ + r)) := fun _ hτ _ hτ' hh =>
  h.strictMonoOn.injOn hτ hτ' (congrArg (ε * ·) hh)

/-- **Moving a straight strand to a dent.**  The strand can be moved to the strip about the graph of
a dent of depth at most `e`. -/
theorem exists_family (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w)
    (hπ : IsLatticeCover I π tubeLattice) {a : ℝ} (ha : |a| ≤ e) :
    ∃ F : ℝ → Fin n → ℝ × ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2) ∧ F 0 = b ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsDented I π b i₀ P s₀ r e w a u (F u) := by
  have hw := h.w_pos
  have hwe := h.w_le
  have he := h.e_pos
  have hed := h.four_e_le
  have he8 := h.e_le
  have hr := h.r_lt
  have hκ1 : ∀ s, |s| ≤ 1 → w * StripSurgery.clamp s = w * s := fun s hs => by
    rw [StripSurgery.clamp_of_abs_le (hs.trans (by norm_num))]
  refine (exists_strand_family hπ h.isBandFamily i₀ (α := s₀ - ρ) (β := s₀ + ρ) (a := s₀ - r)
    (c := s₀ + r) (κ := fun s => w * StripSurgery.clamp s)
    (S := fun u τ => dentCurve P (P s₀ 0) e a u τ)
    (by linarith [h.rho_lt]) (by linarith [h.rho_lt]) (by linarith)
    (contDiff_const.mul StripSurgery.contDiff_clamp) (fun s hs => ?_) (fun s hs s' hs' hh => ?_)
    (fun s => ?_) (contDiff_dentCurve h.contDiff _ _ _) (fun u τ => ?_) (fun τ hτ τ' hτ' hh => ?_)
    (fun τ hτ => ?_) (fun u τ hτ hτ' => ?_) (fun τ hτ s => ?_)
    fun u hu τ hτ s hs i τ' s' hs' hf => ?_).imp fun F hF =>
      ⟨hF.1, hF.2.2.1, fun u hu => ⟨hF.2.1 u hu, hF.2.2.2.1 u, hF.2.2.2.2 u⟩⟩
  · have hev : (fun s => w * StripSurgery.clamp s) =ᶠ[𝓝 s] fun s => w * s := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const
        (show |s| < 3 / 2 by linarith)] with x hx
      rw [StripSurgery.clamp_of_abs_le hx.le]
    rw [hev.deriv_eq, deriv_const_mul_field, deriv_id'', mul_one]
    exact hw.ne'
  · have hh' : w * s = w * s' := by rw [← hκ1 s (abs_le.2 hs), ← hκ1 s' (abs_le.2 hs')]; exact hh
    exact mul_left_cancel₀ hw.ne' hh'
  · have h1 := StripSurgery.abs_clamp_le s
    rw [abs_mul, abs_of_pos hw]
    nlinarith
  · rw [dentCurve_apply_two, dentCurve_apply_two]
  · simp only [dentCurve_apply_two] at hh
    exact h.injOn (Ioo_subset_Icc_self hτ) (Ioo_subset_Icc_self hτ') hh
  · simp only [dentCurve_apply_two]
    exact fun h0 => (h.deriv_pos τ (Ioo_subset_Icc_self hτ)).ne' (by rw [h0, mul_zero])
  · have h1 := h.le_abs τ (Ioo_subset_Icc_self hτ) hτ'
    rw [dentCurve_of_le_abs he h1, dentCurve_of_le_abs he h1]
  · rw [dentCurve_zero]
    exact h.eq_strip τ (Ioo_subset_Icc_self hτ) s
  · have h1 := h.near τ hτ
    have h2 := dentWeight_mem (P τ 2 / e)
    set χ := dentWeight (P τ 2 / e) with hχ
    have h3 : u * χ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 h2.1, mul_le_one₀ hu.2 h2.1 h2.2⟩
    have h4 := hill_nonneg (P τ 2 / e)
    have h5 := hill_le_one (P τ 2 / e)
    have h6 : |a * hill (P τ 2 / e)| ≤ e := by
      rw [abs_mul, abs_of_nonneg h4]
      exact (mul_le_of_le_one_right (abs_nonneg a) h5).trans ha
    have h7 : |w * s| ≤ w := by
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le hs
    have h8 := h.apply_one_pos
    have h10 := abs_le.1 (h1 0)
    have h11 := abs_le.1 (h1 1)
    have h12 := abs_le.1 h6
    have h13 := abs_le.1 h7
    refine h.far_box i τ' s' hs' hf _ ?_ ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, dentCurve_apply_zero, ← hχ, hκ1 s hs]
      simp
      rw [abs_le]
      constructor <;> nlinarith [h3.1, h3.2]
    · simp only [PiLp.add_apply, PiLp.smul_apply, dentCurve_apply_one, ← hχ, hκ1 s hs]
      simp
      constructor <;> nlinarith [h3.1, h3.2]
    · have h9 := h1 2
      rw [h.apply_two, sub_zero] at h9
      simp only [PiLp.add_apply, PiLp.smul_apply, dentCurve_apply_two]
      simp
      linarith

/-- Along the middle of the window the last coordinate of the strand runs through `[-3e, 3e]`. -/
theorem exists_span (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w) :
    ∃ σ₁ σ₂ : ℝ, s₀ - r < σ₁ ∧ σ₁ < σ₂ ∧ σ₂ < s₀ + r ∧
      (fun τ => P τ 2) '' Icc σ₁ σ₂ = Icc (-(3 * e)) (3 * e) := by
  have he := h.e_pos
  have hρ := h.rho_pos
  have hρr := h.rho_lt
  have hε := h.abs_sign
  have hc : Continuous fun τ => ε * P τ 2 := continuous_const.mul h.contDiff_apply_two.continuous
  have habs : ∀ τ, |ε * P τ 2| = |P τ 2| := fun τ => by rw [abs_mul, hε, one_mul]
  have h0 : ε * P s₀ 2 = 0 := by rw [h.apply_two, mul_zero]
  have hs₀ : s₀ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  obtain ⟨σ₂, hσ₂, h2⟩ : ∃ σ₂ ∈ Icc s₀ (s₀ + (ρ + r) / 2), ε * P σ₂ 2 = 3 * e := by
    have h1 : s₀ + (ρ + r) / 2 ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
    have h2 := h.le_abs _ h1 fun h3 => by linarith [h3.2]
    have h3 := h.strictMonoOn hs₀ h1 (by linarith)
    simp only [h0] at h3
    rw [← habs, abs_of_pos h3] at h2
    exact intermediate_value_Icc (by linarith) hc.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨σ₁, hσ₁, h1⟩ : ∃ σ₁ ∈ Icc (s₀ - (ρ + r) / 2) s₀, ε * P σ₁ 2 = -(3 * e) := by
    have h1 : s₀ - (ρ + r) / 2 ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
    have h2 := h.le_abs _ h1 fun h3 => by linarith [h3.1]
    have h3 := h.strictMonoOn h1 hs₀ (by linarith)
    simp only [h0] at h3
    rw [← habs, abs_of_neg h3] at h2
    exact intermediate_value_Icc (by linarith) hc.continuousOn ⟨by linarith, by linarith⟩
  have hm1 : σ₁ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith [hσ₁.1], by linarith [hσ₁.2]⟩
  have hm2 : σ₂ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith [hσ₂.1], by linarith [hσ₂.2]⟩
  have hlt : σ₁ < σ₂ := (h.strictMonoOn.lt_iff_lt hm1 hm2).1 (by simp only [h1, h2]; linarith)
  refine ⟨σ₁, σ₂, by linarith [hσ₁.1], hlt, by linarith [hσ₂.2], ?_⟩
  ext y
  have hy : y ∈ Icc (-(3 * e)) (3 * e) ↔ ε * y ∈ Icc (-(3 * e)) (3 * e) := by
    rw [mem_Icc, ← abs_le, mem_Icc, ← abs_le, abs_mul, hε, one_mul]
  rw [hy]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Icc (s₀ - r) (s₀ + r) := ⟨hm1.1.trans hτ.1, hτ.2.trans hm2.2⟩
    rw [← h1, ← h2]
    exact ⟨h.strictMonoOn.monotoneOn hm1 hτ' hτ.1, h.strictMonoOn.monotoneOn hτ' hm2 hτ.2⟩
  · intro hy'
    obtain ⟨τ, hτ, h3⟩ := intermediate_value_Icc hlt.le hc.continuousOn (by rwa [h1, h2])
    refine ⟨τ, hτ, mul_left_cancel₀ (a := ε) ?_ h3⟩
    rintro rfl
    simp at hε

/-- The points of the moving strand with last coordinate `0`. -/
theorem eq_of_apply_two_eq_zero (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w)
    (hπ : IsLatticeCover I π tubeLattice) {a u τ x : ℝ} (hτ : τ ∈ Ioo (s₀ - r) (s₀ + r))
    {q : EuclideanSpace ℝ (Fin 3)}
    (hq : π q = π (dentCurve P (P s₀ 0) e a u τ + x • EuclideanSpace.single 0 1)) (hq2 : q 2 = 0) :
    τ = s₀ ∧ q 1 = P s₀ 1 + u * (a - P s₀ 1) := by
  have h1 := congrArg (tubeNormal π) hq
  rw [tubeNormal_apply hπ.2.2.2, tubeNormal_apply hπ.2.2.2, Prod.mk.injEq] at h1
  obtain ⟨h1, h2⟩ := h1
  have hP2 : P τ 2 = 0 := by
    rw [← hq2, h2]
    simp [dentCurve_apply_two]
  have hs : τ = s₀ := by
    have hr := h.rho_lt
    have hρ := h.rho_pos
    refine h.injOn (Ioo_subset_Icc_self hτ) ⟨by linarith, by linarith⟩ ?_
    simp only [hP2, h.apply_two]
  refine ⟨hs, ?_⟩
  rw [h1, ← hs]
  simp [dentCurve_apply_one, hP2, hill_zero, dentWeight_of_abs_le]

end IsStraightStrand

namespace IsDented

variable {I : ModelWithCorners ℝ E H} {π : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b K : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {P : ℝ → EuclideanSpace ℝ (Fin 3)}
  {s₀ r ρ ε d e w a u : ℝ}

/-- The points of the strand on the dent. -/
theorem apply_of_abs_le (hK : IsDented I π b i₀ P s₀ r e w a 1 K) (he : 0 < e) {τ s : ℝ}
    (hτ : τ ∈ Ioo (s₀ - r) (s₀ + r)) (hY : |P τ 2| ≤ 3 * e) (hs : |s| ≤ 1) :
    K i₀ (τ, s) = π !₂[P s₀ 0 + w * s, a * hill (P τ 2 / e), P τ 2] := by
  rw [hK.eq_strip τ hτ, dentCurve_one he hY, StripSurgery.clamp_of_abs_le (hs.trans (by norm_num))]
  congr 1
  ext k
  fin_cases k <;> simp

/-- A point of the bands is a point of the strand or a point of the other parts of the bands. -/
theorem exists_or (hK : IsDented I π b i₀ P s₀ r e w a u K) (i : Fin n) (τ : ℝ) :
    (∀ s, K i (τ, s) = b i (τ, s)) ∧
      (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo (s₀ - r) (s₀ + r)) ∨
    i = i₀ ∧ ∃ τ' ∈ Ioo (s₀ - r) (s₀ + r), ∀ s, K i (τ, s) = K i₀ (τ', s) := by
  by_cases hf : i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo (s₀ - r) (s₀ + r)
  · exact Or.inl ⟨fun s => (hK.eq_far i τ hf s).self_of_nhds, hf⟩
  · push Not at hf
    obtain ⟨rfl, k, hk⟩ := hf
    exact Or.inr ⟨rfl, _, hk, fun s =>
      (apply_add_int_of_periodic (hK.isBandFamily.2.1 i) k τ s).symm⟩

/-- Inside the square tube of half side `3 * e` the bands are the strip about the dent. -/
theorem inter_squareTube (hK : IsDented I π b i₀ P s₀ r e w a 1 K)
    (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w) (hπ : IsLatticeCover I π tubeLattice)
    (ha : |a| ≤ e) :
    bandSet K ∩ squareTube π (3 * e) = π '' dentStrip (P s₀ 0) w e a := by
  have he := h.e_pos
  have hw := h.w_pos
  have hed := h.four_e_le
  apply Subset.antisymm
  · rintro x ⟨⟨i, τ, s, hs, hx⟩, q, ⟨hq1, hq2⟩, rfl⟩
    rcases hK.exists_or i τ with ⟨hb, hf⟩ | ⟨rfl, τ', hτ', hb⟩
    · rw [hb] at hx
      exact absurd hx (h.far_tube i τ s hs hf q (hq1.trans (by linarith)) (hq2.trans (by linarith)))
    · rw [hb, hK.eq_strip τ' hτ'] at hx
      have h2 := congrArg Prod.snd (congrArg (tubeNormal π) hx)
      rw [tubeNormal_apply hπ.2.2.2, tubeNormal_apply hπ.2.2.2] at h2
      simp [dentCurve_apply_two] at h2
      rw [← h2] at hq2
      rw [← hK.eq_strip τ' hτ', hK.apply_of_abs_le he hτ' hq2 hs] at hx
      rw [← hx]
      refine ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
      · simp [abs_mul, abs_of_pos hw]
        exact mul_le_of_le_one_right hw.le hs
      · simp
      · simpa using hq2
  · rintro _ ⟨p, ⟨hp0, hp1, hp2⟩, rfl⟩
    obtain ⟨σ₁, σ₂, h1, h2, h3, h4⟩ := h.exists_span
    obtain ⟨τ, hτ, hτp⟩ := h4.symm.subset (abs_le.1 hp2)
    have hτp' : P τ 2 = p 2 := hτp
    have hs : |(p 0 - P s₀ 0) / w| ≤ 1 := by rwa [abs_div, abs_of_pos hw, div_le_one hw]
    refine ⟨⟨i₀, τ, (p 0 - P s₀ 0) / w, hs, ?_⟩, p, ⟨?_, hp2⟩, rfl⟩
    · rw [hK.apply_of_abs_le he ⟨h1.trans_le hτ.1, hτ.2.trans_lt h3⟩ (by rwa [hτp']) hs, hτp']
      congr 1
      ext k
      fin_cases k
      · simp [mul_div_cancel₀ _ hw.ne']
      · simp [hp1]
      · simp
    · rw [hp1, abs_mul, abs_of_nonneg (hill_nonneg _)]
      have h5 := mul_le_of_le_one_right (abs_nonneg a) (hill_le_one (p 2 / e))
      linarith

/-- Outside the square tube of half side `3 * e` the bands do not depend on the depth of the
dent. -/
theorem diff_squareTube_subset (hK : IsDented I π b i₀ P s₀ r e w a 1 K) {a' : ℝ}
    {K' : Fin n → ℝ × ℝ → M} (hK' : IsDented I π b i₀ P s₀ r e w a' 1 K') (he : 0 < e)
    (ha : |a| ≤ e) : bandSet K \ squareTube π (3 * e) ⊆ bandSet K' := by
  rintro _ ⟨⟨i, τ, s, hs, rfl⟩, hx⟩
  rcases hK.exists_or i τ with ⟨hb, hf⟩ | ⟨rfl, τ', hτ', hb⟩
  · exact ⟨i, τ, s, hs, by rw [hb, (hK'.eq_far i τ hf s).self_of_nhds]⟩
  · rw [hb] at hx ⊢
    have hY : 3 * e < |P τ' 2| := by
      by_contra hY
      push Not at hY
      refine hx ?_
      rw [hK.apply_of_abs_le he hτ' hY hs]
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · have h5 := mul_le_of_le_one_right (abs_nonneg a) (hill_le_one (P τ' 2 / e))
        simp [abs_mul, abs_of_nonneg (hill_nonneg _)]
        linarith
      · simpa using hY
    refine ⟨i, τ', s, hs, ?_⟩
    rw [hK.eq_strip τ' hτ', hK'.eq_strip τ' hτ', dentCurve_congr he (by linarith) a]

/-- The moved strand runs once through the strip about the dent. -/
theorem runsAlongDent (hK : IsDented I π b i₀ P s₀ r e w a 1 K)
    (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w) :
    RunsAlongDent I π (P s₀ 0) w e a (bandSet K) := by
  obtain ⟨σ₁, σ₂, h1, h2, h3, h4⟩ := h.exists_span
  have hr := h.r_lt
  refine ⟨n, K, i₀, fun τ => P τ 2, univ, σ₁, σ₂, hK.isBandFamily, rfl, h2, by linarith,
    isOpen_univ, subset_univ _, h.contDiff_apply_two.contDiffOn, fun τ hτ h0 => ?_, h4,
    fun τ hτ s hs => ?_⟩
  · exact (h.deriv_pos τ ⟨h1.le.trans hτ.1, hτ.2.trans h3.le⟩).ne' (by rw [h0, mul_zero])
  · exact hK.apply_of_abs_le h.e_pos ⟨h1.trans_le hτ.1, hτ.2.trans_lt h3⟩
      (abs_le.2 (h4.subset ⟨τ, hτ, rfl⟩)) (abs_le.2 hs)

/-- The bands miss a circle parallel to the core which they missed before, unless the strand is just
crossing it. -/
theorem notMem_tubeCircle (hK : IsDented I π b i₀ P s₀ r e w a u K)
    (h : IsStraightStrand I π b i₀ P s₀ r ρ ε d e w) (hπ : IsLatticeCover I π tubeLattice) {y : ℝ}
    (hy : Disjoint (bandSet b) (tubeCircle π y)) (hne : P s₀ 1 + u * (a - P s₀ 1) ≠ y) :
    Disjoint (bandSet K) (tubeCircle π y) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨i, τ, s, hs, rfl⟩ hx
  rcases hK.exists_or i τ with ⟨hb, -⟩ | ⟨rfl, τ', hτ', hb⟩
  · exact disjoint_left.1 hy ⟨i, τ, s, hs, (hb s).symm⟩ hx
  · obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hx
    rw [hb, hK.eq_strip τ' hτ'] at hq
    exact hne ((h.eq_of_apply_two_eq_zero hπ hτ' hq hq2).2.symm.trans hq1)

end IsDented

variable {I : ModelWithCorners ℝ E H} {π : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {s₀ t₀ x₀ : ℝ}

/-- A strand of a framed link which crosses the annulus between the core of a tube and a parallel
circle, as the first one on its way to the core, can be made straight. -/
theorem exists_isStraightStrand [IsManifold I ∞ M] [T2Space M] (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
    (hπ : IsLatticeCover I π tubeLattice) (hb : IsBandFamily I b) {U : Opens M}
    (hU : bandSet b ⊆ U) (hcore : ∀ i s, b i (s, 0) ∉ tubeCircle π 0) (hx₀ : 0 < x₀)
    (hp : b i₀ (s₀, 0) = π !₂[t₀, x₀, 0])
    (htr : deriv (fun s => (tubeNormal π (b i₀ (s, 0))).2) s₀ ≠ 0)
    (hmin : ∀ i s, ∀ x ∈ Ico 0 x₀, b i (s, 0) ≠ π !₂[t₀, x, 0]) :
    ∃ (c : Fin n → ℝ × ℝ → M) (P : ℝ → EuclideanSpace ℝ (Fin 3)) (r ρ ε d e w : ℝ),
      IsStraightStrand I π c i₀ P s₀ r ρ ε d e w ∧ P s₀ = !₂[t₀, x₀, 0] ∧
      (∀ i τ, c i (τ, 0) = b i (τ, 0)) ∧ bandSet c ⊆ U ∧
      ∀ V : Opens M, U ≤ V → setClass o V R A (bandSet c) = setClass o V R A (bandSet b) := by
  have hcs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => b i (s, 0) := fun i =>
    (hb.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff
  obtain ⟨P, r, ε, hP, hP0, hr, hr4, hε, hwin⟩ := exists_lift_window hE hπ (hcs i₀) hp htr
  have hPk : ∀ k : Fin 3, ContDiff ℝ ∞ fun τ => P τ k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hP
  have hsub : ∀ τ ∈ Icc (s₀ - r) (s₀ + r), τ ∈ Icc (s₀ - 2 * r) (s₀ + 2 * r) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hmono := strictMonoOn_mul_of_deriv_pos (hPk 2).continuous fun τ hτ =>
    (hwin τ (hsub τ hτ)).2.1
  -- the clear box
  obtain ⟨d, O, hd, hO, hCO, hbox, htube⟩ := exists_clear_box hπ
    (isCompact_farCore (fun i => (hb.1 i).continuous) hb.2.1 i₀ (s₀ - r) (s₀ + r)) hx₀.le
    (t₀ := t₀) (by
      rintro x hx ⟨i, τ, hf, hτ⟩
      rcases hx.2.lt_or_eq with hlt | rfl
      · exact hmin i τ x ⟨hx.1, hlt⟩ hτ
      · rw [← hp] at hτ
        obtain ⟨rfl, -, k, hk⟩ := hb.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp) hτ
        refine hf.resolve_left (not_not.2 rfl) k ?_
        rw [← hk]
        exact ⟨by linarith, by linarith⟩)
    (by
      rintro t ⟨i, τ, -, hτ⟩
      exact hcore i τ ⟨_, ⟨by simp, by simp⟩, hτ.symm⟩)
  -- the inner window
  obtain ⟨ρ, hρ, hρr, hnear⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      ∀ τ ∈ Icc (s₀ - ρ) (s₀ + ρ), ∀ k, |P τ k - P s₀ k| ≤ d / 2 := by
    have hev : ∀ᶠ τ in 𝓝 s₀, ∀ k, |P τ k - P s₀ k| ≤ d / 2 := by
      refine eventually_all.2 fun k => ?_
      have hc : ContinuousAt (fun τ => |P τ k - P s₀ k|) s₀ :=
        ((hPk k).continuous.sub continuous_const).abs.continuousAt
      exact (hc.eventually_lt_const (by simpa using half_pos hd)).mono fun τ h => h.le
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 := min_le_left (δ / 2) (r / 2)
    have h2 := min_le_right (δ / 2) (r / 2)
    refine ⟨min (δ / 2) (r / 2), by positivity, by linarith, fun τ hτ => hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2]
  -- the size of the dent
  obtain ⟨e, he, he8, hed, hle⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 8 ∧ 4 * e ≤ d ∧
      ∀ τ ∈ Icc (s₀ - r) (s₀ + r), τ ∉ Icc (s₀ - ρ) (s₀ + ρ) → 4 * e ≤ |P τ 2| := by
    have h0 : ε * P s₀ 2 = 0 := by simp [hP0]
    have hs₀ : s₀ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
    have hr1 : s₀ - ρ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
    have hr2 : s₀ + ρ ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
    have h1 := hmono hr1 hs₀ (by linarith)
    have h2 := hmono hs₀ hr2 (by linarith)
    simp only [h0] at h1 h2
    set m := min (-(ε * P (s₀ - ρ) 2)) (ε * P (s₀ + ρ) 2) with hm
    have hm0 : 0 < m := lt_min (by linarith) h2
    have hm1 := min_le_left (-(ε * P (s₀ - ρ) 2)) (ε * P (s₀ + ρ) 2)
    have hm2 := min_le_right (-(ε * P (s₀ - ρ) 2)) (ε * P (s₀ + ρ) 2)
    have h3 := min_le_left (1 / 8) (min (d / 4) (m / 4))
    have h4 := (min_le_right (1 / 8) (min (d / 4) (m / 4))).trans (min_le_left _ _)
    have h5 := (min_le_right (1 / 8) (min (d / 4) (m / 4))).trans (min_le_right _ _)
    refine ⟨min (1 / 8) (min (d / 4) (m / 4)), by positivity, h3, by linarith, fun τ hτ hτ' => ?_⟩
    have h6 : |P τ 2| = |ε * P τ 2| := by rw [abs_mul, hε, one_mul]
    rw [h6]
    rw [mem_Icc, not_and_or, not_le, not_le] at hτ'
    rcases hτ' with hτ' | hτ'
    · have h7 := hmono hτ hr1 hτ'
      simp only at h7
      linarith [neg_le_abs (ε * P τ 2)]
    · have h7 := hmono hr2 hτ hτ'
      simp only at h7
      linarith [le_abs_self (ε * P τ 2)]
  obtain ⟨c, w, hw, hwe, hc, hcc, hstrip, hfar, hcU, hcl⟩ := exists_straight_strand hE o R A hπ hb
    hU i₀ (a := s₀ - 2 * r) (a' := s₀ - r) (c' := s₀ + r) (c := s₀ + 2 * r) (by linarith)
    (by linarith) (by linarith) (by linarith) hP (fun τ hτ => (hwin τ hτ).1)
    (fun τ hτ h0 => (hwin τ hτ).2.1.ne' (by rw [h0, mul_zero])) (fun τ hτ => (hwin τ hτ).2.2) hO
    (fun i τ hf => hCO ⟨i, τ, hf, rfl⟩) he
  refine ⟨c, P, r, ρ, ε, d, e, w, ?_, hP0, hcc, hcU, hcl⟩
  refine ⟨hc, hP, hε, hρ, hρr, hr4, he, he8, hed, hw, hwe, by simpa [hP0] using hx₀, by simp [hP0],
    fun τ hτ => (hwin τ (hsub τ hτ)).2.1, hstrip, hle, hnear, fun i τ s hs hf p h0 h1 h2 h3 => ?_,
    fun i τ s hs hf p h1 h2 h3 => ?_⟩
  · refine hbox p (by simpa [hP0] using h0) (by simpa [hP0] using h1) h2 ?_
    rw [← h3]
    exact hfar i τ s hs hf
  · refine htube p h1 h2 ?_
    rw [← h3]
    exact hfar i τ s hs hf

/-- **Moving one strand across the core of a tube.**  Let a framed link miss the core of a tube and
a parallel circle, and let a strand of it cross the annulus between the two circles transversally,
as the first one on its way to the core.  The strand can be moved across the core.  The classes
before and after this move are equal in the complement of the parallel circle, and in the complement
of the core they differ by a combination of core crossings. -/
theorem exists_crossed_strand [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hπ : IsLatticeCover I π tubeLattice) {η : ℝ} {U₀ U₁ : Opens M}
    (hU₀ : (U₀ : Set M) = (tubeCircle π 0)ᶜ) (hU₁ : (U₁ : Set M) = (tubeCircle π η)ᶜ)
    (R : Type*) [CommRing R] (A : Rˣ) (hb : IsBandFamily I b) (hb₀ : bandSet b ⊆ U₀)
    (hb₁ : bandSet b ⊆ U₁) (hx₀ : x₀ ∈ Ioo 0 η) (hp : b i₀ (s₀, 0) = π !₂[t₀, x₀, 0])
    (htr : deriv (fun s => (tubeNormal π (b i₀ (s, 0))).2) s₀ ≠ 0)
    (hmin : ∀ i s, ∀ x ∈ Ico 0 x₀, b i (s, 0) ≠ π !₂[t₀, x, 0]) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ bandSet b' ⊆ U₀ ∧ bandSet b' ⊆ U₁ ∧
      setClass o U₀ R A (bandSet b) - setClass o U₀ R A (bandSet b') ∈
        coreCrossingSpan o U₀ R A π ∧
      setClass o U₁ R A (bandSet b) = setClass o U₁ R A (bandSet b') ∧
      b' i₀ (s₀, 0) ∉ tubeWall π η ∧
      ∀ i s, b' i (s, 0) ∈ tubeWall π η → (fun r => b' i (r, 0)) =ᶠ[𝓝 s] fun r => b i (r, 0) := by
  obtain ⟨c, P, r, ρ, ε, d, e, w, h, hP0, hcc, hcU, hcl⟩ := exists_isStraightStrand hE o R A hπ hb
    (U := U₀ ⊓ U₁) (subset_inter hb₀ hb₁)
    (fun i s => hU₀.subset (hb₀ ⟨i, s, 0, by simp, rfl⟩)) hx₀.1 hp htr hmin
  have he := h.e_pos
  have ha : |e / 16| ≤ e := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hP1 : P s₀ 1 = x₀ := by simp [hP0]
  obtain ⟨F, hFs, hF0, hF⟩ := h.exists_family hπ ha
  obtain ⟨G, hGs, hG0, hG⟩ := h.exists_family hπ (a := -(e / 16)) (by rwa [abs_neg])
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hc₀ : Disjoint (bandSet c) (tubeCircle π 0) := by
    rw [← subset_compl_iff_disjoint_right, ← hU₀]
    exact hcU.trans inter_subset_left
  have hc₁ : Disjoint (bandSet c) (tubeCircle π η) := by
    rw [← subset_compl_iff_disjoint_right, ← hU₁]
    exact hcU.trans inter_subset_right
  -- the strand moved to the front of the core
  have hFU : ∀ u ∈ Icc (0 : ℝ) 1, bandSet (F u) ⊆ U₀ := fun u hu => by
    rw [hU₀, subset_compl_iff_disjoint_right]
    have h2 : (1 - u) * x₀ + u * (e / 16) ∈ Ioi 0 := convex_Ioi (0 : ℝ) (mem_Ioi.2 hx₀.1)
      (mem_Ioi.2 (by positivity : 0 < e / 16)) (sub_nonneg.2 hu.2) hu.1 (by ring)
    refine (hF u hu).notMem_tubeCircle h hπ hc₀ (ne_of_gt ?_)
    rw [hP1]
    linarith [mem_Ioi.1 h2]
  -- the strand moved across the core
  have hGU : ∀ u ∈ Icc (0 : ℝ) 1, bandSet (G u) ⊆ U₁ := fun u hu => by
    rw [hU₁, subset_compl_iff_disjoint_right]
    have h2 : (1 - u) * x₀ + u * -(e / 16) ∈ Iio η := convex_Iio η (mem_Iio.2 hx₀.2)
      (mem_Iio.2 (by linarith [hx₀.1, hx₀.2] : -(e / 16) < η)) (sub_nonneg.2 hu.2) hu.1 (by ring)
    refine (hG u hu).notMem_tubeCircle h hπ hc₁ (ne_of_lt ?_)
    rw [hP1]
    linarith [mem_Iio.1 h2]
  have hGU₀ : bandSet (G 1) ⊆ U₀ := by
    rw [hU₀, subset_compl_iff_disjoint_right]
    refine (hG 1 h1).notMem_tubeCircle h hπ hc₀ (ne_of_lt ?_)
    linarith
  have hle₀ : U₀ ⊓ U₁ ≤ U₀ := inf_le_left
  have hle₁ : U₀ ⊓ U₁ ≤ U₁ := inf_le_right
  have hcore : ∀ (K : Fin n → ℝ × ℝ → M) i s, K i (s, 0) ∈ bandSet K := fun K i s =>
    ⟨i, s, 0, by simp, rfl⟩
  have hclF : setClass o U₀ R A (bandSet b) = setClass o U₀ R A (bandSet (F 1)) := by
    rw [← hcl U₀ hle₀, ← hF0]
    exact setClass_eq_of_family hFs (fun u hu => (hF u hu).isBandFamily)
      (hFU 0 (left_mem_Icc.2 zero_le_one)) (hFU 1 h1) fun u hu i s => hFU u hu (hcore _ i s)
  have hclG : setClass o U₁ R A (bandSet b) = setClass o U₁ R A (bandSet (G 1)) := by
    rw [← hcl U₁ hle₁, ← hG0]
    exact setClass_eq_of_family hGs (fun u hu => (hG u hu).isBandFamily)
      (hGU 0 (left_mem_Icc.2 zero_le_one)) (hGU 1 h1) fun u hu i s => hGU u hu (hcore _ i s)
  have hwall : ∀ τ ∈ Ioo (s₀ - r) (s₀ + r), G 1 i₀ (τ, 0) ∉ tubeWall π η := by
    rintro τ hτ ⟨q, ⟨hq1, hq2⟩, hq⟩
    rw [(hG 1 h1).eq_strip τ hτ] at hq
    have h2 := (h.eq_of_apply_two_eq_zero hπ hτ hq hq2).2
    linarith [hq1.1]
  refine ⟨G 1, (hG 1 h1).isBandFamily, hGU₀, hGU 1 h1, ?_, hclG, hwall s₀ ?_, fun i s hs => ?_⟩
  · obtain ⟨K₁, hK₁⟩ := (hF 1 h1).isBandFamily.exists_framedLink_opens (hFU 1 h1)
    obtain ⟨K₂, hK₂⟩ := (hG 1 h1).isBandFamily.exists_framedLink_opens hGU₀
    rw [hclF, setClass_eq_mk hK₁, setClass_eq_mk hK₂]
    refine Submodule.subset_span ⟨K₁, K₂, ?_, rfl⟩
    rw [hK₁, hK₂]
    refine ⟨P s₀ 0, w, e, he, h.e_le, h.w_pos, h.w_le, Subset.antisymm ?_ ?_,
      (hF 1 h1).inter_squareTube h hπ ha, (hG 1 h1).inter_squareTube h hπ (by rwa [abs_neg]),
      (hF 1 h1).runsAlongDent h⟩
    · exact fun x hx => ⟨(hF 1 h1).diff_squareTube_subset (hG 1 h1) he ha hx, hx.2⟩
    · exact fun x hx =>
        ⟨(hG 1 h1).diff_squareTube_subset (hF 1 h1) he (by rwa [abs_neg]) hx, hx.2⟩
  · have hr := h.rho_pos.trans h.rho_lt
    constructor <;> linarith
  · rcases (hG 1 h1).exists_or i s with ⟨-, hf⟩ | ⟨rfl, τ', hτ', hb'⟩
    · have hc : Tendsto (fun r : ℝ => (r, (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
        (by fun_prop : Continuous fun r : ℝ => (r, (0 : ℝ))).tendsto s
      filter_upwards [hc.eventually ((hG 1 h1).eq_far i s hf 0)] with r hr
      rw [hr, hcc]
    · rw [hb'] at hs
      exact absurd hs (hwall τ' hτ')

end FurtherProofs.SkeinFloer
