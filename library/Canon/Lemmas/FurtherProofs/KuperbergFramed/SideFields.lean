/-
The vector fields on one side of a disc near the base point of its rim.
-/
import Mathlib.Analysis.Complex.ReImTopology
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DiscSides
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FieldOverPrism

/-!
# The fields on one side of a disc

Near the base point of the rim of a disc a homotopy of vectors `b` and a field `V` are given, as in
`Canon.Lemmas.FurtherProofs.KuperbergFramed.DiscSides`. On one side of the disc both are changed
near the base point such that `b` is nowhere a non-negative multiple of `V`: the field is moved away
from the disc, and on the surface the tangential part of `b` turns around that of the field in
another way, which is possible because it is given on the boundary of a prism only.

## Main results

* `FurtherProofs.KuperbergFramed.exists_correction`: a map which has no zeros on the boundary of a
  prism is corrected inside.
* `FurtherProofs.KuperbergFramed.exists_side_fields`: the fields on one side of the disc.
-/

open Set Metric Filter
open scoped Topology unitInterval

namespace FurtherProofs.KuperbergFramed

variable {r ε : ℝ}

/-- **A map is corrected inside a prism** such that it has no zeros there. -/
theorem exists_correction {R : Set ℂ} (hR : Convex ℝ R) (hRc : IsCompact R)
    (hRi : (interior R).Nonempty) {φ : I × ℂ → ℂ} (hφ : ContinuousOn φ (univ ×ˢ R))
    (h0 : ∀ t, ∀ z ∈ R, t = 0 ∨ t = 1 ∨ z ∈ frontier R → φ (t, z) ≠ 0) :
    ∃ D : I × ℂ → ℂ, Continuous D ∧
      (∀ t z, t = 0 ∨ t = 1 ∨ z ∉ R ∨ z ∈ frontier R → D (t, z) = 0) ∧
      ∀ t, ∀ z ∈ R, φ (t, z) + D (t, z) ≠ 0 := by
  have hcl := hRc.isClosed.closure_eq
  let P : ℝ × ℂ → I × ℂ := fun q => (projIcc 0 1 zero_le_one q.1, q.2)
  have hP : Continuous P := (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  obtain ⟨F, hF, hFφ⟩ := exists_extension_prism hR hRc hRi rfl (f := φ ∘ P)
    (hφ.comp hP.continuousOn fun q hq => ⟨mem_univ _, hq.1.2⟩) fun q hq => h0 _ _ hq.1.2 (by
      rcases hq.2 with h | h | h
      · exact .inl (by simp [h])
      · exact .inr (.inl (by simp [h]))
      · exact .inr (.inr h))
  have hFt : ∀ t : I, ∀ z ∈ R, t = 0 ∨ t = 1 ∨ z ∈ frontier R → F (t, z) = φ (t, z) :=
    fun t z hz h => by
      rw [hFφ (t, z) ⟨⟨t.2, hz⟩, by
        rcases h with rfl | rfl | h
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr h)]⟩]
      simp [P]
  have hmem : ∀ (t : I) z, z ∈ R → (t, z) ∈ (univ ×ˢ R : Set (I × ℂ)) := fun t z hz =>
    ⟨mem_univ _, hz⟩
  have hfr : frontier (univ ×ˢ R : Set (I × ℂ)) = univ ×ˢ frontier R := frontier_univ_prod_eq R
  refine ⟨(univ ×ˢ R).indicator fun q => F (q.1, q.2) - φ q, continuous_indicator (fun q hq => ?_)
    ?_, fun t z h => ?_, fun t z hz => ?_⟩
  · rw [hfr] at hq
    have h1 : q.2 ∈ R := hcl ▸ frontier_subset_closure hq.2
    exact sub_eq_zero.2 (hFt q.1 q.2 h1 (.inr (.inr hq.2)))
  · rw [closure_prod_eq, hcl, closure_univ]
    exact (by fun_prop : Continuous fun q : I × ℂ => F (q.1, q.2)).continuousOn.sub hφ
  · by_cases hz : z ∈ R
    · rw [indicator_of_mem (hmem t z hz)]
      exact sub_eq_zero.2 (hFt t z hz (by tauto))
    · exact indicator_of_notMem (fun h => hz h.2) _
  · rw [indicator_of_mem (hmem t z hz)]
    simpa using hF _

/-- A function which is one at the origin and has its support in the ball of radius `ρ`. -/
noncomputable def hat (ρ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ := max 0 (1 - ‖x‖ / ρ)

theorem continuous_hat (ρ : ℝ) : Continuous (hat ρ) := by
  unfold hat
  fun_prop

theorem hat_nonneg (ρ : ℝ) (x : ℝ × ℝ × ℝ) : 0 ≤ hat ρ x := le_max_left _ _

theorem hat_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ × ℝ × ℝ} (hx : ρ ≤ ‖x‖) : hat ρ x = 0 :=
  max_eq_left (sub_nonpos.2 ((one_le_div hρ).2 hx))

/-- One half of a square of the plane. -/
theorem exists_halfSquare {ρ : ℝ} (hρ : 0 < ρ) (hε : ε = 1 ∨ ε = -1) :
    ∃ R : Set ℂ, Convex ℝ R ∧ IsCompact R ∧ (interior R).Nonempty ∧
      (∀ z, z ∈ R ↔ |z.re| ≤ ρ ∧ 0 ≤ ε * z.im ∧ |z.im| ≤ ρ) ∧
      ∀ z ∈ R, z ∈ frontier R ↔ |z.re| = ρ ∨ z.im = 0 ∨ |z.im| = ρ := by
  have key : ∀ a b : ℝ, a < b → (∀ v, v ∈ Icc a b ↔ 0 ≤ ε * v ∧ |v| ≤ ρ) →
      (∀ v ∈ Icc a b, v ∈ ({a, b} : Set ℝ) ↔ v = 0 ∨ |v| = ρ) →
      ∃ R : Set ℂ, Convex ℝ R ∧ IsCompact R ∧ (interior R).Nonempty ∧
        (∀ z, z ∈ R ↔ |z.re| ≤ ρ ∧ 0 ≤ ε * z.im ∧ |z.im| ≤ ρ) ∧
        ∀ z ∈ R, z ∈ frontier R ↔ |z.re| = ρ ∨ z.im = 0 ∨ |z.im| = ρ := fun a b hab h1 h2 => by
    refine ⟨Icc (-ρ) ρ ×ℂ Icc a b, ?_, ?_, ?_, fun z => ?_, fun z hz => ?_⟩
    · exact ((convex_Icc (-ρ) ρ).is_linear_preimage ⟨Complex.add_re, fun c z => by simp⟩).inter
        ((convex_Icc a b).is_linear_preimage ⟨Complex.add_im, fun c z => by simp⟩)
    · exact Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
        (Bornology.IsBounded.reProdIm (isBounded_Icc _ _) (isBounded_Icc _ _))
    · rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact ⟨⟨0, (a + b) / 2⟩, by simp [hρ], by
        constructor <;> linarith⟩
    · rw [Complex.mem_reProdIm, h1, mem_Icc, ← abs_le]
    · have h3 := Complex.mem_reProdIm.1 hz
      rw [Complex.frontier_reProdIm, frontier_Icc hab.le, frontier_Icc (by linarith),
        isClosed_Icc.closure_eq, isClosed_Icc.closure_eq, mem_union, Complex.mem_reProdIm,
        Complex.mem_reProdIm, h2 _ h3.2]
      have h4 : z.re ∈ ({-ρ, ρ} : Set ℝ) ↔ |z.re| = ρ := by
        rw [abs_eq hρ.le, mem_insert_iff, mem_singleton_iff, or_comm]
      rw [h4]
      tauto
  rcases hε with rfl | rfl
  · refine key 0 ρ hρ (fun v => ?_) fun v hv => ?_
    · rw [mem_Icc, one_mul]
      exact and_congr_right fun h => by rw [abs_of_nonneg h]
    · rw [mem_insert_iff, mem_singleton_iff, abs_of_nonneg hv.1]
  · refine key (-ρ) 0 (by linarith) (fun v => ?_) fun v hv => ?_
    · rw [mem_Icc, and_comm, neg_one_mul, neg_nonneg]
      exact and_congr_right fun h => by rw [abs_of_nonpos h, neg_le]
    · rw [mem_insert_iff, mem_singleton_iff, abs_of_nonpos hv.2, neg_eq_iff_eq_neg, or_comm]

/-- **One side of the disc.** The field `V` is changed to `G` and the homotopy `b` by a multiple of
`D` such that `b` is nowhere a non-negative multiple of the field. -/
theorem exists_side_fields {ρ η c₀ C : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hη : η ≤ 1 / 4) (hηc : η < c₀)
    (hc₀ : 0 < c₀) (hε : ε = 1 ∨ ε = -1) {b V : I × (ℝ × ℝ × ℝ) → ℝ × ℂ}
    (hb : ContinuousOn b (univ ×ˢ closedSide r ε))
    (hb1 : ∀ t, ∀ x ∈ closedSide r ε, 0 < (b (t, x)).1) (hb0 : ∀ t, (b (t, 0)).2 = 0)
    (hbS : ∀ t, ∀ x ∈ closedSide r ε, x.2.1 = 0 → x ≠ 0 → (b (t, x)).2 ≠ 0)
    (hbc : ∀ t, ∀ x ∈ closedSide r ε, x.2.1 = 0 → x.2.2 = 0 → x ≠ 0 → (b (t, x)).2.re ≠ 0)
    (hV : ContinuousOn V (univ ×ˢ openSide r ε))
    (hV0 : ∀ t, ∀ x ∈ openSide r ε, c₀ ≤ ‖V (t, x)‖)
    (hV1 : ∀ t, ∀ x ∈ openSide r ε, ‖V (t, x)‖ ≤ C)
    (hVs : ∀ t, ∀ x ∈ openSide r ε, ‖x‖ < ρ → -η ≤ ε * (V (t, x)).2.im)
    (hVS : ∀ t, ∀ x ∈ closedSide r ε, x.2.1 = 0 → x ≠ 0 →
      Tendsto V (𝓝[univ ×ˢ openSide r ε] (t, x)) (𝓝 (1, 0)))
    (hVD : ∀ t, ∀ x ∈ closedSide r ε, 0 < x.2.1 → x.2.2 = 0 →
      ∃ v, Tendsto V (𝓝[univ ×ˢ openSide r ε] (t, x)) (𝓝 v) ∧ 0 < ε * v.2.im ∧
        (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, x) ≠ c • v))
    (h01 : ∀ t, t = 0 ∨ t = 1 → ∀ x ∈ openSide r ε, ∀ c d : ℝ, 0 ≤ c → 0 ≤ ε * d →
      b (t, x) ≠ c • V (t, x) + (0, (d : ℂ) * Complex.I)) :
    ∃ (G : I × (ℝ × ℝ × ℝ) → ℝ × ℂ) (D : I × ℂ → ℂ),
      ContinuousOn G (univ ×ˢ (closedSide r ε \ {0})) ∧ Continuous D ∧
      (∀ t, ∀ x ∈ openSide r ε, ρ ≤ ‖x‖ → G (t, x) = V (t, x)) ∧
      (∀ t, ∀ x ∈ openSide r ε, G (t, x) ≠ 0) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ x ∈ closedSide r ε, x ≠ 0 → ∀ c : ℝ, 0 ≤ c →
        b (t, x) ≠ c • G (t, x)) ∧
      (∀ t, ∀ x ∈ closedSide r ε, x.2.1 = 0 → x ≠ 0 → G (t, x) ≠ 0 ∧ ∀ c : ℝ, 0 ≤ c →
        b (t, x) + (0, (b (t, x)).1 • D (t, ⟨x.1, x.2.2⟩)) ≠ c • G (t, x)) ∧
      (∀ t, ∀ x ∈ closedSide r ε, 0 < x.2.1 → x.2.2 = 0 → 0 < ε * (G (t, x)).2.im) ∧
      (∀ t, ∀ᶠ q in 𝓝 (b (t, 0)) ×ˢ 𝓝 (t, 0), q.2.2 ∈ openSide r ε →
        ∀ c : ℝ, 0 ≤ c → q.1 ≠ c • G q.2) ∧
      ∀ t z, t = 0 ∨ t = 1 ∨ ρ < |z.re| ∨ ρ < |z.im| ∨ ε * z.im ≤ 0 → D (t, z) = 0 := by
  obtain ⟨W, hW, hWV, hWC, hWS, hWD⟩ := exists_extension_side hε hV hV1 hVS hVD
  have hslice : ∀ {F : I × (ℝ × ℝ × ℝ) → ℝ × ℂ} {s : Set (ℝ × ℝ × ℝ)}, ContinuousOn F (univ ×ˢ s) →
      ∀ t, ContinuousOn (fun x => F (t, x)) s := fun hF t =>
    hF.comp (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  have hturn : ∀ t : I, t = 0 ∨ t = 1 → ∃ w : ℝ × ℝ × ℝ → ℝ, ContinuousOn w (closedSide r ε) ∧
      (∀ x ∈ closedSide r ε, x.2.1 = 0 → x.2.2 = 0 → w x = 0) ∧
      ∀ x ∈ closedSide r ε, x ≠ 0 → ∀ m c : ℝ, 0 ≤ m → 0 ≤ c → b (t, x) ≠
        c • (W (t, x) + m • ((0, ⟨-(w x * max (W (t, x)).1 0), ε⟩) : ℝ × ℂ)) := fun t ht =>
    exists_side_turn hε (hslice hb t) (hb1 t) (hbc t) (hslice hW t) (hWC t) (hWS t)
      (fun x hx h0 c hc h1 => by
        rcases hx.2.1.eq_or_lt with h2 | h2
        · rw [hWS t x hx h2.symm h0] at h1
          exact hbS t x hx h2.symm h0 (by rw [h1]; simp)
        · rcases hx.2.2.eq_or_lt with h3 | h3
          · exact (hWD t x hx h2 (by rcases hε with rfl | rfl <;> simpa using h3.symm)).2 ht c hc h1
          · refine h01 t ht x ⟨hx.1, h2, h3⟩ c 0 hc (by simp) ?_
            rw [h1, hWV t x ⟨hx.1, h2, h3⟩]
            simp)
      fun x hx c d hc hd => by
        rw [hWV t x hx]
        exact h01 t ht x hx c d hc hd
  obtain ⟨w₀, hw₀, hw₀0, hw₀b⟩ := hturn 0 (.inl rfl)
  obtain ⟨w₁, hw₁, hw₁0, hw₁b⟩ := hturn 1 (.inr rfl)
  obtain ⟨R, hR, hRc, hRi, hRm, hRf⟩ := exists_halfSquare hρ hε
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hεε
  let w : I × (ℝ × ℝ × ℝ) → ℝ := fun q => (1 - q.1) * w₀ q.2 + q.1 * w₁ q.2
  have hw : ContinuousOn w (univ ×ˢ closedSide r ε) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.mul
      (hw₀.comp continuousOn_snd fun q hq => hq.2)).add
    ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
      (hw₁.comp continuousOn_snd fun q hq => hq.2))
  let G : I × (ℝ × ℝ × ℝ) → ℝ × ℂ := fun q =>
    W q + hat ρ q.2 • ((0, ⟨-(w q * max (W q).1 0), ε⟩) : ℝ × ℂ)
  have hG : ContinuousOn G (univ ×ˢ (closedSide r ε \ {0})) := by
    refine hW.add (((continuous_hat ρ).comp continuous_snd).continuousOn.smul
      (continuousOn_const.prodMk ?_))
    have h1 : ContinuousOn (fun q => -(w q * max (W q).1 0)) (univ ×ˢ (closedSide r ε \ {0})) :=
      ((hw.mono (prod_mono_right sdiff_subset)).mul (hW.fst.sup continuousOn_const)).neg
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h1.prodMk continuousOn_const)
  have hGS : ∀ t, ∀ x ∈ closedSide r ε, x.2.1 = 0 → x ≠ 0 →
      G (t, x) = (1, hat ρ x • (⟨-w (t, x), ε⟩ : ℂ)) := fun t x hx h1 h0 => by
    simp [G, hWS t x hx h1 h0]
  have hGt : ∀ t, t = 0 ∨ t = 1 → ∀ x ∈ closedSide r ε, x ≠ 0 → ∀ c : ℝ, 0 ≤ c →
      b (t, x) ≠ c • G (t, x) := by
    rintro t (rfl | rfl) x hx h0 c hc
    · simpa [G, w] using hw₀b x hx h0 (hat ρ x) c (hat_nonneg _ _) hc
    · simpa [G, w] using hw₁b x hx h0 (hat ρ x) c (hat_nonneg _ _) hc
  have hbt : ∀ t, ∀ x ∈ closedSide r ε, x.2.1 = 0 → x.2.2 = 0 ∨ hat ρ x = 0 ∨ t = 0 ∨ t = 1 →
      (b (t, x)).2 ≠ (b (t, x)).1 • hat ρ x • (⟨-w (t, x), ε⟩ : ℂ) := fun t x hx h1 h2 h3 => by
    by_cases h0 : x = 0
    · have h4 : hat ρ 0 = 1 := by simp [hat]
      have h5 := congrArg Complex.im h3
      rw [h0, hb0, h4, one_smul] at h5
      have h6 := (hb1 t x hx).ne'
      rw [h0] at h6
      exact mul_ne_zero h6 hε0 (by simpa using h5.symm)
    rcases h2 with h2 | h2 | h2
    · refine hbc t x hx h1 h2 h0 ?_
      have : w (t, x) = 0 := by simp [w, hw₀0 x hx h1 h2, hw₁0 x hx h1 h2]
      rw [h3, this]
      simp
    · exact hbS t x hx h1 h0 (by rw [h3, h2, zero_smul, smul_zero])
    · refine hGt t h2 x hx h0 (b (t, x)).1 (hb1 t x hx).le ?_
      rw [hGS t x hx h1 h0]
      exact Prod.ext (by simp) h3
  let i : ℂ → ℝ × ℝ × ℝ := fun z => (z.re, 0, z.im)
  have hi : Continuous i := by fun_prop
  have hiR : ∀ z ∈ R, i z ∈ closedSide r ε := fun z hz => by
    have h1 := (hRm z).1 hz
    refine ⟨?_, le_rfl, h1.2.1⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ?_ hρr
    simp [i, Prod.norm_def, h1.1, h1.2.2]
  let Y : I × (ℝ × ℝ × ℝ) → ℂ := fun q => hat ρ q.2 • (⟨-w q, ε⟩ : ℂ)
  have hY : ContinuousOn Y (univ ×ˢ closedSide r ε) :=
    ((continuous_hat ρ).comp continuous_snd).continuousOn.smul
      (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (hw.neg.prodMk continuousOn_const))
  obtain ⟨D, hD, hD0, hDφ⟩ := exists_correction hR hRc hRi
    (φ := fun q => (b (q.1, i q.2)).1⁻¹ • (b (q.1, i q.2)).2 - Y (q.1, i q.2)) (by
      have h1 : ContinuousOn (fun q : I × ℂ => b (q.1, i q.2)) (univ ×ˢ R) :=
        hb.comp (by fun_prop) fun q hq => ⟨mem_univ _, hiR q.2 hq.2⟩
      exact ((h1.fst.inv₀ fun q hq => (hb1 _ _ (hiR q.2 hq.2)).ne').smul h1.snd).sub
        (hY.comp (by fun_prop) fun q hq => ⟨mem_univ _, hiR q.2 hq.2⟩)) fun t z hz h1 h2 => by
      have h3 := hb1 t (i z) (hiR z hz)
      refine hbt t (i z) (hiR z hz) rfl ?_ ?_
      · rw [hRf z hz] at h1
        have h4 : ∀ v : ℝ, |v| = ρ → |v| ≤ ‖i z‖ → hat ρ (i z) = 0 := fun v h4 h5 =>
          hat_eq_zero hρ (h4 ▸ h5)
        rcases h1 with h1 | h1 | h1 | h1 | h1
        · exact .inr (.inr (.inl h1))
        · exact .inr (.inr (.inr h1))
        · exact .inr (.inl (h4 _ h1 (norm_fst_le (i z))))
        · exact .inl h1
        · exact .inr (.inl (h4 _ h1 ((norm_snd_le (i z).2).trans (norm_snd_le (i z)))))
      · change _ = (b (t, i z)).1 • Y (t, i z)
        rw [← (sub_eq_zero.1 h2 : _ = Y (t, i z)), smul_smul, mul_inv_cancel₀ h3.ne', one_smul]
  refine ⟨G, D, hG, hD, fun t x hx h1 => ?_, fun t x hx h1 => ?_, hGt, fun t x hx h1 h0 => ?_,
    fun t x hx h1 h2 => ?_, fun t => ?_, fun t z h1 => hD0 t z ?_⟩
  · simp [G, hat_eq_zero hρ h1, hWV t x hx]
  · have e1 : (V (t, x)).1 = 0 := by simpa [G, hWV t x hx] using congrArg Prod.fst h1
    have e2 : (V (t, x)).2 = (⟨0, -(hat ρ x * ε)⟩ : ℂ) := by
      have := congrArg Prod.snd h1
      simp only [G, hWV t x hx, e1, max_self, mul_zero, neg_zero] at this
      apply Complex.ext
      · simpa using congrArg Complex.re this
      · simpa using eq_neg_of_add_eq_zero_left (congrArg Complex.im this)
    have hx0 : hat ρ x = ‖V (t, x)‖ := by
      have h2 : V (t, x) = (0, (⟨0, -(hat ρ x * ε)⟩ : ℂ)) := Prod.ext e1 e2
      have h3 : (⟨0, -(hat ρ x * ε)⟩ : ℂ) = (-(hat ρ x * ε) : ℝ) * Complex.I := by
        apply Complex.ext <;> simp
      have h4 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      rw [h2, h3, Prod.norm_def]
      simp [h4, abs_of_nonneg (hat_nonneg ρ x), hat_nonneg ρ x]
    have h5 := hV0 t x hx
    by_cases h6 : ‖x‖ < ρ
    · have h7 := hVs t x hx h6
      rw [e2] at h7
      simp only at h7
      have h8 : ε * -(hat ρ x * ε) = -hat ρ x := by linear_combination -hat ρ x * hεε
      rw [h8] at h7
      linarith
    · have := hat_eq_zero hρ (not_lt.1 h6)
      linarith
  · refine ⟨fun h2 => ?_, fun c hc h2 => ?_⟩
    · rw [hGS t x hx h1 h0] at h2
      simpa using congrArg Prod.fst h2
    · rw [hGS t x hx h1 h0] at h2
      have e1 : (b (t, x)).1 = c := by simpa using congrArg Prod.fst h2
      have e2 : (b (t, x)).2 + (b (t, x)).1 • D (t, ⟨x.1, x.2.2⟩) = c • Y (t, x) :=
        congrArg Prod.snd h2
      have e3 : i ⟨x.1, x.2.2⟩ = x := Prod.ext rfl (Prod.ext h1.symm rfl)
      have h3 := (hb1 t x hx).ne'
      by_cases hz : (⟨x.1, x.2.2⟩ : ℂ) ∈ R
      · refine hDφ t _ hz ?_
        simp only [e3]
        rw [← smul_right_inj h3, smul_zero, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ h3,
          one_smul, sub_add_eq_add_sub, e2, e1, sub_self]
      · rw [hD0 t _ (.inr (.inr (.inl hz))), smul_zero, add_zero, ← e1] at e2
        refine hbt t x hx h1 (.inr (.inl (hat_eq_zero hρ ?_))) e2
        by_contra! h4
        refine hz ((hRm _).2 ⟨?_, hx.2.2, ?_⟩)
        · exact (norm_fst_le x).trans h4.le
        · exact (norm_snd_le x.2).trans ((norm_snd_le x).trans h4.le)
  · have h3 := (hWD t x hx h1 h2).1
    have h4 : ε * (G (t, x)).2.im = ε * (W (t, x)).2.im + hat ρ x := by
      simp [G]
      linear_combination hat ρ x * hεε
    rw [h4]
    exact add_pos_of_pos_of_nonneg h3 (hat_nonneg _ _)
  · have hx0 : (0 : ℝ × ℝ × ℝ) ∈ closedSide r ε := ⟨by simpa using hρ.trans hρr, le_rfl, by simp⟩
    have hc := hb1 t 0 hx0
    have hK : 0 < max C 1 := lt_max_of_lt_right one_pos
    have h1 : ∀ᶠ v : ℝ × ℂ in 𝓝 (b (t, 0)), (b (t, 0)).1 / 2 < v.1 ∧
        |v.2.im| < (b (t, 0)).1 / (8 * max C 1) := by
      refine (continuous_fst.continuousAt.eventually_const_lt (half_lt_self hc)).and
        (((by fun_prop : Continuous fun v : ℝ × ℂ => |v.2.im|).tendsto _).eventually_lt_const ?_)
      rw [hb0, Complex.zero_im, abs_zero]
      positivity
    have h2 : ∀ᶠ q : I × (ℝ × ℝ × ℝ) in 𝓝 (t, 0), ‖q.2‖ < ρ / 2 :=
      ((by fun_prop : Continuous fun q : I × (ℝ × ℝ × ℝ) => ‖q.2‖).tendsto _).eventually_lt_const
        (by simpa using hρ)
    filter_upwards [h1.prod_mk h2] with q hq hx c' hc' h3
    have h4 : G q.2 = G (q.2.1, q.2.2) := rfl
    have e1 : q.1.1 = c' * (V (q.2.1, q.2.2)).1 := by
      rw [h3, h4]
      simp [G, hWV _ _ hx]
    have e2 : ε * q.1.2.im = c' * (ε * (V (q.2.1, q.2.2)).2.im + hat ρ q.2.2) := by
      rw [h3, h4]
      simp [G, hWV _ _ hx]
      linear_combination c' * hat ρ q.2.2 * hεε
    have h5 : (V (q.2.1, q.2.2)).1 ≤ max C 1 :=
      (le_abs_self _).trans ((norm_fst_le (V _)).trans ((hV1 _ _ hx).trans (le_max_left _ _)))
    have h6 : 1 / 2 ≤ hat ρ q.2.2 := by
      refine le_trans ?_ (le_max_right _ _)
      have : ‖q.2.2‖ / ρ ≤ 1 / 2 := by
        rw [div_le_iff₀ hρ]
        linarith [hq.2]
      linarith
    have h7 := hVs q.2.1 q.2.2 hx (by linarith [hq.2])
    have h8 : ε * q.1.2.im ≤ |q.1.2.im| := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul]
      rcases hε with rfl | rfl <;> simp
    have h9 : c' / 4 ≤ ε * q.1.2.im := by
      rw [e2]
      nlinarith
    have h10 : (b (t, 0)).1 / 2 < c' * max C 1 :=
      (hq.1.1.trans_eq e1).trans_le (mul_le_mul_of_nonneg_left h5 hc')
    have h11 := hq.1.2
    rw [lt_div_iff₀ (by positivity)] at h11
    nlinarith
  · rcases h1 with h1 | h1 | h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl fun h => h1.not_ge ((hRm z).1 h).1))
    · exact .inr (.inr (.inl fun h => h1.not_ge ((hRm z).1 h).2.2))
    · by_cases hz : z ∈ R
      · have h2 := le_antisymm h1 ((hRm z).1 hz).2.1
        exact .inr (.inr (.inr ((hRf z hz).2 (.inr (.inl ((mul_eq_zero.1 h2).resolve_left hε0))))))
      · exact .inr (.inr (.inl hz))

end FurtherProofs.KuperbergFramed
