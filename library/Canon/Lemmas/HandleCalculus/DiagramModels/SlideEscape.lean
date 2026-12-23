/-
The complements of the circles of a handle slide are connected.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideSheet

/-!
# Complements of the slide curves

The lower sheet is connected and misses every curve.  A point of the upper sheet off the curves of
one colour is joined to the rim without meeting them, by a segment to the centre of its circle, by
a vertical ray, or, between the two circles after the slide, around the inner circle to the centre
of the outer one.

## Main results

* `HandleCalculus.DiagramModels.isPathConnected_compl_slide`: the complement of the curves of one
  colour is path connected.
-/

open Set Metric Topology
open Surface.StandardModel
open scoped ComplexConjugate

noncomputable section

namespace HandleCalculus.DiagramModels

open Surface (standard)

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane set `K` can be escaped from `v`: a path off it leads to a point under which the
profile is not positive, or far out. -/
def Escapes (K : Set ℂ) (v : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = v ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K) ∧
    (profile 2 (pantsPoint (γ 1)).re (pantsPoint (γ 1)).im ≤ 0 ∨ 4 < ‖γ 1 - 1 / 2‖)

/-- A farther point from `1/2` lies under a point nearer the rim. -/
theorem normSq_pantsPoint_lt {v w : ℂ} (h : ‖v - 1 / 2‖ < ‖w - 1 / 2‖) :
    Complex.normSq (pantsPoint v) < Complex.normSq (pantsPoint w) := by
  have hn : ∀ u : ℂ, (u.re - 1 / 2) ^ 2 + u.im ^ 2 = ‖u - 1 / 2‖ ^ 2 := fun u => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h' := normSq_pantsPoint v
  have h'' := normSq_pantsPoint w
  have hlt := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [← hn, ← hn] at hlt
  have := inv_strictAnti₀ (by positivity : 0 < 1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2))
    (show 1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2) <
      1 + 169 / 100 * ((w.re - 1 / 2) ^ 2 + w.im ^ 2) by linarith)
  linarith

/-- Far from `1/2` the point of the disc is outside both holes. -/
theorem profile_nonneg_of_far {v : ℂ} (hv : 4 < ‖v - 1 / 2‖) {x y : ℝ}
    (h : Complex.normSq (pantsPoint v) ≤ x ^ 2 + y ^ 2) (h1 : x ^ 2 + y ^ 2 ≤ 1) :
    0 ≤ profile 2 x y := by
  have h' := normSq_pantsPoint_lt (v := (1 / 2 : ℂ) + 2) (w := v) (by simp; linarith)
  have e := normSq_pantsPoint ((1 / 2 : ℂ) + 2)
  norm_num at e
  rw [profile_two_nonneg_iff]
  refine ⟨h1, ?_⟩
  by_contra hc
  obtain ⟨hl, hu⟩ := abs_le_of_sq_le_sq' (show (|x| - 1 / 2) ^ 2 ≤ (1 / 6) ^ 2 by
    nlinarith [sq_nonneg y]) (by norm_num)
  nlinarith [sq_abs x, abs_nonneg x]

/-- **If every point off a set can escape, the complement of its image in the surface is path
connected.** -/
theorem isPathConnected_compl_image {K : Set ℂ} (hK : K ⊆ Manifold3.discWithHoles 2)
    (hesc : ∀ v ∉ K, Escapes K v) :
    IsPathConnected ((pantsSheet '' K)ᶜ : Set (standard 2)) := by
  let S : Set E3 := carrier 2 ∩ {q | q 2 ≤ 0 ∨ (⟨q 0, q 1⟩ : ℂ) ∉ pantsPoint '' K}
  have hS : Subtype.val '' ((pantsSheet '' K)ᶜ : Set (standard 2)) = S := by
    ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q.2, or_iff_not_imp_left.2 fun hz ⟨v, hv, e⟩ => hq ⟨v, hv, Subtype.ext ?_⟩⟩
      have hP := (profile_pos_of_mem_discWithHoles (hK hv)).le
      have hq2 : (q : E3) 2 ^ 2 = profile 2 ((q : E3) 0) ((q : E3) 1) := q.2
      rw [pantsSheet_val hP, e]
      ext l
      fin_cases l
      · simp [sheet]
      · simp [sheet]
      · simp only [sheet, ← hq2, Real.sqrt_sq_eq_abs]
        simp [abs_of_pos (not_le.1 hz)]
    · rintro ⟨hq, hz⟩
      refine ⟨⟨q, hq⟩, fun ⟨v, hv, e⟩ => ?_, rfl⟩
      have hP := profile_pos_of_mem_discWithHoles (hK hv)
      have he : sheet 2 1 (pantsPoint v) = q := by
        rw [← pantsSheet_val hP.le, e]
      rcases hz with hz | hz
      · rw [← he] at hz
        simp [sheet] at hz
        linarith [Real.sqrt_pos.2 hP]
      · exact hz ⟨v, hv, by rw [← he]; simp [sheet]⟩
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, hS]
  have hone : profile 2 1 0 = 0 := by simp [profile_two_eq]
  let b : E3 := sheet 2 (-1) 1
  have hlow : sheet 2 (-1) '' {w : ℂ | 0 ≤ profile 2 w.re w.im} ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨sheet_mem_carrier (by norm_num) hw, Or.inl (by simp [sheet, Real.sqrt_nonneg])⟩
  have lower : ∀ w : ℂ, 0 ≤ profile 2 w.re w.im → JoinedIn S b (sheet 2 (-1) w) := fun w hw =>
    (((isPathConnected_region 2).image (continuous_sheet 2 (-1))).joinedIn _
      ⟨1, by simp [hone], rfl⟩ _ ⟨w, hw, rfl⟩).mono hlow
  have rim : ∀ w : ℂ, profile 2 w.re w.im = 0 → JoinedIn S b (sheet 2 1 w) := fun w hw => by
    have : sheet 2 1 w = sheet 2 (-1) w := by simp [sheet, hw]
    exact this ▸ lower w hw.ge
  have upper : ∀ w : ℂ, 0 ≤ profile 2 w.re w.im → w ∉ pantsPoint '' K → sheet 2 1 w ∈ S :=
    fun w hw hn => ⟨sheet_mem_carrier (by norm_num) hw, Or.inr (by simpa [sheet] using hn)⟩
  have segm : ∀ (g : ℝ → ℂ) (t : ℝ), Continuous g → 0 ≤ t →
      (∀ r ∈ Icc 0 t, 0 ≤ profile 2 (g r).re (g r).im ∧ g r ∉ pantsPoint '' K) →
      JoinedIn S (sheet 2 1 (g 0)) (sheet 2 1 (g t)) := fun g t hg ht h =>
    ((((convex_Icc 0 t).isPathConnected ⟨0, left_mem_Icc.2 ht⟩).image
      ((continuous_sheet 2 1).comp hg)).joinedIn _ ⟨0, left_mem_Icc.2 ht, rfl⟩
        _ ⟨t, right_mem_Icc.2 ht, rfl⟩).mono
      (image_subset_iff.2 fun r hr => upper _ (h r hr).1 (h r hr).2)
  refine ⟨b, hlow ⟨1, by simp [hone], rfl⟩, fun {q} hq => ?_⟩
  obtain ⟨hqc, hq'⟩ := hq
  have hq2 : q 2 ^ 2 = profile 2 (q 0) (q 1) := hqc
  set w : ℂ := ⟨q 0, q 1⟩
  by_cases hz : q 2 ≤ 0
  · have : sheet 2 (-1) w = q := by
      ext l
      fin_cases l <;>
        simp [sheet, w, ← hq2, Real.sqrt_sq_eq_abs, abs_of_nonpos hz]
    exact this ▸ lower w (by simp [w, ← hq2, sq_nonneg])
  have hn := hq'.resolve_left hz
  have he : sheet 2 1 w = q := by
    ext l
    fin_cases l <;>
      simp [sheet, w, ← hq2, Real.sqrt_sq_eq_abs, abs_of_pos (not_le.1 hz)]
  have hPw : 0 < profile 2 w.re w.im := by
    show 0 < profile 2 (q 0) (q 1)
    rw [← hq2]
    exact pow_pos (not_le.1 hz) 2
  have hwn : Complex.normSq w < 1 := by
    rw [Complex.normSq_apply]
    by_contra hc
    have h1 := (profile_two_nonneg_iff.1 hPw.le).1
    exact hPw.ne' (profile_eq_zero_iff.2 (Or.inl (by linarith)))
  set v := unPants w
  have hvK : v ∉ K := fun h => hn ⟨v, h, pantsPoint_unPants hwn⟩
  obtain ⟨γ, hγ, h0, hoff, hend⟩ := hesc v hvK
  let g : ℝ → ℂ := fun t => pantsPoint (γ t)
  have hg : Continuous g := continuous_pantsPoint.comp hγ
  have hg0 : g 0 = w := by simp only [g, h0]; exact pantsPoint_unPants hwn
  have hgK : ∀ t ∈ Icc (0 : ℝ) 1, g t ∉ pantsPoint '' K := fun t ht h => by
    obtain ⟨u, hu, e⟩ := h
    exact hoff t ht (injective_pantsPoint e ▸ hu)
  let f : ℝ → ℝ := fun t => profile 2 (g t).re (g t).im
  have hf : Continuous f := by
    simp only [f, profile_two_eq]
    fun_prop
  rw [← he, ← hg0]
  rcases (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic 0).eq_empty_or_nonempty with hT | hT
  · have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f t := fun t ht =>
      not_le.1 fun h => (eq_empty_iff_forall_notMem.1 hT t) ⟨ht, h⟩
    have hfar := hend.resolve_left (hpos 1 (right_mem_Icc.2 zero_le_one)).not_ge
    refine (JoinedIn.trans ?_ (segm g 1 hg zero_le_one
      fun r hr => ⟨(hpos r hr).le, hgK r hr⟩).symm)
    -- from the far point straight out to the rim
    have hlt := normSq_pantsPoint_lt_one (γ 1)
    have h22 := normSq_pantsPoint_lt (v := (1 / 2 : ℂ)) (w := γ 1)
      (by rw [sub_self, norm_zero]; linarith)
    have hpne : 0 < ‖g 1‖ := norm_pos_iff.2 fun h => by
      simp only [g] at h
      rw [h, map_zero] at h22
      linarith [Complex.normSq_nonneg (pantsPoint (1 / 2 : ℂ))]
    have hnorm : Complex.normSq (g 1) = ‖g 1‖ ^ 2 := (Complex.sq_norm _).symm
    have hle : ‖g 1‖ ≤ 1 := by
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [← hnorm]
      exact hlt.le
    let out : ℝ → ℂ := fun t => ((1 + t * (‖g 1‖⁻¹ - 1) : ℝ) : ℂ) * g 1
    have hout : ∀ t ∈ Icc (0 : ℝ) 1, ‖g 1‖ ≤ ‖out t‖ ∧ ‖out t‖ ≤ 1 := fun t ht => by
      have hi : 1 ≤ ‖g 1‖⁻¹ := (one_le_inv₀ hpne).2 hle
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith [ht.1])]
      constructor
      · exact le_mul_of_one_le_left hpne.le (by nlinarith [ht.1])
      · calc (1 + t * (‖g 1‖⁻¹ - 1)) * ‖g 1‖ ≤ ‖g 1‖⁻¹ * ‖g 1‖ := by
              gcongr
              nlinarith [ht.2]
          _ = 1 := inv_mul_cancel₀ hpne.ne'
    have hj := segm out 1 (by fun_prop) zero_le_one fun r hr => by
      obtain ⟨h1, h2⟩ := hout r hr
      have hr2 := Complex.sq_norm (out r)
      rw [Complex.normSq_apply] at hr2
      constructor
      · refine profile_nonneg_of_far hfar ?_ (by nlinarith [norm_nonneg (out r)])
        rw [show (pantsPoint (γ 1)) = g 1 from rfl, hnorm]
        nlinarith
      · rintro ⟨u, hu, e⟩
        have hun : ‖u‖ ≤ 2 + 1 := by simpa using (hK hu).1
        have := normSq_pantsPoint_lt (v := u) (w := γ 1) ((norm_sub_le u (1 / 2)).trans_lt
          (lt_of_le_of_lt (by simp; linarith : ‖u‖ + ‖(1 / 2 : ℂ)‖ ≤ 4) hfar))
        rw [e, ← Complex.sq_norm, show pantsPoint (γ 1) = g 1 from rfl, hnorm] at this
        nlinarith
    have h0' : out 0 = g 1 := by simp [out]
    have h1' : profile 2 (out 1).re (out 1).im = 0 := by
      have e : ‖out 1‖ = 1 := by
        simp [out, hpne.ne']
      have := Complex.sq_norm (out 1)
      rw [e, Complex.normSq_apply] at this
      exact profile_eq_zero_iff.2 (Or.inl (by linarith))
    rw [h0'] at hj
    exact (rim _ h1').trans hj.symm
  · have hTc : IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic 0) :=
      isClosed_Icc.inter (isClosed_Iic.preimage hf)
    obtain ⟨ht, hft⟩ := hTc.csInf_mem hT ⟨0, fun t h => h.1.1⟩
    set t₀ := sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic 0) with ht₀
    have hbefore : ∀ r ∈ Ico 0 t₀, 0 < f r := fun r hr => not_le.1 fun h =>
      hr.2.not_ge (csInf_le ⟨0, fun t h => h.1.1⟩ ⟨⟨hr.1, hr.2.le.trans ht.2⟩, h⟩)
    have hf0 : 0 < f 0 := by simpa [f, hg0] using hPw
    have ht0 : 0 < t₀ := ht.1.lt_of_ne fun e => by
      rw [← e] at hft
      exact (not_le.2 hf0) hft
    have hnonneg : ∀ r ∈ Icc 0 t₀, 0 ≤ f r := by
      have hsub : Ico 0 t₀ ⊆ f ⁻¹' Ici 0 := fun r hr => (hbefore r hr).le
      intro r hr
      exact (isClosed_Ici.preimage hf).closure_subset_iff.2 hsub
        (by rwa [closure_Ico ht0.ne])
    refine (rim _ (le_antisymm hft (hnonneg t₀ (right_mem_Icc.2 ht.1)))).trans
      (segm g t₀ hg ht.1 fun r hr => ⟨hnonneg r hr, hgK r ⟨hr.1, hr.2.trans ht.2⟩⟩).symm

/-- The centres `0` and `1` lie under points of the holes. -/
theorem profile_pantsPoint_centre_nonpos (k : Fin 2) :
    profile 2 (pantsPoint ((k : ℕ) : ℂ)).re (pantsPoint ((k : ℕ) : ℂ)).im ≤ 0 := by
  have hs : 1 / 2 + 1 / 2 < √(569 / 400 : ℝ) ∧ √(569 / 400 : ℝ) < 12 / 10 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hx : (pantsPoint ((k : ℕ) : ℂ)).im = 0 ∧
      |(pantsPoint ((k : ℕ) : ℂ)).re| = 13 / 20 / √(569 / 400) := by
    rw [pantsPoint_re, pantsPoint_im]
    fin_cases k <;> norm_num [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [profile_two_eq, hx.1]
  obtain ⟨hl, hu⟩ : 13 / 24 ≤ 13 / 20 / √(569 / 400 : ℝ) ∧ 13 / 20 / √(569 / 400 : ℝ) ≤ 13 / 20 :=
    ⟨(div_le_div_iff₀ (by norm_num) (by linarith)).2 (by linarith),
      div_le_self (by norm_num) (by linarith)⟩
  rw [← hx.2] at hl hu
  set x := (pantsPoint ((k : ℕ) : ℂ)).re
  have h : (|x| - 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36 ≤ 0 := by nlinarith
  have h' : 0 ≤ (|x| + 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36 := by nlinarith
  have hu' : 0 ≤ 1 - x ^ 2 - 0 ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hp : ((x + 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36) ≤ 0 := by
    rcases abs_choice x with e | e <;> rw [e] at h h'
    · exact mul_nonpos_of_nonneg_of_nonpos h' h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos hu' hp

/-- Inside a circle about a centre one escapes straight to the centre. -/
theorem escapes_centre {K : Set ℂ} (k : Fin 2) {v : ℂ}
    (hK : ∀ u : ℂ, ‖u - (k : ℕ)‖ ≤ ‖v - (k : ℕ)‖ → u ∉ K) : Escapes K v := by
  refine ⟨fun t => ((1 - t : ℝ) : ℂ) * (v - (k : ℕ)) + (k : ℕ), by fun_prop, by simp,
    fun t ht => hK _ ?_, Or.inl ?_⟩
  · rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  · simpa using profile_pantsPoint_centre_nonpos k

/-- Outside all the circles one escapes along a vertical ray. -/
theorem escapes_vertical {K : Set ℂ} {v : ℂ}
    (hK : ∀ u : ℂ, u.re = v.re → v.im ^ 2 ≤ u.im ^ 2 → u ∉ K) : Escapes K v := by
  obtain ⟨σ, hσ, hv⟩ : ∃ σ : ℝ, |σ| = 5 ∧ 0 ≤ σ * v.im := by
    rcases le_total 0 v.im with h | h
    · exact ⟨5, by norm_num, by positivity⟩
    · exact ⟨-5, by norm_num, by linarith⟩
  refine ⟨fun t => v + ((t * σ : ℝ) : ℂ) * Complex.I, by fun_prop, by simp,
    fun t ht => hK _ (by simp) ?_, Or.inr ?_⟩
  · have e : (v + ((t * σ : ℝ) : ℂ) * Complex.I).im = v.im + t * σ := by simp
    rw [e]
    nlinarith [mul_nonneg ht.1 hv, sq_nonneg (t * σ)]
  · refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    have e : (v + ((1 * σ : ℝ) : ℂ) * Complex.I - 1 / 2).im = v.im + σ := by simp
    rw [e]
    have : (5 : ℝ) ^ 2 ≤ |v.im + σ| ^ 2 := by
      rw [sq_abs, ← hσ, sq_abs]
      nlinarith
    nlinarith [abs_nonneg (v.im + σ)]

/-- Between two nested circles one escapes around the inner one. -/
theorem escapes_around {K : Set ℂ} {v : ℂ}
    (hK : ∀ u : ℂ, ‖u‖ ≤ ‖v‖ → (1 ≤ ‖u - 1‖ ∨ ‖v - 1‖ ≤ ‖u - 1‖) → u ∉ K) : Escapes K v := by
  obtain ⟨σ, hσ, hv⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * |v.im| = v.im := by
    rcases le_total 0 v.im with h | h
    · exact ⟨1, one_pow 2, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  have hρ : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  let X : ℝ → ℝ := fun t => v.re + (-‖v‖ - v.re) * min 1 (2 * t)
  let γ : ℝ → ℂ := fun t => ((min 1 (2 - 2 * t) : ℝ) : ℂ) *
    ((X t : ℂ) + ((σ * √(‖v‖ ^ 2 - X t ^ 2) : ℝ) : ℂ) * Complex.I)
  obtain ⟨hxl, hxu⟩ := abs_le.1 (Complex.abs_re_le_norm v)
  have hX : ∀ t ∈ Icc (0 : ℝ) 1, -‖v‖ ≤ X t ∧ X t ≤ v.re := fun t ht => by
    have h0 : 0 ≤ min 1 (2 * t) := le_min zero_le_one (by linarith [ht.1])
    have h1 : min 1 (2 * t) ≤ 1 := min_le_left _ _
    constructor <;> simp only [X] <;> nlinarith
  refine ⟨γ, by fun_prop, ?_, fun t ht => ?_, Or.inl ?_⟩
  · have e : √(‖v‖ ^ 2 - v.re ^ 2) = |v.im| := by
      rw [← hρ, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
    simp only [γ, X]
    norm_num [e, hv, Real.sqrt_sq_eq_abs]
  · obtain ⟨h1, h2⟩ := hX t ht
    set s := min 1 (2 - 2 * t)
    have hs0 : 0 ≤ s := le_min zero_le_one (by linarith [ht.2])
    have hs1 : s ≤ 1 := min_le_left _ _
    have hsq := Real.sq_sqrt (show 0 ≤ ‖v‖ ^ 2 - X t ^ 2 by nlinarith)
    have hre : (γ t).re = s * X t := by simp [γ, s]
    have him : (γ t).im = s * (σ * √(‖v‖ ^ 2 - X t ^ 2)) := by simp [γ, s]
    have hN : ‖γ t‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      linear_combination (s ^ 2 * σ ^ 2) * hsq + (s ^ 2 * (‖v‖ ^ 2 - X t ^ 2)) * hσ
    have hN1 : ‖γ t - 1‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 + 1 - 2 * (s * X t) := by
      rw [← hN, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, map_one, map_one,
        mul_one, hre]
    have hv1 : ‖v - 1‖ ^ 2 = ‖v‖ ^ 2 + 1 - 2 * v.re := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, map_one, map_one, mul_one]
    refine hK _ ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) ?_
    · rw [hN]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs0 hs1)
    rcases le_total t (1 / 2) with h | h
    · refine Or.inr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
      have : s = 1 := min_eq_left (by linarith)
      rw [hN1, hv1, this]
      linarith
    · refine Or.inl ((sq_le_sq₀ zero_le_one (norm_nonneg _)).1 ?_)
      have : X t = -‖v‖ := by
        simp only [X, min_eq_left (show (1 : ℝ) ≤ 2 * t by linarith)]
        ring
      rw [hN1, this]
      nlinarith [mul_nonneg hs0 (norm_nonneg v)]
  · simpa [γ] using profile_pantsPoint_centre_nonpos 0

/-- Membership in the circle of radius `r` about the natural number `k`. -/
theorem mem_range_circle_iff {r : ℝ} (hr : 0 < r) {k : ℕ} {v : ℂ} :
    v ∈ range (fun u : Circle => (k : ℂ) + (r : ℂ) * u) ↔ ‖v - k‖ = r := by
  constructor
  · rintro ⟨u, rfl⟩
    simp [abs_of_pos hr, Circle.norm_coe]
  · intro h
    refine ⟨⟨(v - k) / r, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
    · have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      show (k : ℂ) + r * ((v - k) / r) = v
      field_simp
      ring

/-- **The complement of the curves of one colour is path connected.** -/
theorem isPathConnected_compl_slide {γ : Fin 3 → Fin 2 → Circle → standard 2}
    (hγ : γ = slideCurve ∨ γ = slidCurve) (c : Fin 3) :
    IsPathConnected ((⋃ i, range (γ c i))ᶜ : Set (standard 2)) := by
  choose k r hkr heq using fun i => exists_slide_circle hγ c i
  let K : Set ℂ := ⋃ i, range fun u : Circle => (((k i : ℕ) : ℂ) + (r i : ℂ) * u)
  have hcurves : ⋃ i, range (γ c i) = pantsSheet '' K := by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [heq, ← range_comp]
    rfl
  rw [hcurves]
  refine isPathConnected_compl_image
    (iUnion_subset fun i => range_subset_iff.2 fun u => circle_mem_discWithHoles (hkr i) u)
    fun v hv => ?_
  have hc : ((c : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ c.2
  have hc0 : (0 : ℝ) ≤ ((c : ℕ) : ℝ) := Nat.cast_nonneg _
  set ρ : ℝ := 1 / 4 + (c : ℕ) / 100
  have hρ : 0 < ρ := by positivity
  have hρu : ρ ≤ 27 / 100 := by simp only [ρ]; linarith
  have hback : ∀ u, pantsSheet u ∈ pantsSheet '' K →
      u ∈ Manifold3.discWithHoles 2 → u ∈ K := fun u ⟨u', hu', e⟩ hu => by
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hu'
    exact injOn_pantsSheet (circle_mem_discWithHoles (hkr i) w) hu e ▸
      mem_iUnion.2 ⟨i, w, rfl⟩
  have hmem : ∀ (i : Fin 2) (a : Fin 2) (s : ℝ),
      (s ∈ Icc (1 / 4 : ℝ) (3 / 10) ∨ (a = 0 ∧ s = 3)) →
      (γ c i = fun u : Circle => pantsSheet (((a : ℕ) : ℂ) + (s : ℂ) * u)) →
      (k i = a ∧ r i = s) := fun i a s hs e => by
    have h' : ∀ u : Circle, ((k i : ℕ) : ℂ) + (r i : ℂ) * u = ((a : ℕ) : ℂ) + (s : ℂ) * u :=
      fun u => injOn_pantsSheet (circle_mem_discWithHoles (hkr i) u) (circle_mem_discWithHoles hs u)
        (congrFun ((heq i).symm.trans e) u)
    have h1 := h' 1
    have h2 := h' (Circle.exp Real.pi)
    rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
    simp only [Circle.coe_one, mul_one, mul_neg] at h1 h2
    have hk : ((k i : ℕ) : ℂ) = ((a : ℕ) : ℂ) := by linear_combination h1 / 2 + h2 / 2
    have hr : (r i : ℂ) = (s : ℂ) := by linear_combination h1 / 2 - h2 / 2
    exact ⟨Fin.ext (by exact_mod_cast hk), by exact_mod_cast hr⟩
  have hplain : ρ ∈ Icc (1 / 4 : ℝ) (3 / 10) := ⟨by simp only [ρ]; linarith, by linarith⟩
  have hnot : ∀ u : ℂ, (∀ i, ‖u - (k i : ℕ)‖ ≠ r i) → u ∉ K := fun u h hu => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    have hr0 : 0 < r i := by rcases hkr i with h | ⟨-, h⟩ <;> [linarith [h.1]; linarith]
    exact h i ((mem_range_circle_iff hr0).1 hi)
  have hvne : ∀ i, ‖v - (k i : ℕ)‖ ≠ r i := fun i h => hv (mem_iUnion.2 ⟨i,
    (mem_range_circle_iff (by rcases hkr i with h | ⟨-, h⟩ <;> [linarith [h.1]; linarith])).2 h⟩)
  by_cases hslid : γ = slidCurve ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hslid
    obtain ⟨k0, r0⟩ := hmem 0 0 3 (Or.inr ⟨rfl, rfl⟩) (by funext u; simp [slidCurve])
    obtain ⟨k1, r1⟩ := hmem 1 1 ρ (Or.inl hplain) (by funext u; simp [slidCurve, slideCurve, ρ])
    have hv0 : ‖v‖ ≠ 3 := by simpa [k0, r0] using hvne 0
    have hv1 : ‖v - 1‖ ≠ ρ := by simpa [k1, r1] using hvne 1
    have off : ∀ u : ℂ, ‖u‖ ≠ 3 → ‖u - 1‖ ≠ ρ → u ∉ K := fun u h0 h1 =>
      hnot u (Fin.forall_fin_two.2 ⟨by simpa [k0, r0] using h0, by simpa [k1, r1] using h1⟩)
    rcases hv1.lt_or_gt with h1 | h1
    · refine escapes_centre 1 fun u hu => ?_
      simp only [Fin.val_one, Nat.cast_one] at hu
      have := norm_le_norm_sub_add u 1
      rw [norm_one] at this
      exact off u (by linarith) (by linarith)
    rcases hv0.lt_or_gt with h0 | h0
    · refine escapes_around fun u hu hu' => off u (by linarith) ?_
      rcases hu' with h | h <;> linarith
    · refine escapes_vertical fun u hre him => ?_
      have hn : ‖v‖ ≤ ‖u‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply, hre]
        linarith
      have := norm_sub_norm_le u 1
      rw [norm_one] at this
      exact off u (by linarith) (by linarith)
  · have hplainCurve : ∀ i, γ c i = slideCurve c i := fun i => by
      rcases hγ with rfl | rfl
      · rfl
      · funext u
        simp only [not_and, true_implies] at hslid
        simp [slidCurve, hslid]
    have hki : ∀ i, k i = i ∧ r i = ρ := fun i =>
      hmem i i ρ (Or.inl hplain) (by rw [hplainCurve]; rfl)
    have hv' : ∀ i : Fin 2, ‖v - (i : ℕ)‖ ≠ ρ := fun i => by
      simpa [(hki i).1, (hki i).2] using hvne i
    have off : ∀ u : ℂ, (∀ i : Fin 2, ‖u - (i : ℕ)‖ ≠ ρ) → u ∉ K := fun u h =>
      hnot u fun i => by rw [(hki i).1, (hki i).2]; exact h i
    by_cases hin : ∃ i : Fin 2, ‖v - (i : ℕ)‖ < ρ
    · obtain ⟨i, hi⟩ := hin
      refine escapes_centre i fun u hu => off u fun l => ?_
      rcases eq_or_ne l i with rfl | hne
      · exact (hu.trans_lt hi).ne
      · have hd : ‖((i : ℕ) : ℂ) - ((l : ℕ) : ℂ)‖ = 1 := by fin_cases i <;> fin_cases l <;> simp_all
        have := norm_sub_le_norm_sub_add_norm_sub ((i : ℕ) : ℂ) u ((l : ℕ) : ℂ)
        rw [hd, norm_sub_rev ((i : ℕ) : ℂ)] at this
        linarith
    · push Not at hin
      refine escapes_vertical fun u hre him => off u fun i => ne_of_gt ?_
      refine ((hin i).lt_of_ne' (hv' i)).trans_le ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero,
        hre]
      linarith

end HandleCalculus.DiagramModels

end
