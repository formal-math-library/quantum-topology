/-
The turns of a slide become lower and wider.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.StripSlide
import Canon.Lemmas.Manifold.SupportedFamilyFibre

/-!
# Wider turns

In a slide of Kirby tangles a maximum with a minimum above it joins two vertical lines.  An isotopy
of the plane halves the height of this picture, and it moves the left one of the lines to the left.

## Main results

* `Kirby.CubeTangle.mem_turns_iff`: the turns are vertical near their ends.
* `Kirby.CubeTangle.exists_isSupportedFamily_turns`: the isotopy.
-/

open Set Function Manifold TangleB
open scoped ContDiff Topology

noncomputable section

namespace Kirby.CubeTangle

/-- Near their ends the turns are vertical. -/
theorem mem_turns_iff {ξ ζ : ℝ} (h : 5 / 3 ≤ |ζ|) :
    (ξ, ζ) ∈ turns ↔ |ζ| ≤ 2 ∧ (ξ = -1 ∨ ξ = 1) := by
  have key : ∀ {x z : ℝ}, z ≤ 1 / 3 →
      ((∃ t ∈ Icc (0 : ℝ) 1, (x, z) = bendMap id 0 (-1, t)) ↔ 0 ≤ z ∧ (x = -1 ∨ x = 1)) := by
    intro x z hz
    constructor
    · rintro ⟨t, ht, e⟩
      rcases le_or_gt t (1 / 3) with h1 | h1
      · rw [bendMap_of_le _ _ h1] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨ht.1, Or.inl rfl⟩
      rcases le_or_gt (2 / 3) t with h2 | h2
      · rw [bendMap_of_ge _ _ h2] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨sub_nonneg.2 ht.2, Or.inr (by norm_num)⟩
      · have h3 := smoothHump_le_bendMap_snd id (C := 0) (p := (-1, t)) (by norm_num)
        have h4 := (lt_min h1 (by linarith : 1 / 3 < 1 - t)).trans_le (min_le_smoothHump t)
        rw [← e] at h3
        exact absurd (h4.trans_le h3) hz.not_gt
    · rintro ⟨h0, rfl | rfl⟩
      · exact ⟨z, ⟨h0, by linarith⟩, (bendMap_of_le id 0 (p := (-1, z)) hz).symm⟩
      · exact ⟨1 - z, ⟨by linarith, by linarith⟩, by
          rw [bendMap_of_ge _ _ (by linarith)]
          norm_num⟩
  have e : (ξ, ζ) ∈ turns ↔ (∃ t ∈ Icc (0 : ℝ) 1, (ξ, ζ + 2) = bendMap id 0 (-1, t)) ∨
      ∃ t ∈ Icc (0 : ℝ) 1, (-ξ, 2 - ζ) = bendMap id 0 (-1, t) := by
    simp only [turns, mem_ofPred_eq, and_or_left, exists_or]
    refine or_congr (exists_congr fun t => and_congr_right fun _ => ?_)
      (exists_congr fun t => and_congr_right fun _ => ?_)
    · rw [eq_sub_iff_add_eq]
      simp
    · rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', eq_comm]
      simp
  rw [e]
  rcases le_abs.1 h with h1 | h1
  · rw [abs_of_nonneg (by linarith), or_iff_right, key (by linarith)]
    · rw [neg_inj, neg_eq_iff_eq_neg, sub_nonneg, or_comm]
    · rintro ⟨t, -, e⟩
      have h3 := bendMap_snd_le id (C := 0) (p := (-1, t)) (by norm_num)
      rw [← e] at h3
      simp only at h3
      linarith
  · rw [abs_of_nonpos (by linarith), key (by linarith), or_iff_left]
    · rw [neg_le_iff_add_nonneg']
    · rintro ⟨t, -, e⟩
      have h3 := bendMap_snd_le id (C := 0) (p := (-1, t)) (by norm_num)
      rw [← e] at h3
      simp only at h3
      linarith

/-- An interval is stretched about a point by a family of maps of the line. -/
theorem exists_isSupportedFamily_scale {l r a b e k : ℝ} (hl : l < a) (hr : b < r) (hk : -1 < k)
    (hl' : l < a + k * (a - e)) (hr' : b + k * (b - e) < r) :
    ∃ (Φ : ℝ → ℝ → ℝ) (τ : ℝ → ℝ), IsSupportedFamily (Ioo l r) Φ ∧ ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧
      τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc a b, ∀ t, Φ t x = x + τ t * (k * (x - e)) := by
  have hd : ∀ s x : ℝ, HasDerivAt (fun x => x + s * (k * (x - e))) (1 + s * k) x := fun s x =>
    ((hasDerivAt_id x).add ((((hasDerivAt_id x).sub_const e).const_mul k).const_mul s)).congr_deriv
      (by simp)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + s * k := fun s hs => by
    rcases le_or_gt 0 k with h | h
    · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.1 h)
    · nlinarith [hs.2]
  obtain ⟨Φ, τ, hΦ, -, hτ, hτ0, hτ1, hτI, h⟩ := exists_supportedFamily_extending (K := Icc a b)
    (O := Ioo l r) (V := ∅) (f := fun s x => x + s * (k * (x - e))) isCompact_Icc isOpen_univ
    (subset_univ _) (ContDiff.contDiffOn (by
      simp only [uncurry_def]
      fun_prop)) (fun x _ => by simp) isOpen_Ioo isOpen_empty (fun _ _ hy => hy.1.elim)
    (fun s hs x _ y _ hxy => by
      have h1 : (1 + s * k) * (x - y) = 0 := by linear_combination hxy
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hpos s hs).ne'))
    (fun s hs x _ => by
      have h1 : Injective (fderiv ℝ (fun x => x + s * (k * (x - e))) x) := by
        rw [(hd s x).hasFDerivAt.fderiv]
        exact (injective_iff_map_eq_zero _).2 fun v hv => by simpa [(hpos s hs).ne'] using hv
      exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩)
    (fun s hs x hx => Or.inl (by
      have h1 : ∀ y, y + s * (k * (y - e)) = (1 - s) * y + s * (y + k * (y - e)) := fun y => by ring
      have h2 := (convex_Ioi l) hl hl' (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
      have h3 := (convex_Iio r) hr hr' (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
      have h4 := mul_nonneg (hpos s hs).le (sub_nonneg.2 hx.1)
      have h5 := mul_nonneg (hpos s hs).le (sub_nonneg.2 hx.2)
      simp only [smul_eq_mul, mem_Ioi, mem_Iio, ← h1] at h2 h3
      constructor <;> nlinarith))
  exact ⟨Φ, τ, hΦ, hτ, hτ0, hτ1, hτI, fun x hx t => h.self_of_nhdsSet x hx t⟩

/-- The height of the turns is halved and they become wider, such that their left ends approach the
vertical line on their left.  These ends move along the graph of a function `f`. -/
theorem exists_isSupportedFamily_turns {c d r h ε : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ (θ : ℝ → ℝ × ℝ → ℝ × ℝ) (f : ℝ → ℝ),
      IsSupportedFamily (Ioo (c - 4 * r) (c + 4 * r) ×ˢ Ioo (d - 2 * h) (d + 2 * h)) θ ∧
      ContDiff ℝ ∞ f ∧ (∀ t ∉ Icc (7 / 8 : ℝ) (25 / 8), f t = ε) ∧
      (∀ t ∈ Icc (15 / 16 : ℝ) (49 / 16), f t = 1) ∧ (∀ t, f t ∈ Icc ε 1) ∧ (∀ t, f (4 - t) = f t) ∧
      ∀ x, ∀ z, |z - d| < 2 * h →
        ((x, z) ∈ θ 1 '' {p | p.1 = c - 3 * r ∨ ((p.1 - c) / r, (p.2 - d) / h) ∈ turns} ↔
          x = c - 3 * r ∨ h ≤ |z - d| ∧
              (x = c + (2 * f (|z - d| / (2 * h)) - 3) * r ∨ x = c + r) ∨
            ((x - (c - r + r * ε)) / (r * (2 - ε)), 2 * (z - d) / h) ∈ turns) := by
  let W : ℝ → ℝ := fun t => Real.smoothTransition (16 * t - 14)
  have hW : ContDiff ℝ ∞ W := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hW0 : ∀ t ≤ 7 / 8, W t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hW1 : ∀ t, 15 / 16 ≤ t → W t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    (by linarith)
  -- the height is halved
  obtain ⟨Φ, τ', hΦ, -, -, hτ', -, hΦe⟩ := exists_isSupportedFamily_scale (l := d - 2 * h)
    (r := d + 2 * h) (a := d - 7 / 4 * h) (b := d + 7 / 4 * h) (e := d) (k := -(1 / 2))
    (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith)
  obtain ⟨α, hα, -, hα1, C, hC, hCV, hα0⟩ := exists_contDiff_eq_one_near
    (isCompact_Icc (a := c - 3 * r) (b := c + r)) (isOpen_Ioo (a := c - 4 * r) (b := c + 4 * r))
    (Icc_subset_Ioo (by linarith) (by linarith))
  have hθ₁ := hΦ.fibre_snd hα hC hCV hα0
  -- the turns become wider
  obtain ⟨Ψ, τ, hΨ, hτs, hτ0, hτ1, hτI, hΨe⟩ := exists_isSupportedFamily_scale (l := c - 3 * r)
    (r := c + 4 * r) (a := c - r) (b := c + r) (e := c + r) (k := 1 - ε)
    (by linarith) (by linarith) (by linarith [hε.2]) (by nlinarith [hε.1]) (by linarith)
  let b : ℝ → ℝ := fun z => 1 - W ((z - d) / (2 * h)) - W (-((z - d) / (2 * h)))
  have hb : ContDiff ℝ ∞ b := by
    have h1 : ContDiff ℝ ∞ fun z => (z - d) / (2 * h) :=
      (contDiff_id.sub contDiff_const).div_const _
    exact (contDiff_const.sub (hW.comp h1)).sub (hW.comp h1.neg)
  have hbW : ∀ z, b z = 1 - W (|z - d| / (2 * h)) := fun z => by
    rcases le_total 0 (z - d) with h1 | h1
    · have h2 : 0 ≤ (z - d) / (2 * h) := div_nonneg h1 (by linarith)
      simp only [b]
      rw [abs_of_nonneg h1, hW0 (-_) (by linarith), sub_zero]
    · have h2 : (z - d) / (2 * h) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 (by linarith)
      simp only [b]
      rw [abs_of_nonpos h1, hW0 _ (by linarith), sub_zero, neg_div]
  have ht : ∀ {z k : ℝ}, |z - d| / (2 * h) ≤ k ↔ |z - d| ≤ 2 * k * h := fun {z k} => by
    rw [div_le_iff₀ (by linarith), show k * (2 * h) = 2 * k * h by ring]
  have hb0 : ∀ z ∉ Icc (d - 15 / 8 * h) (d + 15 / 8 * h), b z = 0 := fun z hz => by
    rw [hbW, hW1, sub_self]
    by_contra! h1
    have h2 := abs_le.1 (ht.1 h1.le)
    exact hz ⟨by linarith, by linarith⟩
  have hb1 : ∀ z, |z - d| ≤ 7 / 4 * h → b z = 1 := fun z hz => by
    rw [hbW, hW0 _ (ht.2 (by linarith)), sub_zero]
  have hθ₂ := hΨ.fibre_fst hb (isCompact_Icc (a := d - 15 / 8 * h) (b := d + 15 / 8 * h))
    (Icc_subset_Ioo (a₂ := d - 2 * h) (b₂ := d + 2 * h) (by linarith) (by linarith)) hb0
  have hθ := (hθ₂.mono (prod_mono_left (Ioo_subset_Ioo_left (by linarith)))).comp hθ₁
  have hθe : ∀ x ∈ Icc (c - 3 * r) (c + r), ∀ z, (Ψ (1 * b (Φ (1 * α x) z)) x, Φ (1 * α x) z) =
      (Ψ (b (Φ 1 z)) x, Φ 1 z) := fun x hx z => by
    simp only [hα1.self_of_nhdsSet x hx, one_mul]
  -- the change of the heights
  have hφ : ∀ z, |z - d| ≤ 7 / 4 * h → Φ 1 z - d = (z - d) / 2 := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    rw [hΦe z ⟨by linarith, by linarith⟩, hτ']
    ring
  have hφ' : ∀ z, |Φ 1 z - d| ≤ 7 / 8 * h → |z - d| ≤ 7 / 4 * h := fun z hz => by
    have h1 : |d + 2 * (Φ 1 z - d) - d| ≤ 7 / 4 * h := by
      rw [add_sub_cancel_left, abs_mul, abs_two]
      linarith
    have h2 := hφ _ h1
    rwa [← (hΦ.bijective 1).1 (by linarith : Φ 1 (d + 2 * (Φ 1 z - d)) = Φ 1 z)]
  have hφm : ∀ z, |Φ 1 z - d| < 2 * h → |z - d| < 2 * h := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hz
    obtain ⟨h3, h4⟩ := (hΦ.mem_iff 1 z).1 ⟨by linarith, by linarith⟩
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hdiv : ∀ {z k : ℝ}, k ≤ |z / h| ↔ k * h ≤ |z| := fun {z k} => by
    rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
  have hdiv' : ∀ {z k : ℝ}, |z / h| ≤ k ↔ |z| ≤ k * h := fun {z k} => by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  refine ⟨_, fun t => 1 - (1 - ε) * τ (1 - W t * W (4 - t)), hθ, ?_, fun t ht => ?_, fun t ht => ?_,
    fun t => ?_, fun t => ?_, fun x z hz => ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul (hτs.comp (contDiff_const.sub
      (hW.mul (hW.comp (contDiff_const.sub contDiff_id))))))
  · have h1 : W t * W (4 - t) = 0 := by
      rcases le_or_gt t (7 / 8) with h1 | h1
      · rw [hW0 t h1, zero_mul]
      · rw [hW0 (4 - t) (by
          by_contra! h2
          exact ht ⟨h1.le, by linarith⟩), mul_zero]
    simp only [h1, sub_zero, hτ1]
    ring
  · simp only [hW1 t (by linarith [ht.1]), hW1 (4 - t) (by linarith [ht.2]), mul_one, sub_self, hτ0,
      mul_zero, sub_zero]
  · have h1 := hτI (1 - W t * W (4 - t))
    constructor <;> nlinarith [h1.1, h1.2, hε.1, hε.2]
  · simp only [sub_sub_cancel, mul_comm (W (4 - t))]
  · have hf : 1 - (1 - ε) * τ (1 - W (|z - d| / (2 * h)) * W (4 - |z - d| / (2 * h))) =
        1 - (1 - ε) * τ (b z) := by
      rw [hbW, hW1 (4 - _), mul_one]
      have h1 := ht (z := z) (k := 1) |>.2 (by linarith)
      linarith
    have hx1 : ∀ x, (x - c) / r = -1 ↔ x = c - r := fun x => by
      rw [div_eq_iff hr.ne']
      constructor <;> intro h1 <;> linarith
    have hx2 : ∀ x, (x - c) / r = 1 ↔ x = c + r := fun x => by
      rw [div_eq_iff hr.ne']
      constructor <;> intro h1 <;> linarith
    have hε2 : 0 < 2 - ε := by linarith [hε.2]
    have hε2' := hε2.ne'
    have hr2 : 0 < r * (2 - ε) := mul_pos hr hε2
    beta_reduce
    rw [hf]
    constructor
    · rintro ⟨⟨x₀, z₀⟩, hS, e⟩
      have hx₀ : x₀ = c - 3 * r ∨ x₀ ∈ Icc (c - r) (c + r) := hS.imp_right fun h1 => by
        obtain ⟨h2, h3⟩ := (mem_Icc_of_mem_turns h1).1
        rw [le_div_iff₀ hr] at h2
        rw [div_le_iff₀ hr] at h3
        constructor <;> linarith
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hθe x₀ (by
        rcases hx₀ with rfl | h1
        exacts [⟨le_rfl, by linarith⟩, ⟨by linarith [h1.1], h1.2⟩]) z₀).symm.trans e)
      rcases hS with rfl | hS
      · exact Or.inl (hΨ.eq_of_notMem _ fun h1 => lt_irrefl _ h1.1)
      have hx₀' : x₀ ∈ Icc (c - r) (c + r) := hx₀.resolve_left fun h1 => by
        have h2 := (mem_Icc_of_mem_turns hS).1.1
        rw [le_div_iff₀ hr] at h2
        simp only at h1 h2
        linarith
      rw [hΨe x₀ hx₀']
      right
      rcases le_or_gt |z₀ - d| (7 / 4 * h) with h1 | h1
      · right
        have h2 := hφ z₀ h1
        have h3 : |Φ 1 z₀ - d| ≤ 7 / 4 * h := by
          rw [h2, abs_div, abs_two]
          linarith [abs_nonneg (z₀ - d)]
        rw [hb1 _ h3, hτ1, h2]
        convert hS using 2
        · field_simp
          ring
        · ring
      · have h2 := (mem_turns_iff (hdiv.2 (by linarith))).1 hS
        have h3 : 7 / 8 * h < |Φ 1 z₀ - d| := not_le.1 fun h3 => (hφ' z₀ h3).not_gt h1
        have h5 : x₀ = c - r ∨ x₀ = c + r := h2.2.imp (hx1 x₀).1 (hx2 x₀).1
        rcases le_total h |Φ 1 z₀ - d| with h4 | h4
        · left
          refine ⟨h4, h5.imp (fun h5 => ?_) fun h5 => ?_⟩ <;> rw [h5] <;> ring
        · right
          rw [hb1 _ (by linarith), hτ1, mem_turns_iff (by
            rw [hdiv, abs_mul, abs_two]
            linarith), hdiv', abs_mul, abs_two]
          refine ⟨by linarith, h5.imp (fun h5 => ?_) fun h5 => ?_⟩ <;> rw [h5] <;> field_simp <;>
            ring
    · obtain ⟨z₀, rfl⟩ := (hΦ.bijective 1).2 z
      have hz₀ := hφm z₀ hz
      rintro (rfl | ⟨h1, hx⟩ | hS)
      · exact ⟨(c - 3 * r, z₀), Or.inl rfl, (hθe _ ⟨le_rfl, by linarith⟩ _).trans
          (Prod.ext (hΨ.eq_of_notMem _ fun h1 => lt_irrefl _ h1.1) rfl)⟩
      · have h2 : 7 / 4 * h < |z₀ - d| := not_le.1 fun h2 => by
          rw [hφ z₀ h2, abs_div, abs_two] at h1
          linarith
        have h3 : ∀ x₀, x₀ = c - r ∨ x₀ = c + r → ((x₀ - c) / r, (z₀ - d) / h) ∈ turns :=
          fun x₀ h3 => by
            rw [mem_turns_iff (hdiv.2 (by linarith)), hdiv', hx1, hx2]
            exact ⟨hz₀.le, h3⟩
        rcases hx with rfl | rfl
        · refine ⟨(c - r, z₀), Or.inr (h3 _ (Or.inl rfl)),
            (hθe _ ⟨by linarith, by linarith⟩ _).trans (Prod.ext ?_ rfl)⟩
          rw [hΨe _ ⟨le_rfl, by linarith⟩]
          ring
        · refine ⟨(c + r, z₀), Or.inr (h3 _ (Or.inr rfl)),
            (hθe _ ⟨by linarith, by linarith⟩ _).trans (Prod.ext ?_ rfl)⟩
          rw [hΨe _ ⟨by linarith, le_rfl⟩]
          ring
      · obtain ⟨h1, h2, -⟩ := mem_Icc_of_mem_turns hS
        rw [hdiv', abs_mul, abs_two] at h2
        set ξ := (x - (c - r + r * ε)) / (r * (2 - ε)) with hξ
        refine ⟨(c + r * ξ, z₀), Or.inr ?_,
          (hθe _ ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩ _).trans (Prod.ext ?_ rfl)⟩
        · rw [show (c + r * ξ - c) / r = ξ by field_simp; ring]
          rcases le_or_gt |z₀ - d| (7 / 4 * h) with h3 | h3
          · rw [hφ z₀ h3] at hS
            convert hS using 2
            ring
          · have h4 : 7 / 8 * h < |Φ 1 z₀ - d| := not_le.1 fun h4 => (hφ' z₀ h4).not_gt h3
            have h5 := (mem_turns_iff (by
              rw [hdiv, abs_mul, abs_two]
              linarith)).1 hS
            exact (mem_turns_iff (hdiv.2 (by linarith))).2 ⟨hdiv'.2 hz₀.le, h5.2⟩
        · have h3 : ξ * (r * (2 - ε)) = x - (c - r + r * ε) := div_mul_cancel₀ _ hr2.ne'
          rw [hΨe _ ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩, hb1 _ (by linarith), hτ1]
          linear_combination h3

end Kirby.CubeTangle

end
