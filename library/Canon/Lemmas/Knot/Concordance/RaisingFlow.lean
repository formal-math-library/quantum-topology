/-
The raising flow of a regular slab of a height function on the periodic strip.
-/
import Canon.Lemmas.Knot.Concordance.LevelOrbit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The raising flow of a regular slab

Let `g` be a height function on the periodic strip (`Knot.IsAnnulusHeight`) without critical
point with value in `[a, b]`.  Then `g` has no critical value in a slightly larger interval, and
the gradient of `g`, divided by the square of its length and cut off outside that interval, is a
smooth vector field on the plane which is invariant under the deck translations and vanishes
outside a horizontal strip.  Its flow raises the height at unit speed inside the slab
`a ≤ g ≤ b`.

## Main definitions

* `Knot.gradSq g`: the square `(∂g/∂t)² + (∂g/∂u)²` of the length of the gradient.

## Main results

* `Knot.IsAnnulusHeight.exists_margin`: a regular slab has a margin without critical values.
* `Knot.IsAnnulusHeight.exists_raising_flow`: the raising flow of a regular slab.
* `Knot.eq_smul_hamiltonian`: a vector tangent to a level at a regular point is a multiple of the
  Hamiltonian vector.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Knot

/-- A function whose derivative lies in `[0, 1]` everywhere and equals `1` whenever the value
lies in `[a, b]` climbs at unit speed as long as it stays in `[a, b]`. -/
theorem eq_add_of_hasDerivAt_of_mem_Icc {φ h : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ s, HasDerivAt φ (h s) s) (h0 : ∀ s, 0 ≤ h s) (h1 : ∀ s, h s ≤ 1)
    (hone : ∀ s, φ s ∈ Icc a b → h s = 1) (ha : a ≤ φ 0) {r : ℝ} (hr : 0 ≤ r)
    (hb : φ 0 + r ≤ b) : φ r = φ 0 + r := by
  have hmono : Monotone φ :=
    monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => by
      rw [(hd s).deriv]
      exact h0 s
  have hd' : ∀ s, HasDerivAt (fun s => φ s - s) (h s - 1) s := fun s =>
    (hd s).sub (hasDerivAt_id s)
  have hanti : Antitone fun s => φ s - s :=
    antitone_of_deriv_nonpos (fun s => (hd' s).differentiableAt) fun s => by
      rw [(hd' s).deriv]
      linarith [h1 s]
  have hmem : ∀ s ∈ Icc 0 r, φ s ∈ Icc a b := fun s hs => by
    have e1 := hmono hs.1
    have e2 := hanti hs.1
    simp only [sub_zero] at e2
    exact ⟨by linarith, by linarith [hs.2]⟩
  have hconst := constant_of_has_deriv_right_zero (f := fun s => φ s - s) (a := 0) (b := r)
    (fun s _ => (hd' s).continuousAt.continuousWithinAt) (fun s hs => by
      have := (hd' s).hasDerivWithinAt (s := Ici s)
      rwa [hone s (hmem s ⟨hs.1, hs.2.le⟩), sub_self] at this)
  have := hconst r ⟨hr, le_rfl⟩
  simp only [sub_zero] at this
  linarith

/-- The square `(∂g/∂t)² + (∂g/∂u)²` of the length of the gradient of a function on the
plane. -/
def gradSq (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2

/-- The square of the length of the gradient is not negative. -/
theorem gradSq_nonneg (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ gradSq g p := by
  unfold gradSq
  positivity

/-- The gradient has length zero exactly at the critical points. -/
theorem gradSq_eq_zero_iff (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gradSq g p = 0 ↔ fderiv ℝ g p = 0 := by
  constructor
  · intro h
    have h1 : fderiv ℝ g p (1, 0) = 0 := by
      unfold gradSq at h
      nlinarith [sq_nonneg (fderiv ℝ g p (1, 0)), sq_nonneg (fderiv ℝ g p (0, 1))]
    have h2 : fderiv ℝ g p (0, 1) = 0 := by
      unfold gradSq at h
      nlinarith [sq_nonneg (fderiv ℝ g p (1, 0)), sq_nonneg (fderiv ℝ g p (0, 1))]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [clm_apply_eq, h1, h2]
    simp
  · intro h
    simp [gradSq, h]

/-- The derivative of a function along its gradient vector is the square of the length of the
gradient. -/
theorem fderiv_gradVec_eq_gradSq (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fderiv ℝ g p (gradVec g p) = gradSq g p :=
  fderiv_gradVec g p

/-- The gradient vector of a smooth function is smooth. -/
theorem contDiff_gradVec {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (gradVec g) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact (h.clm_apply contDiff_const).prodMk (h.clm_apply contDiff_const)

/-- The square of the length of the gradient of a smooth function is smooth. -/
theorem contDiff_gradSq {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (gradSq g) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact ((h.clm_apply contDiff_const).pow 2).add ((h.clm_apply contDiff_const).pow 2)

namespace IsAnnulusHeight

variable {g : ℝ × ℝ → ℝ}

/-- The gradient vector of a height function is invariant under the deck translations. -/
theorem gradVec_add_deck (hg : IsAnnulusHeight g) (p : ℝ × ℝ) (k : ℤ) :
    gradVec g (p + deck k) = gradVec g p := by
  simp only [gradVec, hg.fderiv_add_deck]

/-- The length of the gradient of a height function is invariant under the deck
translations. -/
theorem gradSq_add_deck (hg : IsAnnulusHeight g) (p : ℝ × ℝ) (k : ℤ) :
    gradSq g (p + deck k) = gradSq g p := by
  simp only [gradSq, hg.fderiv_add_deck]

/-- Outside the closed strip the derivative of a height function is the second coordinate. -/
theorem fderiv_eq_of_notMem (hg : IsAnnulusHeight g) {p : ℝ × ℝ} (hp : p.2 ∉ Icc (0 : ℝ) 1) :
    fderiv ℝ g p = ContinuousLinearMap.snd ℝ ℝ ℝ := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.exists_fderiv_eq_of_lt
  obtain ⟨ε₁, hε₁, h1⟩ := hg.exists_fderiv_eq_of_gt
  by_cases h : p.2 < 0
  · exact h0 p (by linarith)
  · refine h1 p ?_
    by_contra hcon
    exact hp ⟨not_lt.1 h, by linarith⟩

/-- Outside the closed strip a height function is the second coordinate. -/
theorem apply_of_notMem (hg : IsAnnulusHeight g) {p : ℝ × ℝ} (hp : p.2 ∉ Icc (0 : ℝ) 1) :
    g p = p.2 := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.bottom
  obtain ⟨ε₁, hε₁, h1⟩ := hg.top
  by_cases h : p.2 < 0
  · exact h0 p.1 p.2 (by linarith)
  · refine h1 p.1 p.2 ?_
    by_contra hcon
    exact hp ⟨not_lt.1 h, by linarith⟩

/-- **Margin of a regular slab.**  If a height function has no critical point with value in
`[a, b]`, it has none with value in a slightly larger open interval. -/
theorem exists_margin (hg : IsAnnulusHeight g) {a b : ℝ}
    (hreg : ∀ p, g p ∈ Icc a b → fderiv ℝ g p ≠ 0) :
    ∃ η > 0, ∀ p, g p ∈ Ioo (a - η) (b + η) → fderiv ℝ g p ≠ 0 := by
  set m : ℝ → ℝ := fun x => max (max (a - x) (x - b)) 0 with hm
  have hmcont : Continuous m := by fun_prop
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_max_right _ _
  set q : ℝ × ℝ → ℝ := fun p => gradSq g p + m (g p) with hq
  have hqcont : Continuous q :=
    (contDiff_gradSq hg.contDiff).continuous.add (hmcont.comp hg.contDiff.continuous)
  have hqpos : ∀ p, 0 < q p := fun p => by
    rcases (gradSq_nonneg g p).lt_or_eq with h | h
    · have := hm0 (g p)
      simp only [hq]
      linarith
    · have hcrit : fderiv ℝ g p = 0 := (gradSq_eq_zero_iff g p).1 h.symm
      have hnot : g p ∉ Icc a b := fun hmem => hreg p hmem hcrit
      have : 0 < m (g p) := by
        rcases (hm0 (g p)).lt_or_eq with h' | h'
        · exact h'
        · exfalso
          apply hnot
          have e1 : max (a - g p) (g p - b) ≤ 0 := by
            rw [h']
            exact le_max_left _ _
          exact ⟨by linarith [le_trans (le_max_left (a - g p) (g p - b)) e1],
            by linarith [le_trans (le_max_right (a - g p) (g p - b)) e1]⟩
      simp only [hq]
      linarith
  have hper : ∀ p, (q (p + deck 1))⁻¹ = (q p)⁻¹ := fun p => by
    simp only [hq, hg.gradSq_add_deck, hg.apply_add_deck]
  obtain ⟨C, hC⟩ := exists_norm_le_of_deck (G := fun p => (q p)⁻¹) (u₀ := 0) (u₁ := 1) (B := 1)
    (hqcont.inv₀ fun p => (hqpos p).ne') hper (fun p hp => by
      have h1 : gradSq g p = 1 := by
        simp [gradSq, hg.fderiv_eq_of_notMem hp]
      have h2 : 1 ≤ q p := by
        have := hm0 (g p)
        simp only [hq]
        linarith
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hqpos p))]
      exact inv_le_one_of_one_le₀ h2)
  refine ⟨1 / (C + 1), by positivity, fun p hp hcrit => ?_⟩
  have h1 : gradSq g p = 0 := (gradSq_eq_zero_iff g p).2 hcrit
  have h2 : (q p)⁻¹ ≤ C := by
    have := hC p
    rwa [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hqpos p))] at this
  have h3 : 1 / ((C : ℝ) + 1) < q p := by
    have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hC1]
    have h4 : (q p)⁻¹ * q p = 1 := inv_mul_cancel₀ (hqpos p).ne'
    nlinarith [hqpos p]
  have h4 : q p = m (g p) := by
    simp only [hq, h1, zero_add]
  rw [h4] at h3
  have h5 : m (g p) < 1 / ((C : ℝ) + 1) := by
    simp only [hm]
    have hpos : (0 : ℝ) < 1 / ((C : ℝ) + 1) := by positivity
    exact max_lt (max_lt (by linarith [hp.1]) (by linarith [hp.2])) hpos
  exact lt_irrefl _ (h3.trans h5)


end IsAnnulusHeight

/-- A smooth function with values in `[0, 1]` which is `1` on `[a, b]` and `0` outside the open
interval `(a - η, b + η)`. -/
theorem exists_contDiff_cutoff_Icc (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ x ∈ Icc a b, χ x = 1) ∧
      ∀ x, x ∉ Ioo (a - η) (b + η) → χ x = 0 := by
  refine ⟨fun x => Real.smoothTransition ((x - (a - η)) / η) *
    Real.smoothTransition ((b + η - x) / η), ?_, fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · have h1 : 1 ≤ (x - (a - η)) / η := by
      rw [le_div_iff₀ hη]
      linarith [hx.1]
    have h2 : 1 ≤ (b + η - x) / η := by
      rw [le_div_iff₀ hη]
      linarith [hx.2]
    simp only [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
      mul_one]
  · by_cases h : a - η < x
    · have h2 : (b + η - x) / η ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hη.le
        by_contra hcon
        exact hx ⟨h, by linarith⟩
      simp only [Real.smoothTransition.zero_of_nonpos h2, mul_zero]
    · have h1 : (x - (a - η)) / η ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      simp only [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

namespace IsAnnulusHeight

variable {g : ℝ × ℝ → ℝ}

/-- **The raising flow of a regular slab.**  If a height function `g` on the periodic strip has
no critical point with value in `[a, b]`, there is a smooth flow `ψ` of the plane, commuting
with the deck translations, which raises the height at unit speed inside the slab:
`g (ψ r p) = g p + r` as long as `g p` and `g p + r` lie in `[a, b]`, forwards and backwards. -/
theorem exists_raising_flow (hg : IsAnnulusHeight g) {a b : ℝ}
    (hreg : ∀ p, g p ∈ Icc a b → fderiv ℝ g p ≠ 0) :
    ∃ ψ : ℝ → ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => ψ q.1 q.2) ∧
      (∀ p, ψ 0 p = p) ∧
      (∀ r s p, ψ (r + s) p = ψ r (ψ s p)) ∧
      (∀ s p (k : ℤ), ψ s (p + deck k) = ψ s p + deck k) ∧
      (∀ p r, a ≤ g p → 0 ≤ r → g p + r ≤ b → g (ψ r p) = g p + r) ∧
      (∀ p r, g p ≤ b → 0 ≤ r → a ≤ g p - r → g (ψ (-r) p) = g p - r) := by
  obtain ⟨η, hη, hmargin⟩ := hg.exists_margin hreg
  obtain ⟨χ, hχ, hχ0, hχ1, hχone, hχzero⟩ := exists_contDiff_cutoff_Icc a b hη
  -- the denominator and the field
  set D : ℝ × ℝ → ℝ := fun p => gradSq g p + (1 - χ (g p)) with hD
  have hDpos : ∀ p, 0 < D p := fun p => by
    rcases (gradSq_nonneg g p).lt_or_eq with h | h
    · have := hχ1 (g p)
      simp only [hD]
      linarith
    · have hcrit : fderiv ℝ g p = 0 := (gradSq_eq_zero_iff g p).1 h.symm
      have hnot : g p ∉ Ioo (a - η) (b + η) := fun hmem => hmargin p hmem hcrit
      simp only [hD, hχzero _ hnot, ← h]
      norm_num
  have hDsmooth : ContDiff ℝ ∞ D :=
    (contDiff_gradSq hg.contDiff).add (contDiff_const.sub (hχ.comp hg.contDiff))
  set v : ℝ × ℝ → ℝ × ℝ := fun p => (χ (g p) / D p) • gradVec g p with hv
  have hvsmooth : ContDiff ℝ ∞ v :=
    ((hχ.comp hg.contDiff).div hDsmooth fun p => (hDpos p).ne').smul
      (contDiff_gradVec hg.contDiff)
  -- the rate at which the field raises the height
  set H : ℝ × ℝ → ℝ := fun p => χ (g p) / D p * gradSq g p with hH
  have hgv : ∀ p, fderiv ℝ g p (v p) = H p := fun p => by
    simp only [hv, hH, map_smul, fderiv_gradVec_eq_gradSq, smul_eq_mul]
  have hH0 : ∀ p, 0 ≤ H p := fun p =>
    mul_nonneg (div_nonneg (hχ0 _) (hDpos p).le) (gradSq_nonneg g p)
  have hH1 : ∀ p, H p ≤ 1 := fun p => by
    have h1 : gradSq g p ≤ D p := by
      have := hχ1 (g p)
      simp only [hD]
      linarith
    have h2 : H p = χ (g p) * (gradSq g p / D p) := by
      simp only [hH]
      ring
    rw [h2]
    exact mul_le_one₀ (hχ1 _) (div_nonneg (gradSq_nonneg g p) (hDpos p).le)
      ((div_le_one (hDpos p)).2 h1)
  have hHone : ∀ p, g p ∈ Icc a b → H p = 1 := fun p hp => by
    have h1 : D p = gradSq g p := by
      simp only [hD, hχone _ hp, sub_self, add_zero]
    have h2 : gradSq g p ≠ 0 := fun h0 => hreg p hp ((gradSq_eq_zero_iff g p).1 h0)
    simp only [hH, h1, hχone _ hp]
    field_simp
  -- the field is invariant under the deck translations and vanishes off a strip
  have hvdeck : ∀ p (k : ℤ), v (p + deck k) = v p := fun p k => by
    simp only [hv, hD, hg.apply_add_deck, hg.gradSq_add_deck, hg.gradVec_add_deck]
  have hvzero : ∀ p : ℝ × ℝ, p.2 ∉ Icc (min (a - η) 0) (max (b + η) 1) → v =ᶠ[𝓝 p] 0 := by
    intro p hp
    have hopen : IsOpen {q : ℝ × ℝ | q.2 < min (a - η) 0 ∨ max (b + η) 1 < q.2} :=
      (isOpen_lt continuous_snd continuous_const).union
        (isOpen_lt continuous_const continuous_snd)
    have hp' : p ∈ {q : ℝ × ℝ | q.2 < min (a - η) 0 ∨ max (b + η) 1 < q.2} := by
      by_contra hcon
      have hcon' : ¬(p.2 < min (a - η) 0 ∨ max (b + η) 1 < p.2) := hcon
      rw [not_or, not_lt, not_lt] at hcon'
      exact hp ⟨hcon'.1, hcon'.2⟩
    filter_upwards [hopen.mem_nhds hp'] with q hq
    have hq1 : q.2 ∉ Icc (0 : ℝ) 1 := by
      rintro ⟨h1, h2⟩
      rcases hq with hq | hq
      · exact absurd (lt_of_lt_of_le hq (min_le_right _ _)) (not_lt.2 h1)
      · exact absurd (lt_of_le_of_lt (le_max_right _ _) hq) (not_lt.2 h2)
    have hq2 : g q ∉ Ioo (a - η) (b + η) := by
      rw [hg.apply_of_notMem hq1]
      rintro ⟨h1, h2⟩
      rcases hq with hq | hq
      · exact absurd (lt_of_lt_of_le hq (min_le_left _ _)) (not_lt.2 h1.le)
      · exact absurd (lt_of_le_of_lt (le_max_left _ _) hq) (not_lt.2 h2.le)
    simp only [hv, hχzero _ hq2, zero_div, zero_smul, Pi.zero_apply]
  -- hence it is bounded and Lipschitz
  obtain ⟨C, hC⟩ := exists_norm_le_of_deck (G := v) (B := 0) hvsmooth.continuous
    (fun p => hvdeck p 1) (fun p hp => by
      rw [(hvzero p hp).self_of_nhds]
      simp)
  have hper' : ∀ p, fderiv ℝ v (p + deck 1) = fderiv ℝ v p := by
    intro p
    have h : (fun x => v (x + deck 1)) = v := funext fun x => hvdeck x 1
    rw [← fderiv_comp_add_right, h]
  obtain ⟨K, hK⟩ := exists_norm_le_of_deck (G := fderiv ℝ v) (B := 0)
    (hvsmooth.continuous_fderiv (by simp)) hper' (fun p hp => by
      rw [(hvzero p hp).fderiv_eq]
      simp)
  have hLip : LipschitzWith K v :=
    lipschitzWith_of_nnnorm_fderiv_le (hvsmooth.differentiable (by simp)) fun p => by
      exact_mod_cast hK p
  -- the flow
  obtain ⟨ψ, hψ, h0, hd, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hvsmooth hLip hC
  have hderiv : ∀ p s, HasDerivAt (fun s => g (ψ s p)) (H (ψ s p)) s := fun p s => by
    have h1 : HasFDerivAt g (fderiv ℝ g (ψ s p)) (ψ s p) :=
      (hg.contDiff.differentiable (by simp) _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt s (hd s p)
    rwa [hgv] at h2
  refine ⟨ψ, hψ, h0, hadd, fun s p k => ?_, fun p r ha hr hb => ?_, fun p r hb hr ha => ?_⟩
  · have hsol1 : LipschitzFlow.IsSol (fun _ => v) fun r => ψ r (p + deck k) := fun r => hd r _
    have hsol2 : LipschitzFlow.IsSol (fun _ => v) fun r => ψ r p + deck k := by
      intro r
      have h := (hd r p).add_const (deck k)
      show HasDerivAt (fun r => ψ r p + deck k) (v (ψ r p + deck k)) r
      rw [hvdeck]
      exact h
    have := hsol1.eq_of_eq (fun _ => hLip) hsol2 (s := 0) (by simp [h0])
    exact congrFun this s
  · have := eq_add_of_hasDerivAt_of_mem_Icc (φ := fun s => g (ψ s p)) (h := fun s => H (ψ s p))
      (a := a) (b := b) (hderiv p) (fun s => hH0 _) (fun s => hH1 _) (fun s hs => hHone _ hs)
      (by simpa [h0] using ha) hr (by simpa [h0] using hb)
    simpa [h0] using this
  · have hderiv' : ∀ s, HasDerivAt (fun s => -g (ψ (-s) p)) (H (ψ (-s) p)) s := fun s => by
      have h1 : HasDerivAt (fun s => g (ψ (-s) p)) (H (ψ (-s) p) * -1) s :=
        (hderiv p (-s)).comp s (hasDerivAt_neg s)
      have h2 := h1.neg
      have h3 : -(H (ψ (-s) p) * -1) = H (ψ (-s) p) := by ring
      rw [h3] at h2
      exact h2
    have := eq_add_of_hasDerivAt_of_mem_Icc (φ := fun s => -g (ψ (-s) p))
      (h := fun s => H (ψ (-s) p)) (a := -b) (b := -a) hderiv' (fun s => hH0 _) (fun s => hH1 _)
      (fun s hs => hHone _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (by simpa [h0] using hb) hr (by simp only [neg_zero, h0]; linarith)
    simp only [neg_zero, h0] at this
    linarith

end IsAnnulusHeight


/-- A vector on which the derivative of a function on the plane vanishes, at a point which is
not critical, is the multiple of the Hamiltonian vector given by its pairing with that
vector. -/
theorem eq_smul_hamiltonian {g : ℝ × ℝ → ℝ} {p w : ℝ × ℝ} (hp : fderiv ℝ g p ≠ 0)
    (hw : fderiv ℝ g p w = 0) :
    w = ((w.1 * fderiv ℝ g p (0, 1) - w.2 * fderiv ℝ g p (1, 0)) / gradSq g p) •
      hamiltonian g p := by
  have hN : gradSq g p ≠ 0 := fun h0 => hp ((gradSq_eq_zero_iff g p).1 h0)
  rw [clm_apply_eq] at hw
  unfold gradSq at hN ⊢
  ext
  · simp only [hamiltonian, Prod.smul_fst, smul_eq_mul]
    field_simp
    linear_combination (fderiv ℝ g p (1, 0)) * hw
  · simp only [hamiltonian, Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination (fderiv ℝ g p (0, 1)) * hw

end Knot
