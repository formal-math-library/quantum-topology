/-
Straightening crosscuts of the disc with radial ends.
-/
import Canon.Lemmas.Jordan.ChordStraightening
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Straightening crosscuts of the disc with radial ends

The collared chord between two points of the unit circle runs along the two radii to the circle
of radius `r` and there along the chord. Disjoint crosscuts of the disc, whether or not their ends
are close together, are carried onto their collared chords by a homeomorphism fixing the outside.

## Main definitions

* `Jordan.collaredChord`

## Main results

* `Jordan.exists_homeomorph_collaredChords`
-/

open Set Metric ComplexConjugate

noncomputable section

namespace Jordan

/-- The chord at radius `r` between two points of the circle, continued along their radii. -/
def collaredChord (r : ℝ) (p q : ℂ) : Set ℂ :=
  segment ℝ p (r • p) ∪ segment ℝ (r • p) (r • q) ∪ segment ℝ (r • q) q

variable {r : ℝ} {p q p' q' z : ℂ}

/-- The chord of two different points of the circle runs through the open disc. -/
theorem openSegment_subset_unit_ball (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q) :
    openSegment ℝ p q ⊆ ball 0 1 :=
  openSegment_subset_ball_of_ne (mem_closedBall_zero_iff.2 hp.le) (mem_closedBall_zero_iff.2 hq.le)
    hne

/-- The radial piece over a point of the circle. -/
theorem mem_segment_radius_iff (hr : r ≤ 1) :
    z ∈ segment ℝ p (r • p) ↔ ∃ s ∈ Icc r 1, s • p = z := by
  have h : segment ℝ p (r • p) = (fun s : ℝ => s • p) '' segment ℝ 1 r := by
    simp only [segment_eq_image, image_image, smul_smul, smul_eq_mul, mul_one, add_smul]
  rw [h, segment_symm, segment_eq_Icc hr]
  exact Iff.rfl

/-- A point of a shrunk chord has norm at most `r`, and less unless it is an end. -/
theorem norm_le_of_mem_shrunk (hr : 0 < r) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q)
    (hz : z ∈ segment ℝ (r • p) (r • q)) : ‖z‖ < r ∨ z = r • p ∨ z = r • q := by
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with rfl | rfl | hz
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  refine Or.inl ?_
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [smul_comm a r p, smul_comm b r q, ← smul_add, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr
    (mem_ball_zero_iff.1 (openSegment_subset_unit_ball hp hq hne ⟨a, b, ha, hb, hab, rfl⟩))

/-- A shrunk chord is the chord scaled. -/
theorem segment_smul_eq (r : ℝ) (p q : ℂ) :
    segment ℝ (r • p) (r • q) = (fun z => r • z) '' segment ℝ p q :=
  (image_segment ℝ (DistribSMul.toLinearMap ℝ ℂ r).toAffineMap p q).symm

/-- The points of radius at least `r` of a collared chord lie on its radii. -/
theorem eq_smul_of_mem_collaredChord (hr : 0 < r) (hr1 : r ≤ 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hne : p ≠ q) (hz : z ∈ collaredChord r p q) (hzr : r ≤ ‖z‖) :
    z = ‖z‖ • p ∨ z = ‖z‖ • q := by
  have key : ∀ {w : ℂ}, ‖w‖ = 1 → ∀ {s : ℝ}, 0 ≤ s → s • w = ‖s • w‖ • w := fun hw _ hs => by
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hs]
  rcases hz with (hz | hz) | hz
  · obtain ⟨s, hs, rfl⟩ := (mem_segment_radius_iff hr1).1 hz
    exact Or.inl (key hp (hr.le.trans hs.1))
  · rcases norm_le_of_mem_shrunk hr hp hq hne hz with h | rfl | rfl
    exacts [absurd hzr h.not_ge, Or.inl (key hp hr.le), Or.inr (key hq hr.le)]
  · rw [segment_symm] at hz
    obtain ⟨s, hs, rfl⟩ := (mem_segment_radius_iff hr1).1 hz
    exact Or.inr (key hq (hr.le.trans hs.1))

/-- The points of radius below `r` of a collared chord lie on the shrunk chord. -/
theorem mem_shrunk_of_mem_collaredChord (hr1 : r ≤ 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hz : z ∈ collaredChord r p q) (hzr : ‖z‖ ≤ r) : z ∈ segment ℝ (r • p) (r • q) := by
  have key : ∀ {w : ℂ}, ‖w‖ = 1 → z ∈ segment ℝ w (r • w) → z = r • w := fun hw hzw => by
    obtain ⟨s, hs, rfl⟩ := (mem_segment_radius_iff hr1).1 hzw
    rw [norm_smul, hw, mul_one] at hzr
    rw [hs.1.antisymm ((le_abs_self s).trans hzr)]
  rcases hz with (hz | hz) | hz
  · exact key hp hz ▸ left_mem_segment ℝ _ _
  · exact hz
  · rw [segment_symm] at hz
    exact key hq hz ▸ right_mem_segment ℝ _ _

/-- A collared chord is a crosscut of the disc. -/
theorem isArc_collaredChord (hr : 0 < r) (hr1 : r < 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hne : p ≠ q) :
    IsArc (collaredChord r p q) p q ∧ collaredChord r p q ⊆ ball 0 1 ∪ {p, q} := by
  have hseg : ∀ x y : ℂ, x ≠ y → IsArc (segment ℝ x y) x y := fun x y hxy => by
    refine ⟨fun t : ℝ => (1 - t) • x + t • y, by fun_prop, ?_, (segment_eq_image ℝ x y).symm,
      by simp, by simp⟩
    intro a _ b _ h
    have h' : (b - a) • (x - y) = 0 := by
      simp only [sub_smul, smul_sub, one_smul] at h ⊢
      linear_combination (norm := module) h
    exact ((sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right (sub_ne_zero.2 hxy))).symm)
  have hs : ∀ {w : ℂ}, ‖w‖ = 1 → r • w ≠ w := fun hw h => by
    have := congrArg norm h
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr.le] at this
    exact hr1.ne this
  have hn : ∀ {w : ℂ}, ‖w‖ = 1 → ‖r • w‖ = r := fun hw => by
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr.le]
  have hsne : r • p ≠ r • q := fun h => hne (smul_right_injective ℂ hr.ne' h)
  have hrad : ∀ {w : ℂ}, ‖w‖ = 1 → ∀ y ∈ segment ℝ w (r • w), y = ‖y‖ • w ∧ r ≤ ‖y‖ :=
    fun {w} hw y hy => by
      obtain ⟨s, hs, rfl⟩ := (mem_segment_radius_iff hr1.le).1 hy
      rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (hr.le.trans hs.1)]
      exact ⟨rfl, hs.1⟩
  refine ⟨((hseg p _ (hs hp).symm).union (hseg _ _ hsne) ?_).union (hseg _ q (hs hq)) ?_, ?_⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    rintro y ⟨hy, hy'⟩
    obtain ⟨hyp, hyr⟩ := hrad hp y hy
    rcases norm_le_of_mem_shrunk hr hp hq hne hy' with h | h | h
    · exact absurd hyr h.not_ge
    · exact h
    · rw [h, hn hq] at hyp
      exact absurd hyp (fun e => hsne e.symm)
  · refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨Or.inr (right_mem_segment ℝ _ _), left_mem_segment ℝ _ _⟩)
    rintro y ⟨hy, hy'⟩
    obtain ⟨hyq, hyr⟩ := hrad hq y (segment_symm ℝ q (r • q) ▸ hy')
    rcases hy with hy | hy
    · obtain ⟨hyp, -⟩ := hrad hp y hy
      exact absurd (smul_right_injective ℂ (hr.trans_le hyr).ne' (hyp.symm.trans hyq)) hne
    · rcases norm_le_of_mem_shrunk hr hp hq hne hy with h | h | h
      · exact absurd hyr h.not_ge
      · rw [h, hn hp] at hyq
        exact absurd hyq hsne
      · exact h
  · intro y hy
    rcases lt_or_ge ‖y‖ 1 with h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    refine Or.inr ?_
    have hle : ‖y‖ ≤ 1 := by
      have hmem : ∀ {w : ℂ}, ‖w‖ = 1 → w ∈ closedBall (0 : ℂ) 1 := fun hw =>
        mem_closedBall_zero_iff.2 hw.le
      have hmem' : ∀ {w : ℂ}, ‖w‖ = 1 → r • w ∈ closedBall (0 : ℂ) 1 := fun hw =>
        mem_closedBall_zero_iff.2 ((hn hw).trans_le hr1.le)
      have hc := convex_closedBall (0 : ℂ) 1
      refine mem_closedBall_zero_iff.1 ?_
      rcases hy with (hy | hy) | hy
      exacts [hc.segment_subset (hmem hp) (hmem' hp) hy, hc.segment_subset (hmem' hp) (hmem' hq) hy,
        hc.segment_subset (hmem' hq) (hmem hq) hy]
    rcases eq_smul_of_mem_collaredChord hr hr1.le hp hq hne hy (hr1.le.trans h) with e | e <;>
      rw [le_antisymm hle h, one_smul] at e
    exacts [Or.inl e, Or.inr e]

/-- The collared chords of disjoint chords are disjoint. -/
theorem disjoint_collaredChord (hr : 0 < r) (hr1 : r ≤ 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hne : p ≠ q) (hp' : ‖p'‖ = 1) (hq' : ‖q'‖ = 1) (hne' : p' ≠ q')
    (h : Disjoint (segment ℝ p q) (segment ℝ p' q')) :
    Disjoint (collaredChord r p q) (collaredChord r p' q') := by
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases le_or_gt r ‖z‖ with hzr | hzr
  · have hsmul : ∀ {w w' : ℂ}, z = ‖z‖ • w → z = ‖z‖ • w' → w = w' := fun e e' =>
      smul_right_injective ℂ (hr.trans_le hzr).ne' (e.symm.trans e')
    rcases eq_smul_of_mem_collaredChord hr hr1 hp hq hne hz hzr with e | e <;>
      rcases eq_smul_of_mem_collaredChord hr hr1 hp' hq' hne' hz' hzr with e' | e'
    exacts [disjoint_left.1 h (left_mem_segment ℝ p q) (hsmul e e' ▸ left_mem_segment ℝ p' q'),
      disjoint_left.1 h (left_mem_segment ℝ p q) (hsmul e e' ▸ right_mem_segment ℝ p' q'),
      disjoint_left.1 h (right_mem_segment ℝ p q) (hsmul e e' ▸ left_mem_segment ℝ p' q'),
      disjoint_left.1 h (right_mem_segment ℝ p q) (hsmul e e' ▸ right_mem_segment ℝ p' q')]
  · have h₁ := mem_shrunk_of_mem_collaredChord hr1 hp hq hz hzr.le
    have h₂ := mem_shrunk_of_mem_collaredChord hr1 hp' hq' hz' hzr.le
    rw [segment_smul_eq] at h₁ h₂
    exact disjoint_left.1 ((disjoint_image_iff (smul_right_injective ℂ hr.ne')).2 h) h₁ h₂

/-- **Crosscuts with radial ends.** Disjoint crosscuts of the disc are carried onto their collared
chords by a homeomorphism which fixes the outside; their chords are disjoint. -/
theorem exists_homeomorph_collaredChords {ι : Type*} (s : Finset ι) {p q : ι → ℂ} {L : ι → Set ℂ}
    (hr : 0 < r) (hr1 : r < 1) (hL : ∀ i ∈ s, IsArc (L i) (p i) (q i))
    (hunit : ∀ i ∈ s, ‖p i‖ = 1 ∧ ‖q i‖ = 1) (hsub : ∀ i ∈ s, L i ⊆ ball 0 1 ∪ {p i, q i})
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j)) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧
      (∀ i ∈ s, g '' L i = collaredChord r (p i) (q i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)) := by
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  -- straightening any such system
  have straight : ∀ L' : ι → Set ℂ, (∀ i ∈ s, IsArc (L' i) (p i) (q i)) →
      (∀ i ∈ s, L' i ⊆ ball 0 1 ∪ {p i, q i}) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L' i) (L' j)) →
      ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧
        ∀ i ∈ s, g '' segment ℝ (p i) (q i) = L' i := by
    intro L' hL' hsub' hdisj'
    refine hint ▸ exists_homeomorph_straighten_chords s p q L' (convex_closedBall _ _)
      (isCompact_closedBall _ _) (fun i hi => ?_) (fun i hi j hj hij z _ hz hz' =>
        disjoint_left.1 (hdisj' i hi j hj hij) hz hz') fun i hi j hj hij he => ?_
    · obtain ⟨h1, h2⟩ := hunit i hi
      refine ⟨hL' i hi, mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 h2.le, ?_, ?_,
        hint.symm ▸ hsub' i hi, hint.symm ▸ openSegment_subset_unit_ball h1 h2 (hL' i hi).ne⟩ <;>
        simp [hint, h1, h2]
    · have hmem : p i ∈ L' j := by
        rcases (he ▸ mem_insert (p i) _ : p i ∈ ({p j, q j} : Set ℂ)) with h | h
        exacts [h ▸ (hL' j hj).left_mem, h ▸ (hL' j hj).right_mem]
      exact disjoint_left.1 (hdisj' i hi j hj hij) (hL' i hi).left_mem hmem
  obtain ⟨g₀, hg₀, hL₀⟩ := straight L hL hsub hdisj
  have hseg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)) := fun i hi j hj hij =>
    (disjoint_image_iff g₀.injective).1 (by rw [hL₀ i hi, hL₀ j hj]; exact hdisj i hi j hj hij)
  obtain ⟨g₁, hg₁, hL₁⟩ := straight (fun i => collaredChord r (p i) (q i))
    (fun i hi => (isArc_collaredChord hr hr1 (hunit i hi).1 (hunit i hi).2 (hL i hi).ne).1)
    (fun i hi => (isArc_collaredChord hr hr1 (hunit i hi).1 (hunit i hi).2 (hL i hi).ne).2)
    fun i hi j hj hij => disjoint_collaredChord hr hr1.le (hunit i hi).1 (hunit i hi).2
      (hL i hi).ne (hunit j hj).1 (hunit j hj).2 (hL j hj).ne (hseg i hi j hj hij)
  refine ⟨g₀.symm.trans g₁, fun z hz => ?_, fun i hi => ?_, hseg⟩
  · have : g₀.symm z = z := g₀.injective (by rw [g₀.apply_symm_apply, hg₀ z hz])
    rw [Homeomorph.trans_apply, this, hg₁ z hz]
  · rw [← hL₀ i hi, ← hL₁ i hi, image_image]
    simp

/-- The level of a point seen from two radii: `α + β` for the point `α a + β b`. -/
def chordLevel (a b z : ℂ) : ℝ :=
  ((conj z * b).im + (conj a * z).im) / (conj a * b).im

/-- The level is linear. -/
theorem chordLevel_combination (a b x y : ℂ) (u v : ℝ) :
    chordLevel a b (u • x + v • y) = u * chordLevel a b x + v * chordLevel a b y := by
  simp only [chordLevel, map_add, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The level of a point on a ray. -/
theorem chordLevel_smul (a b z : ℂ) (u : ℝ) : chordLevel a b (u • z) = u * chordLevel a b z := by
  simpa using chordLevel_combination a b z z u 0

variable {a b : ℂ}

/-- The level is one at the two radii. -/
theorem chordLevel_left_right (hD : (conj a * b).im ≠ 0) :
    chordLevel a b a = 1 ∧ chordLevel a b b = 1 := by
  have key : ∀ z : ℂ, (conj z * z).im = 0 := fun z => by simp [Complex.mul_im, mul_comm]
  constructor <;> simp only [chordLevel, key, zero_add, add_zero, div_self hD]

/-- A point is the combination of two radii with coefficients summing to its level, and neither
is negative if the point lies in the disc at level at least one. -/
theorem exists_combination_chordLevel (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hD : (conj a * b).im ≠ 0)
    (z : ℂ) : ∃ α β : ℝ, z = α • a + β • b ∧ α + β = chordLevel a b z ∧
      (‖z‖ ≤ 1 → 1 ≤ chordLevel a b z → 0 ≤ α ∧ 0 ≤ β) := by
  have hz : z = ((conj z * b).im / (conj a * b).im) • a +
      ((conj a * z).im / (conj a * b).im) • b := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hD)
    simp only [Complex.real_smul, mul_add, ← mul_assoc, Complex.ofReal_div,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hD)]
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  set α := (conj z * b).im / (conj a * b).im
  set β := (conj a * z).im / (conj a * b).im
  have hsum : α + β = chordLevel a b z := (add_div _ _ _).symm
  refine ⟨α, β, hz, hsum, fun hn h1 => ?_⟩
  set g := (conj a * b).re
  have ha2 : a.re * a.re + a.im * a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
  have hb2 : b.re * b.re + b.im * b.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hb, one_pow]
  have hn2 : Complex.normSq (α • a + β • b) ≤ 1 := by
    rw [← hz, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg z) hn
  have hexp : Complex.normSq (α • a + β • b) = α * α + β * β + 2 * α * β * g := by
    simp only [g, Complex.normSq_apply, Complex.real_smul, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    linear_combination α ^ 2 * ha2 + β ^ 2 * hb2
  have hg : g < 1 := by
    have h2 : g * g + (conj a * b).im * (conj a * b).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, ha, hb,
        one_mul, one_pow]
    nlinarith [mul_self_pos.2 hD]
  have hprod : 0 ≤ α * β := by
    nlinarith [mul_le_mul (hsum ▸ h1) (hsum ▸ h1) zero_le_one (le_trans zero_le_one (hsum ▸ h1)),
      hn2, hexp]
  rcases le_total 0 α with h | h <;> constructor <;> nlinarith

/-- A chord disjoint from another does not run from one side of it to the other. -/
theorem not_chordLevel_lt_one_lt {c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hD : (conj a * b).im ≠ 0) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    ¬ (chordLevel a b c < 1 ∧ 1 < chordLevel a b d) := by
  rintro ⟨hlc, hld⟩
  set u := chordLevel a b c
  set v := chordLevel a b d
  have hne : 0 < v - u := by linarith
  have hs : (v - 1) / (v - u) + (1 - u) / (v - u) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hne.ne']
    ring
  set z := ((v - 1) / (v - u)) • c + ((1 - u) / (v - u)) • d
  have hz : z ∈ segment ℝ c d :=
    ⟨_, _, div_nonneg (by linarith) hne.le, div_nonneg (by linarith) hne.le, hs, rfl⟩
  have hlz : chordLevel a b z = 1 := by
    rw [chordLevel_combination]
    change (v - 1) / (v - u) * u + (1 - u) / (v - u) * v = 1
    field_simp
    ring
  have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 ((convex_closedBall _ _).segment_subset
    (mem_closedBall_zero_iff.2 hc.le) (mem_closedBall_zero_iff.2 hd.le) hz)
  obtain ⟨α, β, he, hsum, hpos⟩ := exists_combination_chordLevel ha hb hD z
  exact disjoint_left.1 h ⟨α, β, (hpos hzn hlz.ge).1, (hpos hzn hlz.ge).2, hsum.trans hlz, he.symm⟩ hz

end Jordan

end
