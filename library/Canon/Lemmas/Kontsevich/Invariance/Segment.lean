/-
The segment between two Morse knots that differ in a window of parameters.
-/
import Canon.Lemmas.Analysis.CriticalSigns
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Knot.Perturbation
import Canon.Lemmas.Kontsevich.Invariance.Defs
import Canon.Lemmas.Kontsevich.Invariance.WindowInjective
import Canon.Lemmas.Kontsevich.Invariance.MorseStep

/-!
# The segment lemma

Let `K₁` and `K₂` be two Morse knots of `ℝ³` that coincide outside the inner part of a window of
parameters.  The segment between them is the family of curves `s ↦ K₁ 0 s + l • (K₂ 0 s - K₁ 0 s)`,
`0 ≤ l ≤ 1`.  If on the window both knots are graphs over one direction of the plane, if the
second knot stays nearer to the first than the first is to its points outside the window, if the
derivatives of the two heights have the same sign at every parameter of the window, if the
heights of the window are near a level that is far from the critical levels outside, and if the
critical values in the window come in the same order for both knots, then every curve of the
segment is a Morse knot whose critical points lie on pairwise different levels.  So the two knots
are the ends of one step (`Kontsevich.Invariance.MorseStep`).

## Main statements

* `Kontsevich.Invariance.deriv_segmentCurve_ne_zero`: the velocity of the segment vanishes
  nowhere.
* `Kontsevich.Invariance.segmentCurve_injective`: the segment has no double point.
* `Kontsevich.Invariance.deriv_deriv_segmentCurve_ne_zero`: the critical points of the height
  of the segment are nondegenerate.
* `Kontsevich.Invariance.segmentCurve_distinct`: they lie on pairwise different levels.
* `Kontsevich.Invariance.morseStep_of_eq_off_window`: the segment lemma.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace Invariance


/-- A convex combination of two positive numbers is positive. -/
theorem convexComb_pos {l p q : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hp : 0 < p) (hq : 0 < q) :
    0 < (1 - l) * p + l * q := by
  have h1 : 0 ≤ (1 - l) * p := mul_nonneg (sub_nonneg.2 hl1) hp.le
  rcases eq_or_lt_of_le hl0 with rfl | hl
  · simpa using hp
  · have := mul_pos hl hq
    linarith

/-- A convex combination of two numbers of the same strict sign is not zero. -/
theorem convexComb_ne_zero {l p q : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (h : 0 < p * q) :
    (1 - l) * p + l * q ≠ 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact (convexComb_pos hl0 hl1 hp hq).ne'
  · have h1 := convexComb_pos hl0 hl1 (neg_pos.2 hp) (neg_pos.2 hq)
    intro h0
    have h2 : (1 - l) * -p + l * -q = -((1 - l) * p + l * q) := by ring
    rw [h2, h0, neg_zero] at h1
    exact lt_irrefl _ h1

/-- If a convex combination of two numbers of the same sign vanishes, both numbers vanish. -/
theorem eq_zero_of_convexComb_eq_zero {l a b : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hs : SignType.sign b = SignType.sign a) (h : (1 - l) * a + l * b = 0) : a = 0 ∧ b = 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [sign_neg ha] at hs
    have hb : b < 0 := sign_eq_neg_one_iff.1 hs
    exact absurd h (convexComb_ne_zero hl0 hl1 (mul_pos_of_neg_of_neg ha hb))
  · rw [ha, sign_zero] at hs
    exact ⟨ha, sign_eq_zero_iff.1 hs⟩
  · rw [sign_pos ha] at hs
    have hb : 0 < b := sign_eq_one_iff.1 hs
    exact absurd h (convexComb_ne_zero hl0 hl1 (mul_pos ha hb))

/-- A convex combination of two numbers of absolute value less than `η` has absolute value less
than `η`. -/
theorem abs_convexComb_lt {l x y η : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : |x| < η)
    (hy : |y| < η) : |(1 - l) * x + l * y| < η := by
  rw [abs_lt] at hx hy ⊢
  have h1 := convexComb_pos hl0 hl1 (sub_pos.2 hx.2) (sub_pos.2 hy.2)
  have h2 := convexComb_pos hl0 hl1 (show 0 < x + η by linarith [hx.1])
    (show 0 < y + η by linarith [hy.1])
  constructor <;> nlinarith

/-- The derivative of a convex combination of two differentiable functions on the line. -/
theorem deriv_convexComb {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (l : ℝ) : deriv (fun x => (1 - l) * f x + l * g x) =
      fun x => (1 - l) * deriv f x + l * deriv g x :=
  funext fun x => (((hf x).hasDerivAt.const_mul (1 - l)).add
    ((hg x).hasDerivAt.const_mul l)).deriv

/-- Two smooth functions on the line whose derivatives have the same sign at every point of an
interval cannot have, at a common critical point in the interval, second derivatives of opposite
strict signs. -/
theorem false_of_deriv_deriv_pos_of_neg {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {A B s : ℝ} (hAB : A < B) (hs : s ∈ Icc A B)
    (hsign : ∀ r ∈ Icc A B, SignType.sign (deriv g r) = SignType.sign (deriv f r))
    (hf1 : deriv f s = 0) (hg1 : deriv g s = 0) (hf2 : 0 < deriv (deriv f) s)
    (hg2 : deriv (deriv g) s < 0) : False := by
  have hfd : Differentiable ℝ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.differentiable
    (by simp)
  have hgd : Differentiable ℝ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.differentiable
    (by simp)
  have F := MorseReparam.eventually_of_deriv_deriv_pos (hf.differentiable (by simp)) (hfd s)
    hf1 hf2
  have G := MorseReparam.eventually_of_deriv_deriv_neg (hg.differentiable (by simp)) (hgd s)
    hg1 hg2
  rcases lt_or_eq_of_le hs.2 with hlt | heq
  · obtain ⟨r, hr1, hr2, hr3⟩ := (F.2.and (G.2.and (Ioo_mem_nhdsGT hlt))).exists
    have h := hsign r ⟨by linarith [hs.1, hr3.1], hr3.2.le⟩
    rw [sign_pos hr1.1, sign_neg hr2.1] at h
    exact absurd h (by decide)
  · subst heq
    obtain ⟨r, hr1, hr2, hr3⟩ := (F.1.and (G.1.and (Ioo_mem_nhdsLT hAB))).exists
    have h := hsign r ⟨hr3.1.le, hr3.2.le⟩
    rw [sign_neg hr1.1, sign_pos hr2.1] at h
    exact absurd h (by decide)

/-- Two smooth functions on the line whose derivatives have the same sign at every point of an
interval have, at a common nondegenerate critical point in the interval, second derivatives of
the same strict sign. -/
theorem deriv_deriv_mul_pos_of_sign_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {A B s : ℝ} (hAB : A < B) (hs : s ∈ Icc A B)
    (hsign : ∀ r ∈ Icc A B, SignType.sign (deriv g r) = SignType.sign (deriv f r))
    (hf1 : deriv f s = 0) (hg1 : deriv g s = 0) (hf2 : deriv (deriv f) s ≠ 0)
    (hg2 : deriv (deriv g) s ≠ 0) : 0 < deriv (deriv f) s * deriv (deriv g) s := by
  rcases lt_or_gt_of_ne hf2 with hfn | hfp <;> rcases lt_or_gt_of_ne hg2 with hgn | hgp
  · exact mul_pos_of_neg_of_neg hfn hgn
  · exact (false_of_deriv_deriv_pos_of_neg hg hf hAB hs (fun r hr => (hsign r hr).symm) hg1 hf1
      hgp hfn).elim
  · exact (false_of_deriv_deriv_pos_of_neg hf hg hAB hs hsign hf1 hg1 hfp hgn).elim
  · exact mul_pos hfp hgp


/-! ### Windows of parameters -/

/-- Every real number has a translate by a multiple of `2π` in a given half-open interval of
length `2π`. -/
theorem exists_int_add_mem_Ico (A s : ℝ) :
    ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Ico A (A + 2 * Real.pi) := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s A
  exact ⟨m, by simpa [zsmul_eq_mul] using hm⟩

/-- A property of real numbers that is invariant under the translations by multiples of `2π`
holds everywhere as soon as it holds on a half-open interval of length `2π`. -/
theorem forall_of_forall_mem_Ico {P : ℝ → Prop} (A : ℝ)
    (hP : ∀ (s : ℝ) (k : ℤ), P (s + k * (2 * Real.pi)) → P s)
    (h : ∀ s ∈ Ico A (A + 2 * Real.pi), P s) (s : ℝ) : P s := by
  obtain ⟨k, hk⟩ := exists_int_add_mem_Ico A s
  exact hP s k (h _ hk)

/-- No translate by a multiple of `2π` of a point between `B` and `A + 2π` lies in the
interval from `A` to `B`. -/
theorem add_notMem_Icc_of_mem_Ioo {A B s : ℝ} (hs : s ∈ Ioo B (A + 2 * Real.pi)) (k : ℤ) :
    s + k * (2 * Real.pi) ∉ Icc A B := by
  intro hk
  have hpi := Real.pi_pos
  rcases le_or_gt 0 k with h0 | h0
  · have h1 : (0 : ℝ) ≤ k := by exact_mod_cast h0
    have h2 : 0 ≤ (k : ℝ) * (2 * Real.pi) := by positivity
    linarith [hk.2, hs.1]
  · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h2 : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
    linarith [hk.1, hs.2]

/-- A point of the interval from `A` to `B`, shorter than `2π`, that is not in the inner
interval from `A'` to `B'` has no translate by a multiple of `2π` in the inner interval. -/
theorem add_notMem_Icc_of_mem_Icc {A A' B' B s : ℝ} (hA : A < A') (hB' : B' < B)
    (hB : B < A + 2 * Real.pi) (hs : s ∈ Icc A B) (hs' : s ∉ Icc A' B') (k : ℤ) :
    s + k * (2 * Real.pi) ∉ Icc A' B' := by
  intro hk
  have hpi := Real.pi_pos
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h2 : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
    linarith [hk.1, hs.2]
  · subst h0
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    exact hs' hk
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h2 : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith
    linarith [hk.2, hs.1]

/-! ### The segment between two knots -/

/-- The point of parameter `s` of the segment between the knots `K₁` and `K₂` at the ratio `l`:
the point that divides the straight segment from `K₁ 0 s` to `K₂ 0 s` in the ratio `l`. -/
def segmentCurve (K₁ K₂ : Knot3) (l s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  K₁ 0 s + l • (K₂ 0 s - K₁ 0 s)

/-- The coordinates of the segment between two knots are convex combinations. -/
theorem segmentCurve_apply (K₁ K₂ : Knot3) (l s : ℝ) (j : Fin 3) :
    segmentCurve K₁ K₂ l s j = (1 - l) * K₁ 0 s j + l * K₂ 0 s j := by
  simp only [segmentCurve, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The segment between two knots is a smooth curve. -/
theorem contDiff_segmentCurve (K₁ K₂ : Knot3) (l : ℝ) :
    ContDiff ℝ ∞ (segmentCurve K₁ K₂ l) :=
  (K₁.contDiff 0).add (((K₂.contDiff 0).sub (K₁.contDiff 0)).const_smul l)

/-- The segment between two knots is a closed curve. -/
theorem periodic_segmentCurve (K₁ K₂ : Knot3) (l : ℝ) :
    Function.Periodic (segmentCurve K₁ K₂ l) (2 * Real.pi) := fun s => by
  simp only [segmentCurve, K₁.periodic 0 s, K₂.periodic 0 s]

/-- The segments between two knots, with the ratio a smooth function of the time, form a jointly
smooth family of curves. -/
theorem contDiff_segmentCurve_smoothTransition (K₁ K₂ : Knot3) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => segmentCurve K₁ K₂ (Real.smoothTransition p.1) p.2 :=
  ((K₁.contDiff 0).comp contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).fun_smul
      (((K₂.contDiff 0).comp contDiff_snd).sub ((K₁.contDiff 0).comp contDiff_snd)))

/-- The coordinates of a knot are differentiable functions of the parameter. -/
theorem differentiable_knot_apply (K : Knot3) (j : Fin 3) :
    Differentiable ℝ fun x => K 0 x j := fun x =>
  differentiableAt_euclidean.1 ((K.contDiff 0).differentiable (by simp) x) j

/-- The derivative of a coordinate of the segment between two knots. -/
theorem deriv_segmentCurve_apply (K₁ K₂ : Knot3) (l s : ℝ) (j : Fin 3) :
    deriv (fun x => segmentCurve K₁ K₂ l x j) s =
      (1 - l) * deriv (fun x => K₁ 0 x j) s + l * deriv (fun x => K₂ 0 x j) s := by
  have h : (fun x => segmentCurve K₁ K₂ l x j) =
      fun x => (1 - l) * K₁ 0 x j + l * K₂ 0 x j :=
    funext fun x => segmentCurve_apply K₁ K₂ l x j
  rw [h, deriv_convexComb (differentiable_knot_apply K₁ j) (differentiable_knot_apply K₂ j)]

/-- The height of the segment between two knots is the convex combination of their heights. -/
theorem segmentCurve_height (K₁ K₂ : Knot3) (l s : ℝ) :
    segmentCurve K₁ K₂ l s 2 = (1 - l) * K₁.height 0 s + l * K₂.height 0 s :=
  segmentCurve_apply K₁ K₂ l s 2

/-- The derivative of the height of the segment between two knots. -/
theorem deriv_segmentCurve_height (K₁ K₂ : Knot3) (l : ℝ) :
    deriv (fun x => segmentCurve K₁ K₂ l x 2) =
      fun x => (1 - l) * deriv (K₁.height 0) x + l * deriv (K₂.height 0) x :=
  funext fun s => deriv_segmentCurve_apply K₁ K₂ l s 2

/-- The derivative of the height of a knot is differentiable. -/
theorem differentiable_deriv_height (K : Knot3) : Differentiable ℝ (deriv (K.height 0)) :=
  (contDiff_infty_iff_deriv.1 (K.contDiff_height 0)).2.differentiable (by simp)

/-- The second derivative of the height of the segment between two knots. -/
theorem deriv_deriv_segmentCurve_height (K₁ K₂ : Knot3) (l : ℝ) :
    deriv (deriv fun x => segmentCurve K₁ K₂ l x 2) =
      fun x => (1 - l) * deriv (deriv (K₁.height 0)) x + l * deriv (deriv (K₂.height 0)) x := by
  rw [deriv_segmentCurve_height]
  exact deriv_convexComb (differentiable_deriv_height K₁) (differentiable_deriv_height K₂) l

/-! ### The segment between two knots that differ in a window -/

section Window

variable {K₁ K₂ : Knot3} {A A' B' B : ℝ}

/-- Two knots that coincide at the parameters without a translate in the inner window coincide
near every parameter between `B` and `A + 2π`. -/
theorem eventuallyEq_of_mem_Ioo (hA : A < A') (hB' : B' < B)
    (heq : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A' B') → K₂ 0 s = K₁ 0 s) {s : ℝ}
    (hs : s ∈ Ioo B (A + 2 * Real.pi)) : K₂ 0 =ᶠ[𝓝 s] K₁ 0 := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  exact heq x fun k hk =>
    add_notMem_Icc_of_mem_Ioo hx k ⟨hA.le.trans hk.1, hk.2.trans hB'.le⟩

/-- The heights of two knots that coincide at the parameters without a translate in the inner
window coincide near every parameter between `B` and `A + 2π`. -/
theorem height_eventuallyEq_of_mem_Ioo (hA : A < A') (hB' : B' < B)
    (heq : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A' B') → K₂ 0 s = K₁ 0 s) {s : ℝ}
    (hs : s ∈ Ioo B (A + 2 * Real.pi)) : K₂.height 0 =ᶠ[𝓝 s] K₁.height 0 :=
  (eventuallyEq_of_mem_Ioo hA hB' heq hs).mono fun x hx => by
    show K₂ 0 x 2 = K₁ 0 x 2
    rw [hx]

/-- The velocity of the segment between two knots that coincide outside the inner window and
are graphs over one direction of the plane on the window vanishes nowhere. -/
theorem deriv_segmentCurve_ne_zero (hA : A < A') (hB' : B' < B)
    (heq : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A' B') → K₂ 0 s = K₁ 0 s)
    {ν₀ ν₁ : ℝ}
    (hg₁ : ∀ s ∈ Icc A B,
      0 < deriv (fun x => K₁ 0 x 0) s * ν₀ + deriv (fun x => K₁ 0 x 1) s * ν₁)
    (hg₂ : ∀ s ∈ Icc A B,
      0 < deriv (fun x => K₂ 0 x 0) s * ν₀ + deriv (fun x => K₂ 0 x 1) s * ν₁)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (s : ℝ) : deriv (segmentCurve K₁ K₂ l) s ≠ 0 := by
  have hper : Function.Periodic (deriv (segmentCurve K₁ K₂ l)) (2 * Real.pi) :=
    Knot.Perturbation.periodic_deriv (periodic_segmentCurve K₁ K₂ l)
  refine forall_of_forall_mem_Ico (P := fun s => deriv (segmentCurve K₁ K₂ l) s ≠ 0) A
    (fun s k h => ?_) (fun s hs => ?_) s
  · beta_reduce at h ⊢
    rwa [(hper.int_mul k) s] at h
  · beta_reduce
    rcases le_or_gt s B with hle | hgt
    · intro h0
      have hd : DifferentiableAt ℝ (segmentCurve K₁ K₂ l) s :=
        (contDiff_segmentCurve K₁ K₂ l).differentiable (by simp) s
      have e0 := deriv_euclidean_apply hd 0
      have e1 := deriv_euclidean_apply hd 1
      rw [h0, deriv_segmentCurve_apply] at e0 e1
      simp only [PiLp.zero_apply] at e0 e1
      have h3 := convexComb_pos hl0 hl1 (hg₁ s ⟨hs.1, hle⟩) (hg₂ s ⟨hs.1, hle⟩)
      have h4 : (1 - l) * (deriv (fun x => K₁ 0 x 0) s * ν₀ + deriv (fun x => K₁ 0 x 1) s * ν₁) +
          l * (deriv (fun x => K₂ 0 x 0) s * ν₀ + deriv (fun x => K₂ 0 x 1) s * ν₁) =
          ((1 - l) * deriv (fun x => K₁ 0 x 0) s + l * deriv (fun x => K₂ 0 x 0) s) * ν₀ +
          ((1 - l) * deriv (fun x => K₁ 0 x 1) s + l * deriv (fun x => K₂ 0 x 1) s) * ν₁ := by
        ring
      rw [h4, ← e0, ← e1, zero_mul, zero_mul, add_zero] at h3
      exact lt_irrefl _ h3
    · have hev : segmentCurve K₁ K₂ l =ᶠ[𝓝 s] K₁ 0 :=
        (eventuallyEq_of_mem_Ioo hA hB' heq ⟨hgt, hs.2⟩).mono fun x hx => by
          simp [segmentCurve, hx]
      rw [hev.deriv_eq]
      exact K₁.deriv_ne_zero 0 s

/-- The segment between two knots that coincide outside the inner window, are graphs over one
direction of the plane on the window, and are nearer to each other on the inner window than
the first knot is to its points outside the window, has no double point. -/
theorem segmentCurve_injective (hA : A < A') (hA' : A' < B') (hB' : B' < B)
    (hB : B < A + 2 * Real.pi)
    (heq : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A' B') → K₂ 0 s = K₁ 0 s)
    {ν₀ ν₁ : ℝ}
    (hg₁ : ∀ s ∈ Icc A B,
      0 < deriv (fun x => K₁ 0 x 0) s * ν₀ + deriv (fun x => K₁ 0 x 1) s * ν₁)
    (hg₂ : ∀ s ∈ Icc A B,
      0 < deriv (fun x => K₂ 0 x 0) s * ν₀ + deriv (fun x => K₂ 0 x 1) s * ν₁)
    {d : ℝ}
    (hsep : ∀ s ∈ Icc A' B', ∀ t, (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo A B) →
      d ≤ dist (K₁ 0 s) (K₁ 0 t))
    (hclose : ∀ s ∈ Icc A' B', dist (K₂ 0 s) (K₁ 0 s) < d)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (s t : ℝ)
    (h : segmentCurve K₁ K₂ l s = segmentCurve K₁ K₂ l t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hoff : ∀ x, (∀ k : ℤ, x + k * (2 * Real.pi) ∉ Icc A' B') →
      segmentCurve K₁ K₂ l x = K₁ 0 x := fun x hx => by simp [segmentCurve, heq x hx]
  refine exists_int_of_window (periodic_segmentCurve K₁ K₂ l) (hA.trans (hA'.trans hB')) hB
    (ν₀ := ν₀) (ν₁ := ν₁) ?_ ?_ ?_ s t h
  · have hd : ∀ j : Fin 3, Differentiable ℝ fun x => segmentCurve K₁ K₂ l x j := fun j x =>
      differentiableAt_euclidean.1 ((contDiff_segmentCurve K₁ K₂ l).differentiable (by simp) x) j
    refine strictMonoOn_of_deriv_pos (convex_Icc A B) ?_ ?_
    · exact (((hd 0).mul_const ν₀).add ((hd 1).mul_const ν₁)).continuous.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Icc A B := ⟨hx.1.le, hx.2.le⟩
      have e : deriv (fun s => segmentCurve K₁ K₂ l s 0 * ν₀ + segmentCurve K₁ K₂ l s 1 * ν₁) x =
          deriv (fun s => segmentCurve K₁ K₂ l s 0) x * ν₀ +
            deriv (fun s => segmentCurve K₁ K₂ l s 1) x * ν₁ :=
        ((((hd 0) x).hasDerivAt.mul_const ν₀).add (((hd 1) x).hasDerivAt.mul_const ν₁)).deriv
      rw [e, deriv_segmentCurve_apply, deriv_segmentCurve_apply]
      have h3 := convexComb_pos hl0 hl1 (hg₁ x hx') (hg₂ x hx')
      nlinarith [h3]
  · intro s t hs ht hst
    have hs' : ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A' B' := fun k hk =>
      hs k ⟨hA.trans_le hk.1, hk.2.trans_lt hB'⟩
    have ht' : ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc A' B' := fun k hk =>
      ht k ⟨hA.trans_le hk.1, hk.2.trans_lt hB'⟩
    rw [hoff s hs', hoff t ht'] at hst
    exact (K₁.injective hst).2
  · intro s hs t ht hst
    have ht' : ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc A' B' := fun k hk =>
      ht k ⟨hA.le.trans hk.1, hk.2.trans hB'.le⟩
    rw [hoff t ht'] at hst
    by_cases hin : s ∈ Icc A' B'
    · have h1 := hsep s hin t fun k hk => ht k ⟨hk.1.le, hk.2.le⟩
      have h2 := hclose s hin
      have h3 : dist (segmentCurve K₁ K₂ l s) (K₁ 0 s) ≤ dist (K₂ 0 s) (K₁ 0 s) := by
        rw [dist_eq_norm, dist_eq_norm]
        have h4 : segmentCurve K₁ K₂ l s - K₁ 0 s = l • (K₂ 0 s - K₁ 0 s) := by
          simp [segmentCurve]
        rw [h4, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0]
        exact mul_le_of_le_one_left (norm_nonneg _) hl1
      rw [hst, dist_comm] at h3
      linarith
    · rw [hoff s (add_notMem_Icc_of_mem_Icc hA hB' hB hs hin)] at hst
      obtain ⟨k, hk⟩ := (K₁.injective hst).2
      refine ht k ?_
      rw [show t + k * (2 * Real.pi) = s by linarith]
      exact hs

/-- The height of the segment between two Morse knots that coincide outside the inner window and
whose heights have derivatives of the same sign on the window has only nondegenerate critical
points. -/
theorem deriv_deriv_segmentCurve_ne_zero (hA : A < A') (hA' : A' < B') (hB' : B' < B)
    (hM₁ : K₁.IsMorse) (hM₂ : K₂.IsMorse)
    (heq : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A' B') → K₂ 0 s = K₁ 0 s)
    (hsign : ∀ s ∈ Icc A B,
      SignType.sign (deriv (K₂.height 0) s) = SignType.sign (deriv (K₁.height 0) s))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (s : ℝ)
    (h0 : deriv (fun x => segmentCurve K₁ K₂ l x 2) s = 0) :
    deriv (deriv fun x => segmentCurve K₁ K₂ l x 2) s ≠ 0 := by
  have hper0 : Function.Periodic (fun x => segmentCurve K₁ K₂ l x 2) (2 * Real.pi) := fun x => by
    beta_reduce
    rw [periodic_segmentCurve K₁ K₂ l x]
  have hper1 := NondegenerateCritical.periodic_deriv hper0
  have hper2 := NondegenerateCritical.periodic_deriv hper1
  revert h0
  refine forall_of_forall_mem_Ico (P := fun s => deriv (fun x => segmentCurve K₁ K₂ l x 2) s = 0 →
    deriv (deriv fun x => segmentCurve K₁ K₂ l x 2) s ≠ 0) A (fun s k h => ?_) (fun s hs => ?_) s
  · beta_reduce at h ⊢
    rwa [(hper1.int_mul k) s, (hper2.int_mul k) s] at h
  · beta_reduce
    rw [deriv_deriv_segmentCurve_height, deriv_segmentCurve_height]
    beta_reduce
    intro h0
    rcases le_or_gt s B with hle | hgt
    · have hsI : s ∈ Icc A B := ⟨hs.1, hle⟩
      obtain ⟨ha, hb⟩ := eq_zero_of_convexComb_eq_zero hl0 hl1 (hsign s hsI) h0
      exact convexComb_ne_zero hl0 hl1 (deriv_deriv_mul_pos_of_sign_eq (K₁.contDiff_height 0)
        (K₂.contDiff_height 0) (hA.trans (hA'.trans hB')) hsI hsign ha hb (hM₁ 0 s ha)
        (hM₂ 0 s hb))
    · have hev := height_eventuallyEq_of_mem_Ioo hA hB' heq ⟨hgt, hs.2⟩
      rw [hev.deriv_eq] at h0
      rw [hev.deriv.deriv_eq]
      have ha : deriv (K₁.height 0) s = 0 := by linear_combination h0
      have h2 : (1 - l) * deriv (deriv (K₁.height 0)) s + l * deriv (deriv (K₁.height 0)) s =
          deriv (deriv (K₁.height 0)) s := by ring
      rw [h2]
      exact hM₁ 0 s ha

/-- The critical points of the height of the segment between two knots lie on pairwise
different levels, when the knots coincide outside the inner window, the first knot has critical
points on pairwise different levels, the derivatives of the two heights have the same sign on
the window, the heights of the window are near a level that is far from the critical levels
outside the window, and the critical values in the window come in the same order for the two
knots. -/
theorem segmentCurve_distinct (hA : A < A') (hB' : B' < B)
    (hS₁ : HasDistinctCriticalValues K₁)
    (heq : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A' B') → K₂ 0 s = K₁ 0 s)
    (hsign : ∀ s ∈ Icc A B,
      SignType.sign (deriv (K₂.height 0) s) = SignType.sign (deriv (K₁.height 0) s))
    {c₀ η : ℝ} (hJ₁ : ∀ s ∈ Icc A B, |K₁.height 0 s - c₀| < η)
    (hJ₂ : ∀ s ∈ Icc A B, |K₂.height 0 s - c₀| < η)
    (hJout : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A B) → deriv (K₁.height 0) s = 0 →
      η ≤ |K₁.height 0 s - c₀|)
    (hord : ∀ x ∈ Icc A B, ∀ x' ∈ Icc A B, x < x' → deriv (K₁.height 0) x = 0 →
      deriv (K₁.height 0) x' = 0 →
      0 < (K₁.height 0 x - K₁.height 0 x') * (K₂.height 0 x - K₂.height 0 x'))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (s s' : ℝ)
    (h1 : deriv (fun x => segmentCurve K₁ K₂ l x 2) s = 0)
    (h2 : deriv (fun x => segmentCurve K₁ K₂ l x 2) s' = 0)
    (h3 : segmentCurve K₁ K₂ l s 2 = segmentCurve K₁ K₂ l s' 2) :
    ∃ k : ℤ, s - s' = k * (2 * Real.pi) := by
  have hper0 : Function.Periodic (fun x => segmentCurve K₁ K₂ l x 2) (2 * Real.pi) := fun x => by
    beta_reduce
    rw [periodic_segmentCurve K₁ K₂ l x]
  have hper1 := NondegenerateCritical.periodic_deriv hper0
  -- what a critical point of the segment in the window knows
  have key_in : ∀ x ∈ Icc A B,
      (1 - l) * deriv (K₁.height 0) x + l * deriv (K₂.height 0) x = 0 →
      deriv (K₁.height 0) x = 0 ∧
        |(1 - l) * K₁.height 0 x + l * K₂.height 0 x - c₀| < η := by
    intro x hx h
    refine ⟨(eq_zero_of_convexComb_eq_zero hl0 hl1 (hsign x hx) h).1, ?_⟩
    have h4 := abs_convexComb_lt hl0 hl1 (hJ₁ x hx) (hJ₂ x hx)
    have h5 : (1 - l) * K₁.height 0 x + l * K₂.height 0 x - c₀ =
        (1 - l) * (K₁.height 0 x - c₀) + l * (K₂.height 0 x - c₀) := by ring
    rwa [h5]
  -- what a critical point of the segment outside the window knows
  have key_out : ∀ x ∈ Ioo B (A + 2 * Real.pi),
      (1 - l) * deriv (K₁.height 0) x + l * deriv (K₂.height 0) x = 0 →
      deriv (K₁.height 0) x = 0 ∧
        (1 - l) * K₁.height 0 x + l * K₂.height 0 x = K₁.height 0 x ∧
        η ≤ |K₁.height 0 x - c₀| := by
    intro x hx h
    have hev := height_eventuallyEq_of_mem_Ioo hA hB' heq hx
    rw [hev.deriv_eq] at h
    have ha : deriv (K₁.height 0) x = 0 := by linear_combination h
    refine ⟨ha, ?_, hJout x (fun k => add_notMem_Icc_of_mem_Ioo hx k) ha⟩
    rw [hev.self_of_nhds]
    ring
  revert h1 h2 h3
  -- reduction of the first parameter to one period
  refine forall_of_forall_mem_Ico (P := fun s =>
    deriv (fun x => segmentCurve K₁ K₂ l x 2) s = 0 →
    deriv (fun x => segmentCurve K₁ K₂ l x 2) s' = 0 →
    segmentCurve K₁ K₂ l s 2 = segmentCurve K₁ K₂ l s' 2 →
    ∃ k : ℤ, s - s' = k * (2 * Real.pi)) A (fun s k h => ?_) (fun s hs => ?_) s
  · beta_reduce at h ⊢
    intro h1 h2 h3
    have e0 : segmentCurve K₁ K₂ l (s + k * (2 * Real.pi)) 2 = segmentCurve K₁ K₂ l s 2 :=
      (hper0.int_mul k) s
    rw [(hper1.int_mul k) s, e0] at h
    obtain ⟨m, hm⟩ := h h1 h2 h3
    exact ⟨m - k, by push_cast; linarith⟩
  beta_reduce
  -- reduction of the second parameter to one period
  refine forall_of_forall_mem_Ico (P := fun s' =>
    deriv (fun x => segmentCurve K₁ K₂ l x 2) s = 0 →
    deriv (fun x => segmentCurve K₁ K₂ l x 2) s' = 0 →
    segmentCurve K₁ K₂ l s 2 = segmentCurve K₁ K₂ l s' 2 →
    ∃ k : ℤ, s - s' = k * (2 * Real.pi)) A (fun s' k h => ?_) (fun s' hs' => ?_) s'
  · beta_reduce at h ⊢
    intro h1 h2 h3
    have e0 : segmentCurve K₁ K₂ l (s' + k * (2 * Real.pi)) 2 = segmentCurve K₁ K₂ l s' 2 :=
      (hper0.int_mul k) s'
    rw [(hper1.int_mul k) s', e0] at h
    obtain ⟨m, hm⟩ := h h1 h2 h3
    exact ⟨m + k, by push_cast; linarith⟩
  beta_reduce
  rw [deriv_segmentCurve_height, segmentCurve_height, segmentCurve_height]
  beta_reduce
  intro h1 h2 h3
  rcases le_or_gt s B with hle | hgt <;> rcases le_or_gt s' B with hle' | hgt'
  · -- both in the window
    have hsI : s ∈ Icc A B := ⟨hs.1, hle⟩
    have hsI' : s' ∈ Icc A B := ⟨hs'.1, hle'⟩
    have ha := (key_in s hsI h1).1
    have ha' := (key_in s' hsI' h2).1
    rcases lt_trichotomy s s' with hlt | heq' | hgt2
    · have h4 := convexComb_ne_zero hl0 hl1 (hord s hsI s' hsI' hlt ha ha')
      exact absurd (by linear_combination h3) h4
    · exact ⟨0, by simp [heq']⟩
    · have h4 := convexComb_ne_zero hl0 hl1 (hord s' hsI' s hsI hgt2 ha' ha)
      exact absurd (by linear_combination -h3) h4
  · -- the first in the window, the second outside
    have hin := (key_in s ⟨hs.1, hle⟩ h1).2
    obtain ⟨-, hout, hfar⟩ := key_out s' ⟨hgt', hs'.2⟩ h2
    rw [h3, hout] at hin
    exact absurd hin (not_lt.2 hfar)
  · -- the first outside the window, the second in it
    have hin := (key_in s' ⟨hs'.1, hle'⟩ h2).2
    obtain ⟨-, hout, hfar⟩ := key_out s ⟨hgt, hs.2⟩ h1
    rw [← h3, hout] at hin
    exact absurd hin (not_lt.2 hfar)
  · -- both outside the window
    obtain ⟨ha, hout, -⟩ := key_out s ⟨hgt, hs.2⟩ h1
    obtain ⟨ha', hout', -⟩ := key_out s' ⟨hgt', hs'.2⟩ h2
    rw [hout, hout'] at h3
    exact hS₁ s s' ha ha' h3

end Window

/-- **The segment lemma.**  Two Morse knots that coincide outside the inner part of a window,
are graphs over one direction of the plane on the window, are near each other and far from the
rest, whose heights have derivatives of the same sign at every parameter of the window and
critical values in the window in the same order, and near a level that is far from the critical
levels outside: they are the two ends of a family of Morse knots with pairwise different
critical values, the segment between them. -/
theorem morseStep_of_eq_off_window {K₁ K₂ : Knot3} {A A' B' B : ℝ} (hA : A < A')
    (hA' : A' < B') (hB' : B' < B) (hB : B < A + 2 * Real.pi)
    (hM₁ : K₁.IsMorse) (hM₂ : K₂.IsMorse) (hS₁ : HasDistinctCriticalValues K₁)
    (heq : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A' B') → K₂ 0 s = K₁ 0 s)
    {ν₀ ν₁ : ℝ}
    (hg₁ : ∀ s ∈ Icc A B,
      0 < deriv (fun x => K₁ 0 x 0) s * ν₀ + deriv (fun x => K₁ 0 x 1) s * ν₁)
    (hg₂ : ∀ s ∈ Icc A B,
      0 < deriv (fun x => K₂ 0 x 0) s * ν₀ + deriv (fun x => K₂ 0 x 1) s * ν₁)
    {d : ℝ}
    (hsep : ∀ s ∈ Icc A' B', ∀ t, (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo A B) →
      d ≤ dist (K₁ 0 s) (K₁ 0 t))
    (hclose : ∀ s ∈ Icc A' B', dist (K₂ 0 s) (K₁ 0 s) < d)
    (hsign : ∀ s ∈ Icc A B,
      SignType.sign (deriv (K₂.height 0) s) = SignType.sign (deriv (K₁.height 0) s))
    {c₀ η : ℝ} (hJ₁ : ∀ s ∈ Icc A B, |K₁.height 0 s - c₀| < η)
    (hJ₂ : ∀ s ∈ Icc A B, |K₂.height 0 s - c₀| < η)
    (hJout : ∀ s, (∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc A B) → deriv (K₁.height 0) s = 0 →
      η ≤ |K₁.height 0 s - c₀|)
    (hord : ∀ x ∈ Icc A B, ∀ x' ∈ Icc A B, x < x' → deriv (K₁.height 0) x = 0 →
      deriv (K₁.height 0) x' = 0 →
      0 < (K₁.height 0 x - K₁.height 0 x') * (K₂.height 0 x - K₂.height 0 x')) :
    MorseStep K₁ K₂ := by
  have hl0 : ∀ u : ℝ, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hl1 : ∀ u : ℝ, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  refine MorseStep.of_curves
    (γ := fun u s => segmentCurve K₁ K₂ (Real.smoothTransition u) s) (a := 0) (b := 1) (δ := 1)
    zero_le_one one_pos (contDiff_segmentCurve_smoothTransition K₁ K₂)
    (fun u => periodic_segmentCurve K₁ K₂ _) (fun u _ s => ?_) (fun u _ s t h => ?_)
    (fun u _ s h => ?_) ∅ (fun u _ _ s s' h1 h2 h3 => ?_) (fun s => ?_) (fun s => ?_)
  · exact deriv_segmentCurve_ne_zero hA hB' heq hg₁ hg₂ (hl0 u) (hl1 u) s
  · exact segmentCurve_injective hA hA' hB' hB heq hg₁ hg₂ hsep hclose (hl0 u) (hl1 u) s t h
  · exact deriv_deriv_segmentCurve_ne_zero hA hA' hB' hM₁ hM₂ heq hsign (hl0 u) (hl1 u) s h
  · exact segmentCurve_distinct hA hB' hS₁ heq hsign hJ₁ hJ₂ hJout hord (hl0 u) (hl1 u) s s'
      h1 h2 h3
  · simp [segmentCurve, Real.smoothTransition.zero]
  · simp [segmentCurve, Real.smoothTransition.one]

end Invariance

end Kontsevich

end
