/-
The bigon between an axis and a graph in a window of coordinates.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerMeasures
import Canon.Lemmas.FloerAnalysis.BP.Proofs.BigonClass
import Canon.Lemmas.FloerAnalysis.HS.LensClasses
import Canon.Lemmas.FloerAnalysis.HS.SlideBandClasses
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.LocalCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift

/-!
# The lens in a window

Let the families of a pointed diagram be, in a positive window of coordinates, the axis and the
graph of a function that rises through zero, stays positive and falls back through zero.  The
part between the two is a region and an embedded bigon from the rising corner to the falling one,
of index one, and it is the only non-zero domain below its indicator.  So for a generic path its
discs are odd in number when it holds no basepoint.

## Main definitions

* `FloerAnalysis.Surgery.IsLensWindow`: the window.
* `FloerAnalysis.Surgery.lensSet`, `FloerAnalysis.Surgery.closedLensSet`: the lens.

## Main results

* `FloerAnalysis.Surgery.IsLensWindow.exists_class`: the class of the bigon.
* `FloerAnalysis.Surgery.IsLensWindow.holdsForGenericPath_odd`: its odd count.
-/

open Set Filter Topology Metric Function Complex HeegaardFloer Manifold3
open HeegaardFloer.ModelDisk FloerAnalysis.NICE SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The open lens under the graph of `h` over `(θ₁, θ₂)`. -/
def lensSet (θ₁ θ₂ : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo θ₁ θ₂ ∧ 0 < p.2 ∧ p.2 < h p.1}

/-- The closed lens. -/
def closedLensSet (θ₁ θ₂ : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc θ₁ θ₂ ∧ 0 ≤ p.2 ∧ p.2 ≤ h p.1}

/-- *A lens window*: in positive coordinates the lower circles are the axis and the upper ones
the graph of `h`, which rises at `θ₁`, falls at `θ₂` and is positive between. -/
structure IsLensWindow (D : PointedDiagram) (G : ℝ × ℝ → D.Surface) (lo hi ρ θ₁ θ₂ : ℝ)
    (h : ℝ → ℝ) (i j : Fin D.d) : Prop where
  loc : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p
  inj : InjOn G (Ioo lo hi ×ˢ Ioo (-ρ) ρ)
  pos : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, 0 < HS.bandArea G (G p) p
  lo_lt : lo < θ₁
  lt : θ₁ < θ₂
  lt_hi : θ₂ < hi
  smooth : ContDiff ℝ ∞ h
  zero_left : h θ₁ = 0
  zero_right : h θ₂ = 0
  rise : 0 < deriv h θ₁
  fall : deriv h θ₂ < 0
  sign : ∀ s ∈ Ioo θ₁ θ₂, 0 < h s
  small : ∀ s ∈ Icc θ₁ θ₂, h s < ρ
  lower : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, G p ∈ circleSet D.lower ↔ p.2 = 0
  upper : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, G p ∈ circleSet D.upper ↔ p.2 = h p.1
  axis : ∀ s ∈ Icc θ₁ θ₂, G (s, 0) ∈ range (D.lower i)
  graph : ∀ s ∈ Icc θ₁ θ₂, G (s, h s) ∈ range (D.upper j)

/-- **The lens as a disc**: the lower half of the circle goes to the axis, the upper to the
graph. -/
theorem exists_lensSet_disc {θ₁ θ₂ : ℝ} {h : ℝ → ℝ} (hlt : θ₁ < θ₂) (hh : Continuous h)
    (h₁ : h θ₁ = 0) (h₂ : h θ₂ = 0) (hpos : ∀ s ∈ Ioo θ₁ θ₂, 0 < h s) :
    ∃ E : ℂ → ℝ × ℝ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = lensSet θ₁ θ₂ h ∧ E '' closedBall 0 1 = closedLensSet θ₁ θ₂ h ∧
      E (-1) = (θ₁, 0) ∧ E 1 = (θ₂, 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (z.im ≤ 0 → (E z).2 = 0) ∧ (0 ≤ z.im → (E z).2 = h (E z).1) := by
  set m : ℝ := (θ₁ + θ₂) / 2 with hm
  set r : ℝ := (θ₂ - θ₁) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set X : ℂ → ℝ := fun z => m + r * z.re
  set φ : ℂ → ℝ := fun z => (1 + z.im / Real.sqrt (1 - z.re ^ 2)) / 2
  set E : ℂ → ℝ × ℝ := fun z => (X z, h (X z) * φ z) with hE
  have hX : ∀ {z : ℂ}, |z.re| ≤ 1 → X z ∈ Icc θ₁ θ₂ := fun {z} hz => by
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    constructor <;> simp only [X] <;> nlinarith
  have hXo : ∀ {z : ℂ}, |z.re| < 1 → X z ∈ Ioo θ₁ θ₂ := fun {z} hz => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hz
    constructor <;> simp only [X] <;> nlinarith
  have hball : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → z.re ^ 2 + z.im ^ 2 ≤ 1 := fun {z} hz => by
    have h := mem_closedBall_zero_iff.1 hz
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have hre : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → |z.re| ≤ 1 := fun {z} hz =>
    (abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  -- the height is between zero and one, and where the abscissa is an end the point is real
  have hend : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → ¬|z.re| < 1 →
      z.im = 0 ∧ h (X z) = 0 ∧ (z.re = 1 ∨ z.re = -1) := fun {z} hz hn => by
    have h1 : |z.re| = 1 := le_antisymm (hre hz) (not_lt.1 hn)
    have h2 : z.re ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
    have h3 : z.im = 0 := by nlinarith [hball hz]
    rcases (abs_eq zero_le_one).1 h1 with e | e
    · refine ⟨h3, ?_, Or.inl e⟩
      rw [show X z = θ₂ by simp only [X, e, hm, hr]; ring, h₂]
    · refine ⟨h3, ?_, Or.inr e⟩
      rw [show X z = θ₁ by simp only [X, e, hm, hr]; ring, h₁]
  have hsq : ∀ {z : ℂ}, |z.re| < 1 → 0 < Real.sqrt (1 - z.re ^ 2) := fun {z} hz =>
    Real.sqrt_pos.2 (by nlinarith [abs_lt.1 hz])
  have hφ : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → φ z ∈ Icc (0 : ℝ) 1 := fun {z} hz => by
    by_cases hlt : |z.re| < 1
    · have hs := hsq hlt
      have : |z.im| ≤ Real.sqrt (1 - z.re ^ 2) :=
        Real.abs_le_sqrt (by nlinarith [hball hz])
      obtain ⟨h1, h2⟩ := abs_le.1 this
      have h3 : -1 ≤ z.im / Real.sqrt (1 - z.re ^ 2) := by rw [le_div_iff₀ hs]; linarith
      have h4 : z.im / Real.sqrt (1 - z.re ^ 2) ≤ 1 := by rw [div_le_one hs]; linarith
      constructor <;> simp only [φ] <;> linarith
    · obtain ⟨h0, -, -⟩ := hend hz hlt
      simp [φ, h0]
      norm_num
  have hcX : Continuous X := by fun_prop
  have hcont : ContinuousOn E (closedBall 0 1) := by
    refine hcX.continuousOn.prodMk fun z hz => ?_
    by_cases hlt : |z.re| < 1
    · refine ((hh.comp hcX).continuousAt.mul ?_).continuousWithinAt
      exact ((continuousAt_const.add (Complex.continuous_im.continuousAt.div
        (Real.continuous_sqrt.comp
          (continuous_const.sub (Complex.continuous_re.pow 2))).continuousAt
        (hsq hlt).ne')).div_const 2)
    · obtain ⟨-, h0, -⟩ := hend hz hlt
      have hlim : Tendsto (fun w => |h (X w)|) (𝓝[closedBall 0 1] z) (𝓝 0) :=
        ((hh.comp hcX).abs.tendsto' z 0 (by simp [h0])).mono_left nhdsWithin_le_nhds
      rw [ContinuousWithinAt, h0, zero_mul]
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with w hw
      obtain ⟨h1, h2⟩ := hφ hw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      exact mul_le_of_le_one_right (abs_nonneg _) h2
  have hinj : InjOn E (closedBall 0 1) := by
    intro z hz w hw e
    have e1 : z.re = w.re := by
      have : r * z.re = r * w.re := by simpa [E, X] using congrArg Prod.fst e
      exact mul_left_cancel₀ hr0.ne' this
    refine Complex.ext e1 ?_
    by_cases hlt : |z.re| < 1
    · have hX0 : X w = X z := by simp [X, e1]
      have e2 : φ z = φ w := mul_left_cancel₀ (hpos _ (hXo hlt)).ne'
        (by simpa [E, hX0] using congrArg Prod.snd e)
      simp only [φ, ← e1] at e2
      have hs := (hsq hlt).ne'
      field_simp at e2
      linarith
    · rw [(hend hz hlt).1, (hend hw (e1 ▸ hlt)).1]
  -- the inverse on the interior abscissas
  have hinv : ∀ {p : ℝ × ℝ}, p.1 ∈ Ioo θ₁ θ₂ → 0 ≤ p.2 → p.2 ≤ h p.1 →
      ∃ z : ℂ, |z.re| < 1 ∧ E z = p ∧ z ∈ closedBall (0 : ℂ) 1 ∧
        (0 < p.2 → p.2 < h p.1 → z ∈ ball (0 : ℂ) 1) := by
    intro p hp h0 hh'
    set a := (p.1 - m) / r with ha
    have ha1 : |a| < 1 := by
      rw [abs_div, abs_of_pos hr0, div_lt_one hr0, abs_lt]
      constructor <;> linarith [hp.1, hp.2]
    set c := 2 * p.2 / h p.1 - 1 with hc
    have hpos' := hpos _ hp
    have hc1 : |c| ≤ 1 := by
      have : 2 * p.2 / h p.1 ≤ 2 := by rw [div_le_iff₀ hpos']; linarith
      have : 0 ≤ 2 * p.2 / h p.1 := by positivity
      rw [abs_le]; constructor <;> linarith
    have hsa : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith [abs_lt.1 ha1])
    set z : ℂ := ⟨a, c * Real.sqrt (1 - a ^ 2)⟩
    have hX1 : X z = p.1 := by simp only [X, z, ha]; field_simp; ring
    have hnorm : ‖z‖ ^ 2 = a ^ 2 + c ^ 2 * (1 - a ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 by nlinarith [abs_lt.1 ha1])
      simp only [z]
      linear_combination c ^ 2 * this
    refine ⟨z, ha1, Prod.ext hX1 ?_, ?_, fun h1 h2 => ?_⟩
    · simp only [E, φ, hX1]
      simp only [z, mul_div_assoc, div_self hsa.ne', mul_one, hc]
      field_simp
      ring
    · rw [mem_closedBall_zero_iff]
      have hc2 : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).2 hc1
      have ha2 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha1
      refine (sq_le_one_iff₀ (norm_nonneg z)).1 ?_
      rw [hnorm]
      nlinarith
    · have hc2 : |c| < 1 := by
        have : 2 * p.2 / h p.1 < 2 := by rw [div_lt_iff₀ hpos']; linarith
        have : 0 < 2 * p.2 / h p.1 := by positivity
        rw [abs_lt]; constructor <;> linarith
      rw [mem_ball_zero_iff]
      have hc2' : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).2 hc2
      have ha2 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha1
      refine (sq_lt_one_iff₀ (norm_nonneg z)).1 ?_
      rw [hnorm]
      nlinarith
  have hone : E 1 = (θ₂, 0) := by
    simp [E, X, show m + r = θ₂ by rw [hm, hr]; ring, h₂]
  have hneg : E (-1) = (θ₁, 0) := by
    simp [E, X, show m + -r = θ₁ by rw [hm, hr]; ring, h₁]
  refine ⟨E, hcont, hinj, ?_, ?_, hneg, hone, fun z hz => ?_⟩
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hz1 := mem_ball_zero_iff.1 hz
      have hlt : |z.re| < 1 := (abs_re_le_norm z).trans_lt hz1
      have hs := hsq hlt
      have him : |z.im| < Real.sqrt (1 - z.re ^ 2) := by
        rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
        have := Complex.sq_norm z
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg z]
      obtain ⟨h1, h2⟩ := abs_lt.1 him
      have h3 : -1 < z.im / Real.sqrt (1 - z.re ^ 2) := by rw [lt_div_iff₀ hs]; linarith
      have h4 : z.im / Real.sqrt (1 - z.re ^ 2) < 1 := by rw [div_lt_one hs]; linarith
      have hp := hpos _ (hXo hlt)
      exact ⟨hXo hlt, mul_pos hp (by simp only [φ]; linarith),
        mul_lt_of_lt_one_right hp (by simp only [φ]; linarith)⟩
    · obtain ⟨z, -, e, -, hz⟩ := hinv hp.1 hp.2.1.le hp.2.2.le
      exact ⟨z, hz hp.2.1 hp.2.2, e⟩
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := hφ hz
      have hh0 : 0 ≤ h (X z) := by
        by_cases hlt : |z.re| < 1
        · exact (hpos _ (hXo hlt)).le
        · exact (hend hz hlt).2.1.ge
      exact ⟨hX (hre hz), mul_nonneg hh0 h1, mul_le_of_le_one_right hh0 h2⟩
    · by_cases hi : p.1 ∈ Ioo θ₁ θ₂
      · obtain ⟨z, -, e, hz, -⟩ := hinv hi hp.2.1 hp.2.2
        exact ⟨z, hz, e⟩
      · rcases hp.1.1.eq_or_lt with e | e
        · refine ⟨-1, by simp, ?_⟩
          rw [hneg]
          exact Prod.ext e (by linarith [hp.2.1, hp.2.2, (congrArg h e).symm.trans h₁])
        · have e' : p.1 = θ₂ := le_antisymm hp.1.2 (not_lt.1 fun h => hi ⟨e, h⟩)
          refine ⟨1, by simp, ?_⟩
          rw [hone]
          exact Prod.ext e'.symm (by linarith [hp.2.1, hp.2.2, (congrArg h e').trans h₂])
  · have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.1 hz
      have := Complex.sq_norm z
      rw [Complex.normSq_apply, h] at this
      nlinarith
    have hs : Real.sqrt (1 - z.re ^ 2) = |z.im| := by
      rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases eq_or_ne z.im 0 with h0 | h0
    · have h1 : ¬|z.re| < 1 := fun h => by nlinarith [abs_lt.1 h]
      have := (hend (sphere_subset_closedBall hz) h1).2.1
      simp [E, this]
    · refine ⟨fun hle => ?_, fun hge => ?_⟩ <;> simp only [E, φ, hs]
      · rw [abs_of_nonpos hle, div_neg, div_self h0]; ring
      · rw [abs_of_nonneg hge, div_self h0]; ring

namespace IsLensWindow

variable {D : PointedDiagram} {G : ℝ × ℝ → D.Surface} {lo hi ρ θ₁ θ₂ : ℝ} {h : ℝ → ℝ}
  {i j : Fin D.d} (L : IsLensWindow D G lo hi ρ θ₁ θ₂ h i j)

include L

/-- The closed lens lies in the window. -/
theorem closed_subset : closedLensSet θ₁ θ₂ h ⊆ Ioo lo hi ×ˢ Ioo (-ρ) ρ := fun p hp =>
  ⟨⟨L.lo_lt.trans_le hp.1.1, hp.1.2.trans_lt L.lt_hi⟩,
    by linarith [hp.2.1, L.small θ₁ (left_mem_Icc.2 L.lt.le), L.zero_left],
    hp.2.2.trans_lt (L.small _ hp.1)⟩

/-- The coordinates are continuous in the window. -/
theorem continuousOn : ContinuousOn G (Ioo lo hi ×ˢ Ioo (-ρ) ρ) := fun p hp =>
  ((L.loc p hp).contMDiffAt.continuousAt).continuousWithinAt

/-- Images of open sets of the window are open. -/
theorem isOpen_image {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUW : U ⊆ Ioo lo hi ×ˢ Ioo (-ρ) ρ) :
    IsOpen (G '' U) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt hU fun p hp => L.loc p (hUW hp)

/-- The lens is open. -/
theorem isOpen_lensSet : IsOpen (lensSet θ₁ θ₂ h) :=
  (isOpen_Ioo.preimage continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (L.smooth.continuous.comp continuous_fst)))

omit L in
/-- The lens lies in the closed lens. -/
theorem lensSet_subset : lensSet θ₁ θ₂ h ⊆ closedLensSet θ₁ θ₂ h := fun _ hp =>
  ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le⟩

/-- The closed lens is compact. -/
theorem isCompact_closed : IsCompact (closedLensSet θ₁ θ₂ h) := by
  obtain ⟨E, hEc, -, -, hcl, -⟩ :=
    exists_lensSet_disc L.lt L.smooth.continuous L.zero_left L.zero_right L.sign
  exact hcl ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hEc

/-- A point of the closed lens is in the lens or on a circle. -/
theorem mem_lens_or_circle {p : ℝ × ℝ} (hp : p ∈ closedLensSet θ₁ θ₂ h) :
    p ∈ lensSet θ₁ θ₂ h ∨ G p ∈ circleSet D.lower ∪ circleSet D.upper := by
  have hW := L.closed_subset hp
  rcases hp.2.1.eq_or_lt with e | e
  · exact Or.inr (Or.inl ((L.lower p hW).2 e.symm))
  rcases hp.2.2.eq_or_lt with e' | e'
  · exact Or.inr (Or.inr ((L.upper p hW).2 e'))
  refine Or.inl ⟨⟨hp.1.1.lt_of_ne fun e'' => ?_, hp.1.2.lt_of_ne fun e'' => ?_⟩, e, e'⟩
  · rw [← e'', L.zero_left] at e'; linarith
  · rw [e'', L.zero_right] at e'; linarith

/-- **The lens is a region of Euler characteristic one.** -/
theorem mem_regions : G '' lensSet θ₁ θ₂ h ∈ regions (range ∘ D.lower) (range ∘ D.upper) ∧
    AlgebraicTopology.eulerCharacteristic ↥(G '' lensSet θ₁ θ₂ h) = 1 := by
  obtain ⟨hconn, hχ⟩ := HS.euler_between (f := fun _ => (0 : ℝ)) continuous_const
    L.smooth.continuous L.lt L.sign
  obtain ⟨hreg, hχ'⟩ := HS.mem_regions_image (a := range ∘ D.lower) (b := range ∘ D.upper)
    L.continuousOn L.inj (fun U hU hUW => L.isOpen_image hU hUW) L.isOpen_lensSet
    ⟨((θ₁ + θ₂) / 2, h ((θ₁ + θ₂) / 2) / 2), ⟨by simp only; linarith [L.lt],
      by simp only; linarith [L.lt]⟩,
      half_pos (L.sign _ ⟨by linarith [L.lt], by linarith [L.lt]⟩),
      half_lt_self (L.sign _ ⟨by linarith [L.lt], by linarith [L.lt]⟩)⟩
    hconn L.isCompact_closed lensSet_subset L.closed_subset
    (fun p hp => by
      have hW := L.closed_subset (lensSet_subset hp)
      rintro (hm | hm)
      · exact hp.2.1.ne' ((L.lower p hW).1 hm)
      · exact hp.2.2.ne ((L.upper p hW).1 hm))
    fun p hp hpn hoff => hoff ((L.mem_lens_or_circle hp).resolve_left hpn)
  exact ⟨hreg, hχ'.trans hχ⟩

/-- The indicator of the lens is constant near every point off the circles. -/
theorem eventually_indicator :
    ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x,
      ((G '' lensSet θ₁ θ₂ h).indicator 1 y : ℤ) = (G '' lensSet θ₁ θ₂ h).indicator 1 x := by
  intro x hx
  by_cases hxl : x ∈ G '' lensSet θ₁ θ₂ h
  · filter_upwards [(L.isOpen_image L.isOpen_lensSet
      (lensSet_subset.trans L.closed_subset)).mem_nhds hxl] with y hy
    rw [indicator_of_mem hy, indicator_of_mem hxl, Pi.one_apply, Pi.one_apply]
  · have hxK : x ∉ G '' closedLensSet θ₁ θ₂ h := by
      rintro ⟨p, hp, rfl⟩
      exact hx ((L.mem_lens_or_circle hp).resolve_left fun h => hxl ⟨p, h, rfl⟩)
    filter_upwards [(L.isCompact_closed.image_of_continuousOn
      (L.continuousOn.mono L.closed_subset)).isClosed.isOpen_compl.mem_nhds hxK] with y hy
    rw [indicator_of_notMem fun hm => hy (image_mono lensSet_subset hm),
      indicator_of_notMem hxl]

/-- A crossing in the closed lens is one of its corners. -/
theorem eq_corner {p : ℝ × ℝ} (hp : p ∈ closedLensSet θ₁ θ₂ h)
    (hA : G p ∈ circleSet D.lower) (hB : G p ∈ circleSet D.upper) :
    p = (θ₁, 0) ∨ p = (θ₂, 0) := by
  have h0 := (L.lower p (L.closed_subset hp)).1 hA
  have hh : h p.1 = 0 := ((L.upper p (L.closed_subset hp)).1 hB).symm.trans h0
  rcases hp.1.1.eq_or_lt with e | e
  · exact Or.inl (Prod.ext e.symm h0)
  rcases hp.1.2.eq_or_lt with e' | e'
  · exact Or.inr (Prod.ext e' h0)
  · exact absurd hh (L.sign _ ⟨e, e'⟩).ne'

/-- The corners are in the closed lens and are crossings. -/
theorem corner_mem {θ : ℝ} (hθ : θ = θ₁ ∨ θ = θ₂) :
    (θ, (0 : ℝ)) ∈ closedLensSet θ₁ θ₂ h ∧ h θ = 0 ∧
      G (θ, 0) ∈ range (D.lower i) ∩ range (D.upper j) := by
  have hI : θ ∈ Icc θ₁ θ₂ := by rcases hθ with rfl | rfl <;> simp [L.lt.le]
  have h0 : h θ = 0 := by rcases hθ with rfl | rfl <;> [exact L.zero_left; exact L.zero_right]
  refine ⟨⟨hI, le_rfl, h0.ge⟩, h0, L.axis θ hI, ?_⟩
  have := L.graph θ hI
  rwa [h0] at this

/-- **The quarters at the corners**: the first at the rise, the fourth at the fall. -/
theorem isCornerQuarter {θ : ℝ} {q : ZMod 4} (hθ : θ = θ₁ ∧ q = 0 ∨ θ = θ₂ ∧ q = 3) :
    HS.IsCornerQuarter (circleSet D.lower) (circleSet D.upper) (G '' lensSet θ₁ θ₂ h)
      (G (θ, 0)) q := by
  have hθ' : θ = θ₁ ∨ θ = θ₂ := hθ.imp And.left And.left
  obtain ⟨hmem, hh0, -⟩ := L.corner_mem hθ'
  have hW0 := L.closed_subset hmem
  set P : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap with hP
  set z : ℂ := (θ : ℂ) with hz
  have hPz : P z = (θ, 0) := by simp [hP, hz]
  set O : Set ℂ := P ⁻¹' (Ioo lo hi ×ˢ Ioo (-ρ) ρ)
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (G ∘ P) O := fun w hw =>
    ((L.loc _ hw).contMDiffAt.comp w P.contMDiff.contMDiffAt).contMDiffWithinAt
  have hu : ContDiff ℝ ∞ fun w : ℂ => -w.im := Complex.imCLM.contDiff.neg
  have hv : ContDiff ℝ ∞ fun w : ℂ => h w.re - w.im :=
    (L.smooth.comp Complex.reCLM.contDiff).sub Complex.imCLM.contDiff
  have du : HasFDerivAt (fun w : ℂ => -w.im) (-Complex.imCLM) z :=
    (Complex.imCLM.hasFDerivAt (x := z)).neg
  have dv : HasFDerivAt (fun w : ℂ => h w.re - w.im)
      (deriv h θ • Complex.reCLM - Complex.imCLM) z := by
    have := ((L.smooth.differentiable (by simp)) θ).hasDerivAt
    exact HasFDerivAt.sub (this.comp_hasFDerivAt_of_eq z
      (Complex.reCLM.hasFDerivAt (x := z)) (by simp [hz])) Complex.imCLM.hasFDerivAt
  set e : ℝ := if θ = θ₁ then 1 else -1 with he
  have he' : e = 1 ∨ e = -1 := by rw [he]; split_ifs <;> simp
  have hne : θ₂ ≠ θ₁ := L.lt.ne'
  have hq : q = if e = 1 then 0 else 3 := by
    rcases hθ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [he]
    · norm_num [he, hne]
  have hslope : 0 < e * deriv h θ := by
    rcases hθ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simpa [he] using L.rise
    · simp [he, hne]; exact L.fall
  have hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G ∘ P) z : ℂ →L[ℝ] ℂ).det := by
    have hzO : z ∈ O := show P z ∈ _ from hPz ▸ hW0
    obtain ⟨m, hm, hme⟩ := HS.exists_pos_det_chartAt_comp
      ((hψ.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).preimage P.continuous |>.mem_nhds
        hzO)).mdifferentiableAt (by simp)) (mem_chart_source ℂ ((G ∘ P) z))
    have hc : DifferentiableAt ℝ (fun p => chartAt ℂ (G (θ, 0)) (G p)) (θ, 0) :=
      ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
        (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ _)).comp (θ, (0 : ℝ))
        ((L.loc _ hW0).contMDiffAt.of_le (by simp))).contDiffAt.differentiableAt one_ne_zero
    have hc' := (hPz.symm ▸ hc.hasFDerivAt :
      HasFDerivAt (fun p => chartAt ℂ (G (θ, 0)) (G p)) _ (P z)).comp z P.hasFDerivAt
    have harea : (fderiv ℝ (chartAt ℂ ((G ∘ P) z) ∘ (G ∘ P)) z).det =
        HS.bandArea G (G (θ, 0)) (θ, 0) := by
      rw [show (chartAt ℂ ((G ∘ P) z) ∘ (G ∘ P)) = (fun p => chartAt ℂ (G (θ, 0)) (G p)) ∘ P by
        ext w; simp [hPz], hc'.fderiv, ModelDisk.clm_det, HS.bandArea, hPz]
      simp [hP, ModelDisk.clmHol, ModelDisk.clmAnti, signedArea, normSq_apply]
      ring
    rw [harea] at hme
    exact pos_of_mul_pos_right (hme ▸ L.pos _ hW0) hm.le
  convert HS.exists_lensCorner ((isOpen_Ioo.prod isOpen_Ioo).preimage P.continuous) hψ
    (L.inj.comp (Complex.equivRealProdCLM.injective.injOn) fun w hw => hw)
    (z₀ := z) (show P z ∈ _ from hPz ▸ hW0) hu hv (by simp [hz]) (by simp [hz, hh0]) he' hq ?_ ?_
    using 1
  · simp [hPz]
  · rw [du.fderiv, dv.fderiv]
    simp only [_root_.neg_apply, _root_.sub_apply,
      _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, one_re, one_im,
      I_re, I_im, smul_eq_mul]
    nlinarith [mul_pos hdet hslope]
  · -- a point of the window near the corner
    have hIn : ∀ᶠ s in 𝓝 θ, s ∈ Ioo θ₁ θ₂ ∨ h s ≤ 0 := by
      have hsm : DifferentiableAt ℝ h θ := (L.smooth.differentiable (by simp)) θ
      have hd := hsm.hasDerivAt
      rcases hθ with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · filter_upwards [eventually_lt_nhds L.lt,
          (hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_gt_nhds L.rise) |>
            eventually_nhdsWithin_iff.1] with s h2 hs
        rcases lt_or_ge θ s with hlt | hle
        · exact Or.inl ⟨hlt, h2⟩
        · rcases hle.eq_or_lt with e' | e'
          · exact Or.inr (by rw [e', hh0])
          · have := hs e'.ne
            rw [slope_def_field, hh0, sub_zero] at this
            exact Or.inr (not_lt.1 fun hc => this.not_ge
              (div_nonpos_of_nonneg_of_nonpos hc.le (by linarith)))
      · filter_upwards [eventually_gt_nhds L.lt,
          (hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_lt_nhds L.fall) |>
            eventually_nhdsWithin_iff.1] with s h2 hs
        rcases lt_or_ge s θ with hlt | hle
        · exact Or.inl ⟨h2, hlt⟩
        · rcases hle.eq_or_lt with e' | e'
          · exact Or.inr (by rw [← e', hh0])
          · have := hs e'.ne'
            rw [slope_def_field, hh0, sub_zero] at this
            exact Or.inr (not_lt.1 fun hc => this.not_ge (div_nonneg hc.le (by linarith)))
    have hzO : z ∈ O := show P z ∈ _ from hPz ▸ hW0
    filter_upwards [((isOpen_Ioo.prod isOpen_Ioo).preimage P.continuous).mem_nhds hzO,
      (Complex.continuous_re.tendsto' z θ (by simp [hz])).eventually hIn] with w hw hs
    simp only [comp_apply, L.lower _ hw, L.upper _ hw]
    refine ⟨by simp [hP], by simp [hP, sub_eq_zero, eq_comm], ?_⟩
    rw [L.inj.mem_image_iff (lensSet_subset.trans L.closed_subset) hw]
    simp only [lensSet, mem_ofPred_eq, hP, ContinuousLinearEquiv.coe_coe,
      Complex.equivRealProdCLM_apply, neg_lt_zero, sub_pos]
    exact ⟨fun h => h.2, fun h => ⟨hs.resolve_right fun h' => by linarith, h⟩⟩

/-- The alternating sums and point measures of the lens at its corners. -/
theorem measures_corner {θ : ℝ} (hθ : θ = θ₁ ∨ θ = θ₂) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) ((G '' lensSet θ₁ θ₂ h).indicator 1)
        (G (θ, 0)) = 1 / 4 ∧
      ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 (G (θ, 0)) Ψ ∧
        (∀ x ∈ Ψ.source, (x ∈ circleSet D.lower ↔ (Ψ x).im = 0) ∧
          (x ∈ circleSet D.upper ↔ (Ψ x).re = 0)) ∧
        CornerChart.alternatingSum ((G '' lensSet θ₁ θ₂ h).indicator 1) (CornerChart.onUniv Ψ) =
          if θ = θ₁ then 1 else -1 := by
  classical
  set f : D.Surface → ℤ := (G '' lensSet θ₁ θ₂ h).indicator 1
  set q : ZMod 4 := if θ = θ₁ then 0 else 3 with hq
  obtain ⟨Ψ, hΨ, hax, hk⟩ := L.isCornerQuarter (θ := θ) (q := q) (by
    rcases hθ with rfl | rfl
    · exact Or.inl ⟨rfl, if_pos rfl⟩
    · exact Or.inr ⟨rfl, if_neg L.lt.ne'⟩)
  have hval : ∀ k, f (quadrantPoint (CornerChart.onUniv Ψ) k) = if k = q then 1 else 0 :=
    fun k => by
    simp only [f, indicator_apply, hk, Pi.one_apply]
  refine ⟨?_, Ψ, hΨ, hax, ?_⟩
  · rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper)
      (BP.eq_on_regions L.eventually_indicator)
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
    change (∑ j, (f (quadrantPoint (CornerChart.onUniv Ψ) j) : ℚ)) / 4 = 1 / 4
    simp [hval]
  · simp only [CornerChart.alternatingSum, hval, hq]
    split_ifs <;> simp_all (config := { decide := true })

/-- Off the closed lens its point measures vanish. -/
theorem pointMeasureAt_eq_zero {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) (hpn : p ∉ G '' closedLensSet θ₁ θ₂ h) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) ((G '' lensSet θ₁ θ₂ h).indicator 1) p =
      0 := by
  refine BP.pointMeasureAt_eq_zero D L.eventually_indicator hp ?_
  filter_upwards [(L.isCompact_closed.image_of_continuousOn
    (L.continuousOn.mono L.closed_subset)).isClosed.isOpen_compl.mem_nhds hpn] with y hy
  exact indicator_of_notMem (fun hm => hy (image_mono lensSet_subset hm)) _

/-- The point measures at all crossings: a quarter at the corners, zero elsewhere. -/
theorem pointMeasureAt_cases {p : D.Surface} (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) :
    (pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) ((G '' lensSet θ₁ θ₂ h).indicator 1) p =
        1 / 4 ∧ (p = G (θ₁, 0) ∨ p = G (θ₂, 0))) ∨
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) ((G '' lensSet θ₁ θ₂ h).indicator 1) p =
        0 ∧ p ∉ G '' closedLensSet θ₁ θ₂ h := by
  by_cases hpc : p ∈ G '' closedLensSet θ₁ θ₂ h
  · obtain ⟨r, hr, rfl⟩ := hpc
    rcases L.eq_corner hr hp.1 hp.2 with e | e <;> subst e
    exacts [Or.inl ⟨(L.measures_corner (Or.inl rfl)).1, Or.inl rfl⟩,
      Or.inl ⟨(L.measures_corner (Or.inr rfl)).1, Or.inr rfl⟩]
  · exact Or.inr ⟨L.pointMeasureAt_eq_zero hp hpc, hpc⟩

/-- The two corners differ. -/
theorem corner_ne : G (θ₁, 0) ≠ G (θ₂, 0) := fun e =>
  L.lt.ne (congrArg Prod.fst (L.inj (L.closed_subset (L.corner_mem (Or.inl rfl)).1)
    (L.closed_subset (L.corner_mem (Or.inr rfl)).1) e))

/-- **The Euler measure of the lens** is one half. -/
theorem eulerMeasure_eq :
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) ((G '' lensSet θ₁ θ₂ h).indicator 1) =
      1 / 2 := by
  classical
  have hcr : ∀ θ, θ = θ₁ ∨ θ = θ₂ → G (θ, 0) ∈ circleSet D.lower ∩ circleSet D.upper := fun θ hθ =>
    ⟨mem_iUnion.2 ⟨i, (L.corner_mem hθ).2.2.1⟩, mem_iUnion.2 ⟨j, (L.corner_mem hθ).2.2.2⟩⟩
  have hfin := FloerAnalysis.finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses
  rw [HS.eulerMeasure_eq_sub_sum (R := fun _ : Unit => G '' lensSet θ₁ θ₂ h)
    (fun _ => L.mem_regions.1) (fun _ _ _ => rfl) (v := fun _ => 1)
    (fun _ x hx => indicator_of_mem hx _) (fun x _ hx => ⟨(), mem_of_indicator_ne_zero hx⟩)
    (X := hfin.toFinset) fun p => by rw [Set.Finite.mem_toFinset, BP.isCrossing_iff]; rfl]
  rw [← Finset.sum_subset (s₁ := {G (θ₁, 0), G (θ₂, 0)})
    (fun p hp => by
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hcr _ (Or.inl rfl)
      · exact Finset.mem_singleton.1 hp ▸ hcr _ (Or.inr rfl))
    fun p hp hpn => by
      rcases L.pointMeasureAt_cases (hfin.mem_toFinset.1 hp) with ⟨-, e | e⟩ | ⟨h0, -⟩
      · exact absurd (Finset.mem_insert.2 (Or.inl e)) hpn
      · exact absurd (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 e))) hpn
      · exact h0,
    Finset.sum_pair L.corner_ne, (L.measures_corner (Or.inl rfl)).1,
    (L.measures_corner (Or.inr rfl)).1]
  simp [L.mem_regions.2]
  norm_num

/-- The further points of a generator through one corner miss the closed lens. -/
theorem notMem_of_points {x : D.Generator} {R : Multiset D.Surface} {θ : ℝ}
    (hθ : θ = θ₁ ∨ θ = θ₂) (hx : points x.1 = G (θ, 0) ::ₘ R) :
    ∀ r ∈ R, r ∈ circleSet D.lower ∩ circleSet D.upper ∧ r ∉ G '' closedLensSet θ₁ θ₂ h := by
  classical
  intro r hr
  obtain ⟨k, hk⟩ := BP.mem_iUnion_of_mem_points x.2.1
    (by rw [hx]; exact Multiset.mem_cons_of_mem hr)
  obtain ⟨k', hk'⟩ := BP.mem_iUnion_of_mem_points x.2.2
    (by rw [hx]; exact Multiset.mem_cons_of_mem hr)
  refine ⟨⟨mem_iUnion.2 ⟨k, hk⟩, mem_iUnion.2 ⟨k', hk'⟩⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  have hri : G p ∈ range (D.lower i) := by
    rcases L.eq_corner hp (mem_iUnion.2 ⟨k, hk⟩) (mem_iUnion.2 ⟨k', hk'⟩) with rfl | rfl
    exacts [(L.corner_mem (Or.inl rfl)).2.2.1, (L.corner_mem (Or.inr rfl)).2.2.1]
  obtain ⟨f, hf, hfx⟩ := x.2.1
  have hone : (points x.1).countP (· ∈ range (D.lower i)) = 1 := by
    rw [← hfx, points_mk, ← Fin.univ_val_map, Multiset.countP_map]
    show (Finset.univ.filter fun l => f l ∈ range (D.lower i)).card = 1
    rw [show (Finset.univ.filter fun l => f l ∈ range (D.lower i)) = {i} by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hl => by_contra fun hne => disjoint_left.1 (D.lower_disjoint hne) (hf l) hl,
        fun e => e ▸ hf l⟩]
    rfl
  rw [hx, Multiset.countP_cons, if_pos (L.corner_mem hθ).2.2.1] at hone
  have : 0 < R.countP (· ∈ range (D.lower i)) := Multiset.countP_pos.2 ⟨_, hr, hri⟩
  omega

/-- **The class of the bigon**: from the rising corner to the falling one, of index one. -/
theorem exists_class {x y : D.Generator} {R : Multiset D.Surface}
    (hx : points x.1 = G (θ₁, 0) ::ₘ R) (hy : points y.1 = G (θ₂, 0) ::ₘ R) :
    (∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ ((G '' lensSet θ₁ θ₂ h).indicator
          1) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) ∧
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1
        ((G '' lensSet θ₁ θ₂ h).indicator 1) := by
  classical
  set f : D.Surface → ℤ := (G '' lensSet θ₁ θ₂ h).indicator 1
  obtain ⟨E, hEc, hEi, hop, hcl, hE₁, hE₂, hsph⟩ :=
    exists_lensSet_disc L.lt L.smooth.continuous L.zero_left L.zero_right L.sign
  have hEK : MapsTo E (closedBall 0 1) (closedLensSet θ₁ θ₂ h) := fun z hz =>
    hcl ▸ mem_image_of_mem E hz
  have hEW : MapsTo E (closedBall 0 1) (Ioo lo hi ×ˢ Ioo (-ρ) ρ) := fun z hz =>
    L.closed_subset (hEK hz)
  have hc : ContinuousOn (G ∘ E) (closedBall 0 1) := L.continuousOn.comp hEc hEW
  have hi' : InjOn (G ∘ E) (closedBall 0 1) := L.inj.comp hEi hEW
  have himg : (G ∘ E) '' closedBall 0 1 = G '' closedLensSet θ₁ θ₂ h := by rw [image_comp, hcl]
  have hcp : ∀ t : ℝ, (circlePoint t).re = Real.cos t ∧ (circlePoint t).im = Real.sin t := fun t =>
    ⟨Complex.exp_ofReal_mul_I_re t, Complex.exp_ofReal_mul_I_im t⟩
  have hmemS : ∀ t, circlePoint t ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (norm_circlePoint t)
  have hπ := Real.pi_pos
  have harcL : ∀ ζ ∈ arc π (2 * π), ζ ∈ sphere (0 : ℂ) 1 ∧ ζ.im ≤ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hmemS t, (hcp t).2 ▸ ?_⟩
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
  have harcU : ∀ ζ ∈ arc (2 * π) (π + 2 * π), ζ ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ ζ.im := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hmemS t, (hcp t).2 ▸ ?_⟩
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hlower : ∀ {ζ : ℂ}, ζ ∈ sphere (0 : ℂ) 1 → ζ.im ≤ 0 → ζ ∈ arc π (2 * π) :=
    fun {ζ} hζ him => by
    rcases eq_or_ne ζ 1 with rfl | hne
    · exact ⟨2 * π, ⟨by linarith, le_rfl⟩, Complex.ext (by simp [(hcp _).1]) (by simp [(hcp _).2])⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := exists_circlePoint_eq π (mem_sphere_zero_iff_norm.1 hζ)
    refine ⟨t, ⟨ht0, not_lt.1 fun hlt => him.not_gt ?_⟩, rfl⟩
    rw [(hcp t).2, ← Real.sin_sub_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hupper : ∀ {ζ : ℂ}, ζ ∈ sphere (0 : ℂ) 1 → 0 ≤ ζ.im → ζ ∈ arc (2 * π) (π + 2 * π) :=
    fun {ζ} hζ him => by
    rcases eq_or_ne ζ (-1) with rfl | hne
    · refine ⟨π + 2 * π, ⟨by linarith, le_rfl⟩, Complex.ext ?_ ?_⟩
      · simp [(hcp _).1, Real.cos_add_two_pi]
      · simp [(hcp _).2, Real.sin_add_two_pi]
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := exists_circlePoint_eq (2 * π) (mem_sphere_zero_iff_norm.1 hζ)
    refine ⟨t, ⟨ht0, not_lt.1 fun hlt => him.not_gt ?_⟩, rfl⟩
    rw [(hcp t).2, ← Real.sin_sub_two_pi, ← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have he₁ : circlePoint π = -1 :=
    Complex.ext (by simp [(hcp _).1]) (by simp [(hcp _).2])
  have he₂ : circlePoint (2 * π) = 1 :=
    Complex.ext (by simp [(hcp _).1]) (by simp [(hcp _).2])
  have hend : ∀ {ξ : ℂ}, ξ ∈ closedBall (0 : ℂ) 1 → (E ξ).2 = 0 →
      ξ ∈ sphere (0 : ℂ) 1 ∧ (0 < ξ.im → False) := fun {ξ} hξ h0 => by
    have hS : ξ ∈ sphere (0 : ℂ) 1 := (mem_closedBall.1 hξ).lt_or_eq.elim
      (fun hlt => absurd (hop ▸ mem_image_of_mem E (show ξ ∈ ball (0 : ℂ) 1 from hlt) :
        E ξ ∈ lensSet θ₁ θ₂ h).2.1 (by rw [h0]; exact lt_irrefl _)) id
    refine ⟨hS, fun hpos => ?_⟩
    have hh : h (E ξ).1 = 0 := ((hsph ξ hS).2 hpos.le).symm.trans h0
    rcases L.eq_corner (hEK hξ) ((L.lower _ (hEW hξ)).2 h0)
        ((L.upper _ (hEW hξ)).2 (h0.trans hh.symm)) with e | e
    · obtain rfl := hEi hξ (by simp) (e.trans hE₁.symm); simp at hpos
    · obtain rfl := hEi hξ (by simp) (e.trans hE₂.symm); simp at hpos
  have htop : ∀ {ξ : ℂ}, ξ ∈ closedBall (0 : ℂ) 1 → (E ξ).2 = h (E ξ).1 →
      ξ ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ ξ.im := fun {ξ} hξ he => by
    have hS : ξ ∈ sphere (0 : ℂ) 1 := (mem_closedBall.1 hξ).lt_or_eq.elim
      (fun hlt => absurd (hop ▸ mem_image_of_mem E (show ξ ∈ ball (0 : ℂ) 1 from hlt) :
        E ξ ∈ lensSet θ₁ θ₂ h).2.2 (by rw [← he]; exact lt_irrefl _)) id
    refine ⟨hS, not_lt.1 fun hneg => ?_⟩
    have h0 := (hsph ξ hS).1 hneg.le
    rcases L.eq_corner (hEK hξ) ((L.lower _ (hEW hξ)).2 h0)
        ((L.upper _ (hEW hξ)).2 he) with e | e
    · obtain rfl := hEi hξ (by simp) (e.trans hE₁.symm); simp at hneg
    · obtain rfl := hEi hξ (by simp) (e.trans hE₂.symm); simp at hneg
  have hclass := BP.exists_class_of_embedded_bigon D hc hi' (x := x) (y := y)
    (t₀ := π) (t₁ := 2 * π) (R := R) (by linarith) (by linarith)
    (fun r hr => himg ▸ (L.notMem_of_points (Or.inl rfl) hx r hr).2)
    (by rw [hx, comp_apply, he₁, hE₁]) (by rw [hy, comp_apply, he₂, hE₂])
    (i := i) (j := j)
    (fun ζ hζ => by
      obtain ⟨hS, him⟩ := harcL ζ hζ
      have hk := hEK (sphere_subset_closedBall hS)
      rw [comp_apply, ← Prod.mk.eta (p := E ζ), (hsph ζ hS).1 him]
      exact L.axis _ hk.1)
    (fun ζ hζ => by
      obtain ⟨hS, him⟩ := harcU ζ hζ
      have hk := hEK (sphere_subset_closedBall hS)
      rw [comp_apply, ← Prod.mk.eta (p := E ζ), (hsph ζ hS).2 him]
      exact L.graph _ hk.1)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ hlow => by
      obtain ⟨hS, him⟩ := hend hξ ((L.lower _ (hEW hξ)).1 (mem_iUnion.2 ⟨i, hlow⟩))
      exact hlower hS (not_lt.1 him))
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ hup => by
      obtain ⟨hS, him⟩ := htop hξ ((L.upper _ (hEW hξ)).1 (mem_iUnion.2 ⟨j, hup⟩))
      exact hupper hS him)
    (f := f) (fun r _ hr => indicator_of_mem (by rwa [image_comp, hop] at hr) _)
    (fun r _ hr => indicator_of_notMem (fun hm => hr (himg ▸ image_mono lensSet_subset hm)) _)
  have hcr : ∀ θ, θ = θ₁ ∨ θ = θ₂ → G (θ, 0) ∈ circleSet D.lower ∩ circleSet D.upper := fun θ hθ =>
    ⟨mem_iUnion.2 ⟨i, (L.corner_mem hθ).2.2.1⟩, mem_iUnion.2 ⟨j, (L.corner_mem hθ).2.2.2⟩⟩
  have hxR := L.notMem_of_points (Or.inl rfl) hx
  obtain ⟨ψ, hψ⟩ : ∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f := by
    refine hclass.resolve_right ?_
    rintro ⟨ψ, hψ⟩
    obtain ⟨Ψ', hΨ', hax', halt'⟩ := hψ.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses _ (hcr θ₁ (Or.inl rfl))
    obtain ⟨-, Ψ, hΨ, hax, halt⟩ := L.measures_corner (θ := θ₁) (Or.inl rfl)
    rw [CornerChart.alternatingSum_eq_of_isStraightening (BP.eq_on_regions L.eventually_indicator)
      one_ne_zero one_ne_zero hΨ' hΨ hax' hax, halt, if_pos rfl, hx, hy, Multiset.count_cons_self,
      Multiset.count_cons_of_ne L.corner_ne, Multiset.count_eq_zero_of_notMem
        fun hm => (hxR _ hm).2 (mem_image_of_mem G (L.corner_mem (Or.inl rfl)).1)] at halt'
    simp at halt'
  have hsum : (R.map (pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f)).sum = 0 := by
    rw [Multiset.map_congr rfl fun r hr => L.pointMeasureAt_eq_zero (hxR r hr).1 (hxR r hr).2]
    simp
  have hclosure : closure {q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) | f q = 1} =
      G '' closedLensSet θ₁ θ₂ h := by
    have hoff : {q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) | f q = 1} =
        G '' lensSet θ₁ θ₂ h := by
      ext q
      refine ⟨fun hq => mem_of_indicator_ne_zero (f := (1 : D.Surface → ℤ))
        (fun h0 => one_ne_zero (hq.2.symm.trans h0)), fun hq => ?_⟩
      obtain ⟨R', -, hR'⟩ := L.mem_regions.1
      exact ⟨connectedComponentIn_subset _ _ (hR' ▸ hq), indicator_of_mem hq _⟩
    rw [hoff]
    refine subset_antisymm (closure_minimal (image_mono lensSet_subset)
      (L.isCompact_closed.image_of_continuousOn (L.continuousOn.mono L.closed_subset)).isClosed) ?_
    rw [← himg, ← closure_ball (0 : ℂ) one_ne_zero]
    refine (hc.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure.trans ?_
    rw [image_comp, hop]
  refine ⟨⟨ψ, hψ, ?_⟩, ⟨ψ, hψ⟩, fun r _ => ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses ψ
    have hm := D.maslovIndex_eq_measures x y (μ := μ) hμ hψ
    rw [L.eulerMeasure_eq, pointMeasure, pointMeasure, hx, hy, Multiset.map_cons,
      Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, hsum,
      (L.measures_corner (Or.inl rfl)).1, (L.measures_corner (Or.inr rfl)).1] at hm
    obtain rfl : μ = 1 := by
      have : (μ : ℚ) = 1 := hm.trans (by norm_num)
      exact_mod_cast this
    exact hμ
  · by_cases hm : r ∈ G '' lensSet θ₁ θ₂ h
    · exact Or.inr (indicator_of_mem hm _)
    · exact Or.inl (indicator_of_notMem hm _)
  · rw [hclosure, ← himg]
    exact BP.nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) 1) hc hi' subset_rfl
  · have hset : {r | IsCrossing (range ∘ D.lower) (range ∘ D.upper) r ∧
        pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f r = 1 / 4} =
          {G (θ₁, 0), G (θ₂, 0)} := by
      ext r
      rw [mem_ofPred_eq, BP.isCrossing_iff, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨hr, hm⟩ => ?_, ?_⟩
      · rcases L.pointMeasureAt_cases hr with ⟨-, e⟩ | ⟨h0, -⟩
        · exact e
        · rw [h0] at hm; norm_num at hm
      · rintro (rfl | rfl)
        exacts [⟨hcr _ (Or.inl rfl), (L.measures_corner (Or.inl rfl)).1⟩,
          ⟨hcr _ (Or.inr rfl), (L.measures_corner (Or.inr rfl)).1⟩]
    rw [hset, encard_pair L.corner_ne]
    rfl
  · rcases L.pointMeasureAt_cases ((BP.isCrossing_iff D).1 hr) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] <;> norm_num
  · rw [hclosure]
    intro hm
    -- only the two corners are points in the closed lens, and they lie on the edge
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ, (θ = θ₁ ∨ θ = θ₂) ∧ r = G (θ, 0) := by
      rcases hr with hr | hr <;> [rw [hx] at hr; rw [hy] at hr] <;>
        rcases Multiset.mem_cons.1 hr with e | e
      exacts [⟨θ₁, Or.inl rfl, e⟩, absurd (interior_subset hm) (hxR r e).2,
        ⟨θ₂, Or.inr rfl, e⟩, absurd (interior_subset hm) (hxR r e).2]
    have hW := L.closed_subset (L.corner_mem hθ).1
    have hev := ((L.loc _ hW).contMDiffAt.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.1 hm))
    have hline : Tendsto (fun e : ℝ => ((θ, e) : ℝ × ℝ)) (𝓝[<] 0) (𝓝 (θ, 0)) :=
      ((continuous_const.prodMk continuous_id).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨hmem, hWe⟩, he0⟩ := ((hline.eventually
      (inter_mem hev ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hW))).and
        self_mem_nhdsWithin).exists
    obtain ⟨p, hp, hpe⟩ := hmem
    obtain rfl := L.inj (L.closed_subset hp) hWe hpe
    exact (show e < 0 from he0).not_ge hp.2.1

/-- **No flat domain below the lens**: the only one is the lens, of index one. -/
theorem hasNoFlatDomainsBelow :
    Cells.HasNoFlatDomainsBelow D ((G '' lensSet θ₁ θ₂ h).indicator 1) := by
  classical
  intro x y φ g μ hg _ hpos hle hμ hμ0
  set O := G '' lensSet θ₁ θ₂ h
  set P := Cells.cellPair D
  have hrc : P.IsRegionConstant g := Cells.CurvePair.isRegionConstant_of_isDomain hg
  obtain ⟨y₀, hy₀, hO⟩ := L.mem_regions.1
  have hg' : EqOn g (fun q => g y₀ * O.indicator 1 q)
      (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun q hq => by
    by_cases hqO : q ∈ O
    · simp only [indicator_of_mem hqO, Pi.one_apply, mul_one]
      refine hrc y₀ hy₀ q ?_
      show q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) y₀
      rw [hO]
      exact hqO
    · have := hle q hq
      simp only [indicator_of_notMem hqO, mul_zero] at this ⊢
      linarith [hpos q hq]
  have hy₀O : y₀ ∈ O := by
    show y₀ ∈ G '' lensSet θ₁ θ₂ h
    rw [← hO]
    exact mem_connectedComponentIn hy₀
  have h01 : g y₀ = 0 ∨ g y₀ = 1 := by
    have h1 := hle y₀ hy₀
    have h2 := hpos y₀ hy₀
    rw [indicator_of_mem hy₀O, Pi.one_apply] at h1
    omega
  rcases h01 with h0 | h1
  · have hz : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q = 0 := fun q hq => by
      rw [hg' hq]; simp [h0]
    exact ⟨hz, Cells.eq_of_dartValue_eq_zero hg (funext fun e => hz _ (P.cornerPoint_mem_off e))⟩
  · exfalso
    have hgi : EqOn g (O.indicator 1) (offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
      fun q hq => by rw [hg' hq]; simp [h1]
    have hm := L.eulerMeasure_eq
    rw [FloerAnalysis.eulerMeasure_congr hgi, FloerAnalysis.pointMeasure_congr hgi,
      FloerAnalysis.pointMeasure_congr hgi, hm] at hμ
    have hme : ∀ z : D.Generator,
        0 ≤ pointMeasure (range ∘ D.lower) (range ∘ D.upper) (O.indicator 1) z.1 := fun z =>
      Multiset.sum_nonneg fun a ha => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 ha
        obtain ⟨k, hk⟩ := BP.mem_iUnion_of_mem_points z.2.1 hq
        obtain ⟨k', hk'⟩ := BP.mem_iUnion_of_mem_points z.2.2 hq
        rcases L.pointMeasureAt_cases ⟨mem_iUnion.2 ⟨k, hk⟩, mem_iUnion.2 ⟨k', hk'⟩⟩ with
          ⟨e, -⟩ | ⟨e, -⟩
        · rw [e]; norm_num
        · rw [e]
    have : (μ : ℚ) ≤ 0 := by exact_mod_cast hμ0
    linarith [hme x, hme y]

/-- **The lens is counted oddly**: for a generic path its classes between two generators have an
odd number of orbits of discs when it holds no basepoint. -/
theorem holdsForGenericPath_odd (hw : ∀ m, D.w m ∉ G '' lensSet θ₁ θ₂ h) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => ∀ (x y : D.Generator) (R : Multiset D.Surface),
      points x.1 = G (θ₁, 0) ::ₘ R → points y.1 = G (θ₂, 0) ::ₘ R →
      Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
          (_ : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ
            ((G '' lensSet θ₁ θ₂ h).indicator 1)),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard := by
  obtain ⟨O, hopen, hdense, hO⟩ := NICE.holdsForGenericPath_odd_of_below A
  refine ⟨O, hopen, hdense, fun J hJ x y R hx hy => ?_⟩
  obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := L.exists_class hx hy
  exact hO J hJ x y ψ _ hψ (fun m => indicator_of_notMem (hw m) _) hμ L.hasNoFlatDomainsBelow
    (Or.inl hpoly)

end IsLensWindow

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
