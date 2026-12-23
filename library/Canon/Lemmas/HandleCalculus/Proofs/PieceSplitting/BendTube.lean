/-
The tube in which the side of the box of a bend meets the top.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.BendWindow

/-!
# The tube of the sweep of a bend

The box of the sweep of a bend is a narrow one in the coordinates of the disc. The points at
which the orbits of its side cross the top form a tube about the oval: its points are those next
to the oval at which the product of the coordinates is below a bound, and that product is the
squared radius, squashed.

## Main definitions

* `HandleCalculus.PieceSplitting.boxScale δ`: the narrow box.
* `HandleCalculus.PieceSplitting.boxRegion δ`, `boxWindow δ`: a compact set and an open one.

## Main results

* `HandleCalculus.PieceSplitting.exists_bendTube`: the tube and its points.
-/

open Set Function Filter Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace HandleCalculus.PieceSplitting

open Canon Canon.BirthModel Canon.FlowHandle HandleCalculus.Cerf

/-- The coordinates of the disc of a box of the thinness `δ`. -/
def boxScale (δ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ := ((1 / 10 : ℝ) • q.1, (δ / 10) • q.2)

/-- The points of a box whose coordinates lie in the window. -/
def boxWindow (δ : ℝ) : Set (ℂ × ℂ) := boxScale δ ⁻¹' discWindow (3 * δ / 10)

/-- A compact part of the window with the box and the orbits of its side down to the top. -/
def boxRegion (δ : ℝ) : Set (ℂ × ℂ) :=
  {q | ‖(boxScale δ q).2‖ ≤ δ / 5 ∧ |√(3 / 2) * (boxScale δ q).1.re| ≤ 5 ∧
    |(boxScale δ q).1.im| ≤ 6 ∧ discShare (boxScale δ q) ∈ Icc (-1 : ℝ) (19 / 20)}

/-- Scaling commutes with the flow. -/
theorem boxScale_boxFlow (δ t : ℝ) (q : ℂ × ℂ) :
    boxScale δ (boxFlow t q) = boxFlow t (boxScale δ q) := by
  simp only [boxScale, boxFlow_apply, smul_smul]
  ring_nf

/-- The scaling is smooth. -/
theorem contDiff_boxScale (δ : ℝ) : ContDiff ℝ ∞ (boxScale δ) := by
  unfold boxScale; fun_prop

private theorem contDiffAt_discShare {r : ℂ × ℂ} (h : 6 + discFirst r ≠ 0) :
    ContDiffAt ℝ ∞ discShare r := by
  have h1 : ContDiff ℝ ∞ fun r : ℂ × ℂ => r.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun r : ℂ × ℂ => r.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun r : ℂ × ℂ => r.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  unfold discShare discShift
  unfold discFirst at h
  refine (contDiffAt_const.mul h2.contDiffAt).sub ((ContDiffAt.add ?_ ?_).add ?_)
  · exact contDiffAt_const.mul (((contDiff_const.mul h1).add
      (contDiff_const.mul (contDiff_const.mul h2))).contDiffAt)
  · exact (((contDiff_const.mul h1).add
      (contDiff_const.mul (contDiff_const.mul h2))).contDiffAt.pow 2).div_const 3
  · exact (contDiffAt_const.mul (h3.contDiffAt.pow 2)).div (contDiffAt_const.add
      ((contDiff_const.mul h1).add (contDiff_const.mul (contDiff_const.mul h2))).contDiffAt) h

/-- The region is compact and in the window. -/
theorem boxRegion_spec {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 400) :
    IsCompact (boxRegion δ) ∧ boxRegion δ ⊆ boxWindow δ ∧ IsOpen (boxWindow δ) ∧
      (boxDomain : Set (ℂ × ℂ)) ⊆ boxRegion δ ∧
      ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 2 → ‖q.2‖ ≤ 2 →
        q ∈ boxRegion δ ∧ -1 < discShare (boxScale δ q) := by
  set B : Set (ℂ × ℂ) := {q | ‖(boxScale δ q).2‖ ≤ δ / 5 ∧
    |√(3 / 2) * (boxScale δ q).1.re| ≤ 5 ∧ |(boxScale δ q).1.im| ≤ 6}
  have hsc := (contDiff_boxScale δ).continuous
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) 120).of_isClosed_subset ?_ ?_
    · exact (isClosed_le (f := fun q => ‖(boxScale δ q).2‖) (by fun_prop) continuous_const).inter
        ((isClosed_le (f := fun q => |√(3 / 2) * (boxScale δ q).1.re|) (by fun_prop)
          continuous_const).inter
          (isClosed_le (f := fun q => |(boxScale δ q).1.im|) (by fun_prop) continuous_const))
    · rintro q ⟨h2, hx, hy⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      have hre : |(boxScale δ q).1.re| ≤ 5 := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hx
        nlinarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 3 / 2 by norm_num),
          abs_nonneg (boxScale δ q).1.re]
      have h1 := (Complex.norm_le_abs_re_add_abs_im (boxScale δ q).1).trans (add_le_add hre hy)
      simp only [boxScale, norm_smul, Real.norm_eq_abs] at h1 h2
      rw [abs_of_pos (show (0 : ℝ) < 1 / 10 by norm_num)] at h1
      rw [abs_of_pos (show 0 < δ / 10 by positivity)] at h2
      exact ⟨by linarith, by nlinarith⟩
  have ha : δ / 5 ≤ 1 / 1000 := by linarith
  have hcB : ContinuousOn (fun q => discShare (boxScale δ q)) B := by
    rintro q ⟨h2, hx, hy⟩
    obtain ⟨-, hX, -⟩ := bounds_of_window ha h2 (hx.trans (by norm_num))
    exact ((contDiffAt_discShare (by linarith [abs_le.1 hX])).continuousAt.comp
      hsc.continuousAt).continuousWithinAt
  have hbox : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 2 → ‖q.2‖ ≤ 2 → q ∈ B ∧
      discShare (boxScale δ q) ∈ Ioo (-1 : ℝ) (19 / 20) := by
    intro q h1 h2
    have e1 : ‖(boxScale δ q).1‖ ≤ 1 / 5 := by
      simp only [boxScale, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show (0 : ℝ) < 1 / 10 by norm_num)]
      linarith
    have e2 : ‖(boxScale δ q).2‖ ≤ δ / 5 := by
      simp only [boxScale, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < δ / 10 by positivity)]
      nlinarith
    have hre := (Complex.abs_re_le_norm _).trans e1
    have hy := (Complex.abs_im_le_norm _).trans e1
    have hx : |√(3 / 2) * (boxScale δ q).1.re| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [(Real.sqrt_le_left (show (0 : ℝ) ≤ 5 / 4 by norm_num)).2
        (show (3 / 2 : ℝ) ≤ (5 / 4) ^ 2 by norm_num), Real.sqrt_nonneg (3 / 2 : ℝ),
        abs_nonneg (boxScale δ q).1.re]
    obtain ⟨hu, hX, hXr⟩ := bounds_of_window ha e2 (hx.trans (by norm_num))
    refine ⟨⟨e2, hx.trans (by norm_num), hy.trans (by norm_num)⟩, ?_⟩
    rw [discShare_eq]
    simp only [discShift]
    rw [abs_le] at hu hX hXr hx hy
    have h0 : 0 ≤ 2 * (boxScale δ q).1.im ^ 2 / (6 + discFirst (boxScale δ q)) :=
      div_nonneg (by positivity) (by linarith)
    have h1' : 2 * (boxScale δ q).1.im ^ 2 / (6 + discFirst (boxScale δ q)) ≤ 1 / 20 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    constructor <;> nlinarith
  have e : boxRegion δ = B ∩ (fun q => discShare (boxScale δ q)) ⁻¹' Icc (-1) (19 / 20) := by
    ext q; simp [boxRegion, B, and_assoc]
  have hmem : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 2 → ‖q.2‖ ≤ 2 →
      q ∈ boxRegion δ ∧ -1 < discShare (boxScale δ q) := fun q h1 h2 => by
    rw [e]
    exact ⟨⟨(hbox q h1 h2).1, Ioo_subset_Icc_self (hbox q h1 h2).2⟩, (hbox q h1 h2).2.1⟩
  refine ⟨?_, ?_, (isOpen_discWindow (by linarith)).preimage hsc,
    fun q hq => (hmem q hq.1.le hq.2.le).1, hmem⟩
  · rw [e]
    exact hB.of_isClosed_subset (hcB.preimage_isClosed_of_isClosed hB.isClosed isClosed_Icc)
      inter_subset_left
  · rintro q ⟨h2, hx, hy, hs⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith [hs.1], by linarith [hs.2]⟩

/-- The coordinates at the top. -/
theorem discInv_discCoord_top {x : Space} (hx : ‖x‖ ^ 2 < 1024) (h0 : |x 0| < 6) :
    (x, (0 : ℝ)) ∈ discDomain ∧ discInv (discCoord (x, 0)) = (x, 0) ∧
      discShare (discCoord (x, 0)) = -1 :=
  have h : (x, (0 : ℝ)) ∈ discDomain := ⟨hx, h0, zero_lt_one⟩
  ⟨h, injOn_discCoord.leftInvOn_invFunOn h, by
    rw [discShare_discCoord]; norm_num [sweepWeight_zero]⟩

/-- A point of the slab has the bounds of the window. -/
theorem bounds_of_slab {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 400) {x : Space}
    (hx : x ∈ ovalSlab (1 / 2)) (hp : ovalProduct x < (δ / 100) ^ 2) :
    1 / 10 ≤ ‖(discCoord (x, 0)).1‖ ∧ ‖(discCoord (x, 0)).2‖ ≤ δ / 10 ∧
      |√(3 / 2) * (discCoord (x, 0)).1.re| ≤ 51 / 10 ∧ |(discCoord (x, 0)).1.im| ≤ 61 / 10 := by
  obtain ⟨h0, h1, h2, hu⟩ := hx
  have hx6 : |x 0| < 6 := by linarith
  obtain ⟨hl, hV, hW⟩ := discCoord_top hx6
  set r := discCoord (x, 0)
  have hru : r.2.re = √(3 / 8) * ovalLift x := by simp [r, discCoord, hl]
  have hrx : √(3 / 2) * r.1.re = x 0 - 3 / 4 * ovalLift x := by
    simp [r, discCoord, hl, ← mul_assoc]
  rw [abs_le] at h0 h2 hu
  have hr6 : 0 < (6 + x 0) / (6 - x 0) := div_pos (by linarith) (by linarith)
  have hy2 : r.1.im ^ 2 = x 2 ^ 2 * ((6 + x 0) / (6 - x 0)) := by
    simp [r, discCoord, discSide, mul_pow, Real.sq_sqrt hr6.le]
  -- the lift bounds the last coordinate
  have hq : 2 * x 2 ^ 2 / (6 - x 0) = ovalLift x + 1 - 2 / 3 * x 0 - x 0 ^ 2 / 3 := by
    simp [ovalLift]; ring
  have hyb : r.1.im ^ 2 = (ovalLift x + 1 - 2 / 3 * x 0 - x 0 ^ 2 / 3) * ((6 + x 0) / 2) := by
    rw [hy2, ← hq]
    field_simp
  have hVlow : 1 / 10 ≤ ‖r.1‖ := by
    by_contra! hlt
    have hre := abs_le.1 ((Complex.abs_re_le_norm r.1).trans hlt.le)
    have him := abs_le.1 ((Complex.abs_im_le_norm r.1).trans hlt.le)
    have hsq : √(3 / 2 : ℝ) ≤ 5 / 4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have : |√(3 / 2) * r.1.re| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_le.2 hre, Real.sqrt_nonneg (3 / 2 : ℝ), abs_nonneg r.1.re]
    rw [hrx, abs_le] at this
    nlinarith
  refine ⟨hVlow, ?_, ?_, ?_⟩
  · have hprod : ‖r.1‖ * ‖r.2‖ < δ / 100 := by
      rw [ovalProduct_eq hx6] at hp
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hp
    nlinarith [norm_nonneg r.2]
  · have hq0 : 0 ≤ 2 * x 2 ^ 2 / (6 - x 0) := div_nonneg (by positivity) (by linarith)
    have hsq : 0 ≤ ovalLift x + 1 - 2 / 3 * x 0 - x 0 ^ 2 / 3 := hq ▸ hq0
    have hxr : (x 0 + 1) ^ 2 ≤ (3 : ℝ) ^ 2 := by linarith [hu.2]
    obtain ⟨hr1, hr2⟩ := abs_le.1 (abs_le_of_sq_le_sq hxr (by norm_num))
    rw [hrx, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  · exact abs_le_of_sq_le_sq (by rw [hyb]; nlinarith [sq_nonneg (x 0 + 1)]) (by norm_num)

/-- **The tube** of the box in the top, with its points. -/
theorem exists_bendTube {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 400) (hδε : δ ≤ ε) :
    ∃ T : ℝ × ℂ → Space, ContDiff ℝ ∞ T ∧ (∀ s w, T (s + 2 * Real.pi, w) = T (s, w)) ∧
      (∀ p, Bijective (fderiv ℝ T p)) ∧
      (∀ s t w w', T (s, w) = T (t, w') → w = w' ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi)) ∧
      (∀ p, ∃ t ≤ 0, (∀ t' ∈ Icc t 0, boxFlow t' (boxSide p) ∈ boxRegion δ) ∧
        (∀ t' ∈ Ioc t 0, -1 < discShare (boxScale δ (boxFlow t' (boxSide p)))) ∧
        discShare (boxScale δ (boxFlow t (boxSide p))) = -1 ∧
        discInv (boxScale δ (boxFlow t (boxSide p))) = (T p, 0)) ∧
      (∀ p, T p ∈ ovalSlab ε ∧ ‖T p‖ ^ 2 < 1024 ∧
        ovalProduct (T p) / (δ / 100) ^ 2 = ‖squash p.2‖ ^ 2) ∧
      ∀ x ∈ ovalSlab (1 / 2), ‖x‖ ^ 2 < 1024 → ovalProduct x < (δ / 100) ^ 2 → x ∈ range T := by
  set r₀ : ℝ × ℂ → ℂ × ℂ := fun p => boxScale δ (boxSide p)
  have hr₀ : ∀ p, ‖(r₀ p).1‖ = 1 / 10 ∧ ‖(r₀ p).2‖ < δ / 10 := fun p => by
    simp only [r₀, boxScale, norm_smul, norm_boxSide_fst, Real.norm_eq_abs]
    rw [abs_of_pos (show 0 < δ / 10 by positivity), abs_of_pos (show (0 : ℝ) < 1 / 10 by norm_num)]
    exact ⟨mul_one _, mul_lt_of_lt_one_right (by positivity) (norm_squash_lt_one _)⟩
  have ha : δ / 10 ≤ 1 / 1000 := by linarith
  have ha3 : 3 * δ / 10 ≤ 1 / 1000 := by linarith
  choose τ hτ0 hτs hτb hτp using fun p => exists_share_eq ha (hr₀ p).1 (hr₀ p).2.le
  -- points on the orbits with the bounds are the crossings
  have huniq : ∀ p t, ‖(boxFlow t (r₀ p)).2‖ ≤ δ / 10 →
      |√(3 / 2) * (boxFlow t (r₀ p)).1.re| ≤ 51 / 10 → |(boxFlow t (r₀ p)).1.im| ≤ 61 / 10 →
      discShare (boxFlow t (r₀ p)) = -1 → t = τ p := fun p t b1 b2 b3 b4 => by
    obtain ⟨c1, c2, c3, -⟩ := hτb p (τ p) (left_mem_Icc.2 (hτ0 p).le)
    refine eq_of_share_eq (r := r₀ p) ha fun u hu => ?_
    rcases hu with rfl | rfl
    exacts [⟨b1, b2, b3, b4⟩, ⟨c1, c2.trans (by norm_num), c3.trans (by norm_num), hτs p⟩]
  have hr₀c : ContDiff ℝ ∞ r₀ := (contDiff_boxScale δ).comp contDiff_boxSide
  have hperτ : ∀ s w, τ (s + 2 * Real.pi, w) = τ (s, w) := fun s w => by
    have e : r₀ (s + 2 * Real.pi, w) = r₀ (s, w) := by
      simp only [r₀, boxSide, Circle.exp_add, Circle.exp_two_pi, mul_one]
    obtain ⟨c1, c2, c3, -⟩ := hτb _ (τ (s, w)) (left_mem_Icc.2 (hτ0 (s, w)).le)
    exact (huniq _ _ (e ▸ c1) (e ▸ c2.trans (by norm_num)) (e ▸ c3.trans (by norm_num))
      (e ▸ hτs (s, w))).symm
  -- the time is smooth
  set Q : ℝ × (ℝ × ℂ) → ℂ × ℂ := fun q => boxFlow q.1 (r₀ q.2)
  have hQ : ContDiff ℝ ∞ Q := by
    simp only [Q, boxFlow_apply]
    exact ((contDiff_fst.neg.exp).smul ((hr₀c.comp contDiff_snd).fst)).prodMk
      ((contDiff_fst.exp).smul ((hr₀c.comp contDiff_snd).snd))
  have hτd : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun p₀ => by
    obtain ⟨c1, c2, c3, -⟩ := hτb p₀ (τ p₀) (left_mem_Icc.2 (hτ0 p₀).le)
    set O : Set (ℝ × (ℝ × ℂ)) := {q | q.1 < 0 ∧ |√(3 / 2) * (Q q).1.re| < 51 / 10 ∧
      |(Q q).1.im| < 61 / 10}
    have hO : IsOpen O :=
      (isOpen_lt (f := fun q : ℝ × (ℝ × ℂ) => q.1) (by fun_prop) continuous_const).inter
        ((isOpen_lt (f := fun q : ℝ × (ℝ × ℂ) => |√(3 / 2) * (Q q).1.re|) (by fun_prop)
          continuous_const).inter (isOpen_lt (f := fun q : ℝ × (ℝ × ℂ) => |(Q q).1.im|)
          (by fun_prop) continuous_const))
    have hQ2 : ∀ q ∈ O, ‖(Q q).2‖ ≤ δ / 10 := fun q hq => by
      simp only [Q, boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 hq.1.le)).trans
        (hr₀ _).2.le
    set Φ : ℝ × (ℝ × ℂ) → ℝ × (ℝ × ℂ) := fun q => (discShare (Q q) + 1, q.2)
    have hΦ : ContDiffOn ℝ ∞ Φ O := fun q hq => by
      obtain ⟨-, hX, -⟩ := bounds_of_window ha (hQ2 q hq) hq.2.1.le
      exact (((contDiffAt_discShare (by linarith [abs_le.1 hX])).comp q hQ.contDiffAt).add
        contDiffAt_const |>.prodMk contDiffAt_snd).contDiffWithinAt
    set q₀ : ℝ × (ℝ × ℂ) := (τ p₀, p₀)
    have hq₀ : q₀ ∈ O := ⟨hτ0 p₀, c2.trans_lt (by norm_num), c3.trans_lt (by norm_num)⟩
    have hΦd := (hΦ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hq₀)
    obtain ⟨d, hd, hdpos⟩ := exists_hasDerivAt_share ha (τ p₀) c1 (c2.trans (by norm_num))
      (c3.trans (by norm_num))
    have hinj : Injective (fderiv ℝ Φ q₀) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hsnd : fderiv ℝ (fun q => (Φ q).2) q₀ v = v.2 := DFunLike.congr_fun
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q₀)).fderiv v
      rw [fderiv.snd hΦd, ContinuousLinearMap.comp_apply, hv, map_zero] at hsnd
      have hv' : v = (v.1, (0 : ℝ × ℂ)) := Prod.ext rfl hsnd.symm
      have hline : HasDerivAt (fun t : ℝ => ((t, p₀) : ℝ × (ℝ × ℂ))) (1, 0) (τ p₀) :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      have h1 : HasDerivAt (fun t : ℝ => (Φ (t, p₀)).1)
          (fderiv ℝ (fun q => (Φ q).1) q₀ (1, 0)) (τ p₀) :=
        HasFDerivAt.comp_hasDerivAt (τ p₀) (l := fun q => (Φ q).1) hΦd.fst.hasFDerivAt hline
      have h := h1.unique (hd.add_const 1)
      rw [fderiv.fst hΦd, ContinuousLinearMap.comp_apply] at h
      have hv1 : v = v.1 • ((1 : ℝ), (0 : ℝ × ℂ)) := by rw [hv']; simp
      have : v.1 * d = 0 := by
        rw [hv1, map_smul] at hv
        rw [← h, ← smul_eq_mul, ← map_smul, hv]
        simp
      rcases mul_eq_zero.1 this with e | e
      · rw [hv', e]; rfl
      · exact absurd e (hdpos (by rw [hτs]; norm_num)).ne'
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × (ℝ × ℂ)) ∞ Φ q₀ :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (hO.mem_nhds hq₀) fun z hz =>
          (hΦ.contDiffAt (hO.mem_nhds hz)).contMDiffAt)
        (by
          rw [mfderiv_eq_fderiv]
          exact ⟨hinj, (LinearMap.injective_iff_surjective
            (f := (fderiv ℝ Φ q₀).toLinearMap)).1 hinj⟩)
    have hΦ₀ : Φ q₀ = (0, p₀) := by simp only [Φ, Q, q₀, hτs]; norm_num
    set g := fun p : ℝ × ℂ => hloc.localInverse (0, p)
    have hgs : ContDiffAt ℝ ∞ g p₀ := by
      have := contMDiffAt_iff_contDiffAt.1 hloc.localInverse_contMDiffAt
      rw [hΦ₀] at this
      exact this.comp p₀ (contDiffAt_const.prodMk contDiffAt_id)
    have hg₀ : g p₀ = q₀ := by
      show hloc.localInverse (0, p₀) = q₀
      rw [← hΦ₀]
      exact hloc.localInverse_left_inv hloc.localInverse_mem_target
    refine (hgs.fst).congr_of_eventuallyEq ?_
    have hc : Tendsto (fun p : ℝ × ℂ => ((0 : ℝ), p)) (𝓝 p₀) (𝓝 (Φ q₀)) :=
      hΦ₀ ▸ (continuous_const.prodMk continuous_id).tendsto' p₀ (0, p₀) rfl
    filter_upwards [hgs.continuousAt.eventually (hO.mem_nhds (hg₀.symm ▸ hq₀)),
      hc.eventually hloc.localInverse_eventuallyEq_right] with p hp he
    have hp2 := congrArg Prod.snd he
    have hp1 := congrArg Prod.fst he
    simp only [Φ, comp_apply, id] at hp1 hp2
    have hb := hQ2 _ hp
    have e2 : (g p).2 = p := hp2
    have e1 : discShare (boxFlow (g p).1 (r₀ p)) = -1 := by
      have h1 : discShare (Q (g p)) + 1 = 0 := hp1
      simp only [Q, e2] at h1
      linarith
    simp only [Q, e2] at hb
    exact (huniq p (g p).1 hb (by simpa [Q, e2] using hp.2.1.le) (by simpa [Q, e2] using hp.2.2.le)
      e1).symm
  -- the tube
  set Θ : ℝ × ℂ → ℂ × ℂ := fun p => boxFlow (τ p) (boxSide p)
  have hΘe : ∀ p, boxScale δ (Θ p) = boxFlow (τ p) (r₀ p) := fun p => boxScale_boxFlow δ _ _
  have hΘ : ContDiff ℝ ∞ Θ := by
    simp only [Θ, boxFlow_apply]
    exact ((hτd.neg.exp).smul contDiff_boxSide.fst).prodMk
      ((hτd.exp).smul contDiff_boxSide.snd)
  have hwin : ∀ p, boxScale δ (Θ p) ∈ discWindow (3 * δ / 10) := fun p => by
    obtain ⟨c1, c2, c3, -⟩ := hτb p (τ p) (left_mem_Icc.2 (hτ0 p).le)
    rw [hΘe]
    exact ⟨by linarith, by linarith, by linarith, by rw [hτs]; norm_num⟩
  set T : ℝ × ℂ → Space := fun p => (discInv (boxScale δ (Θ p))).1
  have hTs : ∀ p, discInv (boxScale δ (Θ p)) = (T p, 0) := fun p =>
    Prod.ext rfl ((discInv_spec ha3 (hwin p)).2.2.2.2.2.2.1.2 (by rw [hΘe]; exact hτs p))
  have hTd : ∀ p, (T p, (0 : ℝ)) ∈ discDomain ∧ discCoord (T p, 0) = boxScale δ (Θ p) := fun p => by
    rw [← hTs]
    exact ⟨(discInv_spec ha3 (hwin p)).1, (discInv_spec ha3 (hwin p)).2.1⟩
  have hTc : ContDiff ℝ ∞ T := contDiff_iff_contDiffAt.2 fun p =>
    (((contDiffAt_discInv ha3 (hwin p)).comp p
      ((contDiff_boxScale δ).contDiffAt.comp p hΘ.contDiffAt))).fst
  refine ⟨T, hTc, fun s w => ?_, fun p => ?_, fun s t w w' e => ?_, fun p => ?_, fun p => ?_,
    fun x hx hn hp => ?_⟩
  · simp only [T, Θ, hperτ]
    simp only [boxSide, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · have hinj : Injective (fderiv ℝ T p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hC : DifferentiableAt ℝ (fun x : Space => discCoord (x, (0 : ℝ))) (T p) :=
        DifferentiableAt.comp (g := discCoord) (f := fun x : Space => (x, (0 : ℝ))) (T p)
          ((contDiffOn_discCoord.differentiableOn (by simp)).differentiableAt
            (isOpen_discDomain.mem_nhds (hTd p).1))
          (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
      have hS : (fun q => boxScale δ (Θ q)) = (fun x : Space => discCoord (x, (0 : ℝ))) ∘ T :=
        funext fun q => (hTd q).2.symm
      have h0 : fderiv ℝ (fun q => boxScale δ (Θ q)) p v = 0 := by
        rw [hS, fderiv_comp p hC (hTc.differentiable (by simp) p), ContinuousLinearMap.comp_apply,
          hv, map_zero]
      -- a left inverse up to the sine of the angle
      set s₀ := p.1
      set K : ℂ × ℂ → ℝ × ℂ := fun r => ((r.1 * (Circle.exp (-s₀) : ℂ)).im / ‖r.1‖,
        unsquash ((100 / δ * ‖r.1‖) • r.2))
      have hnorm : ∀ q, ‖(boxScale δ (Θ q)).1‖ = Real.exp (-τ q) / 10 := fun q => by
        simp only [boxScale, Θ, boxFlow_apply, norm_smul, norm_boxSide_fst, Real.norm_eq_abs,
          Real.abs_exp, mul_one]
        rw [abs_of_pos (show (0 : ℝ) < 1 / 10 by norm_num)]
        ring
      have hsnd : ∀ q, (100 / δ * ‖(boxScale δ (Θ q)).1‖) • (boxScale δ (Θ q)).2 = squash q.2 :=
        fun q => by
        rw [hnorm]
        simp only [boxScale, Θ, boxFlow_apply, boxSide, smul_smul]
        rw [show 100 / δ * (Real.exp (-τ q) / 10) * (δ / 10 * Real.exp (τ q)) =
          Real.exp (-τ q) * Real.exp (τ q) by field_simp; ring, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_smul]
      have hne : (boxScale δ (Θ p)).1 ≠ 0 := norm_pos_iff.1 (hnorm p ▸ by positivity)
      have hK : DifferentiableAt ℝ K (boxScale δ (Θ p)) := by
        refine ContDiffAt.differentiableAt (n := (∞ : WithTop ℕ∞)) ?_ (by simp)
        have hn : ContDiffAt ℝ ∞ (fun r : ℂ × ℂ => ‖r.1‖) (boxScale δ (Θ p)) :=
          contDiffAt_fst.norm ℝ hne
        refine ((Complex.imCLM.contDiff.contDiffAt.comp _
          (contDiffAt_fst.mul contDiffAt_const)).div hn (norm_ne_zero_iff.2 hne)).prodMk
          ((contDiffAt_unsquash ?_).comp _ ((contDiffAt_const.mul hn).smul contDiffAt_snd))
        rw [hsnd]; exact norm_squash_lt_one _
      have eK : (fun q => K (boxScale δ (Θ q))) = fun q => (Real.sin (q.1 - s₀), q.2) := by
        funext q
        refine Prod.ext ?_ (by simp only [K, hsnd, unsquash_squash])
        have e : (boxScale δ (Θ q)).1 * (Circle.exp (-s₀) : ℂ) =
            (Real.exp (-τ q) / 10) • (Circle.exp (q.1 - s₀) : ℂ) := by
          simp only [boxScale, Θ, boxFlow_apply, boxSide, Complex.real_smul, sub_eq_add_neg,
            Circle.exp_add, Circle.coe_mul]
          push_cast
          ring
        simp only [K]
        rw [e, hnorm, Complex.smul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, smul_eq_mul,
          mul_div_cancel_left₀ _ (div_pos (Real.exp_pos _) (by norm_num)).ne']
      have hd : HasFDerivAt (fun q : ℝ × ℂ => (Real.sin (q.1 - s₀), q.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℂ)) p := by
        have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const s₀).sin
        have h2 := h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
        simpa [s₀, ContinuousLinearMap.fst_prod_snd] using h2
      have h3 := (hK.hasFDerivAt.comp p (((contDiff_boxScale δ).comp hΘ).differentiable (by simp)
        p).hasFDerivAt).unique (eK ▸ hd)
      have h4 := DFunLike.congr_fun h3 v
      change fderiv ℝ K _ (fderiv ℝ (fun q => boxScale δ (Θ q)) p v) = v at h4
      rw [← h4, h0, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ T p).toLinearMap) (by simp [Space, Complex.finrank_real_complex])).1 hinj⟩
  · have e' : boxScale δ (Θ (s, w)) = boxScale δ (Θ (t, w')) := by
      rw [← (hTd _).2, ← (hTd _).2, e]
    simp only [boxScale, Θ, boxFlow_apply, Prod.mk.injEq] at e'
    obtain ⟨e1, e2⟩ := e'
    have e1' := congrArg (‖·‖) e1
    simp only [norm_smul, norm_boxSide_fst, Real.norm_eq_abs, Real.abs_exp, mul_one] at e1'
    have hτe : τ (s, w) = τ (t, w') := by
      have := Real.exp_injective (mul_left_cancel₀ (by norm_num) e1')
      linarith
    rw [hτe] at e1 e2
    have hs := smul_right_injective ℂ (Real.exp_pos _).ne'
      (smul_right_injective ℂ (show (1 / 10 : ℝ) ≠ 0 by norm_num) e1)
    have hw := smul_right_injective ℂ (Real.exp_pos _).ne'
      (smul_right_injective ℂ (show δ / 10 ≠ 0 by positivity) e2)
    simp only [boxSide] at hs hw
    refine ⟨by simpa using congrArg unsquash hw, ?_⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Subtype.ext hs)
    exact ⟨n, by linarith⟩
  · refine ⟨τ p, (hτ0 p).le, fun u hu => ?_, fun u hu => ?_, ?_, hTs p⟩
    · obtain ⟨b1, b2, b3, b4⟩ := hτb p u hu
      simp only [boxRegion, mem_ofPred_eq, boxScale_boxFlow]
      refine ⟨b1.trans (by linarith), b2, b3, ?_, b4.trans (by norm_num)⟩
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]; exact (hτs p).ge
      · exact (hτp p u ⟨h, hu.2⟩).le
    · rw [boxScale_boxFlow]; exact hτp p u hu
    · rw [boxScale_boxFlow]; exact hτs p
  · obtain ⟨hd, hc⟩ := hTd p
    have h6 : |T p 0| < 6 := hd.2.1
    obtain ⟨c1, c2, c3, -⟩ := hτb p (τ p) (left_mem_Icc.2 (hτ0 p).le)
    rw [← hΘe, ← hc] at c1 c2 c3
    obtain ⟨hl, hV, hW⟩ := discCoord_top h6
    have hu : |ovalLift (T p)| ≤ δ / 5 := by
      have h := abs_lift_le c1
      have e : √(8 / 3 : ℝ) * √(3 / 8) = 1 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
      simp only [discCoord, hl, ← mul_assoc, e, one_mul] at h
      linarith
    refine ⟨⟨?_, ?_, ?_, hu.trans (by linarith)⟩, hd.1, ?_⟩
    · rw [abs_le]
      have hq : 0 ≤ 2 * T p 2 ^ 2 / (6 - T p 0) :=
        div_nonneg (by positivity) (by linarith [abs_lt.1 h6])
      simp only [ovalLift, abs_le] at hu
      constructor <;> nlinarith [abs_lt.1 h6]
    · have := (Complex.abs_im_le_norm _).trans c1
      simp only [discCoord] at this
      linarith
    · have hq : 2 * T p 2 ^ 2 / (6 - T p 0) ≤ 2 := by
        simp only [ovalLift, abs_le] at hu
        nlinarith [sq_nonneg (T p 0 + 1)]
      rw [div_le_iff₀ (by linarith [abs_lt.1 h6])] at hq
      exact abs_le_of_sq_le_sq (by nlinarith [abs_lt.1 h6]) (by norm_num)
    · rw [ovalProduct_eq h6, hc]
      simp only [boxScale, Θ, boxFlow_apply, boxSide, norm_smul, Circle.norm_coe, Real.norm_eq_abs,
        Real.abs_exp]
      rw [abs_of_pos (show 0 < δ / 10 by positivity),
        abs_of_pos (show (0 : ℝ) < 1 / 10 by norm_num)]
      have := Real.exp_add (-τ p) (τ p)
      rw [neg_add_cancel, Real.exp_zero] at this
      rw [show 1 / 10 * (Real.exp (-τ p) * 1) * (δ / 10 * (Real.exp (τ p) * ‖squash p.2‖)) =
        δ / 100 * (Real.exp (-τ p) * Real.exp (τ p)) * ‖squash p.2‖ by ring, ← this, mul_one,
        mul_pow]
      field_simp
  · obtain ⟨hV, hW, hX, hY⟩ := bounds_of_slab hδ hδ' hx hp
    obtain ⟨hxd, hinv, hsh⟩ := discInv_discCoord_top hn (by linarith [hx.1])
    have h6 : |x 0| < 6 := hxd.2.1
    set r := discCoord (x, 0)
    have hV0 : 0 < ‖r.1‖ := lt_of_lt_of_le (by norm_num) hV
    set t := -Real.log (10 * ‖r.1‖)
    have het : Real.exp (-t) = 10 * ‖r.1‖ := by
      simp only [t, neg_neg, Real.exp_log (show 0 < 10 * ‖r.1‖ by positivity)]
    have het' : Real.exp t = (10 * ‖r.1‖)⁻¹ := by
      simp only [t, Real.exp_neg, Real.exp_log (show 0 < 10 * ‖r.1‖ by positivity)]
    set v : ℂ := (100 / δ * ‖r.1‖) • r.2
    have hv : ‖v‖ < 1 := by
      rw [ovalProduct_eq h6] at hp
      have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hp
      simp only [v, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (show 0 < 100 / δ * ‖r.1‖ by positivity), mul_assoc, div_mul_eq_mul_div,
        div_lt_one hδ]
      linarith
    set p : ℝ × ℂ := (Complex.arg r.1, unsquash v)
    have hflow : boxFlow t (r₀ p) = r := by
      simp only [r₀, boxScale, boxFlow_apply, boxSide, p, squash_unsquash hv, het, het', v,
        smul_smul]
      refine Prod.ext ?_ ?_
      · rw [show 10 * ‖r.1‖ * (1 / 10) = ‖r.1‖ by ring, Circle.coe_exp, Complex.real_smul]
        exact Complex.norm_mul_exp_arg_mul_I r.1
      · rw [show (10 * ‖r.1‖)⁻¹ * (δ / 10 * (100 / δ * ‖r.1‖)) = 1 by field_simp; ring, one_smul]
    have ht : t = τ p := huniq p t (by rw [hflow]; exact hW) (by rw [hflow]; exact hX)
      (by rw [hflow]; exact hY) (by rw [hflow]; exact hsh)
    refine ⟨p, ?_⟩
    simp only [T, hΘe, ← ht, hflow, hinv]

end HandleCalculus.PieceSplitting

end
