/-
Closed bands in a front boundary that are drawn as two strips.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Cylinder
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Transport
import Canon.Lemmas.Skein.BandLengthwise

/-!
# Closed bands drawn as two strips

A closed band that runs through two 1-handles is drawn as two strips in space, which fit together at
both ends.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.IsStripPair R δ S`: the strips `S false` and `S true` fit
  together in the front boundary.
* `FurtherNotions.RelativeHandlebody.Region.gluedBand R x₀ S`: the closed band.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsStripPair.isBandFamily`: it is an embedded annulus.
-/

open Set Function Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R : Region} {δ : ℝ} {S : Bool → ℝ × ℝ → Space}

/-- The strips `S b`, for `0 ≤ s ≤ 1 / 2` and `|t| ≤ 1`, are disjoint and embedded in the front
boundary, except that they fit together at their ends `s = 0` and `s = 1 / 2`. -/
structure IsStripPair (R : Region) (δ : ℝ) (S : Bool → ℝ × ℝ → Space) : Prop where
  pos : 0 < δ
  lt : δ < 1 / 2
  contDiff : ∀ b, ContDiff ℝ ∞ (S b)
  injective_fderiv : ∀ b, ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t, |t| ≤ 1 →
    Injective (fderiv ℝ (S b) (s, t))
  mem_outside : ∀ b, ∀ s ∈ Ioo (-δ) (1 / 2 + δ), ∀ t, S b (s, t) ∈ R.outside
  rel_zero : ∀ b s t, |s| < δ → R.Rel (S b (s, t)) (S (!b) (-s, t))
  rel_half : ∀ b s t, |s - 1 / 2| < δ → R.Rel (S b (s, t)) (S (!b) (1 - s, t))
  eq_of_rel : ∀ b c, ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ s' ∈ Icc (0 : ℝ) (1 / 2), ∀ t t', |t| ≤ 1 →
    |t'| ≤ 1 → R.Rel (S b (s, t)) (S c (s', t')) → s = s' ∧ t = t' ∧ (b = c ∨ s = 0 ∨ s = 1 / 2)

/-- The closed band that runs along the strip `S false` for `0 ≤ s ≤ 1 / 2` and back along the strip
`S true` for `1 / 2 ≤ s ≤ 1`. -/
def gluedBand (R : Region) (x₀ : R.Front) (S : Bool → ℝ × ℝ → Space) (p : ℝ × ℝ) : R.Front :=
  R.point x₀ <| if Int.fract p.1 ≤ 1 / 2 then S false (Int.fract p.1, p.2)
    else S true (1 - Int.fract p.1, p.2)

/-- The closed band made thinner. -/
theorem thinBand_gluedBand (x₀ : R.Front) (S : Bool → ℝ × ℝ → Space) (m : ℝ) :
    (thinBand m fun _ : Fin 1 => R.gluedBand x₀ S) =
      fun _ => R.gluedBand x₀ fun b p => S b (p.1, m * p.2) := by
  ext i ⟨s, t⟩
  rw [thinBand_apply]
  rfl

/-- The sign with which the closed band runs along the two strips. -/
def stripSign (b : Bool) : ℝ :=
  if b then -1 else 1

namespace IsStripPair

variable (hS : R.IsStripPair δ S) {x₀ : R.Front}

include hS

/-- The closed band near the strip `S b`, also a little beyond its ends. -/
theorem gluedBand_eq (b : Bool) (k : ℤ) {r : ℝ} (hr : r ∈ Ioo (-δ) (1 / 2 + δ)) (t : ℝ) :
    R.gluedBand x₀ S (k + stripSign b * r, t) = R.point x₀ (S b (r, t)) := by
  have hδ := hS.lt
  have key : ∀ c r' t, r' ∈ Ioo (-δ) (1 / 2 + δ) → R.Rel (S b (r, t)) (S c (r', t)) →
      R.point x₀ (S c (r', t)) = R.point x₀ (S b (r, t)) := fun c r' t hr' h =>
    ((point_eq_point_iff (hS.mem_outside _ _ hr _) (hS.mem_outside _ _ hr' _)).2 h).symm
  have h0 : r < 0 → |r| < δ := fun h => abs_lt.2 ⟨hr.1, by linarith [hS.pos]⟩
  have h1 : 1 / 2 < r → |r - 1 / 2| < δ := fun h =>
    abs_lt.2 ⟨by linarith [hS.pos], by linarith [hr.2]⟩
  have h2 : r < 0 → -r ∈ Ioo (-δ) (1 / 2 + δ) := fun h => ⟨by linarith [hS.pos], by linarith [hr.1]⟩
  have h3 : 1 / 2 < r → 1 - r ∈ Ioo (-δ) (1 / 2 + δ) := fun h =>
    ⟨by linarith [hr.2], by linarith [hS.pos]⟩
  have h4 := hr.1
  have h5 := hr.2
  cases b
  · rw [stripSign, if_neg (by simp), one_mul]
    obtain h | h := lt_or_ge r 0
    · rw [gluedBand, fract_eq_of_mem (k - 1) (r := r + 1) (by push_cast; ring) (by linarith)
        (by linarith), if_neg (by linarith), show 1 - (r + 1) = -r by ring]
      exact key true _ t (h2 h) (hS.rel_zero false r t (h0 h))
    rw [gluedBand, fract_eq_of_mem k rfl h (by linarith)]
    split_ifs with h6
    · rfl
    · exact key true _ t (h3 (not_le.1 h6)) (hS.rel_half false r t (h1 (not_le.1 h6)))
  · rw [stripSign, if_pos rfl, neg_one_mul]
    obtain h | h := le_or_gt r 0
    · rw [gluedBand, fract_eq_of_mem k (r := -r) rfl (by linarith) (by linarith),
        if_pos (by linarith)]
      exact key false _ t ⟨by linarith [hS.pos], by linarith⟩ (hS.rel_zero true r t
        (abs_lt.2 ⟨hr.1, by linarith [hS.pos]⟩))
    · rw [gluedBand, fract_eq_of_mem (k - 1) (r := 1 - r) (by push_cast; ring) (by linarith)
        (by linarith)]
      split_ifs with h6
      · exact key false _ t ⟨by linarith, by linarith [hS.pos]⟩ (hS.rel_half true r t
          (abs_lt.2 ⟨by linarith [hS.pos], by linarith⟩))
      · rw [sub_sub_cancel]

/-- Every point of the closed band lies on one of the strips. -/
theorem exists_eq (s : ℝ) : ∃ (b : Bool) (k : ℤ), ∃ r ∈ Icc (0 : ℝ) (1 / 2),
    (b = true → r ≠ 0 ∧ r ≠ 1 / 2) ∧ s = k + stripSign b * r ∧
      ∀ t, R.gluedBand x₀ S (s, t) = R.point x₀ (S b (r, t)) := by
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  have h2 := Int.floor_add_fract s
  have hp := hS.pos
  obtain h | h := le_or_gt (Int.fract s) (1 / 2)
  · have e : s = ⌊s⌋ + stripSign false * Int.fract s := by simp [stripSign]
    refine ⟨false, ⌊s⌋, Int.fract s, ⟨h0, h⟩, by simp, e, fun t => ?_⟩
    nth_rw 1 [e]
    exact hS.gluedBand_eq false _ ⟨by linarith, by linarith⟩ t
  · have e : s = (⌊s⌋ + 1 : ℤ) + stripSign true * (1 - Int.fract s) := by
      simp only [stripSign]
      push_cast
      linarith
    refine ⟨true, ⌊s⌋ + 1, 1 - Int.fract s, ⟨by linarith, by linarith⟩,
      fun _ => ⟨by linarith, by linarith⟩, e, fun t => ?_⟩
    nth_rw 1 [e]
    exact hS.gluedBand_eq true _ ⟨by linarith, by linarith⟩ t

/-- **A closed band drawn as two strips is an embedded annulus.** -/
theorem isBandFamily : IsBandFamily (𝓡 3) fun _ : Fin 1 => R.gluedBand x₀ S := by
  have hp := hS.pos
  have hsgn : ∀ b, stripSign b * stripSign b = 1 := fun b => by cases b <;> simp [stripSign]
  have hloc : ∀ p : ℝ × ℝ, ∃ (b : Bool) (c : ℝ), c + stripSign b * p.1 ∈ Icc (0 : ℝ) (1 / 2) ∧
      R.gluedBand x₀ S =ᶠ[𝓝 p] fun q => R.point x₀ (S b (c + stripSign b * q.1, q.2)) := fun p => by
    obtain ⟨b, k, r, hr, -, e, -⟩ := hS.exists_eq (x₀ := x₀) p.1
    have e' : -stripSign b * k + stripSign b * p.1 = r := by
      rw [e]
      linear_combination r * hsgn b
    refine ⟨b, -stripSign b * k, e' ▸ hr, ?_⟩
    have hc : Continuous fun q : ℝ × ℝ => -stripSign b * k + stripSign b * q.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds (show -δ < _ by linarith [hr.1])
      (show _ < 1 / 2 + δ by linarith [hr.2]))] with q hq
    rw [← hS.gluedBand_eq b k hq]
    congr 1
    refine Prod.ext ?_ rfl
    linear_combination (k - q.1) * hsgn b
  refine ⟨fun _ p => ?_, fun _ s t => by simp only [gluedBand, Int.fract_add_one],
    fun _ s t ht => ?_, fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · obtain ⟨b, c, hc, h⟩ := hloc p
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h
    have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => S b (c + stripSign b * q.1, q.2) :=
      (hS.contDiff b).comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
        contDiff_snd)
    have hm := hS.mem_outside b (c + stripSign b * p.1) ⟨by linarith [hc.1], by linarith [hc.2]⟩ p.2
    exact (contMDiffAt_point hm).comp p hf.contMDiff.contMDiffAt
  · obtain ⟨b, c, hc, h⟩ := hloc (s, t)
    have hA : HasFDerivAt (fun q : ℝ × ℝ => (c + stripSign b * q.1, q.2))
        ((stripSign b • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (s, t) := ((hasFDerivAt_fst.const_mul _).const_add c).prodMk hasFDerivAt_snd
    have h1 := HasFDerivAt.comp (g := S b) (s, t)
      ((hS.contDiff b).differentiable (by simp) (c + stripSign b * s, t)).hasFDerivAt hA
    have hm := hS.mem_outside b (c + stripSign b * s) ⟨by linarith [hc.1], by linarith [hc.2]⟩ t
    have e := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (s, t)
      ((contMDiffAt_point (x₀ := x₀) hm).mdifferentiableAt (by simp))
      h1.hasMFDerivAt.mdifferentiableAt
    have i1 : Injective ((stripSign b • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun v w hvw => by
      have hb : stripSign b ≠ 0 := fun h => by simpa [h] using hsgn b
      exact Prod.ext (mul_left_cancel₀ hb (congrArg Prod.fst hvw :)) (congrArg Prod.snd hvw :)
    have i2 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (S b ∘
        fun q : ℝ × ℝ => (c + stripSign b * q.1, q.2)) (s, t)) := by
      rw [h1.hasMFDerivAt.mfderiv]
      exact (hS.injective_fderiv b _ hc t ht).comp i1
    rw [h.mfderiv_eq]
    intro v w hvw
    exact i2 (injective_mfderiv_point hm ((DFunLike.congr_fun e v).symm.trans
      (hvw.trans (DFunLike.congr_fun e w))))
  · obtain ⟨b, k, r, hr, hb, e, e1⟩ := hS.exists_eq (x₀ := x₀) s
    obtain ⟨c, k', r', hr', hc, e', e1'⟩ := hS.exists_eq (x₀ := x₀) s'
    have h' := ((e1 t).symm.trans h).trans (e1' t')
    rw [point_eq_point_iff (hS.mem_outside b r ⟨by linarith [hr.1], by linarith [hr.2]⟩ t)
      (hS.mem_outside c r' ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ t')] at h'
    obtain ⟨rfl, rfl, h2⟩ := hS.eq_of_rel b c r hr r' hr' t t' ht ht' h'
    have hbc : b = c := by
      cases b <;> cases c
      · rfl
      · exact (h2.resolve_left (by simp)).elim (fun h => ((hc rfl).1 h).elim)
          fun h => ((hc rfl).2 h).elim
      · exact (h2.resolve_left (by simp)).elim (fun h => ((hb rfl).1 h).elim)
          fun h => ((hb rfl).2 h).elim
      · rfl
    subst hbc
    exact ⟨rfl, k' - k, by push_cast; linarith⟩

/-- The closed band as a set. -/
theorem bandSet_gluedBand : (bandSet fun _ : Fin 1 => R.gluedBand x₀ S) =
    {x | ∃ b, ∃ r ∈ Icc (0 : ℝ) (1 / 2), ∃ t, |t| ≤ 1 ∧ R.point x₀ (S b (r, t)) = x} := by
  have hp := hS.pos
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    obtain ⟨b, k, r, hr, -, -, e⟩ := hS.exists_eq (x₀ := x₀) s
    exact ⟨b, r, hr, t, ht, (e t).symm⟩
  · rintro ⟨b, r, hr, t, ht, rfl⟩
    exact ⟨0, _, t, ht, hS.gluedBand_eq b 0 ⟨by linarith [hr.1], by linarith [hr.2]⟩ t⟩

/-- The strips run through backwards. -/
theorem reverse : R.IsStripPair δ fun b p => S b (1 / 2 - p.1, p.2) where
  pos := hS.pos
  lt := hS.lt
  contDiff b := (hS.contDiff b).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  injective_fderiv b s hs t ht := by
    have hA : HasFDerivAt (fun q : ℝ × ℝ => (1 / 2 - q.1, q.2))
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (s, t) := (hasFDerivAt_fst.const_sub _).prodMk hasFDerivAt_snd
    have h1 := HasFDerivAt.comp (g := S b) (s, t)
      ((hS.contDiff b).differentiable (by simp) (1 / 2 - s, t)).hasFDerivAt hA
    rw [← comp_def (S b), h1.fderiv]
    refine (hS.injective_fderiv b _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht).comp ?_
    exact fun v w hvw => Prod.ext (neg_injective (congrArg Prod.fst hvw :))
      (congrArg Prod.snd hvw :)
  mem_outside b s hs t := hS.mem_outside b _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ t
  rel_zero b s t hs := by
    have h := hS.rel_half b (1 / 2 - s) t (by rwa [sub_sub_cancel_left, abs_neg])
    rwa [show 1 - (1 / 2 - s) = 1 / 2 - -s by ring] at h
  rel_half b s t hs := by
    have h := hS.rel_zero b (1 / 2 - s) t (by rwa [abs_sub_comm])
    rwa [show -(1 / 2 - s) = 1 / 2 - (1 - s) by ring] at h
  eq_of_rel b c s hs s' hs' t t' ht ht' h := by
    obtain ⟨h1, h2, h3⟩ := hS.eq_of_rel b c _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _
      ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ t t' ht ht' h
    exact ⟨by linarith, h2, h3.imp id fun h => h.symm.imp (fun h => by linarith)
      fun h => by linarith⟩

/-- The strips made thinner. -/
theorem thin {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1) : R.IsStripPair δ fun b p => S b (p.1, m * p.2) :=
  have key : ∀ {t : ℝ}, |t| ≤ 1 → |m * t| ≤ 1 := fun ht => by
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_one₀ hm' (abs_nonneg _) ht
  { pos := hS.pos
    lt := hS.lt
    contDiff := fun b =>
      (hS.contDiff b).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
    injective_fderiv := fun b s hs t ht => by
      have hA : HasFDerivAt (fun q : ℝ × ℝ => (q.1, m * q.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (m • ContinuousLinearMap.snd ℝ ℝ ℝ))
          (s, t) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul m)
      have h1 := HasFDerivAt.comp (g := S b) (s, t)
        ((hS.contDiff b).differentiable (by simp) (s, m * t)).hasFDerivAt hA
      rw [← comp_def (S b), h1.fderiv]
      exact (hS.injective_fderiv b s hs _ (key ht)).comp fun v w hvw =>
        Prod.ext (congrArg Prod.fst hvw :) (mul_left_cancel₀ hm.ne' (congrArg Prod.snd hvw :))
    mem_outside := fun b s hs t => hS.mem_outside b s hs _
    rel_zero := fun b s t => hS.rel_zero b s _
    rel_half := fun b s t => hS.rel_half b s _
    eq_of_rel := fun b c s hs s' hs' t t' ht ht' h => by
      obtain ⟨h1, h2, h3⟩ := hS.eq_of_rel b c s hs s' hs' _ _ (key ht) (key ht') h
      exact ⟨h1, mul_left_cancel₀ hm.ne' h2, h3⟩ }

/-- **A closed band drawn as two strips runs once through a handle** when the strips start radially
at its feet, and stay outside the tube of the handle from then on. -/
theorem exists_runsOnce {φ : AttachingMap} (hφ : φ ∈ R.feet) {c : ℝ} (hc : 2 < c) {γ : ℝ → Space}
    (hγ : ∀ t, ‖γ t‖ = 1)
    (h0 : ∀ r, |c * r| < 1 → ∀ t, |t| ≤ 1 → φ false ((2 : ℝ) ^ (c * r) • γ t) ∈ R.carrier)
    (h1 : ∀ b r t, 0 ≤ r → c * r < 1 → |t| ≤ 1 → S b (r, t) = φ b ((2 : ℝ) ^ (c * r) • γ t))
    (h2 : ∀ b r t, 1 ≤ c * r → r ≤ 1 / 2 → |t| ≤ 1 → ∀ b', ∀ v ∈ shell, S b (r, t) ≠ φ b' v) :
    ∃ k : ℝ × ℝ → R.Front, IsBandFamily (𝓡 3) (fun _ : Fin 1 => k) ∧ Handlebody.RunsOnce R φ k ∧
      (bandSet fun _ : Fin 1 => k) = bandSet fun _ : Fin 1 => R.gluedBand x₀ S := by
  have hp := hS.pos
  have hc0 : 0 < c := by linarith
  have hc1 : c⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ two_pos hc
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0.ne'
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 4 * c⁻¹ * x) (4 * c⁻¹) x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (4 * c⁻¹)
  obtain ⟨ρ, hρ, hρ', hρ1, hρw, hρd, hb, hs⟩ :=
    (hS.isBandFamily (x₀ := x₀)).exists_lengthwise_window
    (φ := fun _ x => 4 * c⁻¹ * x) (lo := fun _ => -(1 / 4)) (hi := fun _ => 1 / 4)
    (c := fun _ => -(1 / 2)) (d := fun _ => 1 / 2) (fun _ => contDiff_const.mul contDiff_id)
    (fun _ x _ => by
      rw [(hd x).deriv]
      positivity)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by linarith) fun _ => by linarith
  have hmono : StrictMono (ρ 0) := strictMono_of_deriv_pos (hρ' 0)
  have e1 : ρ 0 (1 / 2) = 1 / 2 := hρd 0 _ ⟨le_rfl, by norm_num⟩
  have e2 : ρ 0 (-(1 / 2)) = -(1 / 2) := by
    have := hρ1 0 (-(1 / 2))
    rw [show -(1 / 2) + 1 = (1 / 2 : ℝ) by norm_num, e1] at this
    linarith
  have hρ4 : ∀ s, |s| < 1 / 4 → c * ρ 0 s = 4 * s := fun s hs => by
    rw [hρw 0 s ⟨by linarith [(abs_lt.1 hs).1], (abs_lt.1 hs).2.le⟩]
    linear_combination 4 * s * hcc
  have hρc : ∀ s, |c * ρ 0 s| < 1 → |s| < 1 / 4 := fun s hs => by
    have h3 := hρw 0 (1 / 4) ⟨by norm_num, le_rfl⟩
    have h4 := hρw 0 (-(1 / 4)) ⟨le_rfl, by norm_num⟩
    rw [abs_lt] at hs ⊢
    constructor
    · rw [← hmono.lt_iff_lt, h4]
      nlinarith
    · rw [← hmono.lt_iff_lt, h3]
      nlinarith
  have ei : (fun (i : Fin 1) (p : ℝ × ℝ) => R.gluedBand x₀ S (ρ i p.1, p.2)) =
      fun _ p => R.gluedBand x₀ S (ρ 0 p.1, p.2) := funext fun i => by rw [Subsingleton.elim i 0]
  rw [ei] at hb hs
  refine ⟨_, hb, ⟨γ, hγ, fun s t hs ht v hv => ?_⟩, hs⟩
  obtain ⟨b, r, hr0, hr, er⟩ : ∃ b r, 0 ≤ r ∧ r ≤ 1 / 2 ∧ ρ 0 s = stripSign b * r := by
    have h3 := hmono.monotone (abs_le.1 hs).1
    have h4 := hmono.monotone (abs_le.1 hs).2
    rw [e1] at h4
    rw [e2] at h3
    obtain h5 | h5 := le_total 0 (ρ 0 s)
    · exact ⟨false, _, h5, h4, by simp [stripSign]⟩
    · exact ⟨true, -ρ 0 s, by linarith, by linarith, by simp [stripSign]⟩
  have hm := hS.mem_outside b r ⟨by linarith, by linarith⟩ t
  have ek : R.gluedBand x₀ S (ρ 0 s, t) = R.point x₀ (S b (r, t)) := by
    rw [er, ← hS.gluedBand_eq b 0 ⟨by linarith, by linarith⟩ t, Int.cast_zero, zero_add]
  have hw : c * r < 1 → (2 : ℝ) ^ (c * r) • γ t ∈ shell := fun h => by
    have h3 : (2 : ℝ) ^ (c * r) < 2 := by
      calc (2 : ℝ) ^ (c * r) < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h
        _ = 2 := Real.rpow_one 2
    have h4 : 1 ≤ (2 : ℝ) ^ (c * r) := Real.one_le_rpow one_le_two (by positivity)
    rw [shell, mem_ofPred_eq, norm_smul, hγ, mul_one, Real.norm_of_nonneg (by positivity)]
    exact ⟨by linarith, h3⟩
  have hinv : invert ((2 : ℝ) ^ (c * r) • γ t) = (2 : ℝ) ^ (-(c * r)) • γ t := by
    rw [invert_smul (hγ t) (by positivity), Real.rpow_neg two_pos.le]
  have hiff : φ false v ∈ R.trace {R.gluedBand x₀ S (ρ 0 s, t)} ↔
      φ false v ∈ R.outside ∧ R.Rel (φ false v) (S b (r, t)) := by
    refine Iff.trans (exists_congr fun h => ?_) exists_prop
    rw [ek, mem_singleton_iff, ← point_of_mem (x₀ := x₀) h, point_eq_point_iff h hm]
  rw [hiff]
  constructor
  · rintro ⟨-, h⟩
    have hcr : c * r < 1 := by
      by_contra hle
      have hle := not_lt.1 hle
      obtain h | ⟨ψ, hψ, b', w, hw, h3, h4⟩ := h
      · exact h2 b r t hle hr ht false v hv h.symm
      · obtain ⟨rfl, -, -⟩ := R.isFeet.injective φ hφ ψ hψ false b' v
          (mem_closedBall_of_mem_shell hv) w (mem_closedBall_of_mem_shell hw) h3
        exact h2 b r t hle hr ht _ _ (invert_mem_shell hw) h4
    rw [h1 b r t hr0 hcr ht] at h
    have key : (b = false ∧ v = (2 : ℝ) ^ (c * r) • γ t) ∨
        (b = true ∧ v = (2 : ℝ) ^ (-(c * r)) • γ t) := by
      obtain h | ⟨ψ, hψ, b', w, hw', h3, h4⟩ := h
      · obtain ⟨-, h3, h4⟩ := R.isFeet.injective φ hφ φ hφ false b v
          (mem_closedBall_of_mem_shell hv) _ (mem_closedBall_of_mem_shell (hw hcr)) h
        exact Or.inl ⟨h3.symm, h4⟩
      · obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective φ hφ ψ hψ false b' v
          (mem_closedBall_of_mem_shell hv) w (mem_closedBall_of_mem_shell hw') h3
        obtain ⟨-, h5, h6⟩ := R.isFeet.injective φ hφ φ hφ b _ _
          (mem_closedBall_of_mem_shell (hw hcr)) _
          (mem_closedBall_of_mem_shell (invert_mem_shell hv)) h4
        exact Or.inr ⟨h5, by rw [← hinv, h6, invert_invert]⟩
    have hs4 : |s| < 1 / 4 := hρc s (by
      rw [er, ← mul_assoc, mul_comm c, mul_assoc, abs_mul,
        abs_of_nonneg (show 0 ≤ c * r by positivity)]
      cases b <;> simpa [stripSign] using hcr)
    refine ⟨hs4, ?_⟩
    rw [← hρ4 s hs4, er]
    obtain ⟨rfl, h'⟩ | ⟨rfl, h'⟩ := key
    · simpa [stripSign] using h'
    · simpa [stripSign] using h'
  · rintro ⟨hs4, rfl⟩
    have h3 := hρ4 s hs4
    have h4 : |c * (4 * s / c)| < 1 := by
      rw [mul_div_cancel₀ _ hc0.ne', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h5 := h0 _ h4 t ht
    rw [mul_div_cancel₀ _ hc0.ne'] at h5
    refine ⟨apply_mem_outside hφ hv h5, ?_⟩
    have hcr : c * r < 1 := by
      rw [er] at h3
      have := abs_lt.1 hs4
      cases b <;> simp only [stripSign] at h3 <;> simp at h3 <;> linarith
    rw [h1 b r t hr0 hcr ht]
    rw [← h3, er] at hv ⊢
    cases b
    · exact Or.inl (by simp [stripSign])
    · refine Or.inr ⟨φ, hφ, false, _, hv, rfl, ?_⟩
      rw [invert_smul (hγ t) (by positivity), ← Real.rpow_neg two_pos.le]
      simp [stripSign]

end IsStripPair

end FurtherNotions.RelativeHandlebody.Region

end
