/-
The near side of a parallel sheet deforms onto one depth.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Flows
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.NearProfile
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band

/-!
# The near side of a parallel sheet

A point of the cut on the near side of a parallel sheet lies over a point of the edge at some
depth under the sheet.  Sliding that point along the band raises the ledge, and where the ledge is
flat the depth may be moved between the two roots of the profile.  So the near side deforms onto
the points at one depth over a part of the edge, and these stay put.

## Main definitions

* `FloerLinks.Detection.Collar.IsSlide`, `foot`, `overAt`, `nearSet`, `depthLevel`

## Main results

* `FloerLinks.Detection.Collar.exists_isSlide`
* `FloerLinks.Detection.Collar.over_spec`, `foot_spec`
* `FloerLinks.Detection.Collar.exists_retraction`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Along the band of the edge the map shifts the part function. -/
structure IsSlide (P : Piece N) (a : ℝ) (S : ℝ → N → N) : Prop where
  /-- It is continuous. -/
  continuous : Continuous fun p : ℝ × N => S p.1 p.2
  /-- A shift by zero is the identity. -/
  zero : ∀ x, S 0 x = x
  /-- It stays on the edge and adds the shift, inside the band. -/
  spec : ∀ y ∈ P.edge, |part P a y| ≤ 1 → ∀ τ, |part P a y + τ| ≤ 1 →
    S τ y ∈ P.edge ∧ part P a (S τ y) = part P a y + τ

/-- The point of the edge under a point. -/
def foot (P : Piece N) (Φ : ℝ → N → N) (x : N) : N := Φ (-P.height x) x

/-- The point over a point of the edge at depth `w` below the sheet. -/
def overAt (P : Piece N) (a η : ℝ) (Φ : ℝ → N → N) (y : N) (w : ℝ) : N :=
  Φ (η * (ledge (part P a y) - w)) y

/-- The near side of the cut along a parallel sheet. -/
def nearSet (P : Piece N) (a η ε : ℝ) : Set N :=
  {x | 0 ≤ P.cutHeight (collarSheet P a η) ε x ∧ dist P a η x < 0}

/-- The points of the near side at depth `r` where the part function is at least `s₀`. -/
def depthLevel (P : Piece N) (a η ε r s₀ : ℝ) : Set N :=
  {x | x ∈ nearSet P a η ε ∧ dist P a η x = -r ∧ s₀ ≤ part P a x}

variable {P : Piece N} {Φ S : ℝ → N → N} {ρ a η ε r s₀ w₁ w₂ : ℝ} {x y : N}

/-- The part function has the size of the sign. -/
theorem abs_part (ha : a ^ 2 = 1) (x : N) : |part P a x| = |P.sign x| := by
  rw [part, abs_mul, show |a| = 1 by rcases sq_eq_one_iff.1 ha with rfl | rfl <;> simp, one_mul]

/-- The band flow gives a slide. -/
theorem exists_isSlide [T2Space N] [IsManifold (𝓡 3) ∞ N] (ha : a ^ 2 = 1) :
    ∃ S, IsSlide P a S := by
  obtain ⟨F, V, h0, -, hF, -, hBV, hlin⟩ := P.exists_bandFlow
  refine ⟨fun τ => F (a * τ), hF.continuous.comp (((continuous_const.mul continuous_id).comp
    continuous_fst).prodMk continuous_snd), fun x => by simp [h0], fun y hy hs τ hτ => ?_⟩
  rw [abs_part ha] at hs
  have hτ' : |P.sign y + a * τ| ≤ 1 := by
    rwa [show part P a y + τ = a * (P.sign y + a * τ) by
      rw [part]; linear_combination (-τ) * ha, abs_mul,
      show |a| = 1 by rcases sq_eq_one_iff.1 ha with rfl | rfl <;> simp, one_mul] at hτ
  obtain ⟨h1, h2⟩ := hlin y (-1 - P.sign y) (1 - P.sign y)
    ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
    (fun t ht he => hBV ⟨he.1.trans hy, abs_le.2
      ⟨by linarith [he.2, ht.1], by linarith [he.2, ht.2]⟩⟩) (a * τ)
    ⟨by linarith [(abs_le.1 hτ').1], by linarith [(abs_le.1 hτ').2]⟩
  refine ⟨h1.trans hy, ?_⟩
  rw [part, h2, part]
  linear_combination τ * ha

/-- Along the vertical flow the part function stays in the band and on either side of it. -/
theorem IsVertical.part_spec (hV : IsVertical P Φ ρ) (ha : a ^ 2 = 1) {τ : ℝ}
    (h : |P.height x| < ρ) (hτ : |P.height x + τ| < ρ) :
    (|part P a x| ≤ 1 → part P a (Φ τ x) = part P a x) ∧
      (1 ≤ part P a x → 1 ≤ part P a (Φ τ x)) := by
  have keep : ∀ t, |P.height x + t| < ρ → |part P a (Φ t x)| ≤ 1 →
      part P a (Φ t x) = part P a x := fun t ht hs => by
    rw [abs_part ha] at hs
    have hh := hV.height x t h ht
    have := hV.sign (Φ t x) (-t) (hh ▸ ht) (by rw [hh, add_neg_cancel_right]; exact h) hs
    rw [← hV.add, neg_add_cancel, hV.zero] at this
    rw [part, part, this]
  refine ⟨fun hs => ?_, fun hs => le_of_not_gt fun hlt => ?_⟩
  · rw [part, part, hV.sign x τ h hτ (abs_part (P := P) ha x ▸ hs)]
  · rcases le_or_gt (-1) (part P a (Φ τ x)) with hl | hl
    · have := keep τ hτ (abs_le.2 ⟨hl, hlt.le⟩)
      linarith
    · have hf : Continuous fun t => part P a (Φ t x) :=
        (continuous_const.mul P.continuous_sign).comp
          (hV.continuous.comp (continuous_id.prodMk continuous_const))
      obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hf.continuousOn
        (show (0 : ℝ) ∈ uIcc (part P a (Φ 0 x)) (part P a (Φ τ x)) by
          rw [hV.zero]; exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
      have htρ : |P.height x + t| < ρ := by
        rw [abs_lt] at h hτ ⊢
        rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have ht0' : part P a (Φ t x) = 0 := ht0
      have := keep t htρ (by rw [ht0', abs_zero]; exact zero_le_one)
      linarith

/-- The height of the cut is the gauge times the height, less the width. -/
theorem cutHeight_eq (ha : a ^ 2 = 1) (x : N) : P.cutHeight (collarSheet P a η) ε x =
    gauge (dist P a η x) * P.height x - ε := by
  rw [Piece.cutHeight, cutGauge_collarSheet ha]

/-- The height is the ledge and the signed distance to the sheet, scaled. -/
theorem height_eq (hη : 0 < η) (x : N) :
    P.height x = η * (ledge (part P a x) + dist P a η x) := by
  rw [dist, add_sub_cancel, mul_div_cancel₀ _ hη.ne']

/-- Under the sheet membership in the cut is a bound on the profile. -/
theorem mem_nearSet_iff (ha : a ^ 2 = 1) (hη : 0 < η) : x ∈ nearSet P a η ε ↔
    dist P a η x < 0 ∧ profile (ε / (16 * η)) (-dist P a η x) ≤ ledge (part P a x) := by
  rw [nearSet, mem_ofPred_eq, cutHeight_eq ha, sub_nonneg, and_comm]
  refine and_congr_right fun hu => ?_
  rw [← width_le_iff hη (neg_pos.2 hu), neg_neg, height_eq hη x, sub_neg_eq_add]

/-- A point of the near side lies low over a positive height of the ledge. -/
theorem bounds_of_mem_nearSet (ha : a ^ 2 = 1) (hη : 0 < η) (hε : 0 < ε)
    (hx : x ∈ nearSet P a η ε) :
    -1 / 2 < part P a x ∧ 0 < P.height x ∧ P.height x < η := by
  obtain ⟨hu, hp⟩ := (mem_nearSet_iff ha hη).1 hx
  have hlt := lt_profile (k := ε / (16 * η)) (by positivity) (-dist P a η x)
  have hg : 0 < ledge (part P a x) := by linarith
  refine ⟨ledge_pos_iff.1 hg, ?_, ?_⟩ <;> rw [height_eq (a := a) hη x]
  · exact mul_pos hη (by linarith)
  · nlinarith [abs_le.1 (abs_ledge_le (part P a x))]

/-- A point over the edge at an admissible depth. -/
theorem over_spec (hV : IsVertical P Φ ρ) (ha : a ^ 2 = 1) (hη : 0 < η) (hηρ : η < ρ)
    (hε : 0 < ε) (hy : y ∈ P.edge) {w : ℝ} (hw : 0 < w)
    (hp : profile (ε / (16 * η)) w ≤ ledge (part P a y)) :
    overAt P a η Φ y w ∈ nearSet P a η ε ∧ dist P a η (overAt P a η Φ y w) = -w ∧
      foot P Φ (overAt P a η Φ y w) = y ∧
      ledge (part P a (overAt P a η Φ y w)) = ledge (part P a y) ∧
      (part P a y ≤ 1 → part P a (overAt P a η Φ y w) = part P a y) ∧
      (1 ≤ part P a y → 1 ≤ part P a (overAt P a η Φ y w)) := by
  have hwg : w < ledge (part P a y) := (lt_profile (by positivity) w).trans_le hp
  have hs : -1 / 2 < part P a y := ledge_pos_iff.1 (hw.trans hwg)
  set τ := η * (ledge (part P a y) - w) with hτ
  have h0 : P.height y = 0 := hy
  have hτρ : |P.height y + τ| < ρ := by
    rw [h0, zero_add, abs_of_pos (mul_pos hη (sub_pos.2 hwg))]
    nlinarith [abs_le.1 (abs_ledge_le (part P a y))]
  have hρ : |P.height y| < ρ := by rw [h0, abs_zero]; exact hV.pos
  have hh : P.height (overAt P a η Φ y w) = τ := by
    rw [overAt, hV.height y _ hρ hτρ, h0, zero_add]
  obtain ⟨hin, hout⟩ := hV.part_spec ha hρ hτρ
  have hkeep : part P a y ≤ 1 → part P a (overAt P a η Φ y w) = part P a y := fun h1 =>
    hin (abs_le.2 ⟨by linarith, h1⟩)
  have hg : ledge (part P a (overAt P a η Φ y w)) = ledge (part P a y) := by
    rcases le_total (part P a y) 1 with h1 | h1
    · rw [hkeep h1]
    · rw [ledge_of_nonneg (zero_le_one.trans h1), ledge_of_nonneg
        (show 0 ≤ part P a (overAt P a η Φ y w) from zero_le_one.trans (hout h1))]
  have hd : dist P a η (overAt P a η Φ y w) = -w := by
    rw [dist, hh, hg, hτ, mul_div_cancel_left₀ _ hη.ne']
    ring
  refine ⟨(mem_nearSet_iff ha hη).2 ⟨by linarith, ?_⟩, hd, ?_, hg, hkeep, hout⟩
  · rwa [hd, neg_neg, hg]
  · rw [foot, hh, overAt, ← hτ, ← hV.add, neg_add_cancel, hV.zero]

/-- A point of the near side lies over its foot at its depth. -/
theorem foot_spec (hV : IsVertical P Φ ρ) (ha : a ^ 2 = 1) (hη : 0 < η) (hηρ : η < ρ)
    (hε : 0 < ε) (hx : x ∈ nearSet P a η ε) :
    foot P Φ x ∈ P.edge ∧ ledge (part P a (foot P Φ x)) = ledge (part P a x) ∧
      overAt P a η Φ (foot P Φ x) (-dist P a η x) = x ∧
      (part P a x ≤ 1 → part P a (foot P Φ x) = part P a x) ∧
      (1 ≤ part P a x → 1 ≤ part P a (foot P Φ x)) := by
  obtain ⟨hs, hh0, hh⟩ := bounds_of_mem_nearSet ha hη hε hx
  have hρ : |P.height x| < ρ := by rw [abs_of_pos hh0]; linarith
  have hρ0 : |P.height x + -P.height x| < ρ := by rw [add_neg_cancel, abs_zero]; exact hV.pos
  obtain ⟨hin, hout⟩ := hV.part_spec ha hρ hρ0
  have hkeep : part P a x ≤ 1 → part P a (foot P Φ x) = part P a x := fun h1 =>
    hin (abs_le.2 ⟨by linarith, h1⟩)
  have hg : ledge (part P a (foot P Φ x)) = ledge (part P a x) := by
    rcases le_total (part P a x) 1 with h1 | h1
    · rw [hkeep h1]
    · rw [ledge_of_nonneg (zero_le_one.trans h1), ledge_of_nonneg
        (show 0 ≤ part P a (foot P Φ x) from zero_le_one.trans (hout h1))]
  refine ⟨?_, hg, ?_, hkeep, hout⟩
  · show P.height (foot P Φ x) = 0
    rw [foot, hV.height x _ hρ hρ0, add_neg_cancel]
  · rw [overAt, hg, sub_neg_eq_add, ← height_eq hη, foot, ← hV.add, add_neg_cancel, hV.zero]

/-- The near side deforms onto a depth between the roots over the part function above a value. -/
theorem exists_retraction (hV : IsVertical P Φ ρ) (hS : IsSlide P a S) (ha : a ^ 2 = 1)
    (hη : 0 < η) (hηρ : η < ρ) (hε : 0 < ε)
    (hroots : ∀ w, 0 < w → (profile (ε / (16 * η)) w ≤ 1 / 2 ↔ w ∈ Icc w₁ w₂)) (h₁ : 0 < w₁)
    (hr : r ∈ Icc w₁ w₂) (hs₀ : 0 ≤ s₀) (hs₀1 : s₀ < 1) :
    ∃ H : ℝ × N → N, Continuous H ∧
      MapsTo H (Icc 0 1 ×ˢ nearSet P a η ε) (nearSet P a η ε) ∧
      (∀ x ∈ nearSet P a η ε, H (0, x) = x) ∧
      (∀ x ∈ nearSet P a η ε, H (1, x) ∈ depthLevel P a η ε r s₀) ∧
      ∀ x ∈ depthLevel P a η ε r s₀, ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) = x := by
  let shift : ℝ → N → ℝ := fun t y => min 1 (2 * t) * (max (part P a y) s₀ - part P a y)
  let depth : ℝ → N → ℝ := fun t x =>
    -dist P a η x + max 0 (2 * t - 1) * (r + dist P a η x)
  let H : ℝ × N → N := fun q =>
    overAt P a η Φ (S (shift q.1 (foot P Φ q.2)) (foot P Φ q.2)) (depth q.1 q.2)
  have hd : Continuous (dist P a η) := contMDiff_dist.continuous
  have hp : Continuous (part P a) := contMDiff_part.continuous
  have hfoot : Continuous (foot P Φ) :=
    hV.continuous.comp (P.continuous_height.neg.prodMk continuous_id)
  have hy : Continuous fun q : ℝ × N => S (shift q.1 (foot P Φ q.2)) (foot P Φ q.2) :=
    hS.continuous.comp (((continuous_const.min (continuous_const.mul continuous_fst)).mul
      (((hp.comp (hfoot.comp continuous_snd)).max continuous_const).sub
        (hp.comp (hfoot.comp continuous_snd)))).prodMk (hfoot.comp continuous_snd))
  have hH : Continuous H := hV.continuous.comp ((continuous_const.mul
    ((contDiff_ledge.continuous.comp (hp.comp hy)).sub
      ((hd.comp continuous_snd).neg.add ((continuous_const.max
        ((continuous_const.mul continuous_fst).sub continuous_const)).mul
          (continuous_const.add (hd.comp continuous_snd)))))).prodMk hy)
  have hzero : ∀ x ∈ nearSet P a η ε, H (0, x) = x := fun x hx => by
    simp only [H, shift, depth]
    norm_num [hS.zero, (foot_spec hV ha hη hηρ hε hx).2.2.1]
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nearSet P a η ε,
      S (shift t (foot P Φ x)) (foot P Φ x) ∈ P.edge ∧
      part P a (S (shift t (foot P Φ x)) (foot P Φ x)) =
        part P a (foot P Φ x) + shift t (foot P Φ x) ∧ 0 < depth t x ∧
      profile (ε / (16 * η)) (depth t x) ≤
        ledge (part P a (foot P Φ x) + shift t (foot P Φ x)) := fun t ht x hx => by
    obtain ⟨hy0, hg, -, -, -⟩ := foot_spec hV ha hη hηρ hε hx
    obtain ⟨hu, hle⟩ := (mem_nearSet_iff ha hη).1 hx
    rw [← hg] at hle
    set y := foot P Φ x
    set τ := shift t y with hτ
    have hc : 0 ≤ min 1 (2 * t) ∧ min 1 (2 * t) ≤ 1 :=
      ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩
    have hm : 0 ≤ max (part P a y) s₀ - part P a y := sub_nonneg.2 (le_max_left _ _)
    have hτ0 : 0 ≤ τ := mul_nonneg hc.1 hm
    have hys : -1 / 2 < part P a y := ledge_pos_iff.1 (by
      linarith [lt_profile (k := ε / (16 * η)) (by positivity) (-dist P a η x)])
    have hS' : S τ y ∈ P.edge ∧ part P a (S τ y) = part P a y + τ := by
      rcases le_total s₀ (part P a y) with h | h
      · have : τ = 0 := by simp [hτ, shift, max_eq_left h]
        simp [this, hS.zero, hy0]
      · have : τ ≤ s₀ - part P a y := by
          rw [hτ]
          simp only [shift, max_eq_right h]
          exact mul_le_of_le_one_left (by linarith) hc.2
        exact hS.spec y hy0 (abs_le.2 ⟨by linarith, by linarith⟩) τ
          (abs_le.2 ⟨by linarith, by linarith⟩)
    rcases le_or_gt t (1 / 2) with h2 | h2
    · have hd' : depth t x = -dist P a η x := by
        simp [depth, max_eq_left (show 2 * t - 1 ≤ 0 by linarith)]
      rw [hd']
      exact ⟨hS'.1, hS'.2, neg_pos.2 hu, hle.trans (monotone_ledge (by linarith))⟩
    · have hτ1 : τ = max (part P a y) s₀ - part P a y := by
        simp [hτ, shift, min_eq_left (show (1 : ℝ) ≤ 2 * t by linarith)]
      have hflat : ledge (part P a y + τ) = 1 / 2 :=
        ledge_of_nonneg (by rw [hτ1]; linarith [le_max_right (part P a y) s₀])
      have hI := (hroots _ (neg_pos.2 hu)).1
        (hle.trans (le_of_abs_le (abs_ledge_le _)))
      have hd' : depth t x =
          (1 - (2 * t - 1)) * -dist P a η x + (2 * t - 1) * r := by
        simp [depth, max_eq_right (show 0 ≤ 2 * t - 1 by linarith)]
        ring
      have hmem : depth t x ∈ Icc w₁ w₂ := by
        rw [hd']
        simpa only [smul_eq_mul] using convex_Icc w₁ w₂ hI hr
          (show (0 : ℝ) ≤ 1 - (2 * t - 1) by linarith [ht.2])
          (show 0 ≤ 2 * t - 1 by linarith) (sub_add_cancel 1 _)
      exact ⟨hS'.1, hS'.2, h₁.trans_le hmem.1,
        hflat ▸ (hroots _ (h₁.trans_le hmem.1)).2 hmem⟩
  refine ⟨H, hH, fun q hq => ?_, hzero, fun x hx => ?_, fun x hx t ht => ?_⟩
  · obtain ⟨he, hpart, hw, hle⟩ := hstep q.1 hq.1 q.2 hq.2
    exact (over_spec hV ha hη hηρ hε he hw (hpart ▸ hle)).1
  · obtain ⟨he, hpart, hw, hle⟩ := hstep 1 (right_mem_Icc.2 zero_le_one) x hx
    obtain ⟨hmem, hd1, -, -, hkeep, hout⟩ := over_spec hV ha hη hηρ hε he hw (hpart ▸ hle)
    refine ⟨hmem, hd1.trans ?_, ?_⟩
    · simp only [depth]
      norm_num
    · have hge : s₀ ≤ part P a (S (shift 1 (foot P Φ x)) (foot P Φ x)) := by
        rw [hpart]
        simp only [shift]
        norm_num
      rcases le_total (part P a (S (shift 1 (foot P Φ x)) (foot P Φ x))) 1 with h | h
      · exact (hkeep h).symm ▸ hge
      · exact hs₀1.le.trans (hout h)
  · obtain ⟨hn, hxr, hxs⟩ := hx
    obtain ⟨-, -, hover, hkeep, hout⟩ := foot_spec hV ha hη hηρ hε hn
    have hge : s₀ ≤ part P a (foot P Φ x) := by
      rcases le_total (part P a x) 1 with h | h
      · exact (hkeep h).symm ▸ hxs
      · exact hs₀1.le.trans (hout h)
    simp only [H, shift, depth, max_eq_left hge, sub_self, mul_zero, hS.zero]
    rw [hxr] at hover ⊢
    simpa using hover

end FloerLinks.Detection.Collar

end
