import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WoundRadius
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FixedValues

/-!
# Values at the crossings of the windings

In the outer quarters of a dual band a function with arcs of jumps is followed from a fixed height
outside the windings along the radial direction: it changes by the jump times the turns, so at a
crossing of level about `l` with jump `c` it is `c l` up to a bounded error, and bounded at
bounded levels when the ends are at bounded levels.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_pointMeasure_winding_bound`:
  constant jump.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_pointMeasure_level_bound`:
  bounded levels. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand)

/-- The number of jumps of an arc of bounded span. -/
theorem abs_crossCount_le {θ s t L : ℝ} (h : |t - s| ≤ L) :
    |crossCount θ s t| ≤ ⌈L / (2 * π)⌉ + 1 := by
  have hπ := Real.two_pi_pos
  have h₁ := Int.floor_le ((t - θ) / (2 * π))
  have h₂ := Int.lt_floor_add_one ((t - θ) / (2 * π))
  have h₃ := Int.floor_le ((s - θ) / (2 * π))
  have h₄ := Int.lt_floor_add_one ((s - θ) / (2 * π))
  have h₅ : |(t - θ) / (2 * π) - (s - θ) / (2 * π)| ≤ L / (2 * π) := by
    rw [div_sub_div_same, abs_div, abs_of_pos hπ, sub_sub_sub_cancel_right]
    exact div_le_div_of_nonneg_right h hπ.le
  rw [abs_le] at h₅
  rw [crossCount, ← @Int.cast_le ℝ]
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.le_ceil (L / (2 * π))]

namespace WindFrame

open _root_.FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} {F : WindFrame X d k}
  {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} {i : Fin k} {o : Bool}

/-- A point of a winding outside the windings at an angle outside the gap is off its circles. -/
theorem dual_start_notMem (hh : F.IsSmallTranslate n h) (A : Finset (Fin k)) {s : ℝ}
    (hs : ∀ l : ℤ, F.gap < |s - l * (2 * π)|) (hlow : ∀ j r, |h j r| ≤ 1 / 2) (o : Bool) :
    F.dual i (s, partStart o) ∉ circleSet (F.family A n h) := by
  obtain ⟨-, ht, h19, hturn⟩ := partStart_spec o
  refine hh.dual_notMem_family ht (fun _ l hl => ?_) (fun _ r hr => ?_)
  · have := hh.abs_windAngle_sub_lt (i := i) ht
    rw [turnShift, hturn, mul_zero, sub_zero] at this
    have h' := hs l
    rw [hl, add_sub_cancel_right] at h'
    linarith
  · have := hlow (F.idx i) r
    rw [hr] at h19
    rw [abs_le] at this
    rcases lt_abs.1 h19 with h' | h' <;> linarith

variable [RiemannSurface X]

omit [RiemannSurface X] in
/-- The index of an angle of two periods is within five of the turns, reversed. -/
theorem abs_turnIndex_windAngle_add_le (hh : F.IsSmallTranslate n h) {s t : ℝ}
    (hs : |s| ≤ 4 * π) (ht : |t| < 39 / 40) :
    |(turnIndex (F.windAngle n h i) (s, t) : ℝ) + FloerTheory.TorsionNonvanishing.turns n t| ≤ 5 := by
  have := abs_turnIndex_add_le (σ := F.windAngle n h i) (p := (s, t)) (τ :=
      FloerTheory.TorsionNonvanishing.turns n t) (u := 2)
    (by simp only; linarith) (by
      have := hh.abs_windAngle_sub_lt (i := i) ht
      rw [turnShift] at this
      simp only
      linarith [F.gap_lt, Real.pi_pos])
  linarith

/-- The parameters of the translate in all the dual band, and a fine translate. -/
theorem eventually_parameter (F : WindFrame X d k) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h →
      (∀ j r, |h j r| ≤ 1 / 2) ∧ ∀ A : Finset (Fin k), ∀ i ∈ A, F.IsWinding n h →
      ∃ ρ : ℝ → ℝ, StrictMonoOn ρ (Ioo (-39 / 40) (39 / 40)) ∧
        ∀ t, |t| < 39 / 40 → DifferentiableAt ℝ ρ t ∧ 0 < deriv ρ t ∧
          F.family A n h (F.idx i) (Circle.exp (ρ t)) = F.dual i (F.windAngle n h i t, t) := by
  filter_upwards [eventually_all.2 fun i => F.eventually_translate_bounds i one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ hb hδ n h hflat
  refine ⟨fun j r => ((hflat j).2.2 r).1.trans hδ.2.le, fun A i hi hw => ?_⟩
  obtain ⟨⟨ρ, hρ⟩, -⟩ := hb i h (hflat _).1 (hflat _).2.1 (fun r => ((hflat _).2.2 r).1)
    (fun r => ((hflat _).2.2 r).2)
  have habs : ∀ t ∈ Ioo (-39 / 40 : ℝ) (39 / 40), |t| < 39 / 40 := fun t ht =>
    abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
  refine ⟨ρ, strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hρ t (habs t ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (hρ t (habs t (interior_subset ht))).2.1),
    fun t ht => ⟨(hρ t ht).1.differentiableAt (by simp), (hρ t ht).2.1, ?_⟩⟩
  rw [F.family_exp A n (hw.isSmallTranslate.periodic _), F.windBand_of_mem n hi, comp_apply,
    (hρ t ht).2.2, F.twist_dual n i (q := (F.translateRadius h i t, t)) (ht.trans (by norm_num))]
  rfl

/-- **The starts are bounded.** -/
theorem exists_start_bound (L : ℝ) (o : Bool) (i : Fin k) (P : Finset ℝ) (ε : ℝ → ℝ)
    (hP : ∀ x ∈ P, 0 < ε x ∧ ∀ s, |s - x| < ε x →
      (∀ l : ℤ, F.gap < |s - l * (2 * π)|) ∧ (s ≠ x → ∀ a, s ∉ F.partLevel o i a)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ A g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
      ∀ x ∈ P, ∀ s, |s - x| < ε x → s ≠ x → |g (F.dual i (s, partStart o))| ≤ C := by
  classical
  obtain ⟨hoc, ht, h19, hturn⟩ := partStart_spec o
  have ht1 : |partStart o| < 1 := ht.trans (by norm_num)
  set side : ℝ → Bool → ℝ := fun x r => if r then x + ε x / 2 else x - ε x / 2
  have hside : ∀ x ∈ P, ∀ r, |side x r - x| < ε x ∧ side x r ≠ x := fun x hx r => by
    have := (hP x hx).1
    cases r <;> simp only [side, Bool.false_eq_true, if_true, if_false]
    · rw [show x - ε x / 2 - x = -(ε x / 2) by ring, abs_neg, abs_of_pos (half_pos this)]
      exact ⟨half_lt_self this, by linarith⟩
    · rw [show x + ε x / 2 - x = ε x / 2 by ring, abs_of_pos (half_pos this)]
      exact ⟨half_lt_self this, by linarith⟩
  have hV : ∀ (A : Finset (Fin k)) (x : P) (r : Bool), ∃ C : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ n h, IsFlatTranslate δ h → F.IsWinding n h → ∀ g sa ta sb tb,
        F.IsArcFunction (F.family A n h) g sa ta sb tb L →
          |g (F.dual i (side x r, partStart o))| ≤ C := fun A x r => by
    obtain ⟨hgap, hlev⟩ := (hP x x.2).2 _ (hside x x.2 r).1
    refine F.exists_value_bound A (fun h => ?_) (fun j _ p hp e => ?_) ?_ L
    · obtain ⟨a, ha⟩ := (dual_mem_lower_part_iff hoc _).1 h
      exact hlev (hside x x.2 r).2 a ha
    · obtain rfl := F.dual_disjoint j i p (side x r, partStart o) (hp.trans_lt (by norm_num)) ht1 e
      have := ((F.isBand_dual j).injective p (side x r, partStart o) (hp.trans_lt (by norm_num))
        ht1 e).1
      simp only at this
      rw [this] at hp
      linarith
    · exact dual_start_notMem (F.isSmallTranslate_zero 0) A hgap (fun _ _ => by simp) o
  choose C hC using hV
  refine ⟨∑ A, ∑ x, ∑ r, |C A x r|, by positivity, ?_⟩
  filter_upwards [eventually_all.2 fun A => eventually_all.2 fun x : P =>
    eventually_all.2 fun r => hC A x r, eventually_parameter F] with δ hC' hpar n h hflat hw A g
      sa ta sb tb hg x hx s hs hne
  -- the start on the same side
  set r : Bool := decide (x < s)
  have hsame : (x < side x r ↔ x < s) := by
    have := (hP x hx).1
    rcases lt_or_gt_of_ne hne with h | h
    · have hr : r = false := decide_eq_false (not_lt.2 h.le)
      simp only [side, hr, Bool.false_eq_true, if_false]
      exact iff_of_false (by linarith) (not_lt.2 h.le)
    · have hr : r = true := decide_eq_true h
      simp only [side, hr, if_true]
      exact iff_of_true (by linarith) h
  have hseg : ∀ s' ∈ uIcc s (side x r), |s' - x| < ε x ∧ s' ≠ x := fun s' hs' => by
    obtain ⟨h₁, h₂⟩ := hside x hx r
    obtain ⟨l₁, u₁⟩ := abs_lt.1 hs
    obtain ⟨l₂, u₂⟩ := abs_lt.1 h₁
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : side x r < x := (lt_or_gt_of_ne h₂).resolve_right fun h' => by
        linarith [hsame.1 h']
      rcases mem_uIcc.1 hs' with ⟨a, b⟩ | ⟨a, b⟩ <;>
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, (show s' < x by linarith).ne⟩
    · have h' : x < side x r := hsame.2 h
      rcases mem_uIcc.1 hs' with ⟨a, b⟩ | ⟨a, b⟩ <;>
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, (show x < s' by linarith).ne'⟩
  have heq : g (F.dual i (s, partStart o)) = g (F.dual i (side x r, partStart o)) := by
    have hsub : (fun s' => F.dual i (s', partStart o)) '' uIcc s (side x r) ⊆
        (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ := by
      rintro _ ⟨s', hs', rfl⟩ (hl | hl)
      · obtain ⟨a, ha⟩ := (dual_mem_lower_part_iff hoc s').1 hl
        exact ((hP x hx).2 s' (hseg s' hs').1).2 (hseg s' hs').2 a ha
      · exact dual_start_notMem hw.isSmallTranslate A ((hP x hx).2 s' (hseg s' hs').1).1
          (hpar n h hflat).1 o hl
    exact hg.eq_of_mem_component _ (hsub ⟨_, right_mem_uIcc, rfl⟩) _
      ((isPreconnected_uIcc.image _ ((F.isBand_dual i).contMDiff.continuous.comp
        (by fun_prop)).continuousOn).subset_connectedComponentIn ⟨_, right_mem_uIcc, rfl⟩ hsub
          ⟨_, left_mem_uIcc, rfl⟩)
  rw [heq]
  refine (hC' A ⟨x, hx⟩ r n h hflat hw g sa ta sb tb hg).trans ?_
  refine ((le_abs_self _).trans ?_)
  calc |C A ⟨x, hx⟩ r| ≤ ∑ r', |C A ⟨x, hx⟩ r'| :=
        Finset.single_le_sum (f := fun r' => |C A ⟨x, hx⟩ r'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ r)
    _ ≤ ∑ x' : P, ∑ r', |C A x' r'| :=
        Finset.single_le_sum (f := fun x' : P => ∑ r', |C A x' r'|) (fun _ _ => by positivity)
          (Finset.mem_univ _)
    _ ≤ ∑ A', ∑ x' : P, ∑ r', |C A' x' r'| :=
        Finset.single_le_sum (f := fun A' => ∑ x' : P, ∑ r', |C A' x' r'|)
          (fun _ _ => by positivity) (Finset.mem_univ A)

/-- The outer part of a height outside the middle. -/
theorem exists_part {t : ℝ} (h₁ : 13 / 20 < |t|) (h₂ : |t| < 39 / 40) :
    ∃ o, ∀ t' ∈ uIcc (partStart o) t, |t' - partCenter o| < 1 / 4 ∧ |t'| < 39 / 40 := by
  obtain ⟨ha, hb⟩ := abs_lt.1 h₂
  rcases lt_abs.1 h₁ with h | h
  · refine ⟨true, fun t' ht' => ?_⟩
    simp only [partStart, if_true, mem_uIcc] at ht'
    simp only [partCenter, if_true]
    rcases ht' with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · refine ⟨false, fun t' ht' => ?_⟩
    simp only [partStart, Bool.false_eq_true, if_false, mem_uIcc] at ht'
    simp only [partCenter, Bool.false_eq_true, if_false]
    rcases ht' with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- **A line beside a radius**: the change of the function from the start. -/
theorem abs_apply_sub_start_le (hw : F.IsWinding n h) (hi : i ∈ A) {g : X → ℤ}
    {sa ta sb tb : Fin d → ℝ} {L : ℝ} (hg : F.IsArcFunction (F.family A n h) g sa ta sb tb L)
    {ρ : ℝ → ℝ} (hρm : StrictMonoOn ρ (Ioo (-39 / 40) (39 / 40)))
    (hρ : ∀ t, |t| < 39 / 40 → DifferentiableAt ℝ ρ t ∧ 0 < deriv ρ t ∧
      F.family A n h (F.idx i) (Circle.exp (ρ t)) = F.dual i (F.windAngle n h i t, t))
    {s a b : ℝ} {B : ℝ} (hs : |s| ≤ 4 * π) (hab : a ≤ b)
    (hU : ∀ t ∈ Icc a b, |t| < 39 / 40 ∧ F.dual i (s, t) ∉ circleSet F.lower)
    (haγ : F.dual i (s, a) ∉ circleSet (F.family A n h))
    (hbγ : F.dual i (s, b) ∉ circleSet (F.family A n h))
    (ha : |FloerTheory.TorsionNonvanishing.turns n a| ≤ B) (hb : |FloerTheory.TorsionNonvanishing.turns
        n b| ≤ B)
    (hend : ∀ t ∈ Icc a b, (Circle.exp (ρ t) = Circle.exp (sb (F.idx i)) ∨
      Circle.exp (ρ t) = Circle.exp (tb (F.idx i))) →
        |FloerTheory.TorsionNonvanishing.turns n t| ≤ B ∧ F.dual i (s, t) ∉ circleSet (F.family A n
            h)) :
    |g (F.dual i (s, b)) - g (F.dual i (s, a))| ≤
      3 * ((⌈L / (2 * π)⌉ + 1) * (2 * ⌈B⌉ + 10)) := by
  classical
  have hh := hw.isSmallTranslate
  have hmemI : ∀ t ∈ Icc a b, t ∈ Ioo (-39 / 40 : ℝ) (39 / 40) := fun t ht =>
    ⟨by linarith [(abs_lt.1 (hU t ht).1).1], (abs_lt.1 (hU t ht).1).2⟩
  have hinj : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, Circle.exp (ρ t) = Circle.exp (ρ t') → t = t' :=
    fun t ht t' ht' e => ((F.isBand_dual i).injective (F.windAngle n h i t, t)
      (F.windAngle n h i t', t') ((hU t ht).1.trans (by norm_num))
      ((hU t' ht').1.trans (by norm_num))
      (by rw [← (hρ t (hU t ht).1).2.2, ← (hρ t' (hU t' ht').1).2.2, e])).1
  have hends : ∀ w : ℝ, (w = sb (F.idx i) ∨ w = tb (F.idx i)) →
      ∃ p ∈ Icc a b, |FloerTheory.TorsionNonvanishing.turns n p| ≤ B ∧ F.dual i (s,
          p) ∉ circleSet (F.family A n h) ∧
        ∀ t ∈ Ioo a b, Circle.exp (ρ t) = Circle.exp w → t = p := by
    intro w hw'
    by_cases hex : ∃ t ∈ Ioo a b, Circle.exp (ρ t) = Circle.exp w
    · obtain ⟨p, hp, hpw⟩ := hex
      have hp' := Ioo_subset_Icc_self hp
      obtain ⟨h₁, h₂⟩ := hend p hp' (by rcases hw' with rfl | rfl <;> simp [hpw])
      exact ⟨p, hp', h₁, h₂, fun t ht e =>
        hinj t (Ioo_subset_Icc_self ht) p hp' (e.trans hpw.symm)⟩
    · exact ⟨a, left_mem_Icc.2 hab, ha, haγ, fun t ht e => (hex ⟨t, ht, e⟩).elim⟩
  have hstep : ∀ a' ∈ Icc a b, ∀ b' ∈ Icc a b, a' ≤ b' → |FloerTheory.TorsionNonvanishing.turns n a'| ≤ B → |FloerTheory.TorsionNonvanishing.turns n b'| ≤ B →
      F.dual i (s, a') ∉ circleSet (F.family A n h) →
      F.dual i (s, b') ∉ circleSet (F.family A n h) →
      (∀ t ∈ Ioo a' b', Circle.exp (ρ t) ≠ Circle.exp (sb (F.idx i)) ∧
        Circle.exp (ρ t) ≠ Circle.exp (tb (F.idx i))) →
      |g (F.dual i (s, b')) - g (F.dual i (s, a'))| ≤
        (⌈L / (2 * π)⌉ + 1) * (2 * ⌈B⌉ + 10) := by
    intro a' ha' b' hb' hab' hta htb haγ' hbγ' hne
    have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'.1 hb'.2
    set c := crossCount (ρ b') (sb (F.idx i)) (tb (F.idx i))
    have hconst : ∀ t ∈ Ioo a' b', crossCount (ρ t) (sb (F.idx i)) (tb (F.idx i)) = c := by
      intro t ht
      have htI := hsub (Ioo_subset_Icc_self ht)
      have hmono : ρ t ≤ ρ b' :=
        hρm.monotoneOn (hmemI t htI) (hmemI b' hb') ht.2.le
      have hzero : ∀ w, (∀ r ∈ Ico t b', Circle.exp (ρ r) ≠ Circle.exp w) →
          HS.windowCount (ρ t) (ρ b') w = 0 := fun w hw' =>
        windowCount_eq_zero_of_forall hmono fun v hv => by
          obtain ⟨r, hr, rfl⟩ := intermediate_value_Ico ht.2.le
            (fun r hr => ((hρ r (hU r (hsub ⟨ht.1.le.trans hr.1, hr.2⟩)).1).1
              ).continuousAt.continuousWithinAt) hv
          exact hw' r hr
      have e := HS.crossCount_sub_crossCount (ρ t) (ρ b') (sb (F.idx i)) (tb (F.idx i))
      rw [hzero _ fun r hr => (hne r ⟨ht.1.trans_le hr.1, hr.2⟩).1,
        hzero _ fun r hr => (hne r ⟨ht.1.trans_le hr.1, hr.2⟩).2] at e
      linarith
    have hpot := arcFunction_potential hw hi hg hρ (U := {s} ×ˢ Icc a' b')
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (fun p hp => (hU p.2 (hsub hp.2)).1)
      (fun p hp => by
        rw [show p = (s, p.2) from Prod.ext hp.1 rfl]
        exact (hU p.2 (hsub hp.2)).2)
      (c := c) (fun p hp hm => by
        rw [show p = (s, p.2) from Prod.ext hp.1 rfl] at hm
        exact hconst _ ⟨hp.2.1.lt_of_ne fun e => haγ' (e ▸ hm),
          hp.2.2.lt_of_ne fun e => hbγ' (e ▸ hm)⟩)
      (p := (s, a')) (q := (s, b')) ⟨rfl, left_mem_Icc.2 hab'⟩ ⟨rfl, right_mem_Icc.2 hab'⟩
      haγ' hbγ'
    have e : g (F.dual i (s, b')) - g (F.dual i (s, a')) =
        c * (turnIndex (F.windAngle n h i) (s, a') - turnIndex (F.windAngle n h i) (s, b')) := by
      rw [mul_sub]; linarith
    rw [e, abs_mul]
    refine mul_le_mul (abs_crossCount_le (hg.abs_upper_le _)) ?_ (abs_nonneg _)
      ((abs_nonneg c).trans (abs_crossCount_le (hg.abs_upper_le _)))
    have h₁ := abs_le.1 (abs_turnIndex_windAngle_add_le hh (i := i) hs (hU a' ha').1)
    have h₂ := abs_le.1 (abs_turnIndex_windAngle_add_le hh (i := i) hs (hU b' hb').1)
    have l₁ := abs_le.1 hta
    have l₂ := abs_le.1 htb
    have lB := Int.le_ceil B
    rw [← @Int.cast_le ℝ]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨p, hp, hpB, hpγ, hpu⟩ := hends _ (Or.inl rfl)
  obtain ⟨q, hq, hqB, hqγ, hqv⟩ := hends _ (Or.inr rfl)
  have hr : min p q ∈ Icc a b ∧ |FloerTheory.TorsionNonvanishing.turns n (min p q)| ≤ B ∧
      F.dual i (s, min p q) ∉ circleSet (F.family A n h) := by
    rcases min_choice p q with e | e <;> rw [e] <;> [exact ⟨hp, hpB, hpγ⟩; exact ⟨hq, hqB, hqγ⟩]
  have hr' : max p q ∈ Icc a b ∧ |FloerTheory.TorsionNonvanishing.turns n (max p q)| ≤ B ∧
      F.dual i (s, max p q) ∉ circleSet (F.family A n h) := by
    rcases max_choice p q with e | e <;> rw [e] <;> [exact ⟨hp, hpB, hpγ⟩; exact ⟨hq, hqB, hqγ⟩]
  have hne : ∀ t ∈ Ioo a b, t ≠ p → t ≠ q → Circle.exp (ρ t) ≠ Circle.exp (sb (F.idx i)) ∧
      Circle.exp (ρ t) ≠ Circle.exp (tb (F.idx i)) := fun t ht hp hq =>
    ⟨fun e => hp (hpu t ht e), fun e => hq (hqv t ht e)⟩
  have s₁ := hstep a (left_mem_Icc.2 hab) _ hr.1 hr.1.1 ha hr.2.1 haγ hr.2.2 fun t ht =>
    hne t ⟨ht.1, ht.2.trans_le hr.1.2⟩ (ht.2.trans_le (min_le_left p q)).ne
      (ht.2.trans_le (min_le_right p q)).ne
  have s₂ := hstep _ hr.1 _ hr'.1 min_le_max hr.2.1 hr'.2.1 hr.2.2 hr'.2.2 fun t ht =>
    hne t ⟨hr.1.1.trans_lt ht.1, ht.2.trans_le hr'.1.2⟩
      (fun e => by rcases le_total p q with h' | h' <;> simp [h', e] at ht)
      (fun e => by rcases le_total p q with h' | h' <;> simp [h', e] at ht)
  have s₃ := hstep _ hr'.1 b (right_mem_Icc.2 hab) hr'.1.2 hr'.2.1 hb hr'.2.2 hbγ fun t ht =>
    hne t ⟨hr'.1.1.trans_lt ht.1, ht.2⟩ ((le_max_left p q).trans_lt ht.1).ne'
      ((le_max_right p q).trans_lt ht.1).ne'
  rw [abs_le] at s₁ s₂ s₃ ⊢
  constructor <;> linarith

/-- **A crossing has the value of the turns**: constant jump. -/
theorem exists_pointMeasure_winding_bound (F : WindFrame X d k) (L : ℝ) :
    ∃ C : ℚ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ A g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
      ∀ i ∈ A, ∀ c : ℤ, (∀ θ, crossCount θ (sb (F.idx i)) (tb (F.idx i)) = c) →
      ∀ t : ℝ, 13 / 20 < |t| → |t| < 39 / 40 →
        F.dual i (F.windAngle n h i t, t) ∈ circleSet F.lower →
        |(pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g
          (F.dual i
              (F.windAngle n h i t, t)) : ℝ) - c * FloerTheory.TorsionNonvanishing.turns n t| ≤ C :=
              by
  classical
  choose P ε hrep hPε using fun (oi : Bool × Fin k) => F.exists_part_radius oi.1 oi.2
  choose C hC0 hC using fun (oi : Bool × Fin k) => exists_start_bound (F := F) L oi.1 oi.2 (P oi)
    (ε oi) fun x hx => ⟨(hPε oi x hx).1, (hPε oi x hx).2.2.2⟩
  set M : ℤ := (∑ oi, C oi) + (⌈L / (2 * π)⌉ + 1) * 12 + 1
  refine ⟨M + 2, ?_⟩
  filter_upwards [eventually_all.2 hC, eventually_parameter F] with δ hC' hpar n h hflat hw A g
    sa ta sb tb hg i hi c hc t ht₁ ht₂ hl
  obtain ⟨ρ, -, hρ⟩ := (hpar n h hflat).2 A i hi hw
  obtain ⟨o, ho⟩ := exists_part ht₁ ht₂
  obtain ⟨hto, -⟩ := ho t right_mem_uIcc
  obtain ⟨x, m, hxI, hxlev, hxm, hpx⟩ := exists_crossing_rep hto hl
  have hxP : x ∈ P (o, i) := hrep (o, i) x hxI hxlev
  obtain ⟨hε, hε1, -, hnear⟩ := hPε (o, i) x hxP
  set c' : ℤ := ⌊(c : ℝ) * FloerTheory.TorsionNonvanishing.turns n t⌋
  have hfl := Int.floor_le ((c : ℝ) * FloerTheory.TorsionNonvanishing.turns n t)
  have hfl' := Int.lt_floor_add_one ((c : ℝ) * FloerTheory.TorsionNonvanishing.turns n t)
  -- nearby values
  have hQ : ∀ᶠ y in 𝓝 (F.dual i (F.windAngle n h i t, t)),
      y ∈ offCurves (range ∘ F.lower) (range ∘ F.family A n h) →
        |(g y : ℝ) - c * FloerTheory.TorsionNonvanishing.turns n t| ≤ (M : ℝ) := by
    set W : Set ℝ := {t' | (|t' - partCenter o| < 1 / 4 ∧ |t'| < 39 / 40) ∧
      |FloerTheory.TorsionNonvanishing.turns n t' - FloerTheory.TorsionNonvanishing.turns n t| < 1}
    have hW : IsOpen W :=
      ((isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_abs continuous_const)).inter
        (isOpen_lt ((contDiff_turns n).continuous.sub continuous_const).abs continuous_const)
    rw [hpx]
    filter_upwards [(dual_image_mem_nhds (F := F) (isOpen_Ioo.prod hW)
      (fun p hp => (hp.2.1.2).trans (by norm_num)) (x := x) (t := t)
      (Q := Ioo (x - ε (o, i) x) (x + ε (o, i) x) ×ˢ W)
      ⟨⟨by linarith, by linarith⟩, ⟨hto, ht₂⟩, by simp⟩ i).2] with y hy hoff
    obtain ⟨⟨s, t'⟩, ⟨hs, ⟨ht'o, ht'⟩, hturn⟩, rfl⟩ := hy
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, not_or] at hoff
    have hsx : |s - x| < ε (o, i) x := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hne : s ≠ x := fun e => hoff.1 ((dual_mem_lower_part_iff ht'o s).2 (e ▸ hxlev))
    have hline : ∀ r ∈ uIcc (partStart o) t', |r - partCenter o| < 1 / 4 ∧ |r| < 39 / 40 := by
      intro r hr
      obtain ⟨h₀, h₀', -, -⟩ := partStart_spec o
      rcases mem_uIcc.1 hr with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
        exact ⟨abs_lt.2 ⟨by linarith [abs_lt.1 h₀, abs_lt.1 ht'o],
            by linarith [abs_lt.1 h₀, abs_lt.1 ht'o]⟩,
          abs_lt.2 ⟨by linarith [abs_lt.1 h₀', abs_lt.1 ht'],
            by linarith [abs_lt.1 h₀', abs_lt.1 ht']⟩⟩
    have hsstart := dual_start_notMem hw.isSmallTranslate A (i := i)
      (hnear s hsx).1 (hpar n h hflat).1 o
    have hpot := arcFunction_potential hw hi hg hρ (U := {s} ×ˢ uIcc (partStart o) t')
      (isPreconnected_singleton.prod isPreconnected_uIcc) (fun p hp => (hline p.2 hp.2).2)
      (fun p hp hm => by
        rw [show p = (s, p.2) from Prod.ext hp.1 rfl] at hm
        obtain ⟨a, ha⟩ := (dual_mem_lower_part_iff (hline p.2 hp.2).1 s).1 hm
        exact (hnear s hsx).2 hne a ha)
      (c := c) (fun p _ _ => hc _) (p := (s, t')) (q := (s, partStart o))
      ⟨rfl, right_mem_uIcc⟩ ⟨rfl, left_mem_uIcc⟩ hoff.2 hsstart
    have hstart : |g (F.dual i (s, partStart o))| ≤ C (o, i) :=
      hC' (o, i) n h hflat hw A g sa ta sb tb hg x hxP s hsx hne
    have hs4 : |s| ≤ 4 * π := by
      have := Real.pi_gt_three
      exact abs_le.2 ⟨by linarith [hs.1, hxI.1], by linarith [hs.2, hxI.2]⟩
    have h₁ := abs_turnIndex_windAngle_add_le hw.isSmallTranslate (i := i) hs4 ht'
    have h₂ := abs_turnIndex_windAngle_add_le hw.isSmallTranslate (i := i) hs4
      (partStart_spec o).2.1
    rw [(partStart_spec o).2.2.2, add_zero] at h₂
    have hcR : |(c : ℝ)| ≤ ((⌈L / (2 * π)⌉ + 1 : ℤ) : ℝ) := by
      rw [← hc 0]
      exact_mod_cast abs_crossCount_le (hg.abs_upper_le (F.idx i))
    have hCsum : (C (o, i) : ℝ) ≤ ((∑ oi, C oi : ℤ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun oi _ => hC0 oi) (Finset.mem_univ (o, i))
    have hstartR : |(g (F.dual i (s, partStart o)) : ℝ)| ≤ C (o, i) := by exact_mod_cast hstart
    set I₁ : ℝ := ((turnIndex (F.windAngle n h i) (s, t') : ℤ) : ℝ)
    set I₀ : ℝ := ((turnIndex (F.windAngle n h i) (s, partStart o) : ℤ) : ℝ)
    have hval : (g (F.dual i (s, t')) : ℝ) - c * FloerTheory.TorsionNonvanishing.turns n t =
        g (F.dual i (s, partStart o)) +
          c * (I₀ - (I₁ + FloerTheory.TorsionNonvanishing.turns n t') +
              (FloerTheory.TorsionNonvanishing.turns n t' - FloerTheory.TorsionNonvanishing.turns n t))
              := by
      have := congrArg (Int.cast : ℤ → ℝ) hpot
      push_cast at this
      linarith
    rw [hval]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hfac : |I₀ - (I₁ + FloerTheory.TorsionNonvanishing.turns n
        t') + (FloerTheory.TorsionNonvanishing.turns n t' - FloerTheory.TorsionNonvanishing.turns n t)|
        ≤ 12 := by
      rw [abs_le] at h₁ h₂ ⊢
      rw [abs_lt] at hturn
      constructor <;> linarith
    have := mul_le_mul hcR hfac (abs_nonneg _) ((abs_nonneg _).trans hcR)
    simp only [M]
    push_cast at this hcR hCsum ⊢
    linarith
  have hcross := isCrossing_windAngle hw hi ht₂ hl
  -- the mean
  have hkey := abs_pointMeasureAt_sub_le hg.eq_of_mem_component hcross (c := (c' : ℚ))
    (R := ((M + 1 : ℤ) : ℚ)) (hQ.mono fun y hy hyo => by
      have h3 : |((g y - c' : ℤ) : ℝ)| ≤ ((M + 1 : ℤ) : ℝ) := by
        have := abs_le.1 (hy hyo)
        push_cast
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h4 : |g y - c'| ≤ M + 1 := by exact_mod_cast h3
      exact_mod_cast h4)
  have h3 : |((pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g
      (F.dual i (F.windAngle n h i t, t)) : ℚ) : ℝ) - (c' : ℝ)| ≤ ((M + 1 : ℤ) : ℝ) := by
    exact_mod_cast hkey
  push_cast at h3 ⊢
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

/-- **A crossing at a bounded level has a bounded value**, if the ends of the arc have. -/
theorem exists_pointMeasure_level_bound (F : WindFrame X d k) (L : ℝ) (B : ℕ) :
    ∃ C : ℚ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ A g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
      ∀ i ∈ A, F.IsBoundedPoint A n h B (F.family A n h (F.idx i) (Circle.exp (sb (F.idx i)))) →
      F.IsBoundedPoint A n h B (F.family A n h (F.idx i) (Circle.exp (tb (F.idx i)))) →
      ∀ t : ℝ, 13 / 20 < |t| → |t| < 39 / 40 → |FloerTheory.TorsionNonvanishing.turns n t| ≤ B →
        F.dual i (F.windAngle n h i t, t) ∈ circleSet F.lower →
        |pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g
          (F.dual i (F.windAngle n h i t, t))| ≤ C := by
  classical
  choose P ε hrep hPε using fun (oi : Bool × Fin k) => F.exists_part_radius oi.1 oi.2
  choose C hC0 hC using fun (oi : Bool × Fin k) => exists_start_bound (F := F) L oi.1 oi.2 (P oi)
    (ε oi) fun x hx => ⟨(hPε oi x hx).1, (hPε oi x hx).2.2.2⟩
  set K : ℝ := ((B + 1 : ℕ) : ℝ)
  set M : ℤ := (∑ oi, C oi) + 3 * ((⌈L / (2 * π)⌉ + 1) * (2 * ⌈K⌉ + 10))
  refine ⟨M, ?_⟩
  filter_upwards [eventually_all.2 hC, eventually_parameter F] with δ hC' hpar n h hflat hw A g
    sa ta sb tb hg i hi hBs hBt t ht₁ ht₂ htB hl
  obtain ⟨ρ, hρm, hρ⟩ := (hpar n h hflat).2 A i hi hw
  obtain ⟨o, ho⟩ := exists_part ht₁ ht₂
  obtain ⟨hto, -⟩ := ho t right_mem_uIcc
  obtain ⟨x, m, hxI, hxlev, hxm, hpx⟩ := exists_crossing_rep hto hl
  have hxP : x ∈ P (o, i) := hrep (o, i) x hxI hxlev
  obtain ⟨hε, hε1, -, hnear⟩ := hPε (o, i) x hxP
  -- the ends on the arc
  set E : Set ℝ := {e | |e| < 39 / 40 ∧ (Circle.exp (ρ e) = Circle.exp (sb (F.idx i)) ∨
    Circle.exp (ρ e) = Circle.exp (tb (F.idx i)))}
  have hone : ∀ u : Circle, {e : ℝ | |e| < 39 / 40 ∧ Circle.exp (ρ e) = u}.Countable := fun u =>
    Subsingleton.countable fun e he e' he' => ((F.isBand_dual i).injective
      (F.windAngle n h i e, e) (F.windAngle n h i e', e') (he.1.trans (by norm_num))
      (he'.1.trans (by norm_num))
      (by rw [← (hρ e he.1).2.2, ← (hρ e' he'.1).2.2, he.2, he'.2])).1
  have hE : E.Countable := ((hone (Circle.exp (sb (F.idx i)))).union
    (hone (Circle.exp (tb (F.idx i))))).mono fun e he => he.2.imp (And.intro he.1) (And.intro he.1)
  set Bad : Set ℝ := (fun p : ℝ × ℤ => F.windAngle n h i p.1 + p.2 * (2 * π)) '' (E ×ˢ univ)
  have hBad : Bad.Countable := (hE.prod countable_univ).image _
  have hlev : ∀ e, |e| < 39 / 40 → (Circle.exp (ρ e) = Circle.exp (sb (F.idx i)) ∨
      Circle.exp (ρ e) = Circle.exp (tb
          (F.idx i))) → |FloerTheory.TorsionNonvanishing.turns n e| ≤ B := by
    rintro e he (h' | h')
    · exact hBs i hi e he (by rw [← h', (hρ e he).2.2])
    · exact hBt i hi e he (by rw [← h', (hρ e he).2.2])
  -- nearby values
  have hQ : ∀ᶠ y in 𝓝 (F.dual i (F.windAngle n h i t, t)),
      y ∈ offCurves (range ∘ F.lower) (range ∘ F.family A n h) → |g y| ≤ M := by
    set W : Set ℝ := {t' | (|t' - partCenter o| < 1 / 4 ∧ |t'| < 39 / 40) ∧
      |FloerTheory.TorsionNonvanishing.turns n t' - FloerTheory.TorsionNonvanishing.turns n t| < 1}
    have hW : IsOpen W :=
      ((isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_abs continuous_const)).inter
        (isOpen_lt ((contDiff_turns n).continuous.sub continuous_const).abs continuous_const)
    rw [hpx]
    filter_upwards [(dual_image_mem_nhds (F := F) (isOpen_Ioo.prod hW)
      (fun p hp => (hp.2.1.2).trans (by norm_num)) (x := x) (t := t)
      (Q := Ioo (x - ε (o, i) x) (x + ε (o, i) x) ×ˢ W)
      ⟨⟨by linarith, by linarith⟩, ⟨hto, ht₂⟩, by simp⟩ i).2] with y hy hoff
    obtain ⟨⟨s₀, t'⟩, ⟨hs₀, ⟨ht'o, ht'⟩, hturn⟩, rfl⟩ := hy
    have hhor : Continuous fun s => F.dual i (s, t') :=
      (F.isBand_dual i).contMDiff.continuous.comp (by fun_prop)
    have hop : IsOpen (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ :=
      ((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union
        (DomainBoundary.isClosed_curves (hw.isSmallTranslate.isCurveFamily A))).isOpen_compl
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (((hhor.tendsto s₀).eventually (hop.mem_nhds hoff)).and (isOpen_Ioo.mem_nhds hs₀))
    -- an angle missing the ends
    obtain ⟨s, hsBad, hd⟩ := (hBad.dense_compl ℝ).exists_dist_lt s₀ hη
    have hsb : s ∈ Metric.ball s₀ η := by rwa [Metric.mem_ball, dist_comm]
    obtain ⟨hsoff, hs⟩ := hball s hsb
    have hsame : g (F.dual i (s, t')) = g (F.dual i (s₀, t')) :=
      hg.eq_of_mem_component _ hoff _ ((((convex_ball s₀ η).isPreconnected.image _
        hhor.continuousOn).subset_connectedComponentIn ⟨s₀, Metric.mem_ball_self hη, rfl⟩
          (by rintro _ ⟨r, hr, rfl⟩; exact (hball r hr).1)) ⟨s, hsb, rfl⟩)
    rw [← hsame]
    simp only [mem_union, not_or] at hsoff
    have hsx : |s - x| < ε (o, i) x := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hne : s ≠ x := fun e => hsoff.1 ((dual_mem_lower_part_iff ht'o s).2 (e ▸ hxlev))
    obtain ⟨h₀, h₀', -, hturn₀⟩ := partStart_spec o
    have hsstart := dual_start_notMem hw.isSmallTranslate A (i := i)
      (hnear s hsx).1 (hpar n h hflat).1 o
    have hstart : |g (F.dual i (s, partStart o))| ≤ C (o, i) :=
      hC' (o, i) n h hflat hw A g sa ta sb tb hg x hxP s hsx hne
    have hs4 : |s| ≤ 4 * π := by
      have := Real.pi_gt_three
      exact abs_le.2 ⟨by linarith [hs.1, hxI.1], by linarith [hs.2, hxI.2]⟩
    have hK : (B : ℝ) + 1 = K := by simp [K]
    have hK₀ : |FloerTheory.TorsionNonvanishing.turns n (partStart o)| ≤ K := by
      rw [hturn₀, abs_zero, ← hK]; positivity
    have hK' : |FloerTheory.TorsionNonvanishing.turns n t'| ≤ K := by
      rw [abs_le] at htB ⊢
      rw [abs_lt] at hturn
      constructor <;> linarith
    have hline : ∀ r ∈ uIcc (partStart o) t',
        |r| < 39 / 40 ∧ F.dual i (s, r) ∉ circleSet F.lower := by
      intro r hr
      have hr' : |r - partCenter o| < 1 / 4 := by
        rcases mem_uIcc.1 hr with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
          exact abs_lt.2 ⟨by linarith [abs_lt.1 h₀, abs_lt.1 ht'o],
            by linarith [abs_lt.1 h₀, abs_lt.1 ht'o]⟩
      refine ⟨?_, fun hm => ?_⟩
      · rcases mem_uIcc.1 hr with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
          exact abs_lt.2 ⟨by linarith [abs_lt.1 h₀', abs_lt.1 ht'],
            by linarith [abs_lt.1 h₀', abs_lt.1 ht']⟩
      · obtain ⟨a, ha⟩ := (dual_mem_lower_part_iff hr' s).1 hm
        exact (hnear s hsx).2 hne a ha
    have hends : ∀ r, |r| < 39 / 40 → (Circle.exp (ρ r) = Circle.exp (sb (F.idx i)) ∨
        Circle.exp (ρ r) = Circle.exp (tb (F.idx i))) →
        |FloerTheory.TorsionNonvanishing.turns n r| ≤ K ∧ F.dual i (s, r) ∉ circleSet (F.family A n
            h) := fun r hr he => by
      refine ⟨(hlev r hr he).trans (by linarith), fun hm => hsBad ?_⟩
      obtain ⟨j, hj⟩ := exists_eq_windAngle_add hw.isSmallTranslate hi hr hm
      exact ⟨(r, j), ⟨⟨hr, he⟩, trivial⟩, hj.symm⟩
    have hdiff : |g (F.dual i (s, t')) - g (F.dual i (s, partStart o))| ≤
        3 * ((⌈L / (2 * π)⌉ + 1) * (2 * ⌈K⌉ + 10)) := by
      rcases le_total (partStart o) t' with hle | hle
      · rw [uIcc_of_le hle] at hline
        exact abs_apply_sub_start_le hw hi hg hρm hρ hs4 hle hline hsstart hsoff.2 hK₀ hK'
          fun r hr => hends r (hline r hr).1
      · rw [uIcc_of_ge hle] at hline
        rw [abs_sub_comm]
        exact abs_apply_sub_start_le hw hi hg hρm hρ hs4 hle hline hsoff.2 hsstart hK' hK₀
          fun r hr => hends r (hline r hr).1
    have hCsum := Finset.single_le_sum (fun oi _ => hC0 oi) (Finset.mem_univ (o, i))
    calc |g (F.dual i (s, t'))| = |(g (F.dual i (s, t')) - g (F.dual i (s, partStart o))) +
          g (F.dual i (s, partStart o))| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by simp only [M]; linarith)
  have hkey := abs_pointMeasureAt_sub_le hg.eq_of_mem_component
    (isCrossing_windAngle hw hi ht₂ hl) (c := 0) (R := (M : ℚ)) (hQ.mono fun y hy hyo => by
      rw [sub_zero]
      exact_mod_cast hy hyo)
  rwa [sub_zero] at hkey

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing
