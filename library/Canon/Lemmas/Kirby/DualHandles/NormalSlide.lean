/-
Links that round the two positions of a slide are related by a self-map of the ring.
-/
import Canon.Lemmas.Kirby.DualHandles.NormalMeridian
import Canon.Lemmas.Kirby.DualHandles.RoundedStrands
import Canon.Lemmas.Kirby.DualHandles.SlidPolygon
import Canon.Lemmas.Kirby.DualHandles.SlideRounding
import Canon.Lemmas.Knot.Reparam

/-!
# Slides of polygons

A polygon in normal position is rounded to a link with the circle as first component and smooth
strands, the polygon after a slide to the link with the slid smooth strands and equal elsewhere.
The slide of the ring carries the first link to the second, so the classes of the two polygons
are related.

## Main results

* `Kirby.DualHandles.IsSlide.isRingRelated`.
-/

open Real PolyLink Knot Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ} {u u' : Fin (n + 1) → List IntPoint} {strands : List (Strand n)}
  {a b : Strand n → ℝ} {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3}

namespace StrandGaps

/-- Points of replaced paths: outside the box or on an arc. -/
theorem substitute_cases (hu : IsNormal u strands) (hg : StrandGaps B q strands a b)
    (hq : Realises (realLink u) B γ q) {F : Strand n → ℝ → R3} (hF : StrandArcs strands F)
    (A : ℝ → R3) (i : Fin n) (t : ℝ) :
    (¬InBox (substitute q strands a b F A i.succ t)) ∨
      ∃ s ∈ strands, s.comp = i ∧ ∃ m : ℤ, |strandLevel s.up (a s) (b s) (t - m * (2 * π))| ≤ 1 ∧
        substitute q strands a b F A i.succ t =
          F s (strandLevel s.up (a s) (b s) (t - m * (2 * π))) := by
  rcases hg.mem_or_not_inBox hu hq i t with ⟨s, hs, rfl, m, hm⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨s, hs, rfl, m, (abs_strandLevel_lt hm).le,
      hg.substitute_of_mem hq hF hs m ⟨hm.1.le, hm.2.le⟩⟩
  · rw [hg.substitute_of_notMem hq hF h1]
    exact Or.inl h2

/-- Links near a replaced path with strands near the centre have radius above one half, and off
the middles of the strands radius above `3/5` or a height above `13/100000`. -/
theorem exists_room (hu : IsNormal u strands) (hg : StrandGaps B q strands a b)
    (hq : Realises (realLink u) B γ q) {F : Strand n → ℝ → R3} (hF : StrandArcs strands F)
    (hsmall : ∀ s ∈ strands, ∀ σ, |σ| ≤ 1 → F s σ 0 ^ 2 + F s σ 1 ^ 2 < 8 / 25) {A : ℝ → R3}
    (hAc : Continuous A) (hper : Function.Periodic A (2 * π)) :
    ∃ ε, 0 < ε ∧ ∀ (i : Fin n) (t : ℝ) (Y : R3),
      ‖Y - substitute q strands a b F A i.succ t‖ ≤ ε →
        1 / 2 < ‖zPart (ringSphere Y)‖ ∧
          (t ∉ arcTimes strands a b i.succ →
            3 / 5 < ‖zPart (ringSphere Y)‖ ∨ 13 / 100000 < |Y 2|) := by
  set p := substitute q strands a b F A with hp
  have hr : Continuous fun Y : R3 => ‖zPart (ringSphere Y)‖ := by
    simp only [ringSphere_eq_swapPairs]
    exact (contDiff_zPart.continuous.comp (Manifold.swapPairs.continuous.comp
      (continuous_subtype_val.comp Knot.contMDiff_stereoInv.continuous))).norm
  have hz : Continuous fun Y : R3 => |Y 2| := by fun_prop
  have hV : IsOpen {Y : R3 | 1 / 2 < ‖zPart (ringSphere Y)‖} := isOpen_lt continuous_const hr
  have hU : IsOpen {Y : R3 | 3 / 5 < ‖zPart (ringSphere Y)‖ ∨ 13 / 100000 < |Y 2|} :=
    (isOpen_lt continuous_const hr).union (isOpen_lt continuous_const hz)
  have hc := hg.continuous_substitute hq hF hAc
  have hpper := periodic_substitute (a := a) (b := b) (strands := strands) (F := F) hq hper
  have key : ∀ i : Fin n, ∃ e, 0 < e ∧ ∀ (t : ℝ) (Y : R3), ‖Y - p i.succ t‖ ≤ e →
      1 / 2 < ‖zPart (ringSphere Y)‖ ∧ (t ∉ arcTimes strands a b i.succ →
        3 / 5 < ‖zPart (ringSphere Y)‖ ∨ 13 / 100000 < |Y 2|) := by
    intro i
    obtain ⟨e, he, hsub⟩ := ((hpper i.succ).compact_of_continuous Real.two_pi_pos.ne'
      (hc i.succ)).exists_thickening_subset_open hV (by
        rintro _ ⟨t, rfl⟩
        rcases hg.substitute_cases hu hq hF A i t with h | ⟨s, hs, -, m, hl, e⟩
        · exact lt_trans (by norm_num) (three_fifths_lt_of_not_inBox h)
        · show 1 / 2 < ‖zPart (ringSphere (p i.succ t))‖
          rw [hp, e]
          exact half_lt_norm_zPart (hsmall s hs _ hl))
    have hK : IsCompact (p i.succ '' (Icc 0 (2 * π) \ arcTimes strands a b i.succ)) :=
      (isCompact_Icc.diff (arcTimes_props strands a b i.succ).1).image (hc i.succ)
    obtain ⟨e', he', hsub'⟩ := hK.exists_thickening_subset_open hU (by
        rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
        rcases hg.substitute_cases hu hq hF A i t with h | ⟨s, hs, hsc, m, hl, e⟩
        · exact Or.inl (three_fifths_lt_of_not_inBox h)
        · refine Or.inr ?_
          simp only [arcTimes, Fin.cases_succ, Set.mem_ofPred_eq] at ht
          push Not at ht
          have h78 := ht s hs hsc m
          rw [hp, e, hF.eq_vert s hs _ (le_trans (by norm_num) h78) hl]
          simp only [vertPoint, Matrix.cons_val]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
          linarith)
    refine ⟨min e e' / 2, half_pos (lt_min he he'), fun t Y hY => ⟨hsub ?_, fun ht => hsub' ?_⟩⟩
    · exact Metric.mem_thickening_iff.2 ⟨_, mem_range_self t, by
        rw [dist_eq_norm]; linarith [min_le_left e e']⟩
    · set t₀ := toIcoMod Real.two_pi_pos 0 t with ht₀
      have ht₀' : t₀ + (toIcoDiv Real.two_pi_pos 0 t : ℝ) * (2 * π) = t := by
        rw [ht₀, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
      have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      rw [zero_add] at hmem
      refine Metric.mem_thickening_iff.2 ⟨p i.succ t₀,
        ⟨t₀, ⟨⟨hmem.1, hmem.2.le⟩, fun h => ht ?_⟩, rfl⟩, ?_⟩
      · rw [← ht₀']
        exact ((arcTimes_props strands a b i.succ).2 t₀ _).2 h
      · have ep := (hpper i.succ).int_mul (toIcoDiv Real.two_pi_pos 0 t) t₀
        rw [ht₀', ← hp] at ep
        rw [dist_eq_norm, ← ep]
        linarith [min_le_right e e', half_pos (lt_min he he')]
  choose e he he' using key
  obtain ⟨c, hc0, hcle⟩ := Knot.exists_pos_forall_le_of_finite e he
  exact ⟨c, hc0, fun i t Y h => he' i t Y (h.trans (hcle i))⟩

end StrandGaps

/-- **Slides of polygons.**  Links that round the polygons before and after a slide are related
by a self-map of the ring. -/
theorem IsSlide.isRingRelated {ccw : Bool} (h : IsSlide u u' strands ccw)
    (hP : (realLink u).Embedded) (hP' : (realLink u').Embedded)
    {L L' : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)} (hL : IsRoundedBy (realLink u) L)
    (hL' : IsRoundedBy (realLink u') L') : IsRingRelated L L' := by
  obtain ⟨B, γ, q, hq, hN⟩ := hL
  obtain ⟨B'', γ'', q'', hq'', hN'⟩ := hL'
  have hu := h.normal
  obtain ⟨a, b, hg⟩ := exists_strandGaps hu hq
  have hγ := hq.pos 0
  -- the circle
  have hα : realLink u 0 = [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)] := by
    rw [realLink, hu.alpha, map_alphaSquare]
  obtain ⟨θ, hθs, hθd, hθ2π, δ, hδ, hθ⟩ := hq.exists_round_square hα
  set C : ℝ → R3 := fun t => circlePt (θ t) with hC
  have hCs : ContDiff ℝ ∞ C := contDiff_euclidean.2 fun j => by
    fin_cases j
    · simpa [hC] using hθs.cos
    · simpa [hC] using hθs.sin
    · simpa [hC] using contDiff_const
  have hCper : Function.Periodic C (2 * π) := fun t => by simp [hC, hθ2π, circlePt]
  have hAA : ∀ w ∈ Icc (0 : ℝ) 1, LocDir (fun t => (1 - w) • q 0 t + w • C t) δ ∧
      (∀ t, ((1 - w) • q 0 t + w • C t) 2 = 0 ∧
        9 / 20 ≤ ((1 - w) • q 0 t + w • C t) 0 ^ 2 + ((1 - w) • q 0 t + w • C t) 1 ^ 2 ∧
        ((1 - w) • q 0 t + w • C t) 0 ^ 2 + ((1 - w) • q 0 t + w • C t) 1 ^ 2 < 121 / 25) ∧
      ∀ s t, (1 - w) • q 0 s + w • C s = (1 - w) • q 0 t + w • C t →
        ∃ k : ℤ, s - t = k * (2 * π) := fun w hw => by
    obtain ⟨k1, k2, k3⟩ := hθ w hw
    refine ⟨k1, fun t => ⟨(k2 t).1, (k2 t).2, ?_⟩, k3⟩
    rw [← norm_sq_horiz, horiz_add, horiz_smul, horiz_smul]
    have hc1 : ‖horiz (C t)‖ ≤ 1 := by
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 (le_of_eq ?_)
      rw [norm_sq_horiz]
      simp [hC]
    have : ‖(1 - w) • horiz (q 0 t) + w • horiz (C t)‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hw.2), Real.norm_of_nonneg hw.1]
      nlinarith [mul_le_mul_of_nonneg_left (sq_le_one_of_alpha hu hq t) (sub_nonneg.2 hw.2),
        mul_le_mul_of_nonneg_left hc1 hw.1]
    nlinarith [norm_nonneg ((1 - w) • horiz (q 0 t) + w • horiz (C t))]
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsub : ∀ w : ℝ, w ∈ Icc (0 : ℝ) 1 → 1 - w ∈ Icc (0 : ℝ) 1 := fun w hw =>
    ⟨by linarith [hw.2], by linarith [hw.1]⟩
  obtain ⟨hC1, hC2, hC3⟩ := hAA 1 hone
  simp only [sub_self, zero_smul, one_smul, zero_add] at hC1 hC2 hC3
  -- the class before
  set F₀ : Strand n → ℝ → R3 := fun s => s.smoothArc with hF₀
  set F₁ : Strand n → ℝ → R3 := fun s σ => handR3 ccw (s.slidArc σ) with hF₁
  have hp₀ : NearIso (substitute q strands a b F₀ C) L := by
    refine hg.nearIso_step hu hq hP (F := fun s => vertPoint s.x) (A := q 0)
      (fun w hw => hu.strandArcs_round hw) hδ (hq.continuous 0) hCs.continuous (hq.periodic 0)
      hCper hAA ?_
    rwa [hg.substitute_vert hu hq]
  -- the class after
  have hp₁ : NearIso (substitute q strands a b F₁ C) L' := by
    have hpoly := hu.strandArcs_poly.hand ccw
    have hA0 : ∀ t, q 0 t 2 = 0 ∧ 9 / 20 ≤ q 0 t 0 ^ 2 + q 0 t 1 ^ 2 ∧
        q 0 t 0 ^ 2 + q 0 t 1 ^ 2 < 121 / 25 := fun t => by
      simpa using (hAA 0 ⟨le_rfl, zero_le_one⟩).2.1 t
    have hR := h.realises_substitute hg hq (hg.injective_substitute hu hq hP hpoly hA0
      fun s t e => (hq.injective hP 0 0 s t e).2)
    have h1 := hR.nearIso_of_realises hq'' hP' hN'
    have h2 : NearIso (substitute q strands a b (fun s σ => handR3 ccw (s.flatArc σ)) C) L' := by
      refine hg.nearIso_step hu hq hP (fun w hw => ?_) hδ (hq.continuous 0) hCs.continuous
        (hq.periodic 0) hCper hAA h1
      simpa only [sub_sub_cancel, add_comm] using hu.strandArcs_straighten ccw (hsub w hw)
    refine hg.nearIso_step hu hq hP (fun w hw => ?_) hδ hCs.continuous hCs.continuous hCper hCper
      (fun w _ => ?_) h2
    · simpa only [sub_sub_cancel, add_comm] using hu.strandArcs_flatten ccw (hsub w hw)
    · simp only [← add_smul, sub_add_cancel, one_smul]
      exact ⟨hC1, hC2, hC3⟩
  have hF₀a : StrandArcs strands F₀ := by simpa using hu.strandArcs_round hone
  have hF₁a : StrandArcs strands F₁ := hu.strandArcs_slid.hand ccw
  have hx := fun s (hs : s ∈ strands) => (hu.strand_mem s hs).1
  have hF₀s : ∀ s ∈ strands, ContDiff ℝ ∞ (F₀ s) := fun s hs =>
    contDiff_blendPoint contDiff_const (fun _ => by
      intro e
      have := (sq_strand_mem (hx s hs)).1
      rw [e] at this
      norm_num at this) fun _ => by
      nlinarith [(sq_strand_mem (hx s hs)).2, norm_nonneg ((s.x / 1000000 : ℝ) : ℂ)]
  have hF₁s : ∀ s ∈ strands, ContDiff ℝ ∞ (F₁ s) := fun s hs => by
    have hsl : ContDiff ℝ ∞ s.slidArc := contDiff_blendPoint (contDiff_slideFlat (hx s hs))
      (fun σ e => by
        have := (norm_sq_slideFlat_mem (hx s hs) σ).1
        rw [e] at this
        norm_num at this)
      (fun σ => by
        nlinarith [(norm_sq_slideFlat_mem (hx s hs) σ).2, norm_nonneg (slideFlat s.x σ)])
    have hco := contDiff_euclidean.1 hsl
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · simpa [hF₁] using hco 0
    · cases ccw
      · simpa [hF₁] using (hco 1).neg
      · simpa [hF₁] using hco 1
    · simpa [hF₁] using hco 2
  obtain ⟨ε₀, hε₀, hroom₀⟩ := hg.exists_room hu hq hF₀a (fun s hs σ hσ =>
    sq_horiz_blendPoint_lt hσ (sq_strand_mem (hx s hs))) hCs.continuous hCper
  obtain ⟨ε₁, hε₁, hroom₁⟩ := hg.exists_room hu hq hF₁a (fun s hs σ hσ => by
    have := sq_horiz_blendPoint_lt hσ (norm_sq_slideFlat_mem (hx s hs) σ)
    cases ccw <;> simpa [hF₁, Strand.slidArc] using this) hCs.continuous hCper
  obtain ⟨η₀, hη₀, H₀⟩ := hg.exists_rounded hu hq hP hF₀a hF₀s hCs hCper hδ hC1 hC2 hC3 hp₀ hε₀
  obtain ⟨η₁, hη₁, H₁⟩ := hg.exists_rounded hu hq hP hF₁a hF₁s hCs hCper hδ hC1 hC2 hC3 hp₁ hε₁
  obtain ⟨η, hη, hηle₀, hηle₁, hηγ⟩ : ∃ η, 0 < η ∧ η ≤ η₀ ∧ η ≤ η₁ ∧ η ≤ γ / 16 :=
    ⟨min (min η₀ η₁) (γ / 16), lt_min (lt_min hη₀ hη₁) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  obtain ⟨L₀, hiso₀, hn₀, heq₀, hmol₀⟩ := H₀ φ hηle₀
  obtain ⟨L₁, hiso₁, hn₁, heq₁, hmol₁⟩ := H₁ φ hηle₁
  -- off the middles the two paths agree
  have hagree : ∀ (i : Fin n), ∀ t ∉ arcTimes strands a b i.succ, ∀ y, |y - t| < φ.rOut →
      substitute q strands a b F₀ C i.succ y = substitute q strands a b F₁ C i.succ y := by
    intro i t ht y hy
    rcases hg.mem_or_not_inBox hu hq i y with ⟨s, hs, rfl, m, hm⟩ | ⟨h1, -⟩
    · rw [hg.substitute_of_mem hq hF₀a hs m ⟨hm.1.le, hm.2.le⟩,
        hg.substitute_of_mem hq hF₁a hs m ⟨hm.1.le, hm.2.le⟩]
      set σ := strandLevel s.up (a s) (b s) (y - m * (2 * π)) with hσ
      rcases le_or_gt (13 / 50 : ℝ) |σ| with h' | h'
      · exact (handR3_slid_eq_smooth ccw (hx s hs) h' (abs_strandLevel_lt hm).le).symm
      · exfalso
        simp only [arcTimes, Fin.cases_succ, Set.mem_ofPred_eq] at ht
        push Not at ht
        have hgap := (hg.isGap s hs).gap_le (hq.breaks _)
        have hd : 0 < b s - a s := sub_pos.2 (hg.isGap s hs).2.2.1
        have e := strandLevel_sub s.up (a s) (b s) (y - m * (2 * π)) (t - m * (2 * π))
        rw [sub_sub_sub_cancel_right, ← hσ] at e
        have hty : |t - y| / (b s - a s) ≤ 1 / 16 := by
          rw [div_le_iff₀ hd, abs_sub_comm]
          linarith [show φ.rOut = η from rfl]
        have h3 := abs_sub_abs_le_abs_sub (strandLevel s.up (a s) (b s) (t - m * (2 * π))) σ
        rw [e, abs_mul, abs_div, abs_of_pos hd,
          show |if s.up then (2 : ℝ) else -2| = 2 by cases s.up <;> simp] at h3
        linarith [ht s hs rfl m]
    · rw [hg.substitute_of_notMem hq hF₀a h1, hg.substitute_of_notMem hq hF₁a h1]
  obtain ⟨Φ, hfix, hmove⟩ := exists_slideMap ccw
  have hhalf₀ := fun i t => hroom₀ i t _ (hn₀ i.succ t)
  have hhalf₁ := fun i t => hroom₁ i t _ (hn₁ i.succ t)
  have hcarry : Carries Φ L₀ L₁ := fun i t => by
    have hsolid := (mem_ring_iff_of_half_le (hhalf₀ i t).1.le).2 (norm_ringSphere _).le
    by_cases ht : t ∈ arcTimes strands a b i.succ
    · rw [heq₀ _ _ ht] at hsolid ⊢
      rw [heq₁ _ _ ht]
      simp only [arcTimes, Fin.cases_succ, Set.mem_ofPred_eq] at ht
      obtain ⟨s, hs, rfl, m, hm⟩ := ht
      have hI := mem_Icc_of_abs_strandLevel_le (hg.isGap s hs).2.2.1 (hm.le.trans (by norm_num))
      rw [hg.substitute_of_mem hq hF₀a hs m hI] at hsolid ⊢
      rw [hg.substitute_of_mem hq hF₁a hs m hI]
      set σ := strandLevel s.up (a s) (b s) (t - m * (2 * π))
      simp only [hF₀, hF₁] at hsolid ⊢
      rcases le_or_gt |σ| (1 / 2 : ℝ) with h' | h'
      · exact hmove s.x (hx s hs) σ h'
      · have h1 : |σ| ≤ 1 := hm.le.trans (by norm_num)
        rw [handR3_slid_eq_smooth ccw (hx s hs) (le_trans (by norm_num) h'.le) h1]
        refine hfix _ hsolid (Or.inr ?_)
        rw [Strand.smoothArc, blendPoint_two]
        have := le_abs_combineHeight (a := 0) ⟨le_rfl, zero_le_one⟩
          (N := ‖((s.x / 1000000 : ℝ) : ℂ)‖ ^ 2)
          ⟨by linarith [(sq_strand_mem (hx s hs)).1], by linarith [(sq_strand_mem (hx s hs)).2]⟩
          h'.le h1
        rw [sub_zero, one_mul, zero_mul, add_zero] at this
        linarith
    · have e : L₁ i.succ t = L₀ i.succ t := by
        rw [hmol₀ _ _ ht, hmol₁ _ _ ht]
        exact (mollify_congr φ (hagree i t ht)).symm
      rw [e]
      exact hfix _ hsolid (((hhalf₀ i t).2 ht).imp le_of_lt le_of_lt)
  -- the circle at its standard parameter
  have hzero : ∀ {G : Strand n → ℝ → R3} {M : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)},
      (∀ i, ∀ t ∈ arcTimes strands a b i, M i t = substitute q strands a b G C i t) →
      ∀ t, M 0 t = circlePt (θ t) := fun {G M} he t => by
    rw [he 0 t (by simp [arcTimes])]
    rfl
  obtain ⟨M₀, hM₀, hM₀c, hM₀s⟩ := exists_reparam_circle hθs hθd hθ2π (hzero heq₀)
  obtain ⟨M₁, hM₁, hM₁c, hM₁s⟩ := exists_reparam_circle hθs hθd hθ2π (hzero heq₁)
  refine ⟨M₀, M₁, Φ, hiso₀.trans hM₀, ⟨hM₀c, fun i t => ?_⟩, fun i t => ?_,
    ⟨hM₁c, fun i t => ?_⟩, hM₁.symm.trans hiso₁.symm⟩
  · rw [hM₀s]
    exact (hhalf₀ i t).1
  · rw [hM₀s, hM₁s]
    exact hcarry i t
  · rw [hM₁s]
    exact (hhalf₁ i t).1

end Kirby.DualHandles

end
