import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.TurnLogs
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.QuarterMeans
import Canon.Lemmas.FloerAnalysis.SURG.WindingLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FixedValues

/-!
# The point measures away from the radii of the windings

A crossing of a winding with a lower circle outside the windings, or in the middle of a dual band,
is in a fixed box about a crossing of the circles without turns, in which the wound circle is the
graph of its height and the lower circle the middle radius.  So near it a function with short
arcs of jumps has the values at the four corners of the box.  These are bounded outside the
windings, and in the middle within a bound of `c n` for the jump `c` of the wound circle: along
the tip radius the middle is entered from outside across `n` turns.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_pointMeasure_outside_bound`:
  outside.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_pointMeasure_middle_bound`:
  in the middle. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand)

namespace WindFrame

open _root_.FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

omit [RiemannSurface X] in
/-- The lower circles are radii in the bands of no turns. -/
theorem exists_isRadial_windBand (A : Finset (Fin k)) (j : Fin d) :
    ∃ lev : Fin d → Set ℝ, IsRadialFamily (F.windBand A 0 j) F.lower lev := by
  by_cases hj : j ∈ range F.idx
  · obtain ⟨i, rfl⟩ := hj
    by_cases hi : i ∈ A
    · exact ⟨_, F.windBand_zero_of_mem hi ▸ F.isRadial_band _⟩
    · exact ⟨_, by rw [F.windBand_of_notMem 0 hi]; exact F.isRadial_near i⟩
  · exact ⟨_, (F.windBand_of_notMem_range A 0 hj).symm ▸ F.isRadial_band j⟩

omit [RiemannSurface X] in
/-- A point of a band with a core point on the lower circles is on them at every height. -/
theorem windBand_mem_lower_iff (A : Finset (Fin k)) (j : Fin d) {x y : ℝ} (hy : |y| < 1) :
    F.windBand A 0 j (x, y) ∈ circleSet F.lower ↔ F.windBand A 0 j (x, 0) ∈ circleSet F.lower := by
  obtain ⟨lev, hlev⟩ := F.exists_isRadial_windBand A j
  simp only [Manifold3.circleSet, mem_iUnion]
  exact exists_congr fun a =>
    (hlev.mem_iff a (x, y) hy).trans (hlev.mem_iff a (x, 0) (by simp)).symm

/-- **A box about a crossing without turns**: no other radius meets it and, for a wound circle, it
is in the middle of the dual band. -/
theorem exists_crossing_box (A : Finset (Fin k)) (j : Fin d) {x : ℝ}
    (hx : F.windBand A 0 j (x, 0) ∈ circleSet F.lower) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ s, |s - x| < ε → s ≠ x → F.windBand A 0 j (s, 0) ∉ circleSet F.lower) ∧
      ∀ i ∈ A, F.idx i = j → ∀ s y : ℝ, |s - x| < ε → |y| ≤ 1 / 2 →
        ∃ q : ℝ × ℝ, |q.2| < 1 / 2 ∧ F.windBand A 0 j (s, y) = F.dual i q := by
  obtain ⟨lev, hlev⟩ := F.exists_isRadial_windBand A j
  have hdisc : ∀ a, ∀ᶠ s in 𝓝 x, s ≠ x → F.windBand A 0 j (s, 0) ∉ range (F.lower a) := fun a => by
    by_cases ha : x ∈ lev a
    · filter_upwards [hlev.discrete a x ha] with s hs hne hm
      exact hne (hs ((hlev.mem_iff a (s, 0) (by simp)).1 hm))
    · have hcl : IsClosed (range (F.lower a)) :=
        have := F.isOfType.t2Space
        (isCompact_range (F.lower_isSmoothEmbedding a).isEmbedding.continuous).isClosed
      have hc : Continuous fun s : ℝ => F.windBand A 0 j (s, 0) :=
        (F.isBand_windBand A 0 j).contMDiff.continuous.comp (by fun_prop)
      filter_upwards [(hcl.preimage hc).isOpen_compl.mem_nhds
        (fun hm => ha ((hlev.mem_iff a (x, 0) (by simp)).1 hm))] with s hs _
      exact hs
  have hmid : ∀ i : Fin k, ∀ᶠ s in 𝓝 x, i ∈ A → F.idx i = j → ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      F.windBand A 0 j (s, y) ∈ F.dual i '' {q | |q.2| < 1 / 2} := fun i => by
    by_cases hi : i ∈ A ∧ F.idx i = j
    · obtain ⟨hi, rfl⟩ := hi
      have ho : IsOpen (F.dual i '' {q | |q.2| < 1 / 2}) :=
        (Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i _
          (isOpen_lt continuous_snd.abs continuous_const) fun p hp =>
            ⟨trivial, abs_lt.1 (lt_trans (show |p.2| < 1 / 2 from hp) (by norm_num))⟩
      have hev : ∀ᶠ s in 𝓝 x, ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          F.windBand A 0 (F.idx i) (s, y) ∈ F.dual i '' {q | |q.2| < 1 / 2} := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
        refine (F.isBand_windBand A 0 _).contMDiff.continuous.continuousAt.preimage_mem_nhds
          (ho.mem_nhds ?_)
        rw [F.windBand_zero_of_mem hi] at hx ⊢
        obtain ⟨a, ha⟩ := mem_iUnion.1 hx
        obtain ⟨q, hq, he⟩ := F.level_middle i a x
          (((F.isRadial_band _).mem_iff a (x, 0) (by simp)).1 ha) y
          (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        exact ⟨q, hq, he.symm⟩
      exact hev.mono fun s hs _ _ => hs
    · exact Eventually.of_forall fun s h₁ h₂ => absurd ⟨h₁, h₂⟩ hi
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((eventually_all.2 hdisc).and
    (eventually_all.2 hmid))
  refine ⟨ε, hε, fun s hs hne hm => ?_, fun i hi hij s y hs hy => ?_⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact (hball (show dist s x < ε from hs)).1 a hne ha
  · obtain ⟨q, hq, he⟩ := (hball (show dist s x < ε from hs)).2 i hi hij y
      ⟨by linarith [(abs_le.1 hy).1], (abs_le.1 hy).2⟩
    exact ⟨q, hq, he.symm⟩

/-- The corners of the box about a core point. -/
def boxCorner (A : Finset (Fin k)) (j : Fin d) (x ε : ℝ) (a b : Bool) : X :=
  F.windBand A 0 j (if a then x + ε / 2 else x - ε / 2, if b then 1 / 4 else -1 / 4)

/-- **The point measure in a box** from the values at the four corners. -/
theorem abs_pointMeasureAt_box_le {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}
    (hw : F.IsWinding n h) {g : X → ℤ}
    (hg : ∀ p ∈ (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ,
      ∀ q ∈ connectedComponentIn (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ p, g q = g p)
    {j : Fin d} {x ε : ℝ} (hε : 0 < ε) (hx : F.windBand A 0 j (x, 0) ∈ circleSet F.lower)
    (hlow : ∀ s, |s - x| < ε → s ≠ x → F.windBand A 0 j (s, 0) ∉ circleSet F.lower)
    (hn : ∀ s y : ℝ, |s - x| < ε → |y| ≤ 1 / 2 →
      F.windBand A n j (s, y) = F.windBand A 0 j (s, y))
    (hh : ∀ s, |h j s| < 1 / 4) {c R : ℚ}
    (hR : ∀ a b, |(g (F.boxCorner A j x ε a b) : ℚ) - c| ≤ R) :
    |pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g
      (F.windBand A 0 j (x, h j x)) - c| ≤ R := by
  have hhs := hw.isSmallTranslate
  set G := F.windBand A 0 j
  have hG := F.isBand_windBand A 0 j
  have hxx : |x - x| < ε := by simpa using hε
  have hmemγ : G (x, h j x) ∈ range (F.family A n h j) :=
    ⟨Circle.exp x, (F.family_exp A n (hhs.periodic j) x).trans (hn x _ hxx
      ((hh x).le.trans (by norm_num)))⟩
  have hp : IsCrossing (range ∘ F.lower) (range ∘ F.family A n h) (G (x, h j x)) :=
    (BP.isCrossing_iff (hhs.diagram (Fin.pos j) A (hw.isPreconnected A) F.z (hw.z_notMem A))).2
      ⟨(F.windBand_mem_lower_iff A j ((hh x).trans (by norm_num))).2 hx,
        mem_iUnion.2 ⟨j, hmemγ⟩⟩
  set C := circleSet F.lower ∪ circleSet (F.family A n h)
  -- off the axes the box is off the circles
  have hoff : ∀ s u, |s - x| < ε → s ≠ x → |u| ≤ 1 / 2 → u ≠ h j s → G (s, u) ∉ C := by
    intro s u hs hne hu hus
    rintro (hl | hm)
    · exact hlow s hs hne ((F.windBand_mem_lower_iff A j (hu.trans_lt (by norm_num))).1 hl)
    · obtain ⟨j', v, hv⟩ := mem_iUnion.1 hm
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
      rw [F.family_exp A n (hhs.periodic j'), ← hn s u hs hu] at hv
      obtain rfl := F.windBand_disjoint A n (p := (θ, h j' θ)) (q := (s, u)) (hhs.abs_lt _ _)
        (hu.trans_lt (by norm_num)) hv
      obtain ⟨h₁, l, hl⟩ := (F.isBand_windBand A n j').injective (θ, h j' θ) (s, u)
        (hhs.abs_lt _ _) (hu.trans_lt (by norm_num)) hv
      simp only at h₁ hl
      refine hus ?_
      rw [← h₁, show θ = s + l * (2 * π) by linarith]
      exact (hhs.periodic j').int_mul l s
  -- each side quarter is in the region of its corner
  have hside : ∀ (a b : Bool) (s u : ℝ),
      s ∈ (if a then Ioo x (x + ε) else Ioo (x - ε) x) →
      u ∈ (if b then Ioo (h j s) (1 / 2) else Ioo (-1 / 2) (h j s)) →
      g (G (s, u)) = g (F.boxCorner A j x ε a b) := by
    intro a b s u hs hu
    set S : Set ℝ := if a then Ioo x (x + ε) else Ioo (x - ε) x
    set e : ℝ := if b then 1 / 2 else -1 / 2
    set K : Set X := (fun r : ℝ × ℝ => G (r.1, h j r.1 + r.2 * (e - h j r.1))) '' (S ×ˢ Ioo 0 1)
    have hK : IsPreconnected K := by
      refine ((show IsPreconnected S by cases a <;> exact isPreconnected_Ioo).prod
        isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
      have := (hhs.contDiff j).continuous
      exact hG.contMDiff.continuous.comp (by fun_prop)
    have hKC : K ⊆ Cᶜ := by
      rintro _ ⟨⟨r, l⟩, ⟨hr, hl0, hl1⟩, rfl⟩
      have hb := abs_lt.1 (hh r)
      have hne : e - h j r ≠ 0 := by
        cases b <;> simp only [e, Bool.false_eq_true, if_true, if_false] <;>
          intro h0 <;> linarith
      refine hoff r _ ?_ ?_ ?_ ?_
      · cases a <;> exact abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · cases a
        · exact hr.2.ne
        · exact hr.1.ne'
      · simp only
        cases b <;> simp only [e, Bool.false_eq_true, if_true, if_false] <;>
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      · simp only
        intro h0
        exact mul_ne_zero hl0.ne' hne (by linarith)
    have hmem : ∀ r v, r ∈ S → v ∈ (if b then Ioo (h j r) (1 / 2) else Ioo (-1 / 2) (h j r)) →
        G (r, v) ∈ K := fun r v hr hv => by
      have hb := abs_lt.1 (hh r)
      refine ⟨(r, (v - h j r) / (e - h j r)), ⟨hr, ?_⟩, ?_⟩
      · cases b <;> simp only [e, Bool.false_eq_true, if_true, if_false] at hv ⊢
        · constructor
          · exact div_pos_of_neg_of_neg (by linarith [hv.2]) (by linarith)
          · rw [div_lt_one_of_neg (by linarith)]
            linarith [hv.1]
        · constructor
          · exact div_pos (by linarith [hv.1]) (by linarith)
          · rw [div_lt_one (by linarith)]
            linarith [hv.2]
      · have hne : e - h j r ≠ 0 := by
          cases b <;> simp only [e, Bool.false_eq_true, if_true, if_false] <;>
            intro h0 <;> linarith
        simp only
        rw [div_mul_cancel₀ _ hne, add_sub_cancel]
    have hc0 := hmem s u hs hu
    refine hg _ (hKC ?_) _ (hK.subset_connectedComponentIn ?_ hKC hc0)
    all_goals
      refine hmem _ _ ?_ ?_
      · cases a <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
          exact ⟨by linarith, by linarith⟩
      · have hb := abs_lt.1 (hh (if a then x + ε / 2 else x - ε / 2))
        cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
          exact ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  refine abs_pointMeasureAt_sub_le hg hp ?_
  have hnh : G '' (Ioo (x - ε) (x + ε) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) ∈ 𝓝 (G (x, h j x)) :=
    ((Isotopy.isBandSystem (fun l => F.isBand_windBand A 0 l)
      (fun l m p q => F.windBand_disjoint A 0)).isOpen_image j _
        (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
          ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩).mem_nhds
      ⟨(x, h j x), ⟨⟨by linarith, by linarith⟩, by linarith [(abs_lt.1 (hh x)).1],
        by linarith [(abs_lt.1 (hh x)).2]⟩, rfl⟩
  filter_upwards [hnh] with y hy hyo
  obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := hy
  replace hyo : G (s, u) ∉ C := hyo
  simp only at hs hu
  have hu1 : |u| < 1 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsne : s ≠ x := fun e => hyo (Or.inl (e ▸ (F.windBand_mem_lower_iff A j hu1).2 hx))
  have hune : u ≠ h j s := fun e => hyo (Or.inr (mem_iUnion.2 ⟨j, Circle.exp s, by
    rw [F.family_exp A n (hhs.periodic j), ← e, hn s u (abs_lt.2 ⟨by linarith [hs.1],
      by linarith [hs.2]⟩) (abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩)]⟩))
  rw [hside (decide (x < s)) (decide (h j s < u)) s u ?_ ?_]
  · exact hR _ _
  · rcases lt_or_gt_of_ne hsne with h' | h'
    · simp [not_lt.2 h'.le, hs.1, h']
    · simp [h', hs.2]
  · rcases lt_or_gt_of_ne hune with h' | h'
    · simp [not_lt.2 h'.le, hu.1, h']
    · simpa [h'] using hu.2

/-- The core points of no turns on the lower circles are finitely many in a period. -/
theorem finite_core_crossings (A : Finset (Fin k)) (j : Fin d) :
    {x ∈ Ico (0 : ℝ) (2 * π) | F.windBand A 0 j (x, 0) ∈ circleSet F.lower}.Finite := by
  have hz := F.isSmallTranslate_zero 0
  have hfin := finite_curves_inter F.isCurveFamily_lower (hz.isCurveFamily A)
    (hz.crosses_lower_family A)
  refine Set.Finite.of_finite_image (f := fun x => F.windBand A 0 j (x, 0)) (hfin.subset ?_)
    fun x hx y hy e => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.2, mem_iUnion.2 ⟨j, Circle.exp x, F.family_exp A 0 (h := 0) (fun _ => rfl) x⟩⟩
  · obtain ⟨-, l, hl⟩ := (F.isBand_windBand A 0 j).injective (x, 0) (y, 0) (by simp) (by simp) e
    exact eq_of_mem_Ico hx.1 hy.1 hl

/-- The corners of a box are off the circles without turns. -/
theorem boxCorner_notMem {A : Finset (Fin k)} {j : Fin d} {x ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ s, |s - x| < ε → s ≠ x → F.windBand A 0 j (s, 0) ∉ circleSet F.lower) (a b : Bool) :
    F.boxCorner A j x ε a b ∉ circleSet F.lower ∪ circleSet (F.family A 0 0) := by
  set s : ℝ := if a then x + ε / 2 else x - ε / 2
  set y : ℝ := if b then 1 / 4 else -1 / 4
  have hy : |y| < 1 ∧ y ≠ 0 := by cases b <;> norm_num [y]
  have hs : |s - x| < ε ∧ s ≠ x := by
    cases a <;> simp only [s, Bool.false_eq_true, if_true, if_false] <;>
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun h => by linarith⟩
  rintro (hl | hm)
  · exact hlow s hs.1 hs.2 ((F.windBand_mem_lower_iff A j hy.1).1 hl)
  · obtain ⟨j', v, hv⟩ := mem_iUnion.1 hm
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    rw [F.family_exp A 0 (h := 0) fun _ => rfl] at hv
    obtain rfl := F.windBand_disjoint A 0 (p := (θ, 0)) (q := (s, y)) (by simp) hy.1 hv
    exact hy.2 ((F.isBand_windBand A 0 j').injective (θ, 0) (s, y) (by simp) hy.1 hv).1.symm

/-- **The point measures outside the windings are bounded.** -/
theorem exists_pointMeasure_outside_bound (L : ℝ) :
    ∃ C : ℚ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ A g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
      ∀ p ∈ circleSet F.lower ∩ circleSet (F.family A n h),
        (∀ i ∈ A, ∀ q : ℝ × ℝ, |q.2| ≤ 19 / 20 → F.dual i q ≠ p) →
        |pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g p| ≤ C := by
  classical
  set T : Finset (Fin k) → Fin d → Finset ℝ := fun A j => (F.finite_core_crossings A j).toFinset
  have hbox : ∀ A : Finset (Fin k), ∀ j, ∀ x ∈ T A j,
      ∃ ε : ℝ, 0 < ε ∧ ∀ s, |s - x| < ε → s ≠ x → F.windBand A 0 j (s, 0) ∉ circleSet F.lower :=
    fun A j x hx => by
      obtain ⟨ε, hε, h₁, -⟩ := F.exists_crossing_box A j ((Set.Finite.mem_toFinset _).1 hx).2
      exact ⟨ε, hε, h₁⟩
  choose! ε hε hlow using hbox
  have hone : ∀ A : Finset (Fin k), ∀ j, (∀ i ∈ A, F.idx i ≠ j) → ∀ x ∈ T A j, ∀ a b,
      ∃ C : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
        ∀ g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
          |g (F.boxCorner A j x (ε A j x) a b)| ≤ C := fun A j hj x hx a b => by
    have hoff := F.boxCorner_notMem (hε A j x hx) (hlow A j x hx) a b
    refine F.exists_value_bound A (fun h => hoff (Or.inl h)) (fun i hi q hq he => ?_)
      (fun h => hoff (Or.inr h)) L
    exact hj i hi (F.eq_idx_of_windBand_eq_dual (by cases b <;> norm_num)
      (hq.trans_lt (by norm_num)) he.symm).symm
  choose! C hC using hone
  obtain ⟨R, hR⟩ := Finite.bddAbove_range
    fun p : (A : Finset (Fin k)) × (j : Fin d) × T A j × Bool × Bool =>
      C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hle : ∀ A j, ∀ x ∈ T A j, ∀ a b, C A j x a b ≤ R := fun A j x hx a b =>
    hR ⟨⟨A, j, ⟨x, hx⟩, a, b⟩, rfl⟩
  refine ⟨R, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_all.2 fun A : Finset (Fin k) => eventually_all.2 fun j : Fin d =>
      eventually_imp_distrib_left.2 fun hj : ∀ i ∈ A, F.idx i ≠ j =>
      (T A j).eventually_all.2 fun x hx => eventually_all.2 fun a => eventually_all.2 fun b =>
        hC A j hj x hx a b] with δ hδ hC n h hf hw A g sa ta sb tb hg p hp hpout
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hp.2
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hh := hw.isSmallTranslate
  rw [F.family_exp A n (hh.periodic j)] at hu
  -- the circle is not wound
  have hj : ∀ i ∈ A, F.idx i ≠ j := by
    rintro i hi rfl
    rw [F.windBand_of_mem n hi, comp_apply] at hu
    by_cases hq : ∀ q : ℝ × ℝ, |q.2| < 19 / 20 → F.dual i q ≠ F.band (F.idx i) (θ, h (F.idx i) θ)
    · rw [F.twist_eq_self n i hq] at hu
      obtain ⟨a, ha⟩ := mem_iUnion.1 hp.1
      rw [← hu] at ha
      obtain ⟨q, hq', he⟩ := F.level_middle i a θ
        (((F.isRadial_band _).mem_iff a (θ, h _ θ) (hh.abs_lt _ _)).1 ha) _ (hh.abs_lt _ θ)
      exact hpout i hi q (by linarith) (he.symm.trans hu)
    · push Not at hq
      obtain ⟨q, hq, he⟩ := hq
      rw [← he, F.twist_dual n i (hq.trans (by norm_num))] at hu
      exact hpout i hi (q.1 + turnShift n q.2, q.2) hq.le hu
  rw [F.windBand_eq_zero_of_forall_ne (n := n) hj] at hu
  obtain ⟨m, hm⟩ := exists_add_mem_Ico θ
  set x := θ + m * (2 * π)
  have hpx : p = F.windBand A 0 j (x, h j x) := by
    rw [show h j x = h j θ from (hh.periodic j).int_mul m θ,
      (F.isBand_windBand A 0 j).periodic_int, hu]
  have hxT : x ∈ T A j := (Set.Finite.mem_toFinset _).2 ⟨hm,
    (F.windBand_mem_lower_iff A j (hh.abs_lt j x)).1 (hpx ▸ hp.1)⟩
  rw [hpx, ← sub_zero (pointMeasureAt _ _ _ _)]
  refine F.abs_pointMeasureAt_box_le hw hg.eq_of_mem_component (hε A j x hxT)
    ((Set.Finite.mem_toFinset _).1 hxT).2 (hlow A j x hxT)
    (fun s y _ _ => by rw [F.windBand_eq_zero_of_forall_ne (n := n) hj])
    (fun s => ((hf j).2.2 s).1.trans_lt hδ.2) fun a b => ?_
  rw [sub_zero]
  exact_mod_cast (hC A j hj x hxT a b n h hf hw g sa ta sb tb hg).trans (hle A j x hxT a b)

/-- **The start of a middle**: on the tip radius just inside the middle the value is `c n` up to a
bound. -/
theorem exists_middle_start_bound (A : Finset (Fin k)) {i : Fin k} (hi : i ∈ A) (L : ℝ) :
    ∃ C : ℚ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
      ∀ c : ℤ, (∀ θ, crossCount θ (sb (F.idx i)) (tb (F.idx i)) = c) →
        |(g (F.dual i (F.tip i, -3 / 5)) : ℚ) - c * n| ≤ C := by
  have hoff : ∀ {n : ℤ} {h : Fin d → ℝ → ℝ}, F.IsSmallTranslate n h → ∀ (m : ℤ) (t : ℝ),
      t ∈ Ioo (-39 / 40 : ℝ) (-1 / 2) → FloerTheory.TorsionNonvanishing.turns n t = m →
      F.dual i (F.tip i, t) ∉ circleSet F.lower ∪ circleSet (F.family A n h) := by
    intro n h hh m t ht hm
    rintro (hl | hγ)
    · exact F.dual_near_notMem_lower ⟨by linarith [ht.1], ht.2⟩ (fun a => F.tip_notMem i a) hl
    · have habs : |t| < 39 / 40 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine hh.dual_notMem_family habs (fun _ l hl => ?_) (fun h' => absurd hi h') hγ
      have hw := hh.abs_windAngle_sub_lt (i := i) habs
      have hg := F.tip_gap i (l + m)
      rw [turnShift, hm] at hw
      push_cast at hg
      rw [hl, show F.windAngle n h i t + l * (2 * π) - (l + m) * (2 * π) =
        F.windAngle n h i t - 2 * π * m by ring] at hg
      exact absurd hg hw.le.not_gt
  obtain ⟨C, hC⟩ := F.exists_value_bound A (q := F.dual i (F.tip i, -24 / 25))
    (fun h => hoff (F.isSmallTranslate_zero 0) 0 _ (by norm_num) (by simp) (Or.inl h))
    (fun l _ r hr he => by
      obtain rfl := F.dual_disjoint l i r _ (hr.trans_lt (by norm_num)) (by norm_num) he
      have e := ((F.isBand_dual l).injective r (F.tip l, -24 / 25) (hr.trans_lt (by norm_num))
        (by norm_num) he).1
      simp only at e
      rw [e] at hr
      norm_num at hr)
    (fun h => hoff (F.isSmallTranslate_zero 0) 0 _ (by norm_num) (by simp) (Or.inr h)) L
  set B : ℝ := L / (2 * π) + 2
  set u : ℝ := |F.tip i| / (2 * π) + F.gap / (2 * π)
  refine ⟨C + (⌈B⌉ * (2 * ⌈2 * u + 1⌉) : ℤ), ?_⟩
  filter_upwards [hC] with δ hC n h hf hw g sa ta sb tb hg c hc
  have hh := hw.isSmallTranslate
  obtain ⟨ρ, hA⟩ := hw.exists_isWoundArc A i hi
  have hJ : F.IsArcJump (F.family A n h) i (F.windAngle n h i) ρ g 1 1 fun _ => c :=
    ⟨hg.eq_of_mem_component, fun r hr hlr =>
      hc (ρ r) ▸ hg.hasJump_upper _ _ (by rw [hA.apply_exp r hr]; exact hlr),
      fun a _ b _ _ => by simp⟩
  have h0 : FloerTheory.TorsionNonvanishing.turns n (-24 / 25) = (0 :
      ℤ) := by simpa using turns_of_le (n := n) (by norm_num)
  have h1 : FloerTheory.TorsionNonvanishing.turns n (-3 / 5) = n := turns_middle (by norm_num) (by
      norm_num)
  have key := hJ.potential hA (hh.isCurveFamily A) (U := {F.tip i} ×ˢ Ioo (-39 / 40 : ℝ) (-1 / 2))
    (isPreconnected_singleton.prod isPreconnected_Ioo) (fun p hp => hp.2)
    (fun p hp hl => F.dual_near_notMem_lower (x := p.1) ⟨by linarith [hp.2.1], hp.2.2⟩
      (fun a => by rw [mem_singleton_iff.1 hp.1]; exact F.tip_notMem i a) hl)
    (fun _ _ _ => rfl) (p := (F.tip i, -24 / 25)) (q := (F.tip i, -3 / 5))
    ⟨rfl, by norm_num, by norm_num⟩ ⟨rfl, by norm_num, by norm_num⟩
    (fun h' => hoff hh 0 _ (by norm_num) h0 (Or.inr h'))
    (fun h' => hoff hh n _ (by norm_num) h1 (Or.inr h'))
  have hu : ∀ t, |t| < 39 / 40 → |(turnIndex (F.windAngle n h i) (F.tip i, t) :
      ℝ) + FloerTheory.TorsionNonvanishing.turns n t| ≤
      2 * u + 1 := fun t ht => by
    have hg' := div_nonneg F.gap_pos.le Real.two_pi_pos.le
    have ht' := div_nonneg (abs_nonneg (F.tip i)) Real.two_pi_pos.le
    refine abs_turnIndex_add_le ?_ ?_
    · simp only [u]
      rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      nlinarith [Real.two_pi_pos]
    · refine (hh.abs_windAngle_sub_lt ht).le.trans ?_
      simp only [u]
      rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne']
      linarith [abs_nonneg (F.tip i)]
  have e₀ := hu (-24 / 25) (by norm_num)
  have e₁ := hu (-3 / 5) (by norm_num)
  rw [h0] at e₀
  rw [h1] at e₁
  set I₀ := turnIndex (F.windAngle n h i) (F.tip i, -24 / 25)
  set I₁ := turnIndex (F.windAngle n h i) (F.tip i, -3 / 5)
  have hI₀ : |I₀| ≤ ⌈2 * u + 1⌉ := by
    have : |(I₀ : ℝ)| ≤ (⌈2 * u + 1⌉ : ℝ) := by
      rw [Int.cast_zero, add_zero] at e₀
      exact e₀.trans (Int.le_ceil _)
    exact_mod_cast this
  have hI₁ : |I₁ + n| ≤ ⌈2 * u + 1⌉ := by
    have : |((I₁ + n : ℤ) : ℝ)| ≤ (⌈2 * u + 1⌉ : ℝ) := by
      push_cast
      exact e₁.trans (Int.le_ceil _)
    exact_mod_cast this
  have hcB : |c| ≤ ⌈B⌉ := by
    have h' := (FloerAnalysis.SpinClass.abs_crossCount_le 0 (sb (F.idx i)) (tb (F.idx i))).trans
      (add_le_add_left (div_le_div_of_nonneg_right (hg.abs_upper_le _) Real.two_pi_pos.le) 2)
    rw [hc 0] at h'
    have : |(c : ℝ)| ≤ (⌈B⌉ : ℝ) := h'.trans (le_trans (by simp only [B]; linarith) (Int.le_ceil _))
    exact_mod_cast this
  have hval := hC n h hf hw g sa ta sb tb hg
  have hb : |g (F.dual i (F.tip i, -3 / 5)) - c * n| ≤ C + ⌈B⌉ * (2 * ⌈2 * u + 1⌉) := by
    rw [show g (F.dual i (F.tip i, -3 / 5)) - c * n =
      g (F.dual i (F.tip i, -24 / 25)) + c * (I₀ - (I₁ + n)) by linarith]
    refine (abs_add_le _ _).trans (add_le_add hval ?_)
    rw [abs_mul]
    exact mul_le_mul hcB ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
      ((abs_nonneg _).trans hcB)
  exact_mod_cast hb

/-- **The point measures in the middles** are the jump times `n`, up to a bound. -/
theorem exists_pointMeasure_middle_bound (L : ℝ) :
    ∃ C : ℚ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ A g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
      ∀ i ∈ A, ∀ c : ℤ, (∀ θ, crossCount θ (sb (F.idx i)) (tb (F.idx i)) = c) →
      ∀ t : ℝ, |t| ≤ 13 / 20 → F.dual i (F.windAngle n h i t, t) ∈ circleSet F.lower →
        |pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g
          (F.dual i (F.windAngle n h i t, t)) - c * n| ≤ C := by
  classical
  set T : Finset (Fin k) → Fin k → Finset ℝ :=
    fun A i => (F.finite_core_crossings A (F.idx i)).toFinset
  have hbox : ∀ A : Finset (Fin k), ∀ i ∈ A, ∀ x ∈ T A i, ∃ ε : ℝ, 0 < ε ∧
      (∀ s, |s - x| < ε → s ≠ x → F.windBand A 0 (F.idx i) (s, 0) ∉ circleSet F.lower) ∧
      ∀ s y : ℝ, |s - x| < ε → |y| ≤ 1 / 2 →
        ∃ q : ℝ × ℝ, |q.2| < 1 / 2 ∧ F.windBand A 0 (F.idx i) (s, y) = F.dual i q :=
    fun A i hi x hx => by
      obtain ⟨ε, hε, h₁, h₂⟩ :=
        F.exists_crossing_box A (F.idx i) ((Set.Finite.mem_toFinset _).1 hx).2
      exact ⟨ε, hε, h₁, h₂ i hi rfl⟩
  choose! ε hε hlow hmid using hbox
  choose! C₀ hC₀ using fun A : Finset (Fin k) => fun i : Fin k => fun hi : i ∈ A =>
    F.exists_middle_start_bound A hi L
  have hone : ∀ A : Finset (Fin k), ∀ i ∈ A, ∀ x ∈ T A i, ∀ a b,
      ∃ C : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
        ∀ g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
          |g (F.boxCorner A (F.idx i) x (ε A i x) a b) - g (F.dual i (F.tip i, -3 / 5))| ≤ C :=
    fun A i hi x hx a b => by
      set M : Set X := F.dual i '' {p | |p.2| < 13 / 20}
      have hMo : IsOpen M := (Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i _
        (isOpen_lt continuous_snd.abs continuous_const) fun p hp =>
          ⟨trivial, abs_lt.1 (lt_trans (show |p.2| < 13 / 20 from hp) (by norm_num))⟩
      refine F.exists_difference_bound A hMo (F.isPreconnected_dual_middle i _)
        (fun l _ r hr hr' => ?_) ?_ ⟨(F.tip i, -3 / 5), by norm_num, rfl⟩
        (F.boxCorner_notMem (hε A i hi x hx) (hlow A i hi x hx) a b) ?_ L
      · rintro ⟨q, hq, he⟩
        obtain rfl := F.dual_disjoint i l q r ((show |q.2| < 13 / 20 from hq).trans (by norm_num))
          (hr'.trans_lt (by norm_num)) he
        rw [← ((F.isBand_dual i).injective q r ((show |q.2| < 13 / 20 from hq).trans (by norm_num))
          (hr'.trans_lt (by norm_num)) he).1] at hr
        exact lt_asymm hq hr
      · obtain ⟨q, hq, he⟩ := hmid A i hi x hx (if a then x + ε A i x / 2 else x - ε A i x / 2)
          (if b then 1 / 4 else -1 / 4) (by
            have := hε A i hi x hx
            cases a <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
              exact abs_lt.2 ⟨by linarith, by linarith⟩)
          (by cases b <;> norm_num)
        exact ⟨q, show |q.2| < 13 / 20 by linarith, he.symm⟩
      · have hz := F.isSmallTranslate_zero 0
        rintro (hl | hγ)
        · exact F.dual_near_notMem_lower ⟨by norm_num, by norm_num⟩ (fun a => F.tip_notMem i a) hl
        · refine hz.dual_notMem_family (by norm_num) (fun _ l hl => ?_) (fun h' => absurd hi h') hγ
          have hw := hz.abs_windAngle_sub_lt (i := i) (t := -3 / 5) (by norm_num)
          have hg := F.tip_gap i l
          simp [turnShift] at hw
          rw [hl, add_sub_cancel_right] at hg
          exact absurd hg hw.le.not_gt
  choose! C hC using hone
  obtain ⟨R₀, hR₀⟩ := Finite.bddAbove_range fun p : Finset (Fin k) × Fin k => C₀ p.1 p.2
  obtain ⟨R, hR⟩ := Finite.bddAbove_range
    fun p : (A : Finset (Fin k)) × (i : Fin k) × T A i × Bool × Bool =>
      C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hle : ∀ A i, ∀ x ∈ T A i, ∀ a b, C A i x a b ≤ R := fun A i x hx a b =>
    hR ⟨⟨A, i, ⟨x, hx⟩, a, b⟩, rfl⟩
  have hle₀ : ∀ A i, C₀ A i ≤ R₀ := fun A i => hR₀ ⟨⟨A, i⟩, rfl⟩
  refine ⟨R + R₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_all.2 fun A => eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
      (hC₀ A i hi).and ((T A i).eventually_all.2 fun x hx => eventually_all.2 fun a =>
        eventually_all.2 fun b => hC A i hi x hx a b)]
    with δ hδ hev n h hf hw A g sa ta sb tb hg i hi c hc t ht hlow'
  obtain ⟨hstart, hcorner⟩ := hev A i hi
  have hh := hw.isSmallTranslate
  have ht' : |t| < 39 / 40 := ht.trans_lt (by norm_num)
  obtain ⟨u, hu⟩ := (hh.radius_mem i t ht').2
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand_band _).periodic_graph (hh.periodic _)) θ]
    at hu
  obtain ⟨m, hm⟩ := exists_add_mem_Ico θ
  set x := θ + m * (2 * π)
  have hpx : F.dual i (F.windAngle n h i t, t) = F.windBand A 0 (F.idx i) (x, h (F.idx i) x) := by
    rw [show h (F.idx i) x = h (F.idx i) θ from (hh.periodic _).int_mul m θ,
      (F.isBand_windBand A 0 _).periodic_int, F.windBand_zero_of_mem hi, hu, windAngle, turnShift,
      turns_middle (by linarith [(abs_le.1 ht).1]) (abs_le.1 ht).2, mul_comm (2 * π) (n : ℝ),
      (F.isBand_dual i).periodic_int]
  have hxT : x ∈ T A i := (Set.Finite.mem_toFinset _).2 ⟨hm,
    (F.windBand_mem_lower_iff A _ (hh.abs_lt _ x)).1 (hpx ▸ hlow')⟩
  rw [hpx]
  refine F.abs_pointMeasureAt_box_le hw hg.eq_of_mem_component (hε A i hi x hxT)
    ((Set.Finite.mem_toFinset _).1 hxT).2 (hlow A i hi x hxT)
    (fun s y hs hy => ?_) (fun s => ((hf _).2.2 s).1.trans_lt hδ.2) fun a b => ?_
  · obtain ⟨q, hq, he⟩ := hmid A i hi x hxT s y hs hy
    rw [he]
    rw [F.windBand_zero_of_mem hi] at he
    rw [F.windBand_of_mem n hi, comp_apply, he,
      F.twist_dual_middle n i (hq.le.trans (by norm_num))]
  · have h₁ := hcorner x hxT a b n h hf hw g sa ta sb tb hg
    have h₁' : |((g (F.boxCorner A (F.idx i) x (ε A i x) a b) : ℚ) -
        g (F.dual i (F.tip i, -3 / 5)))| ≤ R := by
      exact_mod_cast h₁.trans (hle A i x hxT a b)
    exact (abs_sub_le _ (g (F.dual i (F.tip i, -3 / 5)) : ℚ) _).trans
      (add_le_add h₁' ((hstart n h hf hw g sa ta sb tb hg c hc).trans (hle₀ A i)))

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
