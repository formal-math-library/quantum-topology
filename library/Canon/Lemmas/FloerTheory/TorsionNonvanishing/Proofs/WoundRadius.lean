/-
The potential beside the radii of the windings and the point measures on one radius.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcFunction
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcPotential
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Domains
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.QuarterMeans
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Crossings on the radii of the windings

In the outer quarters of a dual band the lower circles are radii, and beside one of them a
function with arcs of jumps has the potential of the wound circle.  So when its jump is constant,
the point measures at two crossings of one radius differ by the jump times the levels.

## Main results

* `FloerAnalysis.pointMeasureAt_of_sides`: the point measure from the values on the four sides.
* `FloerTheory.TorsionNonvanishing.WindFrame.arcFunction_potential`: the potential in a dual band.
* `FloerTheory.TorsionNonvanishing.WindFrame.pointMeasureAt_sub_of_levels`: one radius.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FloerAnalysis

/-- **The point measure from the sides**: if near a crossing the function is on the four quarters
the sum of values attached to the sides of the two families, it is half the sum of these values. -/
theorem pointMeasureAt_of_sides {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}
    {f : S → ℤ} {p : S}
    (hf : ∀ x ∉ curveUnion a ∪ curveUnion b,
      ∀ y ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ x, f y = f x)
    (hp : IsCrossing a b p) {U : Set S} (hU : U ∈ 𝓝 p) {P Q : Bool → Set S}
    (hPo : ∀ i, IsOpen (P i)) (hQo : ∀ i, IsOpen (Q i))
    (hPd : Disjoint (P false) (P true)) (hQd : Disjoint (Q false) (Q true))
    (hPA : ∀ i, Disjoint (P i) (curveUnion a)) (hQB : ∀ i, Disjoint (Q i) (curveUnion b))
    (hP : ∀ y ∈ U, y ∉ curveUnion a → ∃ i, y ∈ P i)
    (hQ : ∀ y ∈ U, y ∉ curveUnion b → ∃ i, y ∈ Q i)
    (hPc : ∀ i, p ∈ closure (P i)) (hQc : ∀ i, p ∈ closure (Q i)) {u v : Bool → ℤ}
    (h : ∀ i j, ∀ y ∈ U, y ∈ P i → y ∈ Q j → y ∉ curveUnion a ∪ curveUnion b → f y = u i + v j) :
    pointMeasureAt a b f p = ((u false + u true + v false + v true : ℤ) : ℚ) / 2 := by
  classical
  obtain ⟨c, hc, -, hcU⟩ := exists_isCrossingChart_of_germ (Classical.choose_spec hp) hU
    (A' := curveUnion a) (B' := curveUnion b) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  set φ : ℂ → S := fun z => (c.symm z : S)
  have hφc : ContinuousOn φ (Metric.ball 0 1) :=
    continuous_subtype_val.comp_continuousOn (hc.1 ▸ c.continuousOn_symm)
  -- each half disc is on one side
  have half : ∀ (C : Set S) (R : Bool → Set S) (K : Set ℂ), (∀ i, IsOpen (R i)) →
      Disjoint (R false) (R true) → (∀ y ∈ U, y ∉ C → ∃ i, y ∈ R i) → IsPreconnected K →
      K ⊆ Metric.ball 0 1 → (∀ z ∈ K, φ z ∉ C) → K.Nonempty → ∃ i, φ '' K ⊆ R i := by
    intro C R K hRo hRd hR hK hKb hKC hKn
    have hsub : φ '' K ⊆ R false ∪ R true := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := hR _ (hcU z (hKb hz)) (hKC z hz)
      cases i <;> [exact Or.inl hi; exact Or.inr hi]
    rcases (hK.image φ (hφc.mono hKb)).subset_or_subset (hRo false) (hRo true) hRd hsub with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  have hnhds : φ '' Metric.ball 0 1 ∈ 𝓝 p := by
    have h0 : IsOpen (c.symm '' Metric.ball 0 1) := by
      rw [← hc.1, c.symm_image_target_eq_source]
      exact c.open_source
    refine IsOpen.mem_nhds ?_ ⟨0, Metric.mem_ball_self one_pos, hc.2.1⟩
    have := isOpen_univ.isOpenMap_subtype_val _ h0
    rwa [image_image] at this
  have sides : ∀ (C : Set S) (R : Bool → Set S) (pr : ℂ → ℝ),
      (∀ s : Bool,
        IsPreconnected (Metric.ball (0 : ℂ) 1 ∩ {z | if s then 0 < pr z else pr z < 0})) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ∈ C ↔ pr z = 0) →
      (∀ i, IsOpen (R i)) → Disjoint (R false) (R true) → (∀ i, Disjoint (R i) C) →
      (∀ y ∈ U, y ∉ C → ∃ i, y ∈ R i) → (∀ i, p ∈ closure (R i)) →
      ∃ σ : Bool → Bool, Injective σ ∧
        ∀ s : Bool, ∀ z ∈ Metric.ball (0 : ℂ) 1, (if s then 0 < pr z else pr z < 0) →
          φ z ∈ R (σ s) := by
    intro C R pr hK hC hRo hRd hRC hR hRc
    have hh : ∀ s : Bool, ∃ i, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (if s then 0 < pr z else pr z < 0) → φ z ∈ R i := fun s => by
      rcases (Metric.ball (0 : ℂ) 1 ∩ {z | if s then 0 < pr z else pr z < 0}).eq_empty_or_nonempty
        with he | hne
      · exact ⟨false, fun z hz hs => absurd (he.subset ⟨hz, hs⟩) (notMem_empty z)⟩
      · obtain ⟨i, hi⟩ := half C R _ hRo hRd hR (hK s) inter_subset_left
          (fun z hz hzC => by
            have h0 := (hC z hz.1).1 hzC
            have h1 := hz.2
            cases s <;> simp [h0] at h1) hne
        exact ⟨i, fun z hz hs => hi ⟨z, ⟨hz, hs⟩, rfl⟩⟩
    choose σ hσ using hh
    refine ⟨σ, ?_, hσ⟩
    have huniq : ∀ (i j : Bool) (y : S), y ∈ R i → y ∈ R j → i = j := fun i j y hi hj => by
      cases i <;> cases j
      exacts [rfl, absurd hj (disjoint_left.1 hRd hi), absurd hi (disjoint_left.1 hRd hj), rfl]
    have hsurj : Surjective σ := fun i => by
      obtain ⟨y, ⟨z, hz, rfl⟩, hyR⟩ := mem_closure_iff_nhds.1 (hRc i) _ hnhds
      have hz0 : pr z ≠ 0 := fun h0 =>
        disjoint_left.1 (hRC i) hyR ((hC z hz).2 h0)
      rcases lt_or_gt_of_ne hz0 with hneg | hpos
      · exact ⟨false, huniq _ _ _ (hσ false z hz (by simpa using hneg)) hyR⟩
      · exact ⟨true, huniq _ _ _ (hσ true z hz (by simpa using hpos)) hyR⟩
    exact Finite.injective_iff_surjective.2 hsurj
  have him : ∀ s : Bool,
      IsPreconnected (Metric.ball (0 : ℂ) 1 ∩ {z | if s then 0 < z.im else z.im < 0}) := fun s => by
    cases s
    · exact ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected
    · exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hre : ∀ s : Bool,
      IsPreconnected (Metric.ball (0 : ℂ) 1 ∩ {z | if s then 0 < z.re else z.re < 0}) := fun s => by
    cases s
    · exact ((convex_ball _ _).inter (convex_halfSpace_re_lt 0)).isPreconnected
    · exact ((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).isPreconnected
  obtain ⟨σ, hσi, hσ⟩ := sides _ P Complex.im him (fun z hz => (hc.2.2 z hz).1) hPo hPd hPA hP hPc
  obtain ⟨τ, hτi, hτ⟩ := sides _ Q Complex.re hre (fun z hz => (hc.2.2 z hz).2) hQo hQd hQB hQ hQc
  set m : ZMod 4 → ℂ := fun j => (1 + Complex.I) / 2 * Complex.I ^ j.val with hm
  have hval : ∀ (j : ZMod 4) (s r : Bool), (if s then 0 < (m j).im else (m j).im < 0) →
      (if r then 0 < (m j).re else (m j).re < 0) →
      f (quadrantPoint c j) = u (σ s) + v (τ r) := fun j s r hs hr => by
    have hb := Manifold3.sector_subset_ball j (CornerChart.middle_mem_sector j)
    exact h _ _ _ (hcU _ hb) (hσ s _ hb hs) (hτ r _ hb hr)
      (hc.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
  have hv : ((1 : ZMod 4)).val = 1 ∧ ((2 : ZMod 4)).val = 2 ∧ ((3 : ZMod 4)).val = 3 :=
    ⟨rfl, rfl, rfl⟩
  have e0 := hval 0 true true (by norm_num [m]) (by norm_num [m])
  have e1 := hval 1 true false (by norm_num [m, hv.1]) (by norm_num [m, hv.1])
  have e2 := hval 2 false false (by norm_num [m, hv.2.1, pow_succ])
    (by norm_num [m, hv.2.1, pow_succ])
  have e3 := hval 3 false true (by norm_num [m, hv.2.2, pow_succ])
    (by norm_num [m, hv.2.2, pow_succ])
  rw [BP.pointMeasureAt_eq_of_chart hf hc,
    show ∑ j, (f (quadrantPoint c j) : ℚ) = f (quadrantPoint c 0) + f (quadrantPoint c 1) +
      f (quadrantPoint c 2) + f (quadrantPoint c 3) from Fin.sum_univ_four _, e0, e1, e2, e3]
  have hpair : ∀ (w : Bool → ℤ) (e : Bool → Bool), Injective e →
      w (e false) + w (e true) = w false + w true := fun w e he => by
    cases h0 : e false <;> cases h1 : e true
    · exact absurd (he (h0.trans h1.symm)) Bool.false_ne_true
    · rfl
    · exact add_comm _ _
    · exact absurd (he (h0.trans h1.symm)) Bool.false_ne_true
  push_cast
  have hu := congrArg (Int.cast : ℤ → ℚ) (hpair u σ hσi)
  have hw := congrArg (Int.cast : ℤ → ℚ) (hpair v τ hτi)
  push_cast at hu hw
  linarith

end FloerAnalysis

namespace FloerTheory.TorsionNonvanishing.WindFrame

open FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- The middle height of one of the two outer parts of a dual band, the far one for `true`. -/
def partCenter (o : Bool) : ℝ :=
  if o then 3 / 4 else -3 / 4

/-- A height of the part outside the windings. -/
def partStart (o : Bool) : ℝ :=
  if o then 24 / 25 else -24 / 25

/-- The angles of the lower circles in the part. -/
def partLevel (o : Bool) (i : Fin k) (a : Fin d) : Set ℝ :=
  if o then F.farLevel i a else F.nearLevel i a

variable {F} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} {i : Fin k} {o : Bool}

/-- In an outer part the lower circles are radii. -/
theorem isRadial_part (o : Bool) (i : Fin k) :
    IsRadialFamily (subBand (F.dual i) (partCenter o) (1 / 4)) F.lower (F.partLevel o i) := by
  cases o
  · exact F.isRadial_near i
  · exact F.isRadial_far i

/-- In coordinates. -/
theorem dual_mem_lower_part_iff {t : ℝ} (ht : |t - partCenter o| < 1 / 4) (x : ℝ) :
    F.dual i (x, t) ∈ circleSet F.lower ↔ ∃ a, x ∈ F.partLevel o i a := by
  have hu : |4 * (t - partCenter o)| < 1 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  rw [Manifold3.circleSet, mem_iUnion]
  refine exists_congr fun a => ?_
  rw [← (isRadial_part o i).mem_iff a (x, 4 * (t - partCenter o)) hu, subBand]
  rw [show (1 / 4 : ℝ) * (4 * (t - partCenter o)) + partCenter o = t by ring]

/-- The start is in the part, outside the windings and short of the edge. -/
theorem partStart_spec (o : Bool) : |partStart o - partCenter o| < 1 / 4 ∧
    |partStart o| < 39 / 40 ∧ 19 / 20 < |partStart o| ∧ ∀ n, turns n (partStart o) = 0 := by
  cases o <;> simp only [partStart, partCenter, Bool.false_eq_true, if_true, if_false]
  · exact ⟨by norm_num [abs_lt], by norm_num, by norm_num, fun n => turns_of_le (by norm_num)⟩
  · exact ⟨by norm_num [abs_lt], by norm_num, by norm_num, fun n => turns_of_ge (by norm_num)⟩

/-- The levels of a part are outside the gap. -/
theorem gap_lt_partLevel {a : Fin d} {x : ℝ} (hx : x ∈ F.partLevel o i a) (l : ℤ) :
    F.gap < |x - l * (2 * π)| := by
  cases o
  · exact F.near_gap i a x hx l
  · exact F.far_gap i a x hx l

/-- A level has a translate by periods in the first period. -/
theorem exists_part_rep {x : ℝ} (hx : ∃ a, x ∈ F.partLevel o i a) :
    ∃ m : ℤ, x + m * (2 * π) ∈ Ico 0 (2 * π) ∧ ∃ a, x + m * (2 * π) ∈ F.partLevel o i a := by
  obtain ⟨m, hm⟩ := exists_add_mem_Ico x
  obtain ⟨a, ha⟩ := hx
  have hb : IsBand (subBand (F.dual i) (partCenter o) (1 / 4)) :=
    isBand_subBand (F.isBand_dual i) (by norm_num) (by cases o <;> norm_num [partCenter])
  exact ⟨m, hm, a, ((isRadial_part o i).add_int_mul_mem_iff hb a x m).2 ha⟩

variable (F) in
/-- A level has a neighbourhood without another level, outside the gap. -/
theorem exists_part_radius (o : Bool) (i : Fin k) :
    ∃ (P : Finset ℝ) (ε : ℝ → ℝ), (∀ x, x ∈ Ico 0 (2 * π) → (∃ a, x ∈ F.partLevel o i a) → x ∈ P) ∧
      ∀ x ∈ P, 0 < ε x ∧ ε x ≤ 1 ∧ x ∈ Icc 0 (2 * π) ∧ ∀ s, |s - x| < ε x →
        (∀ l : ℤ, F.gap < |s - l * (2 * π)|) ∧ (s ≠ x → ∀ a, s ∉ F.partLevel o i a) := by
  classical
  have hcl : ∀ a, IsClosed (F.partLevel o i a) := fun a => by
    have e : F.partLevel o i a = (fun s => F.dual i (s, partCenter o)) ⁻¹' range (F.lower a) := by
      ext s
      rw [mem_preimage, ← (isRadial_part o i).mem_iff a (s, 0) (by simp), subBand]
      simp
    rw [e]
    have := F.isOfType.t2Space
    exact ((isCompact_range (F.lower_isSmoothEmbedding a).isEmbedding.continuous).isClosed).preimage
      ((F.isBand_dual i).contMDiff.continuous.comp (by fun_prop))
  have hfin : ∀ a, (F.partLevel o i a ∩ Icc (-1) (2 * π + 1)).Finite := fun a => by
    obtain ⟨T, hT, hsub⟩ := (isCompact_Icc.inter_left (hcl a)).elim_nhds_subcover
      (fun x => {y | y ∈ F.partLevel o i a → y = x})
      fun x hx => (isRadial_part o i).discrete a x hx.1
    refine (T.finite_toSet).subset fun y hy => ?_
    obtain ⟨x, hxT, hxy⟩ := mem_iUnion₂.1 (hsub hy)
    exact (hxy hy.1) ▸ hxT
  set T : Set ℝ := ⋃ a, F.partLevel o i a ∩ Icc (-1) (2 * π + 1)
  have hTfin : T.Finite := finite_iUnion hfin
  have hε : ∀ x ∈ T ∩ Icc 0 (2 * π), ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ s, |s - x| < ε →
      (∀ l : ℤ, F.gap < |s - l * (2 * π)|) ∧ (s ≠ x → ∀ a, s ∉ F.partLevel o i a) := fun x hx => by
    obtain ⟨a, ha, -⟩ := mem_iUnion.1 hx.1
    have hπ := Real.pi_gt_three
    have hgap : ∀ᶠ s in 𝓝 x, F.gap < |s| ∧ F.gap < |s - 2 * π| := by
      have h0 := gap_lt_partLevel ha 0
      have h1 := gap_lt_partLevel ha 1
      simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_one, one_mul] at h0 h1
      exact ((continuous_abs.tendsto x).eventually (lt_mem_nhds h0)).and
        (((continuous_id.sub continuous_const).abs.tendsto x).eventually (lt_mem_nhds h1))
    have hother : ∀ᶠ s in 𝓝 x, s ∈ (T \ {x})ᶜ :=
      (hTfin.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hgap.and hother)
    refine ⟨min η (1 / 2), lt_min hη one_half_pos, (min_le_right _ _).trans one_half_lt_one.le,
      fun s hs => ?_⟩
    obtain ⟨⟨g0, g1⟩, hs'⟩ :=
      hball (show dist s x < η by rw [Real.dist_eq]; exact hs.trans_le (min_le_left _ _))
    have hs2 := abs_lt.1 (hs.trans_le (min_le_right _ _))
    refine ⟨fun l => ?_, fun hne a hsa => hs' ⟨mem_iUnion.2 ⟨a, hsa,
      by linarith [hx.2.1], by linarith [hx.2.2]⟩, hne⟩⟩
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · have : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
      have hgl := F.gap_lt
      exact lt_abs.2 (Or.inl (by nlinarith [hx.2.1]))
    · simpa using g0
    · rcases (by omega : l = 1 ∨ 2 ≤ l) with rfl | hl2
      · simpa using g1
      · have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
        have hgl := F.gap_lt
        exact lt_abs.2 (Or.inr (by nlinarith [hx.2.2]))
  choose! ε hε using hε
  refine ⟨((hTfin.inter_of_left (Icc 0 (2 * π))).toFinset), ε, fun x hx ⟨a, ha⟩ => ?_,
    fun x hx => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨mem_iUnion.2 ⟨a, ha, by linarith [hx.1], by linarith [hx.2]⟩, hx.1, hx.2.le⟩
  · rw [Set.Finite.mem_toFinset] at hx
    exact ⟨(hε x hx).1, (hε x hx).2.1, hx.2, (hε x hx).2.2⟩

/-- In the dual band of a wound direction the family runs only at the wound angle. -/
theorem exists_eq_windAngle_add (hh : F.IsSmallTranslate n h) (hi : i ∈ A) {p : ℝ × ℝ}
    (hp : |p.2| < 39 / 40) (hpγ : F.dual i p ∈ circleSet (F.family A n h)) :
    ∃ m : ℤ, p.1 = F.windAngle n h i p.2 + m * (2 * π) := by
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hpγ
  obtain rfl := F.eq_idx_of_windBand_eq_dual (A := A) (n := n)
    (p := (Complex.arg u, h j (Complex.arg u))) (hh.abs_lt j _) (hp.trans (by norm_num)) hu
  exact (hh.dual_mem_family_iff hi hp).1 ⟨u, hu⟩

variable [RiemannSurface X]

/-- The meeting of a wound angle and a lower circle is a crossing. -/
theorem isCrossing_windAngle (hw : F.IsWinding n h) (hi : i ∈ A) {t : ℝ} (ht : |t| < 39 / 40)
    (hl : F.dual i (F.windAngle n h i t, t) ∈ circleSet F.lower) :
    IsCrossing (range ∘ F.lower) (range ∘ F.family A n h)
      (F.dual i (F.windAngle n h i t, t)) :=
  (BP.isCrossing_iff (hw.isSmallTranslate.diagram
    (Nat.pos_of_ne_zero fun hd => absurd hl (by subst hd; simp [Manifold3.circleSet])) A
    (hw.isPreconnected A) F.z (hw.z_notMem A))).2 ⟨hl, mem_iUnion.2 ⟨F.idx i,
      (hw.isSmallTranslate.dual_mem_family_iff hi (p := (F.windAngle n h i t, t)) ht).2
        ⟨0, by simp⟩⟩⟩

/-- **The potential in a dual band** of a function with arcs of jumps. -/
theorem arcFunction_potential (hw : F.IsWinding n h) (hi : i ∈ A) {g : X → ℤ}
    {sa ta sb tb : Fin d → ℝ} {L : ℝ} (hg : F.IsArcFunction (F.family A n h) g sa ta sb tb L)
    {ρ : ℝ → ℝ} (hρ : ∀ t, |t| < 39 / 40 → DifferentiableAt ℝ ρ t ∧ 0 < deriv ρ t ∧
      F.family A n h (F.idx i) (Circle.exp (ρ t)) = F.dual i (F.windAngle n h i t, t))
    {U : Set (ℝ × ℝ)} (hU : IsPreconnected U) (hUt : ∀ p ∈ U, |p.2| < 39 / 40)
    (hUl : ∀ p ∈ U, F.dual i p ∉ circleSet F.lower) {c : ℤ}
    (hc : ∀ p ∈ U, F.dual i p ∈ circleSet (F.family A n h) →
      crossCount (ρ p.2) (sb (F.idx i)) (tb (F.idx i)) = c)
    {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U)
    (hpγ : F.dual i p ∉ circleSet (F.family A n h))
    (hqγ : F.dual i q ∉ circleSet (F.family A n h)) :
    g (F.dual i p) + c * turnIndex (F.windAngle n h i) p =
      g (F.dual i q) + c * turnIndex (F.windAngle n h i) q := by
  have hh := hw.isSmallTranslate
  have hγ := hh.isCurveFamily A
  have habs : ∀ p ∈ U, |p.2| < 1 := fun p hp => (hUt p hp).trans (by norm_num)
  have hnhds : ∀ p ∈ U, ∀ᶠ t in 𝓝 p.2, |t| < 39 / 40 := fun p hp =>
    (isOpen_lt continuous_abs continuous_const).mem_nhds (hUt p hp)
  have hl := DomainBoundary.isClosed_curves F.isCurveFamily_lower
  refine add_mul_turnIndex_eq (c := F.family A n h (F.idx i))
    (C := circleSet F.lower ∪ circleSet (F.family A n h)) (ρ := ρ) (F.isBand_dual i)
    (hl.union (DomainBoundary.isClosed_curves hγ)) hg.eq_of_mem_component (hγ.injective _)
    (hγ.contMDiff _) (hγ.velocity_ne_zero _) (fun w hw' => Or.inr (mem_iUnion.2 ⟨_, hw'⟩)) hU habs
    (fun p hp => F.dual_pos i p (habs p hp))
    (fun p hp => (hnhds p hp).mono fun t ht => (hh.differentiableAt_windAngle ht).continuousAt)
    (fun p hp => (hnhds p hp).mono fun t ht => (hρ t ht).2.2)
    (fun p hp _ => ⟨hh.differentiableAt_windAngle (hUt p hp), (hρ _ (hUt p hp)).1,
      (hρ _ (hUt p hp)).2.1⟩)
    (fun p hp _ => ?_) (fun p hp hpC => ?_) hp hq
    (fun h' => h'.elim (hUl p hp) hpγ) (fun h' => h'.elim (hUl q hq) hqγ)
  · filter_upwards [(F.isBand_dual i).contMDiff.continuous.continuousAt.eventually
        (hl.isOpen_compl.mem_nhds (hUl p hp)),
      continuousAt_snd.eventually (hnhds p hp)] with w hwl hwt hwC
    exact exists_eq_windAngle_add hh hi hwt (hwC.resolve_left hwl)
  · have hpγ' := hpC.resolve_left (hUl p hp)
    obtain ⟨m, hm⟩ := exists_eq_windAngle_add hh hi (hUt p hp) hpγ'
    rw [← hc p hp hpγ']
    refine hg.hasJump_upper _ _ ?_
    rw [(hρ _ (hUt p hp)).2.2, ← (F.isBand_dual i).periodic_int m, ← hm]
    exact hUl p hp

omit [RiemannSurface X] in
/-- Near a point of a dual band all points have coordinates near its coordinates. -/
theorem dual_image_mem_nhds {x t : ℝ} {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q)
    (hQb : ∀ p ∈ Q, |p.2| < 1) (hx : (x, t) ∈ Q) (i : Fin k) :
    IsOpen (F.dual i '' Q) ∧ F.dual i '' Q ∈ 𝓝 (F.dual i (x, t)) := by
  have ho : IsOpen (F.dual i '' Q) :=
    (Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i Q hQ
      fun p hp => ⟨trivial, abs_lt.1 (hQb p hp)⟩
  exact ⟨ho, ho.mem_nhds ⟨_, hx, rfl⟩⟩

omit [RiemannSurface X] in
/-- A crossing at a wound angle, moved to the first period. -/
theorem exists_crossing_rep {t : ℝ} (ht : |t - partCenter o| < 1 / 4)
    (hl : F.dual i (F.windAngle n h i t, t) ∈ circleSet F.lower) :
    ∃ (x : ℝ) (m : ℤ), x ∈ Ico 0 (2 * π) ∧ (∃ a, x ∈ F.partLevel o i a) ∧
      x = F.windAngle n h i t + m * (2 * π) ∧
      F.dual i (F.windAngle n h i t, t) = F.dual i (x, t) := by
  obtain ⟨m, hm, hlev⟩ := exists_part_rep ((dual_mem_lower_part_iff ht _).1 hl)
  exact ⟨_, m, hm, hlev, rfl, ((F.isBand_dual i).periodic_int m _ _).symm⟩

/-- The point measure on a near radius from the potentials on its two sides. -/
theorem pointMeasureAt_near_radius (hw : F.IsWinding n h) (hi : i ∈ A) {g : X → ℤ}
    (hf : ∀ p ∈ (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ,
      ∀ q ∈ connectedComponentIn (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ p, g q = g p)
    {x ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : ∃ a, x ∈ F.nearLevel i a)
    (hnear : ∀ s, |s - x| < ε → s ≠ x → ∀ a, s ∉ F.nearLevel i a) {c : ℤ} {G : Bool → ℤ}
    (hG : ∀ (r : Bool) (p : ℝ × ℝ), p.1 ∈ (if r then Ioo x (x + ε) else Ioo (x - ε) x) →
      p.2 ∈ Ioo (-39 / 40 : ℝ) (-13 / 20) → F.dual i p ∉ circleSet (F.family A n h) →
      g (F.dual i p) + c * turnIndex (F.windAngle n h i) p = G r)
    {τ : ℝ} (hτ : τ ∈ Ioo (-39 / 40 : ℝ) (-13 / 20)) {j : ℤ}
    (hj : x = F.windAngle n h i τ + j * (2 * π)) :
    pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g
        (F.dual i (F.windAngle n h i τ, τ)) =
      ((G false + G true - c * (2 * j - 1) : ℤ) : ℚ) / 2 := by
  have hh := hw.isSmallTranslate
  have hπ := Real.pi_gt_three
  set σ := F.windAngle n h i
  have habs : ∀ r ∈ Ioo (-39 / 40 : ℝ) (-13 / 20), |r| < 39 / 40 ∧ |r - partCenter false| < 1 / 4 :=
    fun r hr => by
      simp only [partCenter, Bool.false_eq_true, if_false]
      exact ⟨abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have hlow : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (-39 / 40 : ℝ) (-13 / 20) →
      (F.dual i p ∈ circleSet F.lower ↔ ∃ a, p.1 ∈ F.nearLevel i a) := fun p hp =>
    dual_mem_lower_part_iff (o := false) (habs _ hp).2 p.1
  have hpx : F.dual i (σ τ, τ) = F.dual i (x, τ) := by
    rw [hj, (F.isBand_dual i).periodic_int]
  set W : Set ℝ := Ioo (-39 / 40 : ℝ) (-13 / 20) ∩ σ ⁻¹' Ioo (σ τ - 1) (σ τ + 1)
  have hσ : ContinuousOn σ (Ioo (-39 / 40 : ℝ) (-13 / 20)) := fun r hr =>
    (hh.differentiableAt_windAngle (habs r hr).1).continuousAt.continuousWithinAt
  have hW : IsOpen W := hσ.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
  set box : Set (ℝ × ℝ) := Ioo (x - ε) (x + ε) ×ˢ W
  set D : ℝ × ℝ → ℝ := fun p => p.1 - σ p.2 - j * (2 * π)
  have hD : ∀ p ∈ box, |D p| < 2 := fun p hp => by
    obtain ⟨h₁, h₂⟩ := hp.2.2
    exact abs_lt.2 ⟨by simp only [D]; linarith [hp.1.1], by simp only [D]; linarith [hp.1.2]⟩
  have hDc : ContinuousOn D box :=
    (continuousOn_fst.sub (hσ.comp continuousOn_snd fun p hp => hp.2.1)).sub continuousOn_const
  have hbox : IsOpen box := isOpen_Ioo.prod hW
  have hb1 : ∀ p ∈ box, |p.2| < 1 := fun p hp => (habs _ hp.2.1).1.trans (by norm_num)
  have hopen : ∀ O : Set (ℝ × ℝ), IsOpen O → O ⊆ box → IsOpen (F.dual i '' O) := fun O hO hOb =>
    (Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i O hO
      fun p hp => ⟨trivial, abs_lt.1 (hb1 p (hOb hp))⟩
  have hinj : InjOn (F.dual i) box := fun p hp q hq e => by
    obtain ⟨e₂, l, hl⟩ := (F.isBand_dual i).injective p q (hb1 p hp) (hb1 q hq) e
    have h₁ : |p.1 - q.1| < 2 :=
      abs_lt.2 ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
    have hl0 : l = 0 := by
      by_contra hne
      rw [hl, abs_mul, abs_of_pos Real.two_pi_pos] at h₁
      have : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith
    exact Prod.ext (by rw [hl0] at hl; simpa [sub_eq_zero] using hl) e₂
  -- on the arc
  have honγ : ∀ p ∈ box, (F.dual i p ∈ circleSet (F.family A n h) ↔ D p = 0) := fun p hp => by
    refine ⟨fun hm => ?_, fun h0 => mem_iUnion.2 ⟨F.idx i,
      (hh.dual_mem_family_iff hi (habs _ hp.2.1).1).2 ⟨j, by simp only [D] at h0; linarith⟩⟩⟩
    obtain ⟨l, hl⟩ := exists_eq_windAngle_add hh hi (habs _ hp.2.1).1 hm
    have hDl : D p = ((l - j : ℤ) : ℝ) * (2 * π) := by simp only [D, hl]; push_cast; ring
    rcases eq_or_ne (l - j) 0 with h0 | h0
    · rw [hDl, h0]; simp
    · have h1 := hD p hp
      rw [hDl, abs_mul, abs_of_pos Real.two_pi_pos] at h1
      have : (1 : ℝ) ≤ |((l - j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      nlinarith
  set P : Bool → Set X := fun r =>
    F.dual i '' (box ∩ Prod.fst ⁻¹' (if r then Ioi x else Iio x))
  set Q : Bool → Set X := fun r => F.dual i '' (box ∩ D ⁻¹' (if r then Ioi 0 else Iio 0))
  have hdisj : ∀ (f : ℝ × ℝ → ℝ) (z : ℝ), Disjoint (F.dual i '' (box ∩ f ⁻¹' Iio z))
      (F.dual i '' (box ∩ f ⁻¹' Ioi z)) := fun f z =>
    disjoint_left.2 fun _ ⟨p, hp, e⟩ ⟨q, hq, e'⟩ =>
    lt_asymm (show f p < z from hp.2) (hinj hq.1 hp.1 (e'.trans e.symm) ▸ hq.2)
  have hUn : F.dual i '' box ∈ 𝓝 (F.dual i (σ τ, τ)) := by
    rw [hpx]
    exact (hopen box hbox subset_rfl).mem_nhds
      ⟨(x, τ), ⟨⟨by linarith, by linarith⟩, hτ, by simp⟩, rfl⟩
  have hlim : ∀ r : Bool, ∃ l : Filter ℝ, l.NeBot ∧
      Tendsto (fun η => F.dual i (x + η, τ)) l (𝓝 (F.dual i (σ τ, τ))) ∧
      ∀ᶠ η in l, F.dual i (x + η, τ) ∈ P r ∧ F.dual i (x + η, τ) ∈ Q r := fun r => by
    have hcont : Tendsto (fun η => F.dual i (x + η, τ)) (𝓝 0) (𝓝 (F.dual i (σ τ, τ))) := by
      rw [hpx]
      simpa [comp_def] using (((F.isBand_dual i).contMDiff.continuous.comp
        (by fun_prop : Continuous fun η : ℝ => (x + η, τ))).tendsto 0)
    have hval : ∀ η : ℝ, D (x + η, τ) = η := fun η => by simp only [D]; linarith
    have hmem : ∀ᶠ η in 𝓝 (0 : ℝ), (x + η, τ) ∈ box := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with η hη
      exact ⟨⟨by linarith [hη.1], by linarith [hη.2]⟩, hτ, by simp⟩
    cases r
    · refine ⟨𝓝[<] 0, inferInstance, hcont.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with η hη hneg
      exact ⟨⟨_, ⟨hη, show x + η < x from by simpa using hneg⟩, rfl⟩,
        ⟨_, ⟨hη, show D (x + η, τ) < 0 from (hval η).symm ▸ hneg⟩, rfl⟩⟩
    · refine ⟨𝓝[>] 0, inferInstance, hcont.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with η hη hpos
      exact ⟨⟨_, ⟨hη, show x < x + η from by simpa using hpos⟩, rfl⟩,
        ⟨_, ⟨hη, show 0 < D (x + η, τ) from (hval η).symm ▸ hpos⟩, rfl⟩⟩
  set v : Bool → ℤ := fun r => -c * (if r then j else j - 1)
  refine (pointMeasureAt_of_sides (a := range ∘ F.lower) (b := range ∘ F.family A n h) (P := P)
    (Q := Q) (u := G) (v := v) hf (isCrossing_windAngle hw hi (habs τ hτ).1 (by
      rw [hpx]; exact (hlow (x, τ) hτ).2 hx)) hUn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro r
    exact hopen _ (hbox.inter ((by cases r <;> simp [isOpen_Ioi, isOpen_Iio] :
      IsOpen (if r then Ioi x else Iio x)).preimage continuous_fst)) inter_subset_left
  · intro r
    exact hopen _ (hDc.isOpen_inter_preimage hbox
      (by cases r <;> simp [isOpen_Ioi, isOpen_Iio])) inter_subset_left
  · simpa [P] using hdisj Prod.fst x
  · simpa [Q] using hdisj D 0
  · intro r
    refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨hp, hside⟩, rfl⟩ hm
    obtain ⟨a, ha⟩ := (hlow p hp.2.1).1 hm
    refine hnear p.1 (abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) ?_ a ha
    cases r <;> simp at hside <;> linarith [hside] 
  · intro r
    refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨hp, hside⟩, rfl⟩ hm
    have := (honγ p hp).1 hm
    cases r <;> simp [this] at hside
  · rintro _ ⟨p, hp, rfl⟩ hoff
    have hne : p.1 ≠ x := fun e => hoff ((hlow p hp.2.1).2 (e ▸ hx))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [⟨false, p, ⟨hp, hlt⟩, rfl⟩, ⟨true, p, ⟨hp, hgt⟩, rfl⟩]
  · rintro _ ⟨p, hp, rfl⟩ hoff
    have hne : D p ≠ 0 := fun e => hoff ((honγ p hp).2 e)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [⟨false, p, ⟨hp, hlt⟩, rfl⟩, ⟨true, p, ⟨hp, hgt⟩, rfl⟩]
  · intro r
    obtain ⟨l, hl, htend, hev⟩ := hlim r
    exact mem_closure_of_tendsto htend (hev.mono fun η hη => hη.1)
  · intro r
    obtain ⟨l, hl, htend, hev⟩ := hlim r
    exact mem_closure_of_tendsto htend (hev.mono fun η hη => hη.2)
  · rintro a b y ⟨p, hp, rfl⟩ hpa hpb hoff
    obtain ⟨p', ⟨hp', ha⟩, e⟩ := hpa
    obtain rfl := hinj hp' hp e
    obtain ⟨q', ⟨hq', hb⟩, e'⟩ := hpb
    obtain rfl := hinj hq' hp e'
    have hside : q'.1 ∈ (if a then Ioo x (x + ε) else Ioo (x - ε) x) := by
      cases a
      · exact ⟨hp.1.1, ha⟩
      · exact ⟨ha, hp.1.2⟩
    have hkey := hG a q' hside hp.2.1 fun hm => hoff (Or.inr hm)
    have hidx : turnIndex σ q' = if b then j else j - 1 := by
      have hD' := abs_lt.1 (hD q' hp)
      rw [turnIndex, Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
      simp only [D] at hD'
      cases b <;> simp [D] at hb ⊢ <;> constructor <;> linarith
    rw [hidx] at hkey
    simp only [v]
    linarith
  · simp only [v, Bool.false_eq_true, if_true, if_false]
    congr 2
    ring

/-- **Two crossings of one radius** differ in value by the jump times their distance in levels. -/
theorem pointMeasureAt_sub_of_levels {n : ℤ} {h : Fin d → ℝ → ℝ} (hw : F.IsWinding n h)
    {A : Finset (Fin k)} {g : X → ℤ} {sa ta sb tb : Fin d → ℝ} {L : ℝ}
    (hg : F.IsArcFunction (F.family A n h) g sa ta sb tb L) {i : Fin k} (hi : i ∈ A) {c : ℤ}
    (hc : ∀ θ, crossCount θ (sb (F.idx i)) (tb (F.idx i)) = c) {t t' : ℝ} {m : ℤ}
    (ht : t ∈ Ioo (-39 / 40 : ℝ) (-13 / 20)) (ht' : t' ∈ Ioo (-39 / 40 : ℝ) (-13 / 20))
    (hm : F.windAngle n h i t' = F.windAngle n h i t + m * (2 * π))
    (hl : F.dual i (F.windAngle n h i t, t) ∈ circleSet F.lower) :
    pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g
        (F.dual i (F.windAngle n h i t', t')) =
      pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g
        (F.dual i (F.windAngle n h i t, t)) + c * m := by
  classical
  obtain ⟨ρ, hA⟩ := hw.exists_isWoundArc A i hi
  have hJ : F.IsArcJump (F.family A n h) i (F.windAngle n h i) ρ g 1 1 fun _ => c :=
    ⟨hg.eq_of_mem_component, fun r hr hlr =>
      hc (ρ r) ▸ hg.hasJump_upper _ _ (by rw [hA.apply_exp r hr]; exact hlr),
      fun a _ b _ _ => by simp⟩
  obtain ⟨P, ε, hrep, hPε⟩ := F.exists_part_radius false i
  have hto : |t - partCenter false| < 1 / 4 := by
    simp only [partCenter, Bool.false_eq_true, if_false]
    exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨x, j, hxI, hxlev, hxj, -⟩ := exists_crossing_rep (o := false) hto hl
  obtain ⟨hε, hε1, -, hnear⟩ := hPε x (hrep x hxI hxlev)
  set side : Bool → Set (ℝ × ℝ) := fun r =>
    (if r then Ioo x (x + ε x) else Ioo (x - ε x) x) ×ˢ Ioo (-39 / 40 : ℝ) (-13 / 20)
  have hval : ∀ r : Bool, ∃ G : ℤ, ∀ p ∈ side r, F.dual i p ∉ circleSet (F.family A n h) →
      g (F.dual i p) + c * turnIndex (F.windAngle n h i) p = G := fun r => by
    by_cases hex : ∃ q ∈ side r, F.dual i q ∉ circleSet (F.family A n h)
    · obtain ⟨q, hq, hqγ⟩ := hex
      refine ⟨_, fun p hp hpγ => hJ.potential hA (hw.isSmallTranslate.isCurveFamily A)
        (U := side r) ?_ (fun q hq => ⟨hq.2.1, hq.2.2.trans (by norm_num)⟩) (fun q hq hm => ?_)
        (fun _ _ _ => rfl) hp hq hpγ hqγ⟩
      · cases r <;> exact isPreconnected_Ioo.prod isPreconnected_Ioo
      · obtain ⟨a, ha⟩ := (dual_mem_lower_part_iff (o := false) (by
          simp only [partCenter, Bool.false_eq_true, if_false]
          exact abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩) q.1).1 hm
        cases r <;>
          exact (hnear q.1 (abs_lt.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)).2
            (by first | exact hq.1.2.ne | exact hq.1.1.ne') a ha
    · exact ⟨0, fun p hp hpγ => absurd ⟨p, hp, hpγ⟩ hex⟩
  choose G hG using hval
  have hG' : ∀ (r : Bool) (p : ℝ × ℝ), p.1 ∈ (if r then Ioo x (x + ε x) else Ioo (x - ε x) x) →
      p.2 ∈ Ioo (-39 / 40 : ℝ) (-13 / 20) → F.dual i p ∉ circleSet (F.family A n h) →
      g (F.dual i p) + c * turnIndex (F.windAngle n h i) p = G r :=
    fun r p h₁ h₂ => hG r p ⟨h₁, h₂⟩
  rw [pointMeasureAt_near_radius hw hi hg.eq_of_mem_component hε hε1 hxlev
      (fun s hs => (hnear s hs).2) hG' ht' (j := j - m) (by rw [hm, hxj]; push_cast; ring),
    pointMeasureAt_near_radius hw hi hg.eq_of_mem_component hε hε1 hxlev
      (fun s hs => (hnear s hs).2) hG' ht hxj]
  push_cast
  ring

end FloerTheory.TorsionNonvanishing.WindFrame
