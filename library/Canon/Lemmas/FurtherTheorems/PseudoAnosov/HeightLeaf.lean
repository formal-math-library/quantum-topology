/-
The vertical distance and complete horizontal leaves.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Height
import Canon.Lemmas.Surface.FlatCover.Anchor.Rectangle
import Canon.Lemmas.Surface.FlatCover.Anchor.Turn
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The vertical distance and complete leaves

The vertical distance is zero along a horizontal segment and additive across a complete leaf, as
heights on the two sides glue.  Along a vertical segment it is the difference of the parameters:
a point has as its height the largest parameter whose complete leaf has it on the upper side.

* `FurtherTheorems.PseudoAnosov.vdist_hseg`: horizontal segments.
* `FurtherTheorems.PseudoAnosov.vdist_eq_add`: points on the two sides of a leaf.
* `FurtherTheorems.PseudoAnosov.vdist_vseg`: vertical segments.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {l m : ℝ → X} {s : Set ℝ}

/-- The vertical distance is zero along a horizontal segment. -/
theorem vdist_hseg (hl : D.IsHSeg l s) (hs : s.OrdConnected) {t t' : ℝ} (ht : t ∈ s)
    (ht' : t' ∈ s) : vdist D (l t) (l t') = 0 := by
  have h := vdist_le_of_isNatural hl (hs.convex.linear_image ofRealCLM.toLinearMap)
    (mem_image_of_mem _ ht) (mem_image_of_mem _ ht')
  exact (by simpa using h : vdist D (l t) (l t') ≤ 0).antisymm (vdist_nonneg _ _ _)

/-- The vertical distance along a vertical segment is at most the difference of parameters. -/
theorem vdist_vseg_le (hm : D.IsVSeg m s) (hs : s.OrdConnected) {t t' : ℝ} (ht : t ∈ s)
    (ht' : t' ∈ s) : vdist D (m t) (m t') ≤ |t - t'| := by
  have h := vdist_le_of_isNatural hm (hs.convex.linear_image
    (LinearMap.toSpanSingleton ℝ ℂ I)) (mem_image_of_mem _ ht) (mem_image_of_mem _ ht')
  simpa using h

/-- The absolute value of the difference of a height from a constant is a height. -/
theorem IsHeight.abs_sub_const {u : X → ℝ} (hu : IsHeight D u) (c : ℝ) :
    IsHeight D fun x => |u x - c| :=
  ⟨(hu.continuous.sub continuous_const).abs, fun e he x hx => (hu.eventually_le e he x hx).mono
    fun y hy => (abs_abs_sub_abs_le _ _).trans (by simpa using hy)⟩

variable [PreconnectedSpace X] {U W : Set X} {x y : X}

/-- **Additivity across a leaf.** -/
theorem vdist_eq_add (hl : D.IsHSeg l univ) (h : IsSidePair (range l) U W) (hx : x ∈ U)
    (hy : y ∈ W) (t : ℝ) : vdist D x y = vdist D x (l t) + vdist D (l t) y := by
  classical
  refine (vdist_triangle D x (l t) y).antisymm ?_
  -- two heights which vanish on the leaf glue to one
  have key : ∀ a b : X → ℝ, IsHeight D a → IsHeight D b →
      |a x - a (l t)| + |b (l t) - b y| ≤ vdist D x y := by
    intro a b ha hb
    have hzero : ∀ u, IsHeight D u → ∀ z ∈ range l, |u z - u (l t)| = 0 := by
      rintro u hu _ ⟨r, rfl⟩
      exact ((hu.abs_sub_le_vdist _ _).trans_eq
        (vdist_hseg hl ordConnected_univ (mem_univ _) (mem_univ _))).antisymm (abs_nonneg _)
    have ha' := ha.abs_sub_const (a (l t))
    have hb' := hb.abs_sub_const (b (l t))
    have hA := hzero a ha
    have hB := hzero b hb
    set A : X → ℝ := fun z => |a z - a (l t)|
    set B : X → ℝ := fun z => |b z - b (l t)|
    change ∀ z ∈ range l, A z = 0 at hA
    change ∀ z ∈ range l, B z = 0 at hB
    set w : X → ℝ := fun z => if z ∈ U then A z else -B z with hw
    have hU : ∀ z ∈ U, w =ᶠ[𝓝 z] A := fun z hz =>
      (h.isOpen_left.eventually_mem hz).mono fun z' hz' => if_pos hz'
    have hW : ∀ z ∈ W, w =ᶠ[𝓝 z] fun z => -B z := fun z hz =>
      (h.isOpen_right.eventually_mem hz).mono fun z' hz' =>
        if_neg (disjoint_left.1 h.disjoint.symm hz')
    have hL : ∀ z ∈ range l, w z = 0 := fun z hz => by
      rw [hw]
      dsimp only
      rw [if_neg fun hzU => h.notMem_of_mem_left hzU hz, hB z hz, neg_zero]
    have hcases : ∀ z, z ∈ U ∨ z ∈ W ∨ z ∈ range l := fun z => by
      by_cases hz : z ∈ range l
      · exact Or.inr (Or.inr hz)
      · exact (h.union_eq.symm.subset hz : z ∈ U ∪ W).imp_right Or.inl
    have hwh : IsHeight D w := by
      refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun e he z hze => ?_⟩
      · rcases hcases z with hz | hz | hz
        · exact ha'.continuous.continuousAt.congr (hU z hz).symm
        · exact hb'.continuous.neg.continuousAt.congr (hW z hz).symm
        · rw [ContinuousAt, hL z hz]
          refine squeeze_zero_norm (a := fun z' => A z' + B z') (fun z' => ?_) ?_
          · rw [hw, Real.norm_eq_abs]
            dsimp only
            split_ifs
            · rw [abs_of_nonneg (abs_nonneg _)]
              exact le_add_of_nonneg_right (abs_nonneg _)
            · rw [abs_neg, abs_of_nonneg (abs_nonneg _)]
              exact le_add_of_nonneg_left (abs_nonneg _)
          · exact (ha'.continuous.add hb'.continuous).tendsto' z _ (by simp [hA z hz, hB z hz])
      · rcases hcases z with hz | hz | hz
        · filter_upwards [ha'.eventually_le e he z hze, hU z hz] with z' h1 h2
          rwa [h2, (hU z hz).self_of_nhds]
        · filter_upwards [hb'.eventually_le e he z hze, hW z hz] with z' h1 h2
          rw [h2, (hW z hz).self_of_nhds]
          simpa only [neg_sub_neg, abs_sub_comm] using h1
        · filter_upwards [ha'.eventually_le e he z hze, hb'.eventually_le e he z hze]
            with z' h1 h2
          rw [hA z hz, sub_zero] at h1
          rw [hB z hz, sub_zero] at h2
          rw [hL z hz, sub_zero, hw]
          dsimp only
          split_ifs
          · exact h1
          · rwa [abs_neg]
    have := hwh.abs_sub_le_vdist x y
    rw [(hU x hx).self_of_nhds, (hW y hy).self_of_nhds, sub_neg_eq_add] at this
    rw [abs_sub_comm (b (l t))]
    exact (le_abs_self _).trans this
  have h1 : ∀ b, IsHeight D b → vdist D x (l t) ≤ vdist D x y - |b (l t) - b y| := fun b hb =>
    vdist_le fun a ha => by linarith [key a b ha hb]
  have h2 : vdist D (l t) y ≤ vdist D x y - vdist D x (l t) :=
    vdist_le fun b hb => by linarith [h1 b hb]
  linarith

omit [PreconnectedSpace X]

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Two complete leaves through points of a natural rectangle are as far apart on every vertical
segment as in the rectangle. -/
theorem abs_sub_eq_of_rectangle (P : D.IsIrreducible) {f : ℂ → X} {x₀ x₁ y₀ y₁ : ℝ}
    (hf : IsNatural D.charts f (Ioo x₀ x₁ ×ℂ Ioo y₀ y₁)) {l l' : ℝ → X} (hl : D.IsHSeg l univ)
    (hl' : D.IsHSeg l' univ) {p p' : ℂ} (hp : p ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁)
    (hp' : p' ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁) (hpl : f p ∈ range l) (hpl' : f p' ∈ range l') {t t' : ℝ}
    (hm : D.IsVSeg m (uIcc t t')) (ht : m t ∈ range l) (ht' : m t' ∈ range l') :
    |t' - t| = |p'.im - p.im| := by
  obtain ⟨U, V, -, h⟩ := rectangle_sides P hl hf hp hpl
  have hg : D.IsVSeg (fun y => f ((y : ℂ) * I + p'.re)) (uIcc p.im p'.im) := by
    simpa using isVSeg_comp hf 1 (p'.re : ℂ) (s := uIcc p.im p'.im) fun y hy =>
      ⟨by simpa using hp'.1, by simpa using ordConnected_Ioo.uIcc_subset hp.2 hp'.2 hy⟩
  refine vdist_eq P hl hl' hm hg ht ht' ((h _ ⟨?_, ?_⟩).1 ?_) ?_
  · simpa using hp'.1
  · simpa using hp.2
  · simp
  · rwa [add_comm, re_add_im]

/-- A rectangle with convex sides is convex. -/
theorem convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) :
    Convex ℝ (s ×ℂ t) :=
  (hs.linear_preimage reCLM.toLinearMap).inter (ht.linear_preimage imCLM.toLinearMap)

/-- Every open set around a complex number contains a rectangle around it. -/
theorem exists_rectangle_subset {U : Set ℂ} {z : ℂ} (hU : U ∈ 𝓝 z) :
    ∃ r > 0, Ioo (z.re - r) (z.re + r) ×ℂ Ioo (z.im - r) (z.im + r) ⊆ U := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r / 2, half_pos hr, fun w hw => h ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h1 : |(w - z).re| < r / 2 := by
    rw [sub_re, abs_lt]; constructor <;> linarith [hw.1.1, hw.1.2]
  have h2 : |(w - z).im| < r / 2 := by
    rw [sub_im, abs_lt]; constructor <;> linarith [hw.2.1, hw.2.2]
  linarith

/-- **A height along a vertical segment.** -/
theorem exists_isHeight_vseg (P : D.IsIrreducible) {a b : ℝ} (hab : a < b)
    (hm : D.IsVSeg m (Icc a b)) : ∃ u, IsHeight D u ∧ u (m a) = a ∧ u (m b) = b := by
  have hdense : ∀ c d : ℝ, c < d → c ∈ Icc a b → d ∈ Icc a b → ∃ t ∈ Ioo c d, ∃ l,
      D.IsHSeg l univ ∧ l 0 = m t := fun c d hcd hc hd =>
    hm.exists_complete hcd fun t ht => ⟨hc.1.trans ht.1.le, ht.2.le.trans hd.2⟩
  -- the complete leaves through the segment and their upper sides
  set T : Set ℝ := {t ∈ Ioo a b | ∃ l, D.IsHSeg l univ ∧ l 0 = m t}
  have hT : ∀ t : T, ∃ l, D.IsHSeg l univ ∧ l 0 = m t := fun t => t.2.2
  choose l hl hl0 using hT
  set U : T → Set X := fun t => connectedComponentIn (range (l t))ᶜ (m b)
  set V : T → Set X := fun t => connectedComponentIn (range (l t))ᶜ (m a)
  have hleaf := fun t : T => leaf_sides P (hl t) ordConnected_Icc hm (left_mem_Icc.2 hab.le)
    (right_mem_Icc.2 hab.le) t.2.1.1 t.2.1.2 ⟨0, hl0 t⟩
  have hside : ∀ t : T, IsSidePair (range (l t)) (U t) (V t) := fun t => (hleaf t).1
  have hmono : ∀ t t' : T, t < t' → U t' ∪ range (l t') ⊆ U t := fun t t' htt =>
    (up_subset_up P (hl t) (hl t') ordConnected_Icc hm (left_mem_Icc.2 hab.le)
      (right_mem_Icc.2 hab.le) t.2.1.1 htt t'.2.1.2 ⟨0, hl0 t⟩ ⟨0, hl0 t'⟩).1
  -- the height is the largest parameter whose leaf has the point on its upper side
  set S : X → Set ℝ := fun x => insert a {r | ∃ t : T, (t : ℝ) = r ∧ x ∈ U t}
  have hSb : ∀ x, ∀ r ∈ S x, r ≤ b := by
    rintro x r (rfl | ⟨t, rfl, -⟩)
    exacts [hab.le, t.2.1.2.le]
  set u : X → ℝ := fun x => sSup (S x)
  have hau : ∀ x, a ≤ u x := fun x => le_csSup ⟨b, hSb x⟩ (mem_insert _ _)
  have hub : ∀ x, u x ≤ b := fun x => csSup_le ⟨a, mem_insert _ _⟩ (hSb x)
  have hle : ∀ x, ∀ t : T, x ∈ U t → t ≤ u x := fun x t ht =>
    le_csSup ⟨b, hSb x⟩ (Or.inr ⟨t, rfl, ht⟩)
  have hlt : ∀ x, ∀ t : T, t < u x → x ∈ U t := fun x t ht => by
    obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup ⟨a, mem_insert _ _⟩ ht
    rcases hr with rfl | ⟨t', rfl, ht'⟩
    · exact absurd htr t.2.1.1.not_gt
    · exact hmono t t' htr (Or.inl ht')
  have hex : ∀ c d, a ≤ c → c < d → d ≤ b → ∃ t : T, c < t ∧ (t : ℝ) < d := fun c d hc hcd hd => by
    obtain ⟨t, ht, h⟩ := hdense c d hcd ⟨hc, hcd.le.trans hd⟩ ⟨hc.trans hcd.le, hd⟩
    exact ⟨⟨t, ⟨hc.trans_lt ht.1, ht.2.trans_le hd⟩, h⟩, ht.1, ht.2⟩
  have hcont : Continuous u := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rcases lt_or_ge c a with hca | hca
      · exact Eventually.of_forall fun y => hca.trans_le (hau y)
      obtain ⟨t, hct, htu⟩ := hex c (u x) hca hc (hub x)
      filter_upwards [(hside t).isOpen_left.mem_nhds (hlt x t htu)] with y hy
      exact hct.trans_le (hle y t hy)
    · rcases lt_or_ge b c with hcb | hcb
      · exact Eventually.of_forall fun y => (hub y).trans_lt hcb
      obtain ⟨t, hut, htc⟩ := hex (u x) c (hau x) hc hcb
      obtain ⟨t', hut', htt'⟩ := hex (u x) t (hau x) hut t.2.1.2.le
      have hxt : x ∈ V t := by
        refine ((hside t).union_eq.symm.subset (?_ : x ∈ (range (l t))ᶜ)).resolve_left ?_
        · exact fun h => (hle x t' (hmono t' t htt' (Or.inr h))).not_gt hut'
        · exact fun h => (hle x t h).not_gt hut
      filter_upwards [(hside t).isOpen_right.mem_nhds hxt] with y hy
      refine (le_of_not_gt fun h => ?_ : u y ≤ t).trans_lt htc
      exact disjoint_left.1 (hside t).disjoint (hlt y t h) hy
  refine ⟨u, .of_isNatural hcont fun f O hO hf z hz => ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hQ⟩ := exists_rectangle_subset (hO.mem_nhds hz)
    set Q := Ioo (z.re - r) (z.re + r) ×ℂ Ioo (z.im - r) (z.im + r)
    have hQc : Convex ℝ Q := convex_reProdIm (convex_Ioo _ _) (convex_Ioo _ _)
    have key : ∀ p ∈ Q, ∀ q ∈ Q, u (f q) - u (f p) ≤ |q.im - p.im| := by
      intro p hp q hq
      by_contra! hlt'
      have hseg : segment ℝ p q ⊆ Q := hQc.segment_subset hp hq
      have hmeet : ∀ t : T, u (f p) < t → t < u (f q) → ∃ v ∈ segment ℝ p q, f v ∈ range (l t) := by
        intro t h1 h2
        by_contra! hno
        refine ((hle (f p) t ?_).not_gt h1)
        refine (hside t).subset_of_mem ((convex_segment p q).isPreconnected.image f
          ((hf.mono hQ).continuousOn.mono hseg)) (disjoint_left.2 ?_)
          (mem_image_of_mem f (right_mem_segment ℝ p q)) (hlt _ t h2)
          (mem_image_of_mem f (left_mem_segment ℝ p q))
        rintro _ ⟨v, hv, rfl⟩
        exact hno v hv
      set δ := (u (f q) - u (f p) - |q.im - p.im|) / 2 with hδ
      have hδ0 : 0 < δ := half_pos (sub_pos.2 hlt')
      have habs := abs_nonneg (q.im - p.im)
      obtain ⟨t, ht1, ht2⟩ := hex (u (f p)) (u (f p) + δ) (hau _) (by linarith)
        (by linarith [hub (f q)])
      obtain ⟨t', ht1', ht2'⟩ := hex (u (f q) - δ) (u (f q)) (by linarith [hau (f p)])
        (by linarith) (hub _)
      obtain ⟨v, hv, hvl⟩ := hmeet t ht1 (by linarith)
      obtain ⟨v', hv', hvl'⟩ := hmeet t' (by linarith) ht2'
      have h1 := abs_sub_eq_of_rectangle P (hf.mono hQ) (hl t) (hl t') (hseg hv) (hseg hv') hvl
        hvl' (hm.mono (ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self t.2.1)
          (Ioo_subset_Icc_self t'.2.1))) ⟨0, hl0 t⟩ ⟨0, hl0 t'⟩
      have him : ∀ v ∈ segment ℝ p q, v.im ∈ uIcc p.im q.im := fun v hv => by
        rw [← segment_eq_uIcc]
        exact (image_segment ℝ imCLM.toLinearMap.toAffineMap p q).subset (mem_image_of_mem _ hv)
      have h2 := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc (him v hv) (him v' hv'))
      have h3 := le_abs_self ((t' : ℝ) - t)
      linarith
    have hzQ : z ∈ Q := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    filter_upwards [(IsOpen.reProdIm isOpen_Ioo isOpen_Ioo : IsOpen Q).mem_nhds hzQ] with w hw
    exact abs_sub_le_iff.2 ⟨key z hzQ w hw, abs_sub_comm w.im z.im ▸ key w hw z hzQ⟩
  · refine (hau _).antisymm' (le_of_not_gt fun h => ?_)
    obtain ⟨t, -, ht⟩ := hex a _ le_rfl h (hub _)
    exact disjoint_left.1 (hside t).disjoint (hlt _ t ht)
      ((hleaf t).2.2 a (left_mem_Icc.2 hab.le) t.2.1.1)
  · refine (hub _).antisymm (le_of_not_gt fun h => ?_)
    obtain ⟨t, ht, -⟩ := hex _ b (hau _) h le_rfl
    exact (hle _ t ((hleaf t).2.1 b (right_mem_Icc.2 hab.le) t.2.1.2)).not_gt ht

/-- **Vertical segments.** The vertical distance along a vertical segment is the difference of the
parameters. -/
theorem vdist_vseg (P : D.IsIrreducible) (hm : D.IsVSeg m s) (hs : s.OrdConnected) {t t' : ℝ}
    (ht : t ∈ s) (ht' : t' ∈ s) : vdist D (m t) (m t') = |t - t'| := by
  refine (vdist_vseg_le hm hs ht ht').antisymm ?_
  wlog h : t < t' generalizing t t'
  · rcases (not_lt.1 h).eq_or_lt with rfl | h'
    · simp
    · rw [abs_sub_comm, vdist_comm]
      exact this ht' ht h'
  obtain ⟨u, hu, h1, h2⟩ := exists_isHeight_vseg P h (hm.mono (hs.out ht ht'))
  have := hu.abs_sub_le_vdist (m t) (m t')
  rwa [h1, h2] at this

end FurtherTheorems.PseudoAnosov
