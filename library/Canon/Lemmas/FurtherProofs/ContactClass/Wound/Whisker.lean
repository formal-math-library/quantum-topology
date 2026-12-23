/-
Lemmas only: a circle across another and an arc that ends on it do not separate a surface.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CircleArcs

/-!
# A circle with a whisker

A closed set does not separate a surface.  An arc that ends on it does not change this.  Nor does a
circle that crosses a circle of the set once and touches the rest of the set in one point.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_compl_union_whisker`: the arc.
* `FurtherProofs.ContactClass.isPreconnected_compl_union_touching`: the circle.
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer
open Isotopy (IsBand)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Connected complements** beside a set with interior points. -/
theorem isPreconnected_compl_of_subset_closure {S : Type*} [TopologicalSpace S] {Z W : Set S}
    (hWZ : W ⊆ Z) (hW : IsPreconnected Wᶜ) (hZ : Wᶜ ⊆ closure Zᶜ)
    (h : ∀ p ∈ Z, p ∉ W → HasJoinedSides Z p) : IsPreconnected Zᶜ := by
  have hZW : Zᶜ ⊆ Wᶜ := compl_subset_compl.2 hWZ
  have hr : range ((↑) : ↥Wᶜ → S) = Wᶜ := Subtype.range_coe
  have hi : IsInducing ((↑) : ↥Wᶜ → S) := IsInducing.subtypeVal
  have hpre : ∀ {A : Set S}, A ⊆ Zᶜ → IsPreconnected A →
      IsPreconnected ((↑) ⁻¹' A : Set ↥Wᶜ) := fun hA hA' => by
    rw [← hi.isPreconnected_image, image_preimage_eq_of_subset (hr.symm ▸ hA.trans hZW)]
    exact hA'
  have key := isPreconnected_compl_of_joinedSides (S := ↥Wᶜ) (W := ∅) (Z := (↑) ⁻¹' Z)
    (empty_subset _) (by
      rw [compl_empty]
      exact (isPreconnected_iff_preconnectedSpace.1 hW).isPreconnected_univ) (fun x => by
      rw [hi.closure_eq_preimage_closure_image, ← preimage_compl, mem_preimage,
        image_preimage_eq_of_subset (hr.symm ▸ hZW)]
      exact hZ x.2) fun p hp _ => by
      obtain ⟨A, hA, hA', N, hN, hNA⟩ := h p hp p.2
      exact ⟨(↑) ⁻¹' A, preimage_mono hA, hpre hA hA', (↑) ⁻¹' N,
        continuous_subtype_val.continuousAt.preimage_mem_nhds hN, fun z hz => hNA hz⟩
  have := key.image _ continuous_subtype_val.continuousOn
  rwa [← preimage_compl, image_preimage_eq_of_subset (hr.symm ▸ hZW)] at this

/-- Two points cut the circle in arcs that end at the first one. -/
theorem exists_circleArc {u₀ u₁ u : Circle} (h0 : u ≠ u₀) (h1 : u ≠ u₁) :
    ∃ T : Set Circle, IsPreconnected T ∧ u ∈ T ∧ u₀ ∈ closure T ∧ u₀ ∉ T ∧ u₁ ∉ T := by
  have hπ := Real.two_pi_pos
  obtain ⟨a, rfl⟩ := Circle.exp_surjective u₀
  have hrep : ∀ u : Circle, ∃ b ∈ Ico a (a + 2 * π), Circle.exp b = u := fun u => by
    obtain ⟨b, rfl⟩ := Circle.exp_surjective u
    refine ⟨toIcoMod hπ a b, toIcoMod_mem_Ico hπ a b, Circle.exp_eq_exp.2 ⟨-toIcoDiv hπ a b, ?_⟩⟩
    have := toIcoMod_add_toIcoDiv_zsmul hπ a b
    rw [zsmul_eq_mul] at this
    push_cast
    linarith
  obtain ⟨b, hb, rfl⟩ := hrep u₁
  obtain ⟨s, hs, rfl⟩ := hrep u
  have hsa : a < s := hs.1.lt_of_ne fun h => h0 (by rw [h])
  have hinj : ∀ {x y : ℝ}, |x - y| < 2 * π → Circle.exp x = Circle.exp y → x = y := fun h he => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have h2 : m = 0 := by
      rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos hπ] at h
      have h1 : |(m : ℝ)| < 1 := by
        by_contra h1
        linarith [le_mul_of_one_le_left hπ.le (not_lt.1 h1)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simpa [h2] using hm
  have hcl : ∀ {x y z : ℝ}, x < y → z ∈ Icc x y →
      Circle.exp z ∈ closure (Circle.exp '' Ioo x y) := fun hxy hz =>
    image_closure_subset_closure_image Circle.exp.continuous
      (mem_image_of_mem _ (by rwa [closure_Ioo hxy.ne]))
  rcases lt_trichotomy s b with h | rfl | h
  · refine ⟨Circle.exp '' Ioo a b, isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn,
      ⟨s, ⟨hsa, h⟩, rfl⟩, hcl (hsa.trans h) ⟨le_rfl, (hsa.trans h).le⟩, ?_, ?_⟩
    · rintro ⟨x, hx, he⟩
      exact hx.1.ne' (hinj (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2, hb.2]⟩) he)
    · rintro ⟨x, hx, he⟩
      exact hx.2.ne (hinj (abs_lt.2 ⟨by linarith [hx.1, hb.2], by linarith [hx.2]⟩) he)
  · exact absurd rfl h1
  · refine ⟨Circle.exp '' Ioo b (a + 2 * π),
      isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn, ⟨s, ⟨h, hs.2⟩, rfl⟩, ?_, ?_,
      ?_⟩
    · rw [← Circle.exp_add_two_pi]
      exact hcl (h.trans hs.2) ⟨(h.trans hs.2).le, le_rfl⟩
    · rintro ⟨x, hx, he⟩
      exact (hb.1.trans_lt hx.1).ne' (hinj (abs_lt.2 ⟨by linarith [hx.1, hb.1], by linarith [hx.2]⟩)
        he)
    · rintro ⟨x, hx, he⟩
      exact hx.1.ne' (hinj (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2, hb.1]⟩) he)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- The complement of a smooth circle is dense in an open set. -/
theorem subset_closure_sdiff_circle {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {U V : Set S} (hU : IsOpen U)
    (hV : U \ range c ⊆ V) : U ⊆ closure V := by
  have h := dense_compl_circles (a := fun _ : Unit => c) (fun _ => hc)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  rw [iUnion_const] at h
  exact (h.open_subset_closure_inter hU).trans (closure_mono hV)

omit [CompactSpace S] in
/-- Off a closed set a circle is the core of a band. -/
theorem exists_isBand_of_notMem {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {A : Set S} (hA : IsClosed A) {p : S}
    (hp : p ∈ range c) (hpA : p ∉ A) : ∃ G : ℝ × ℝ → S, IsBand G ∧ ∃ s, G (s, 0) = p ∧
      ∀ᶠ z in 𝓝 (s, (0 : ℝ)), G z ∈ A ∪ range c ↔ z.2 = 0 := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨G, hG, hG0⟩ := DualCore.exists_isBand_core (b := ⟨c, hc.contMDiff.continuous⟩) hc
  have hG0' : ∀ s, G (s, 0) = c (Circle.exp s) := hG0
  refine ⟨G, hG, s, hG0' s, ?_⟩
  filter_upwards [hG.contMDiff.continuous.continuousAt.eventually
    (hA.isOpen_compl.mem_nhds ((hG0' s).symm ▸ hpA)),
    (continuous_snd.abs.continuousAt (x := (s, (0 : ℝ)))).eventually_lt_const
      (show |(0 : ℝ)| < 1 by simp)] with z h1 h2
  rw [mem_union, or_iff_right h1]
  refine ⟨fun ⟨u, hu⟩ => ?_, fun h0 => ⟨Circle.exp z.1, by rw [← hG0', ← h0]⟩⟩
  obtain ⟨r, rfl⟩ := Circle.exp_surjective u
  exact (hG.injective z (r, 0) h2 (by simp) (by rw [hG0', hu])).1

/-- **A circle across another does not separate more**, even if it touches the rest of the set in
one point. -/
theorem isPreconnected_compl_union_touching {b c : Circle → S}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {u₀ u₁ : Circle}
    (hbc : ∀ v, c v ∈ range b ↔ v = u₀)
    (htr : ∀ u v, b u = c v → (conj (velocity b u) * velocity c v).im ≠ 0)
    {A : Set S} (hA : IsClosed A) (hbA : Disjoint (range b) A) (hcA : ∀ v, c v ∈ A ↔ v = u₁)
    (hconn : IsPreconnected (A ∪ range b)ᶜ) : IsPreconnected (A ∪ range b ∪ range c)ᶜ := by
  have hbcl : IsClosed (range b) := (isCompact_range hb.contMDiff.continuous).isClosed
  have hccl : IsClosed (range c) := (isCompact_range hc.contMDiff.continuous).isClosed
  have hAb := hA.union hbcl
  refine isPreconnected_compl_of_subset_closure subset_union_left hconn
    (subset_closure_sdiff_circle hc hAb.isOpen_compl fun x hx h => h.elim hx.1 hx.2)
    fun p hp hpA => ?_
  obtain ⟨v, rfl⟩ := hp.resolve_left hpA
  -- beside the crossing
  have hx : (A ∪ range c) ∩ range b = {c u₀} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr ⟨_, rfl⟩, (hbc u₀).2 rfl⟩)
    rintro x ⟨h | ⟨v, rfl⟩, hx⟩
    · exact absurd h (disjoint_left.1 hbA hx)
    · rw [(hbc v).1 hx]
      rfl
  have hnear := eventually_hasJoinedSides (α := fun _ : Unit => b) (a := fun _ : Unit => c)
    (fun _ => hb) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hc)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ _ => htr) (hA.union hccl) (i := ())
    hx (by
      filter_upwards [hA.isOpen_compl.mem_nhds (disjoint_left.1 hbA ((hbc u₀).2 rfl))] with y hy
      exact ⟨fun h => ⟨(), h.resolve_left hy⟩, fun ⟨_, h⟩ => Or.inr h⟩)
  rw [iUnion_const, ← union_assoc, union_comm (range b)] at hnear
  -- the arc
  obtain ⟨T, hT, hvT, hclT, h0T, h1T⟩ := exists_circleArc (u₀ := u₀) (u₁ := u₁) (u := v)
    (fun h => hpA (Or.inr ((hbc v).2 h))) fun h => hpA (Or.inl ((hcA v).2 h))
  obtain ⟨_, hz, t, ht, rfl⟩ := mem_closure_iff_nhds.1
    (image_closure_subset_closure_image hc.contMDiff.continuous (mem_image_of_mem c hclT)) _ hnear
  refine (hz (Or.inr ⟨t, rfl⟩) fun h => h0T ?_).of_isPreconnected
    (hT.image c hc.contMDiff.continuous.continuousOn) ?_ (mem_image_of_mem c ht)
      (mem_image_of_mem c hvT)
  · rwa [← hc.isEmbedding.injective h]
  · rintro _ ⟨t, ht, rfl⟩
    exact exists_isBand_of_notMem hc hAb ⟨t, rfl⟩ fun h => h.elim
      (fun h => h1T ((hcA t).1 h ▸ ht)) fun h => h0T ((hbc t).1 h ▸ ht)

/-- **An arc that ends on a closed set does not separate more.** -/
theorem isPreconnected_compl_union_whisker {G : ℝ × ℝ → S} (hG : IsBand G) {A : Set S}
    (hA : IsClosed A) (hAc : IsPreconnected Aᶜ) {a b : ℝ} (hab : a < b) (hab' : b < a + 2 * π)
    (h : ∀ s ∈ Ico a b, G (s, 0) ∉ A) (hb : G (b, 0) ∈ A) :
    IsPreconnected (A ∪ (fun s => G (s, 0)) '' Icc a b)ᶜ := by
  have hGc := hG.contMDiff.continuous
  set P := (fun s => G (s, 0)) '' Icc a b with hP
  have hγ := hG.isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl) fun _ => by simp
  refine isPreconnected_compl_of_subset_closure subset_union_left hAc
    (subset_closure_sdiff_circle hγ hA.isOpen_compl fun x hx h => h.elim hx.1 ?_)
    fun p hp hpA => ?_
  · rintro ⟨s, -, rfl⟩
    exact hx.2 ⟨Circle.exp s, Surgery.graphCircle_zero_exp hG s⟩
  obtain ⟨s, hs, rfl⟩ := hp.resolve_left hpA
  have hsb : s < b := hs.2.lt_of_ne fun h => hpA (by rwa [h])
  -- beside the free end
  obtain ⟨ε, hε, hεA, hε1, hεb, hεπ⟩ : ∃ ε > 0, (∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-ε) ε, G z ∉ A) ∧
      ε ≤ 1 ∧ a + ε ≤ b ∧ b + ε ≤ a + 2 * π := by
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1
      ((hA.isOpen_compl.preimage hGc).mem_nhds (h a ⟨le_rfl, hab⟩))
    refine ⟨min (min r 1) (min (b - a) (a + 2 * π - b)), by simp [hr, hab, hab'], fun z hz => ?_,
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have h1 := (min_le_left (min r 1) (min (b - a) (a + 2 * π - b))).trans (min_le_left _ _)
      refine hrA (Metric.mem_ball.2 (max_lt ?_ ?_))
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1.1, hz.1.2]
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.2.1, hz.2.2]
    · linarith [(min_le_right (min r 1) (min (b - a) (a + 2 * π - b))).trans (min_le_left _ _)]
    · linarith [(min_le_right (min r 1) (min (b - a) (a + 2 * π - b))).trans (min_le_right _ _)]
  have hmem : ∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-ε) ε, (G z ∈ A ∪ P ↔ z.2 = 0 ∧ a ≤ z.1) := by
    intro z hz
    rw [mem_union, or_iff_right (hεA z hz)]
    refine ⟨fun ⟨r, hr, he⟩ => ?_, fun h => ⟨z.1, ⟨h.2, by linarith [hz.1.2]⟩, by rw [← h.1]⟩⟩
    rw [← hG.eq_of_abs_lt (p := (r, 0)) (by simp) (abs_lt.2 ⟨by linarith [hz.2.1],
      by linarith [hz.2.2]⟩) he (abs_lt.2 ⟨by linarith [hz.1.2, hr.1], by linarith [hz.1.1, hr.2]⟩)]
    exact ⟨rfl, hr.1⟩
  have hend : ∀ s ∈ Ico a (a + ε), HasJoinedSides (A ∪ P) (G (s, 0)) := fun s hs => by
    have hpre : ∀ a b c d : ℝ, IsPreconnected (Ioo a b ×ˢ Ioo c d) := fun a b c d =>
      isPreconnected_Ioo.prod isPreconnected_Ioo
    set R : Set (ℝ × ℝ) := Ioo (a - ε) (a + ε) ×ˢ Ioo 0 ε ∪ Ioo (a - ε) a ×ˢ Ioo (-ε) ε ∪
      Ioo (a - ε) (a + ε) ×ˢ Ioo (-ε) 0
    have hR : IsPreconnected R :=
      IsPreconnected.union' ⟨(a - ε / 2, -(ε / 2)), Or.inr ⟨⟨by simp only; linarith, by
        simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩, ⟨by
        simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by
        simp only; linarith⟩ (IsPreconnected.union' ⟨(a - ε / 2, ε / 2), ⟨⟨by
        simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by
        simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩, by
        simp only; linarith, by simp only; linarith⟩ (hpre _ _ _ _) (hpre _ _ _ _)) (hpre _ _ _ _)
    have hRB : R ⊆ Ioo (a - ε) (a + ε) ×ˢ Ioo (-ε) ε := union_subset (union_subset
      (prod_mono_right (Ioo_subset_Ioo_left (by linarith))) (prod_mono_left
        (Ioo_subset_Ioo_right (by linarith)))) (prod_mono_right (Ioo_subset_Ioo_right hε.le))
    refine ⟨G '' R, ?_, hR.image G hGc.continuousOn, G '' (Ioo (a - ε) (a + ε) ×ˢ Ioo (-ε) ε),
      (hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => (abs_lt.2 hp.2).trans_le
        hε1).mem_nhds (mem_image_of_mem G ⟨⟨by linarith [hs.1], hs.2⟩, by simp [hε]⟩), ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hm
      obtain ⟨h1, h2⟩ := (hmem z (hRB hz)).1 hm
      rcases hz with (hz | hz) | hz
      exacts [hz.2.1.ne' h1, hz.1.2.not_ge h2, hz.2.2.ne h1]
    · rintro _ ⟨⟨z, hz, rfl⟩, hm⟩
      refine mem_image_of_mem G ?_
      rcases lt_trichotomy z.2 0 with h | h | h
      · exact Or.inr ⟨hz.1, hz.2.1, h⟩
      · exact Or.inl (Or.inr ⟨⟨hz.1.1, not_le.1 fun h' => hm ((hmem z hz).2 ⟨h, h'⟩)⟩, hz.2⟩)
      · exact Or.inl (Or.inl ⟨hz.1, h, hz.2.2⟩)
  -- along the arc
  rcases hs.1.eq_or_lt with rfl | has
  · exact hend a ⟨le_rfl, by linarith⟩
  refine (hend (a + ε / 2) ⟨by linarith, by linarith⟩).of_isPreconnected
    (P := (fun s => G (s, 0)) '' Ioo a b)
    (isPreconnected_Ioo.image _ (hGc.comp (by fun_prop)).continuousOn) ?_
    ⟨a + ε / 2, ⟨by linarith, by linarith⟩, rfl⟩ ⟨s, ⟨has, hsb⟩, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨G, hG, r, rfl, ?_⟩
  filter_upwards [hGc.continuousAt.eventually (hA.isOpen_compl.mem_nhds (h r ⟨hr.1.le, hr.2⟩)),
    (continuous_snd.abs.continuousAt (x := (r, (0 : ℝ)))).eventually_lt_const
      (show |(0 : ℝ)| < 1 by simp), continuousAt_fst.eventually (Ioo_mem_nhds hr.1 hr.2)]
    with z h1 h2 h3
  rw [mem_union, or_iff_right h1]
  exact ⟨fun ⟨x, _, hx⟩ => (hG.injective z (x, 0) h2 (by simp) hx.symm).1,
    fun h0 => ⟨z.1, Ioo_subset_Icc_self h3, by rw [← h0]⟩⟩

end FurtherProofs.ContactClass

end
