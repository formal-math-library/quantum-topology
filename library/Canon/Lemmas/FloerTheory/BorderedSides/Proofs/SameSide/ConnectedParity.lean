/-
Three discs with rims that cancel in pairs in a connected surface.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.DiscParity

/-!
# Parity of three discs in a connected surface

Off the rims the number of open discs through a point, counted modulo two, does not change across
an arc shared by two rims, and the small sets at the corners do not disconnect.  So in a connected
surface, closed or not, it takes one value.

## Main results

* `FloerTheory.BorderedSides.exists_disc_separating_connected`: if one disc holds one of two points
  and not the other, so does one of the other two.
-/

open Set Filter Topology Metric Canon Sutured.Slides

noncomputable section

namespace FloerTheory.BorderedSides

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- The number modulo two of the open discs through a point. -/
private def discCount (g : Fin 3 → ℂ → Y) (y : Y) : ZMod 2 :=
  open scoped Classical in ∑ l, if y ∈ g l '' ball 0 1 then 1 else 0

/-- Next to a point off the corners the count off the rims is constant, and such points occur. -/
private theorem exists_discCount_eq (hY : HasPlaneCharts Y) {g : Fin 3 → ℂ → Y}
    (hg : ∀ l, IsDiscMap (g l)) {y : Y}
    (hlocal : (∃ l, y ∈ g l '' sphere 0 1) →
      ∃ h : ℝ × ℝ → Y, IsOpenEmbedding h ∧ h (0, 0) = y ∧ ∃ l,
        Disjoint (range h) (g l '' sphere 0 1) ∧
          ∀ l', l' ≠ l → range h ∩ g l' '' sphere 0 1 = h '' {q | q.2 = 0}) :
    ∃ c, (∀ᶠ z in 𝓝 y, z ∉ (⋃ l, g l '' sphere 0 1) → discCount g z = c) ∧
      ∃ᶠ z in 𝓝 y, z ∉ ⋃ l, g l '' sphere 0 1 := by
  classical
  have hmem : ∀ (l : Fin 3) (S : Set Y), IsPreconnected S → Disjoint S (g l '' sphere 0 1) →
      ∀ a ∈ S, ∀ b ∈ S, (a ∈ g l '' ball 0 1 ↔ b ∈ g l '' ball 0 1) := fun l S hS hd a ha b hb => by
    rcases isPreconnected_iff_subset_of_disjoint.1 hS _ _ ((hg l).isOpen_image_ball hY)
        (hg l).isCompact_image.isClosed.isOpen_compl (fun x hx => by
          by_contra hn
          simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
          obtain ⟨w, hw, rfl⟩ := hn.2
          rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
          · exact hn.1 ⟨w, mem_ball_zero_iff.2 h, rfl⟩
          · exact disjoint_left.1 hd hx ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩)
        (eq_empty_of_forall_notMem fun x hx =>
          hx.2.2 (image_mono ball_subset_closedBall hx.2.1)) with h | h
    · exact iff_of_true (h ha) (h hb)
    · exact iff_of_false (fun hc => h ha (image_mono ball_subset_closedBall hc))
        fun hc => h hb (image_mono ball_subset_closedBall hc)
  by_cases hy : y ∈ ⋃ l, g l '' sphere 0 1
  · obtain ⟨h, hh, rfl, l, hl, hl'⟩ := hlocal (mem_iUnion.1 hy)
    have hoff : ∀ q, h q ∉ (⋃ l, g l '' sphere 0 1) → q.2 ≠ 0 := fun q hq h0 => by
      obtain ⟨l', hne⟩ := exists_ne l
      exact hq (mem_iUnion.2 ⟨l', ((hl' l' hne).symm.subset ⟨q, h0, rfl⟩).2⟩)
    choose! s hs using fun l' (hne : l' ≠ l) =>
      exists_mem_iff_of_rim hY (hg l') hh (hl' l' hne)
    refine ⟨discCount g (h (0, 1)), ?_, ?_⟩
    · filter_upwards [hh.isOpen_range.mem_nhds (mem_range_self ((0 : ℝ), (0 : ℝ)))]
      rintro _ ⟨q, rfl⟩ hq
      have hl0 := hmem l _ (isPreconnected_range hh.continuous) hl (h q) (mem_range_self q)
        (h (0, 1)) (mem_range_self _)
      have key : ∀ a b : Fin 3, a ≠ l → b ≠ l →
          ((if h q ∈ g a '' ball 0 1 then (1 : ZMod 2) else 0) +
              if h q ∈ g b '' ball 0 1 then 1 else 0) =
            (if h (0, 1) ∈ g a '' ball 0 1 then 1 else 0) +
              if h (0, 1) ∈ g b '' ball 0 1 then 1 else 0 := fun a b ha hb => by
        simp only [hs a ha, hs b hb]
        rcases lt_or_gt_of_ne (hoff q hq) with hlt | hgt
        · cases s a <;> cases s b <;> norm_num [hlt, hlt.le, hlt.not_gt] <;> rfl
        · cases s a <;> cases s b <;> norm_num [hgt, hgt.le, hgt.not_gt]
      fin_cases l <;> simp only [discCount, Fin.sum_univ_three]
      · simp only [Fin.zero_eta] at hl0; simp only [hl0]
        linear_combination key 1 2 (by decide) (by decide)
      · simp only [Fin.mk_one] at hl0; simp only [hl0]
        linear_combination key 0 2 (by decide) (by decide)
      · simp only [Fin.reduceFinMk] at hl0; simp only [hl0]
        linear_combination key 0 1 (by decide) (by decide)
    · have hc : Tendsto (fun r : ℝ => h (0, r)) (𝓝[≠] 0) (𝓝 (h (0, 0))) :=
        ((hh.continuous.comp (by fun_prop : Continuous fun r : ℝ => ((0 : ℝ), r))).tendsto 0
          ).mono_left nhdsWithin_le_nhds
      refine hc.frequently (Eventually.frequently
        (eventually_mem_nhdsWithin.mono fun r (hr : r ≠ 0) hR => ?_))
      obtain ⟨l', hl''⟩ := mem_iUnion.1 hR
      rcases eq_or_ne l' l with rfl | hne
      · exact disjoint_left.1 hl (mem_range_self _) hl''
      · obtain ⟨q', hq', he⟩ := (hl' l' hne).subset ⟨mem_range_self _, hl''⟩
        rw [hh.injective he] at hq'
        exact hr hq'
  · have hRc : IsClosed (⋃ l, g l '' sphere 0 1) := isClosed_iUnion_of_finite fun l =>
      ((isCompact_sphere 0 1).image_of_continuousOn
        ((hg l).continuousOn.mono sphere_subset_closedBall)).isClosed
    have hall : ∀ l, ∀ᶠ z in 𝓝 y, (z ∈ g l '' ball 0 1 ↔ y ∈ g l '' ball 0 1) := fun l => by
      have hnr : y ∉ g l '' sphere 0 1 := fun h => hy (mem_iUnion.2 ⟨l, h⟩)
      by_cases hyl : y ∈ g l '' ball 0 1
      · filter_upwards [((hg l).isOpen_image_ball hY).mem_nhds hyl] with z hz
        exact iff_of_true hz hyl
      · have hyD : y ∉ g l '' closedBall 0 1 := by
          rw [← ball_union_sphere, image_union]
          exact fun h => h.elim hyl hnr
        filter_upwards [(hg l).isCompact_image.isClosed.isOpen_compl.mem_nhds hyD] with z hz
        exact iff_of_false (fun h => hz (image_mono ball_subset_closedBall h)) hyl
    refine ⟨discCount g y, (eventually_all.2 hall).mono fun z hz _ => by
      simp only [discCount, hz], ?_⟩
    exact (hRc.isOpen_compl.eventually_mem hy).frequently

/-- **Parity in a connected surface.**  Three discs whose rims cancel in pairs off small closed
sets, each inside an open set with connected rest: if the third open disc holds `p` and not `q`,
one of the other two holds exactly one of them. -/
theorem exists_disc_separating_connected [PreconnectedSpace Y] (hY : HasPlaneCharts Y)
    {g : Fin 3 → ℂ → Y} (hg : ∀ l, IsDiscMap (g l)) {κ : Type*} [Finite κ] {U B : κ → Set Y}
    (hU : ∀ j, IsOpen (U j)) (hB : ∀ j, IsClosed (B j)) (hBU : ∀ j, B j ⊆ U j)
    (hdis : Pairwise fun j k => Disjoint (U j) (U k))
    (hann : ∀ j, IsPreconnected (U j \ B j))
    (hlocal : ∀ y, (∀ j, y ∉ B j) → (∃ l, y ∈ g l '' sphere 0 1) →
      ∃ h : ℝ × ℝ → Y, IsOpenEmbedding h ∧ h (0, 0) = y ∧ ∃ l,
        Disjoint (range h) (g l '' sphere 0 1) ∧
          ∀ l', l' ≠ l → range h ∩ g l' '' sphere 0 1 = h '' {q | q.2 = 0})
    {p q : Y} (hp : ∀ j, p ∉ U j) (hq : ∀ j, q ∉ U j) (hpr : ∀ l, p ∉ g l '' sphere 0 1)
    (hqr : ∀ l, q ∉ g l '' sphere 0 1)
    (hp2 : p ∈ g 2 '' ball 0 1) (hq2 : q ∉ g 2 '' ball 0 1) :
    ∃ l : Fin 3, l ≠ 2 ∧
      ((p ∈ g l '' ball 0 1 ∧ q ∉ g l '' ball 0 1) ∨
        (q ∈ g l '' ball 0 1 ∧ p ∉ g l '' ball 0 1)) := by
  classical
  set R := ⋃ l, g l '' sphere 0 1
  set S := ⋃ j, B j
  have hS : IsClosed S := isClosed_iUnion_of_finite hB
  have hnS : ∀ y ∉ S, ∀ j, y ∉ B j := fun y hy j hj => hy (mem_iUnion.2 ⟨j, hj⟩)
  -- the points next to which the count is `c`
  let O : ZMod 2 → Set Y := fun c =>
    {y | y ∉ S ∧ ∀ᶠ z in 𝓝 y, z ∉ R → discCount g z = c}
  have hO : ∀ c, IsOpen (O c) := fun c =>
    hS.isOpen_compl.inter
      (isOpen_setOfPred_eventually_nhds (p := fun z => z ∉ R → discCount g z = c))
  have hcov : ∀ y ∉ S, ∃ c, y ∈ O c := fun y hy =>
    let ⟨c, hc, _⟩ := exists_discCount_eq hY hg (hlocal y (hnS y hy))
    ⟨c, hy, hc⟩
  have huniq : ∀ {y c c'}, y ∈ O c → y ∈ O c' → c = c' := fun {y c c'} h h' => by
    obtain ⟨-, -, hfreq⟩ := exists_discCount_eq hY hg (hlocal y (hnS y h.1))
    obtain ⟨z, hz, h1, h2⟩ := (hfreq.and_eventually (h.2.and h'.2)).exists
    exact (h1 hz).symm.trans (h2 hz)
  have hside : ∀ j, U j \ B j ⊆ O 0 ∨ U j \ B j ⊆ O 1 := fun j => by
    refine isPreconnected_iff_subset_of_disjoint.1 (hann j) _ _ (hO 0) (hO 1) (fun y hy => ?_)
      (eq_empty_of_forall_notMem fun y hy => zero_ne_one (huniq hy.2.1 hy.2.2))
    obtain ⟨c, hc⟩ := hcov y fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rcases eq_or_ne k j with rfl | hkj
      · exact hy.2 hk
      · exact disjoint_left.1 (hdis hkj) (hBU k hk) hy.1
    fin_cases c
    exacts [Or.inl hc, Or.inr hc]
  -- with the small sets added
  let J : Set κ := {j | U j \ B j ⊆ O 0 ∧ ¬U j \ B j ⊆ O 1}
  let V₀ := O 0 ∪ ⋃ j ∈ J, U j
  let V₁ := O 1 ∪ ⋃ j ∈ Jᶜ, U j
  have hin : ∀ j y, y ∈ U j → y ∉ S → y ∈ U j \ B j := fun j y hy hyS => ⟨hy, hnS y hyS j⟩
  have hJc : ∀ j ∉ J, U j \ B j ⊆ O 1 := fun j hj =>
    (hside j).elim (fun h => not_not.1 fun h' => hj ⟨h, h'⟩) id
  have hdisj : V₀ ∩ V₁ = ∅ := eq_empty_of_forall_notMem fun y hy => by
    rcases hy with ⟨h0 | h0, h1 | h1⟩
    · exact zero_ne_one (huniq h0 h1)
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 h1
      exact zero_ne_one (huniq h0 (hJc j hj (hin j y hyj h0.1)))
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 h0
      exact zero_ne_one (huniq (hj.1 (hin j y hyj h1.1)) h1)
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 h0
      obtain ⟨j', hj', hyj'⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (hdis fun e : j = j' => hj' (e ▸ hj)) hyj hyj'
  have hall : univ ⊆ V₀ ∪ V₁ := fun y _ => by
    by_cases hy : y ∈ S
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hjJ : j ∈ J
      exacts [Or.inl (Or.inr (mem_biUnion hjJ (hBU j hj))),
        Or.inr (Or.inr (mem_biUnion hjJ (hBU j hj)))]
    · obtain ⟨c, hc⟩ := hcov y hy
      fin_cases c
      exacts [Or.inl (Or.inl hc), Or.inr (Or.inl hc)]
  have hone : ∃ c, ∀ x, (∀ j, x ∉ U j) → (∀ l, x ∉ g l '' sphere 0 1) → discCount g x = c := by
    rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ V₀ V₁
        ((hO 0).union (isOpen_biUnion fun j _ => hU j))
        ((hO 1).union (isOpen_biUnion fun j _ => hU j)) hall (by rw [univ_inter, hdisj]) with h | h
    · refine ⟨0, fun x hx hxr => ?_⟩
      rcases h (mem_univ x) with h' | h'
      · exact h'.2.self_of_nhds fun hR => let ⟨l, hl⟩ := mem_iUnion.1 hR; hxr l hl
      · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h'
        exact absurd hj (hx j)
    · refine ⟨1, fun x hx hxr => ?_⟩
      rcases h (mem_univ x) with h' | h'
      · exact h'.2.self_of_nhds fun hR => let ⟨l, hl⟩ := mem_iUnion.1 hR; hxr l hl
      · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h'
        exact absurd hj (hx j)
  obtain ⟨c, hc⟩ := hone
  have h := (hc p hp hpr).trans (hc q hq hqr).symm
  simp only [discCount, Fin.sum_univ_three, hp2, hq2, if_true, if_false] at h
  by_contra hno
  push Not at hno
  have h0 : p ∈ g 0 '' ball 0 1 ↔ q ∈ g 0 '' ball 0 1 :=
    ⟨(hno 0 (by decide)).1, (hno 0 (by decide)).2⟩
  have h1 : p ∈ g 1 '' ball 0 1 ↔ q ∈ g 1 '' ball 0 1 :=
    ⟨(hno 1 (by decide)).1, (hno 1 (by decide)).2⟩
  simp only [h0, h1] at h
  exact one_ne_zero (α := ZMod 2) (by linear_combination h)

end FloerTheory.BorderedSides

end
