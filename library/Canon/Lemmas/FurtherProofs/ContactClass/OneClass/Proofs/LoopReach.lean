/-
The page off loops that cross one strip each reaches the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.ArcStar
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PageDisc
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook

/-!
# Loops that cross one strip each

Loops at a point of a page meet in this point alone, and each of them crosses one strip of an open
book, at one place.  Then every other point of the page is joined to the binding off the loops: the
page off thin bands is a disc, and the loops are a star of arcs in it.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_reaching`: the way to the binding.
-/

open Set Function Filter Metric Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Where a loop crosses the middle of a strip, it runs through its thin parts once. -/
theorem eventually_exists_crossing {X : Type*} {g : ℝ → X} {F : ℝ × ℝ → X} {u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) {θ : ℝ → ℝ} (hθ : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u)
    (hθ0 : θ u₀ = 0) (hθ' : 0 < deriv θ u₀) (hg : ∀ᶠ u in 𝓝 u₀, g u = F (1 / 2, θ u)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ a b, 0 < a ∧ b < 1 ∧ a < b ∧
      (∀ u ∈ Ioo a b, ∃ s ∈ Ioo (-η) η, g u = F (1 / 2, s)) ∧
      (∀ s ∈ Ioo (-η) η, ∃ u ∈ Ioo a b, g u = F (1 / 2, s)) ∧
      ∀ s ∈ Icc (-η) η, ∃ u ∈ Icc a b, g u = F (1 / 2, s) := by
  have h1 : ∀ᶠ u in 𝓝 u₀, 0 < deriv θ u :=
    ((hθ.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).eventually
      (lt_mem_nhds hθ')
  obtain ⟨r, hr, h⟩ := (nhds_basis_Icc_pos u₀).eventually_iff.1
    ((eventually_mem_set.2 (Ioo_mem_nhds hu₀.1 hu₀.2)).and (hθ.and (h1.and hg)))
  have hc : ContinuousOn θ (Icc (u₀ - r) (u₀ + r)) := fun u hu =>
    (h hu).2.1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn θ (Icc (u₀ - r) (u₀ + r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun u hu => (h (interior_subset hu)).2.2.1
  have hl : u₀ - r ∈ Icc (u₀ - r) (u₀ + r) := ⟨le_rfl, by linarith⟩
  have hm₀ : u₀ ∈ Icc (u₀ - r) (u₀ + r) := ⟨by linarith, by linarith⟩
  have hr' : u₀ + r ∈ Icc (u₀ - r) (u₀ + r) := ⟨by linarith, le_rfl⟩
  have h2 : 0 < -θ (u₀ - r) := by linarith [hm hl hm₀ (by linarith)]
  have h3 : 0 < θ (u₀ + r) := by linarith [hm hm₀ hr' (by linarith)]
  filter_upwards [Ioo_mem_nhdsGT h2, Ioo_mem_nhdsGT h3] with η hη hη'
  have hv : ∀ s ∈ Icc (-η) η, ∃ u ∈ Icc (u₀ - r) (u₀ + r), θ u = s := fun s hs =>
    intermediate_value_Icc (by linarith) hc ⟨by linarith [hs.1, hη.2], by linarith [hs.2, hη'.2]⟩
  obtain ⟨a, ha, ha'⟩ := hv (-η) ⟨le_rfl, by linarith [hη.1]⟩
  obtain ⟨b, hb, hb'⟩ := hv η ⟨by linarith [hη.1], le_rfl⟩
  have hab : a < b := (hm.lt_iff_lt ha hb).1 (by linarith [hη.1])
  have hsub : Icc a b ⊆ Icc (u₀ - r) (u₀ + r) := Icc_subset_Icc ha.1 hb.2
  refine ⟨a, b, (h ha).1.1, (h hb).1.2, hab, fun u hu => ⟨θ u, ?_, ?_⟩, fun s hs => ?_,
    fun s hs => ?_⟩
  · have hu' := hsub (Ioo_subset_Icc_self hu)
    exact ⟨ha' ▸ hm ha hu' hu.1, hb' ▸ hm hu' hb hu.2⟩
  · exact (h (hsub (Ioo_subset_Icc_self hu))).2.2.2
  · obtain ⟨u, hu, rfl⟩ := hv s (Ioo_subset_Icc_self hs)
    exact ⟨u, ⟨(hm.lt_iff_lt ha hu).1 (ha'.trans_lt hs.1), (hm.lt_iff_lt hu hb).1
      (hs.2.trans_eq hb'.symm)⟩, (h hu).2.2.2⟩
  · obtain ⟨u, hu, rfl⟩ := hv s hs
    exact ⟨u, ⟨(hm.le_iff_le ha hu).1 (ha'.trans_le hs.1), (hm.le_iff_le hu hb).1
      (hs.2.trans_eq hb'.symm)⟩, (h hu).2.2.2⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- **The page off the loops reaches the binding.** -/
theorem IsStripBook.exists_reaching (hB : IsStripBook o T ρ δ F) {κ : Type*} [Finite κ] [Nonempty κ]
    {w : M} {g : κ → ℝ → M} (hg : ∀ k, ContinuousOn (g k) (Icc 0 1)) (hg0 : ∀ k, g k 0 = w)
    (hg1 : ∀ k, g k 1 = w)
    (hpage : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ρ (g k u) = -1 ∧ g k u ∉ ⋃ i, range (L i))
    (hinj : ∀ k l, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g k u = g l v → k = l ∧ u = v)
    {j : κ → Fin d}
    (hgF : ∀ k i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g k u = F i p → i = j k ∧ p.1 = 1 / 2)
    (hcross : ∀ k, ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧
      θ u₀ = 0 ∧ 0 < deriv θ u₀ ∧ ∀ᶠ u in 𝓝 u₀, g k u = F (j k) (1 / 2, θ u)) {x : M}
    (hx : ρ x = -1) (hxB : x ∉ ⋃ i, range (L i)) (hxg : x ∉ ⋃ k, g k '' Icc 0 1) :
    ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ i, range (L i)).Nonempty ∧
      C ⊆ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) \ ⋃ k, g k '' Icc 0 1 := by
  have hF := hB.isStripSystem
  have hc : ∀ k, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ a b, 0 < a ∧ b < 1 ∧ a < b ∧
      (∀ u ∈ Ioo a b, ∃ s ∈ Ioo (-η) η, g k u = F (j k) (1 / 2, s)) ∧
      (∀ s ∈ Ioo (-η) η, ∃ u ∈ Ioo a b, g k u = F (j k) (1 / 2, s)) ∧
      ∀ s ∈ Icc (-η) η, ∃ u ∈ Icc a b, g k u = F (j k) (1 / 2, s) := fun k => by
    obtain ⟨u₀, hu₀, θ, hθ, hθ0, hθ', h⟩ := hcross k
    exact eventually_exists_crossing hu₀ hθ hθ0 hθ' h
  obtain ⟨η, h, hη, hη'⟩ := ((eventually_all.2 hc).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  choose a b ha hb hab hin hout hout' using h
  -- a loop meets the closed bands between the times `a` and `b` alone
  have hband : ∀ k i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-η) η, g k u = F i p →
      i = j k ∧ p.1 = 1 / 2 ∧ u ∈ Icc (a k) (b k) := fun k i u hu p hp he => by
    obtain ⟨rfl, h1⟩ := hgF k i u hu p ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩ he
    obtain ⟨v, hv, hvp⟩ := hout' k p.2 hp.2
    have h2 : F (j k) p = F (j k) (1 / 2, p.2) := by rw [← h1]
    have h3 := (hinj k k v ⟨(ha k).trans_le hv.1, hv.2.trans_lt (hb k)⟩ u hu
      (hvp.trans (h2.symm.trans he.symm))).2
    exact ⟨rfl, h1, h3 ▸ hv⟩
  have hwF : w ∉ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η) := by
    obtain ⟨k⟩ := id ‹Nonempty κ›
    rw [← hg0 k]
    rintro (h1 | h1)
    · exact (hpage k 0 (by simp)).2 h1
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h1
      exact (hband k i 0 (by simp) p hp he.symm).2.2.1.not_gt (ha k)
  have hw : ρ w = -1 := by
    obtain ⟨k⟩ := id ‹Nonempty κ›
    rw [← hg0 k]
    exact (hpage k 0 (by simp)).1
  obtain ⟨Q, q, hQ⟩ := hB.exists_isPageCut
  obtain ⟨G, hGc, hGi, hGK, hGb, -, hG0⟩ := exists_pageDisc o hB.pos hB.isOpenBook.1 hB.apply_tube
    hF hQ ⟨hη, by linarith⟩ hw hwF
  have hK : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      F i p ∈ (⋃ i, range (L i)) ∪ {q | ρ q = -1} := fun i p hp => by
    by_cases h1 : p.1 = 0 ∨ p.1 = 1
    · exact Or.inl ((strip_mem_binding_iff hF i hp).2 h1)
    · push Not at h1
      exact Or.inr (hF.mem_page i p ⟨⟨hp.1.1.lt_of_ne' h1.1, hp.1.2.lt_of_ne h1.2⟩, hp.2⟩).1
  -- a point of a closed band slides to the binding
  have hslide : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-η) η, F i p ∉ ⋃ k, g k '' Icc 0 1 →
      ∃ C : Set M, IsPreconnected C ∧ F i p ∈ C ∧ (C ∩ ⋃ i, range (L i)).Nonempty ∧
        C ⊆ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) \ ⋃ k, g k '' Icc 0 1 := fun i p hp hpg => by
    obtain ⟨I, hI, hpI, hI1, hI2, hI3⟩ : ∃ I : Set ℝ, IsPreconnected I ∧ p.1 ∈ I ∧
        I ⊆ Icc 0 1 ∧ (1 / 2 ∈ I → p.1 = 1 / 2) ∧ ((0 : ℝ) ∈ I ∨ (1 : ℝ) ∈ I) := by
      rcases le_or_gt p.1 (1 / 2) with h2 | h2
      · exact ⟨Icc 0 p.1, isPreconnected_Icc, ⟨hp.1.1, le_rfl⟩, Icc_subset_Icc_right hp.1.2,
          fun h => h2.antisymm h.2, Or.inl ⟨le_rfl, hp.1.1⟩⟩
      · exact ⟨Icc p.1 1, isPreconnected_Icc, ⟨le_rfl, hp.1.2⟩, Icc_subset_Icc_left hp.1.1,
          fun h => absurd h.1 h2.not_ge, Or.inr ⟨hp.1.2, le_rfl⟩⟩
    have hbox : ∀ s ∈ I, (s, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
      ⟨hI1 hs, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    refine ⟨(fun s => F i (s, p.2)) '' I, hI.image _ ((hF.continuousOn i).comp (by fun_prop) hbox),
      ⟨p.1, hpI, rfl⟩, ?_, ?_⟩
    · rcases hI3 with h2 | h2
      · exact ⟨_, ⟨0, h2, rfl⟩, (strip_mem_binding_iff hF i (hbox 0 h2)).2 (Or.inl rfl)⟩
      · exact ⟨_, ⟨1, h2, rfl⟩, (strip_mem_binding_iff hF i (hbox 1 h2)).2 (Or.inr rfl)⟩
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨hK i _ (hbox s hs), fun h2 => ?_⟩
      obtain ⟨k, u, hu, he⟩ := mem_iUnion.1 h2
      obtain ⟨-, h3, -⟩ := hband k i u hu (s, p.2) ⟨hI1 hs, hp.2⟩ he
      obtain rfl : p.1 = s := (hI2 (h3 ▸ hs)).trans h3.symm
      exact hpg h2
  by_cases hx1 : x ∈ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η)
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx1
    exact hslide i p hp hxg
  obtain ⟨y, hy, rfl⟩ : x ∈ G '' ball 0 1 := by
    rw [hGb]
    exact ⟨Or.inr hx, not_or.2 ⟨hxB, hx1⟩⟩
  -- the loops off the bands are legs in the disc
  let J : κ × Bool → Set ℝ := fun p => cond p.2 (Icc (b p.1) 1) (Icc 0 (a p.1))
  have hJ : ∀ p, ∀ u ∈ J p, u ∈ Icc (0 : ℝ) 1 ∧ u ∉ Ioo (a p.1) (b p.1) := by
    rintro ⟨k, _ | _⟩ u hu
    · exact ⟨⟨hu.1, by linarith [hu.2, hab k, hb k]⟩, fun h => h.1.not_ge hu.2⟩
    · exact ⟨⟨by linarith [hu.1, hab k, ha k], hu.2⟩, fun h => h.2.not_ge hu.1⟩
  have hJc : ∀ p, IsCompact (J p) ∧ Convex ℝ (J p) := by
    rintro ⟨k, _ | _⟩ <;> exact ⟨isCompact_Icc, convex_Icc _ _⟩
  have hmem : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ G '' closedBall 0 1 ↔ u ∉ Ioo (a k) (b k) :=
    fun k u hu => by
      rw [hGK]
      refine ⟨fun h1 h2 => ?_, fun h1 => ⟨Or.inr (hpage k u hu).1, fun h2 => ?_⟩⟩
      · obtain ⟨s, hs, he⟩ := hin k u h2
        exact h1.2 (mem_iUnion.2 ⟨j k, (1 / 2, s), ⟨by norm_num, hs⟩, he.symm⟩)
      · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h2
        obtain ⟨rfl, h3, -⟩ := hband k i u hu p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩ he.symm
        obtain ⟨v, hv, h4⟩ := hout k p.2 hp.2
        rw [← h3] at h4
        have h5 := (hinj k k v ⟨(ha k).trans hv.1, hv.2.trans (hb k)⟩ u hu (h4.trans he)).2
        exact h1 (h5 ▸ hv)
  let γ : κ × Bool → ℝ → ℂ := fun p u => invFunOn G (closedBall 0 1) (g p.1 u)
  have hm : ∀ p, ∀ u ∈ J p, g p.1 u ∈ G '' closedBall 0 1 := fun p u hu =>
    (hmem p.1 u (hJ p u hu).1).2 (hJ p u hu).2
  have hγ : ∀ p, ∀ u ∈ J p, G (γ p u) = g p.1 u := fun p u hu => invFunOn_eq (hm p u hu)
  have hγc : ∀ p, ContinuousOn (γ p) (J p) := fun p =>
    (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) hGc hGi).comp
      ((hg p.1).mono fun u hu => (hJ p u hu).1) (hm p)
  -- two points of the legs
  have hleg : ∀ p q, ∀ u ∈ J p, ∀ v ∈ J q, g p.1 u = g q.1 v → (p = q ∧ u = v) ∨ g p.1 u = w := by
    intro p q u hu v hv he
    by_cases h1 : u = 0 ∨ u = 1
    · rcases h1 with rfl | rfl
      · exact Or.inr (hg0 _)
      · exact Or.inr (hg1 _)
    push Not at h1
    have h2 := (hJ p u hu).1
    obtain ⟨h3, rfl⟩ := hinj p.1 q.1 u ⟨h2.1.lt_of_ne' h1.1, h2.2.lt_of_ne h1.2⟩ v (hJ q v hv).1 he
    obtain ⟨k, c⟩ := p
    obtain ⟨l, c'⟩ := q
    obtain rfl : k = l := h3
    refine Or.inl ⟨?_, rfl⟩
    have := hab k
    cases c <;> cases c'
    · rfl
    · exact absurd (hv.1.trans hu.2) this.not_ge
    · exact absurd (hu.1.trans hv.2) this.not_ge
    · rfl
  have hγi : ∀ p, InjOn (γ p) (J p) := fun p u hu v hv he => by
    have h1 : g p.1 u = g p.1 v := by rw [← hγ p u hu, ← hγ p v hv, he]
    have h2 : ∀ x ∈ J p, g p.1 x = w → x = cond p.2 1 0 := fun x hx hxw => by
      have h3 : ¬ (0 < x ∧ x < 1) := fun h3 =>
        h3.1.ne' (hinj p.1 p.1 x h3 0 (by simp) (hxw.trans (hg0 _).symm)).2
      obtain ⟨k, _ | _⟩ := p
      · exact (not_lt.1 fun h4 => h3 ⟨h4, by linarith [hx.2, hab k, hb k]⟩).antisymm hx.1
      · exact hx.2.antisymm (not_lt.1 fun h4 => h3 ⟨by linarith [hx.1, hab k, ha k], h4⟩)
    rcases hleg p p u hu v hv h1 with h3 | h3
    · exact h3.2
    · rw [h2 u hu h3, h2 v hv (h1.symm.trans h3)]
  obtain ⟨C, hC, hyC, ⟨z₀, hz₀C, hz₀⟩, hCs⟩ := exists_isPreconnected_sphere
    (A := fun p => γ p '' J p) (x := 0)
    (fun p => Jordan.isLogTrivial_image (hJc p).1 (hJc p).2 (hγc p) (hγi p))
    (fun p => (hJc p).1.image_of_continuousOn (hγc p)) (fun p q hpq => by
      rintro _ ⟨⟨u, hu, rfl⟩, v, hv, he⟩
      have h1 := (hleg p q u hu v hv (by rw [← hγ p u hu, ← hγ q v hv, he])).resolve_left
        fun h => hpq h.1
      refine hGi (invFunOn_mem (hm p u hu)) (mem_closedBall_self zero_le_one) ?_
      rw [hγ p u hu, h1, hG0])
    (fun p => by
      rintro _ ⟨u, hu, rfl⟩
      exact invFunOn_mem (hm p u hu)) (ball_subset_closedBall hy) (fun hyA => by
      obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hyA
      rw [hγ p u hu] at hxg
      exact hxg (mem_iUnion.2 ⟨p.1, u, (hJ p u hu).1, rfl⟩))
  have hL : ∀ z ∈ C, G z ∉ ⋃ k, g k '' Icc 0 1 := fun z hz hzL => by
    obtain ⟨k, u, hu, he⟩ := mem_iUnion.1 hzL
    have h1 := (hmem k u hu).1 (he ▸ mem_image_of_mem G (hCs hz).1)
    obtain ⟨c, hc⟩ : ∃ c, u ∈ J (k, c) := by
      rcases le_or_gt u (a k) with h2 | h2
      · exact ⟨false, hu.1, h2⟩
      · exact ⟨true, not_lt.1 fun h3 => h1 ⟨h2, h3⟩, hu.2⟩
    refine (hCs hz).2 (mem_iUnion.2 ⟨(k, c), u, hc,
      hGi (invFunOn_mem (hm (k, c) u hc)) (hCs hz).1 ?_⟩)
    rw [hγ (k, c) u hc, he]
  have hGC : G '' C ⊆ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) \ ⋃ k, g k '' Icc 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hGK.le (mem_image_of_mem G (hCs hz).1)).1, hL z hz⟩
  have hGp : IsPreconnected (G '' C) := hC.image G (hGc.mono fun z hz => (hCs hz).1)
  -- the end on the circle
  have hGz : G z₀ ∉ G '' ball 0 1 := by
    rintro ⟨z, hz, he⟩
    rw [← hGi (ball_subset_closedBall hz) (hCs hz₀C).1 he] at hz₀
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hz₀)
  rw [hGb] at hGz
  have h3 : G z₀ ∈ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η) :=
    by_contra fun h3 => hGz ⟨(hGC ⟨z₀, hz₀C, rfl⟩).1, h3⟩
  rcases h3 with h3 | h3
  · exact ⟨G '' C, hGp, ⟨y, hyC, rfl⟩, ⟨G z₀, ⟨z₀, hz₀C, rfl⟩, h3⟩, hGC⟩
  · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h3
    obtain ⟨C', hC', h4, h5, h6⟩ := hslide i p hp (he ▸ hL z₀ hz₀C)
    rw [he] at h4
    exact ⟨G '' C ∪ C', IsPreconnected.union (G z₀) ⟨z₀, hz₀C, rfl⟩ h4 hGp hC',
      Or.inl ⟨y, hyC, rfl⟩, h5.mono (inter_subset_inter_left _ subset_union_right),
      union_subset hGC h6⟩

end FurtherProofs.ContactClass
