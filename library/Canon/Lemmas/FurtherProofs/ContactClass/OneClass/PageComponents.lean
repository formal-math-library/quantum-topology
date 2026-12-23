/-
Components of parts of a page.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageHomogeneity
import Canon.Manifold3.Contact

/-!
# Components of parts of a page

The closed pages of an open book are locally connected.  So the points of a compact part of a page
that are joined to the binding off loops are joined to it off a neighbourhood of the loops, and a
component of an open part of the page comes to each set that it is joined to.

## Main results

* `FurtherProofs.ContactClass.nonempty_closure_connectedComponentIn_inter`: components come to the
  sets that they are joined to.
* `FurtherProofs.ContactClass.exists_forall_isPreconnected`: a uniform distance from the loops.
* `FurtherProofs.ContactClass.exists_isPreconnected_closedPage`: closed pages are locally
  connected.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- A component of a locally connected set `S` comes to the set `B` if a connected part of `S ∪ B`
joins one of its points to `B`. -/
theorem nonempty_closure_connectedComponentIn_inter {S B C : Set X} {x : X} (hC : IsPreconnected C)
    (hCS : C ⊆ S ∪ B) (hxC : x ∈ C) (hxS : x ∈ S) (hB : (C ∩ B).Nonempty)
    (hl : ∀ z ∈ S, ∃ K ⊆ S, IsPreconnected K ∧ ∀ᶠ y in 𝓝 z, y ∈ S ∪ B → y ∈ K) :
    (closure (connectedComponentIn S x) ∩ B).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, disjoint_left] at h
  set D := connectedComponentIn S x with hDdef
  have hD : ∀ z ∈ C, z ∈ closure D → ∀ᶠ y in 𝓝 z, y ∈ C → y ∈ D := by
    intro z hz hzD
    obtain ⟨K, hKS, hK, hKz⟩ := hl z ((hCS hz).resolve_right (h hzD))
    obtain ⟨y, hyD, hy⟩ := ((mem_closure_iff_frequently.1 hzD).and_eventually hKz).exists
    have hKD := hK.subset_connectedComponentIn (hy (.inl (connectedComponentIn_subset S x hyD))) hKS
    rw [← connectedComponentIn_eq hyD] at hKD
    exact hKz.mono fun y hy hyC => hKD (hy (hCS hyC))
  obtain ⟨b, hbC, hb⟩ := hB
  obtain ⟨y, hyC, h1, h2⟩ := hC {z | ∀ᶠ y in 𝓝 z, y ∈ C → y ∈ D} (closure D)ᶜ
    isOpen_setOfPred_eventually_nhds isClosed_closure.isOpen_compl
    (fun z hz => (em (z ∈ closure D)).imp (hD z hz) id)
    ⟨x, hxC, hD x hxC (subset_closure (mem_connectedComponentIn hxS))⟩ ⟨b, hbC, fun h' => h h' hb⟩
  exact h2 (subset_closure (h1.self_of_nhds hyC))

/-- **A uniform distance.**  The points of a compact set that are joined to `B` off `Γ` in the
locally connected set `Y` are joined to it off one neighbourhood of `Γ`. -/
theorem exists_forall_isPreconnected {Y B Γ W : Set X} {K : ℝ → Set X} (hK : Monotone K)
    (hKΓ : ∀ z ∈ Y \ Γ, ∃ t > 0, z ∉ K t ∧ IsClosed (K t))
    (hl : ∀ z ∈ Y, ∀ N ∈ 𝓝 z, ∃ C ⊆ N ∩ Y, IsPreconnected C ∧ ∀ᶠ y in 𝓝 z, y ∈ Y → y ∈ C)
    (hW : IsCompact W)
    (h : ∀ x ∈ W, ∃ C ⊆ Y \ Γ, IsPreconnected C ∧ x ∈ C ∧ (C ∩ B).Nonempty) :
    ∃ t > 0, ∀ x ∈ W, ∃ C ⊆ Y \ K t, IsPreconnected C ∧ x ∈ C ∧ (C ∩ B).Nonempty := by
  let E : ℝ → Set X := fun t => {x | ∃ C ⊆ Y \ K t, IsPreconnected C ∧ x ∈ C ∧ (C ∩ B).Nonempty}
  let G : ℝ → Set X := fun t => {x | ∀ᶠ y in 𝓝 x, y ∈ Y → y ∈ E t}
  have hE : Antitone E := fun s t hst x ⟨C, hC, h⟩ =>
    ⟨C, hC.trans (sdiff_subset_sdiff_right (hK hst)), h⟩
  have hG : Antitone G := fun s t hst x hx => hx.mono fun y hy hyY => hE hst (hy hyY)
  have hGo : ∀ t, IsOpen (G t) := fun t => isOpen_setOfPred_eventually_nhds
  have key : ∀ z ∈ Y \ Γ, ∃ C : Set X, (∀ᶠ y in 𝓝 z, y ∈ Y → y ∈ C) ∧
      ((∃ y ∈ C, ∃ s > 0, y ∈ E s) → ∃ s > 0, z ∈ G s) ∧ (z ∈ B → ∃ s > 0, z ∈ E s) := by
    intro z hz
    obtain ⟨t, ht, hzt, hKt⟩ := hKΓ z hz
    obtain ⟨C, hCN, hC, hCz⟩ := hl z hz.1 _ (hKt.isOpen_compl.mem_nhds hzt)
    refine ⟨C, hCz, ?_, fun hzB => ⟨t, ht, {z}, singleton_subset_iff.2 ⟨hz.1, hzt⟩,
      isPreconnected_singleton, rfl, z, rfl, hzB⟩⟩
    rintro ⟨y, hy, s, hs, D, hDs, hD, hyD, hDB⟩
    refine ⟨min s t, lt_min hs ht, hCz.mono fun x hx hxY => ⟨C ∪ D, ?_, hC.union y hy hyD hD,
      .inl (hx hxY), hDB.mono (inter_subset_inter_left B subset_union_right)⟩⟩
    exact union_subset (fun x hx => ⟨(hCN hx).2, fun h => (hCN hx).1 (hK (min_le_right s t) h)⟩)
      (hDs.trans (sdiff_subset_sdiff_right (hK (min_le_left s t))))
  have hWG : W ⊆ ⋃ t : {t : ℝ // 0 < t}, G t := by
    intro x hx
    obtain ⟨C, hCY, hC, hxC, b, hbC, hbB⟩ := h x hx
    by_contra hxG
    have hor : ∀ z ∈ C, z ∈ (⋃ t : {t : ℝ // 0 < t}, G t) ∨
        ∀ᶠ y in 𝓝 z, y ∈ C → y ∉ ⋃ t : {t : ℝ // 0 < t}, G t := by
      intro z hz
      obtain ⟨D, hD, hDG, -⟩ := key z (hCY hz)
      refine or_iff_not_imp_left.2 fun hzG => hD.mono fun y hy hyC hyG => hzG ?_
      obtain ⟨s, hs⟩ := mem_iUnion.1 hyG
      obtain ⟨t, ht, hzt⟩ := hDG ⟨y, hy (hCY hyC).1, s, s.2, hs.self_of_nhds (hCY hyC).1⟩
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hzt⟩
    obtain ⟨D, hD, hDG, hDB⟩ := key b (hCY hbC)
    obtain ⟨s, hs, hbs⟩ := hDB hbB
    obtain ⟨t, ht, hbt⟩ := hDG ⟨b, hD.self_of_nhds (hCY hbC).1, s, hs, hbs⟩
    obtain ⟨y, hyC, hy1, hy2⟩ := hC (⋃ t : {t : ℝ // 0 < t}, G t)
      {z | ∀ᶠ y in 𝓝 z, y ∈ C → y ∉ ⋃ t : {t : ℝ // 0 < t}, G t}
      (isOpen_iUnion fun t => hGo t) isOpen_setOfPred_eventually_nhds hor
      ⟨b, hbC, mem_iUnion.2 ⟨⟨t, ht⟩, hbt⟩⟩ ⟨x, hxC, (hor x hxC).resolve_left hxG⟩
    exact hy2.self_of_nhds hyC hy1
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨⟨t, ht⟩, hWt⟩ := hW.elim_directed_cover (fun t : {t : ℝ // 0 < t} => G t)
    (fun t => hGo t) hWG (directed_of_isDirected_ge fun s t hst => hG hst)
  exact ⟨t, ht, fun x hx => (hWt hx).self_of_nhds (by
    obtain ⟨C, hCY, -, hxC, -⟩ := h x hx
    exact (hCY hxC).1)⟩

end Topology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- **Closed pages are locally connected.** -/
theorem exists_isPreconnected_closedPage (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    {z : M} (hz : z ∈ (⋃ i, range (L i)) ∪ {q | π q = -1}) {N : Set M} (hN : N ∈ 𝓝 z) :
    ∃ C ⊆ N ∩ ((⋃ i, range (L i)) ∪ {q | π q = -1}), IsPreconnected C ∧
      ∀ᶠ y in 𝓝 z, y ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} → y ∈ C := by
  obtain ⟨hsm, -, T, -, hπ⟩ := hB
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  by_cases hzL : z ∈ ⋃ i, range (L i)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hzL
    rw [← T.core] at hN ⊢
    obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 ((T.continuous i).continuousAt hN)
    have hc : Continuous fun p : ℝ × ℝ => T i (p.1, ((-p.2 : ℝ) : ℂ)) :=
      (T.continuous i).comp (by fun_prop)
    refine ⟨(fun p : ℝ × ℝ => T i (p.1, ((-p.2 : ℝ) : ℂ))) '' (Metric.ball t η ×ˢ Ico 0 η), ?_,
      (((convex_ball t η).prod (convex_Ico 0 η)).isPreconnected).image _ hc.continuousOn, ?_⟩
    · rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
      have hn : ‖((-x : ℝ) : ℂ)‖ = x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx.1]
      refine ⟨hηN ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, hn]
        exact ⟨hs, hx.2⟩
      · rcases hx.1.eq_or_lt with rfl | h0
        · refine .inl (mem_iUnion.2 ⟨i, s, ?_⟩)
          simp [← T.core]
        · refine .inr ((hπ i s _ ?_).trans ?_)
          · simpa using h0.ne'
          · have : (x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
            rw [hn]
            push_cast
            field_simp
    · refine (T.isOpenMap i).image_mem_nhds (Metric.ball_mem_nhds (t, (0 : ℂ)) hη) |> fun h =>
        mem_of_superset h ?_
      rintro _ ⟨⟨s, w⟩, hp, rfl⟩ hy
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hp
      refine ⟨(s, ‖w‖), ⟨hp.1, norm_nonneg w, hp.2⟩, ?_⟩
      suffices ((-‖w‖ : ℝ) : ℂ) = w by simp only [this]
      by_cases hw : w = 0
      · simp [hw]
      · have h1 : π (T i (s, w)) = -1 := hy.resolve_left fun h => hw (by
          obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
          rw [← T.core] at hu
          exact (T.injective hu).2.1.symm)
        rw [hπ i s w hw, div_eq_iff (by exact_mod_cast (norm_pos_iff.2 hw).ne')] at h1
        push_cast
        exact (neg_one_mul _).symm.trans h1.symm
  · obtain ⟨f, R, -, hR, hf, -, -, hfR, hfN, -, hev⟩ := exists_pagePatch hL hsm hzL
      (hz.resolve_left hzL) hN
    refine ⟨f '' R, ?_, hR.image f hf.continuousOn, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨hfN (mem_image_of_mem f hp), .inr (hfR p hp).1⟩
    · filter_upwards [hev, hL.isOpen_compl.mem_nhds hzL] with y hy hyL h
      exact hy (h.resolve_left hyL)

end FurtherProofs.ContactClass
