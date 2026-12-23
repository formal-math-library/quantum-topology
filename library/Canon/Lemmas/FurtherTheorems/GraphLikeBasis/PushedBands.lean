/-
Flat links pushed into the surface of a banded graph.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Lift
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LevelRegion
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.MovedCores
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Recore

/-!
# Flat links pushed into the surface

A flat link of a region round the surface `P` of a banded graph, with its centre lines in `P`, is
isotopic in the region to a flat link of `P × [-1, 1]` over a system of curves which joins the same
ends of strands.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_pushed`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {N : Set (F × ℝ)} {k n m : ℕ} {ξ : Fin k → ℝ → F × ℝ} {b : Fin n → ℝ × ℝ → F}
  {a : Fin m → ℝ × ℝ → F}

/-- The shifts of the centre lines of a flat link which push them into the surface. -/
theorem IsLevelRegion.exists_shifts {U : Set ℂ} (e : F ≃ₜ U)
    (hN : IsLevelRegion G N) (hξ : G.IsPointCable colour ξ)
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)))
    (hP : coreSet b a ⊆ G.pointSurface) (hC : IsCellSystem G colour (coreSet b a)) :
    ∃ (η : ℝ) (gb : Fin n → ℝ → ℝ) (ga : Fin m → ℝ → ℝ), 0 < η ∧
      (∀ j, ∀ p ∈ bandRect, (0 < p.1 ∧ p.1 < η) ∨ (1 - η < p.1 ∧ p.1 < 1) →
        a j p ∈ interior G.pointSurface) ∧
      (∀ i, ContDiff ℝ ∞ (gb i)) ∧ (∀ i s, gb i (s + 1) = gb i s) ∧ (∀ i s, |gb i s| ≤ 1 / 4) ∧
      (∀ i s, b i (s, 0) ∈ marks G colour → gb i s = 0) ∧
      (∀ i s, IsInside (closedCell G) G.pointSurface (b i) (s, gb i s)) ∧
      (∀ j, ContDiff ℝ ∞ (ga j)) ∧ (∀ j s, |ga j s| ≤ 1 / 4) ∧ (∀ j, ga j 0 = 0 ∧ ga j 1 = 0) ∧
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ marks G colour → ga j s = 0) ∧
      (∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, IsInside (closedCell G) G.pointSurface (a j) (s, ga j s)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨η, hη, hnear⟩ := hN.exists_near h hξ
  have hcl : ∀ c, IsClosed (closedCell G c) := fun c => (isCompact_closedCell c).isClosed
  have hSP : ∀ c ∈ {c | InSurface G c}, closedCell G c ⊆ G.pointSurface := by
    rintro (v | e) hc
    · exact fun x hx => .inl (mem_iUnion₂.2 ⟨v, hc, hx⟩)
    · exact fun x hx => .inr (mem_iUnion.2 ⟨e, hx⟩)
  have hdisc := fun (c : Fin nV ⊕ Fin nE) (_ : c ∈ {c | InSurface G c}) =>
    nonempty_closedCell_homeomorph (G := G) c
  have hself : ∀ {f : ℝ × ℝ → F} {s : ℝ}, f (s, 0) ∈ interior G.pointSurface →
      IsInside (closedCell G) G.pointSurface f (s, 0) := fun hf => ⟨hf, fun c => Iff.rfl⟩
  choose gb hgb hgbp hgb4 hgb0 hgbi using fun i =>
    (hN.isCellCore_band h hP hC i).exists_periodic_push e hcl hSP hdisc
      (show (0 : ℝ) < 1 / 4 by norm_num) (flat_loop_facts h i).2.1 fun s => by
        simp only [mem_ofPred_eq, (flat_loop_facts h i).2.1]
  choose ga hga hga4 hga0 hgai using fun j =>
    (hN.isCellCore_rect h hP hC hη j (hnear j)).exists_push e hcl hSP hdisc
      (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨η, gb, ga, hη, hnear, hgb, hgbp, fun i s => (hgb4 i s).le, hgb0, fun i s => ?_, hga,
    fun j s => (hga4 j s).le, fun j => ⟨hga0 j 0 (.inl (.inl ?_)), hga0 j 1 (.inl (.inr ?_))⟩,
    fun j s hs hm => hga0 j s (.inr ⟨hs, hm⟩), fun j s hs => ?_⟩
  · by_cases hm : b i (s, 0) ∈ marks G colour
    · rw [hgb0 i s hm]
      exact hself (hN.mem_interior_of_mem_marks hm ((flat_loop_facts h i).2.2.2.2 s))
    · exact hgbi i s hm
  · exact (half_pos hη).le
  · show 1 - η / 2 ≤ 1
    linarith
  · by_cases hm : s ∈ Iic (η / 2) ∪ Ici (1 - η / 2) ∪
      {s ∈ Icc (0 : ℝ) 1 | a j (s, 0) ∈ marks G colour}
    · rw [hga0 j s hm]
      refine hself ?_
      rcases hm with (h1 | h1) | h1
      · exact hnear j (s, 0) ⟨Ioo_subset_Icc_self hs, h0⟩
          (.inl ⟨hs.1, (show s ≤ η / 2 from h1).trans_lt (half_lt_self hη)⟩)
      · exact hnear j (s, 0) ⟨Ioo_subset_Icc_self hs, h0⟩
          (.inr ⟨by linarith [show 1 - η / 2 ≤ s from h1], hs.2⟩)
      · exact hN.mem_interior_of_mem_marks h1.2 ((flat_arc_facts h j).2.2.2 s hs 0 h0)
    · exact hgai j s hm

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A strip and the disc at one of its ends contain the ends of strands there. -/
theorem endPoint_mem_closedCell (e : Fin nE) (c : Bool) (l : Fin (colour e)) :
    G.endPoint colour e c l ∈ closedCell G (.inr e) ∧
      G.endPoint colour e c l ∈ closedCell G (.inl (G.ends e c)) := by
  have h : G.endPoint colour e c l ∈
      G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ G.disc (G.ends e c) := by
    rw [G.strip_inter_disc]
    exact ⟨c, rfl, _, Ioo_subset_Icc_self (cableCentre_mem_Ioo l), rfl⟩
  exact h

/-- The pushed centre lines are moved inside their cells. -/
theorem isMovedInCells_of_shifts
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)))
    (hC : IsCellSystem G colour (coreSet b a)) {gb : Fin n → ℝ → ℝ} {ga : Fin m → ℝ → ℝ}
    (hgb0 : ∀ i s, b i (s, 0) ∈ marks G colour → gb i s = 0)
    (hgbi : ∀ i s, ∀ c, b i (s, gb i s) ∈ closedCell G c ↔ b i (s, 0) ∈ closedCell G c)
    (hga0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ marks G colour → ga j s = 0)
    (hgai : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ c,
      a j (s, ga j s) ∈ closedCell G c ↔ a j (s, 0) ∈ closedCell G c)
    {b' : Fin n → ℝ × ℝ → F} {a' : Fin m → ℝ × ℝ → F}
    (h' : IsFlatParam G ξ b' a') (hb' : ∀ i s, b' i (s, 0) = b i (s, gb i s))
    (ha' : ∀ j s, a' j (s, 0) = a j (s, ga j s)) :
    IsMovedInCells G colour ((univ : Set (Fin n ⊕ Fin m)) ×ˢ Icc (0 : ℝ) 1)
      (fun x => x.1.elim (fun i => b i (x.2, 0)) fun j => a j (x.2, 0))
      (fun x => x.1.elim (fun i => b' i (x.2, 0)) fun j => a' j (x.2, 0)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have habs : |(0 : ℝ)| ≤ 1 := by norm_num
  have hcont : ∀ {N : Set (F × ℝ)} {b : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F},
      IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)) →
      ContinuousOn (fun x : (Fin n ⊕ Fin m) × ℝ => x.1.elim (fun i => b i (x.2, 0))
        fun j => a j (x.2, 0)) (univ ×ˢ Icc (0 : ℝ) 1) := fun h => by
    refine continuousOn_prod_of_discrete_left.2 ?_
    rintro (i | j)
    · exact ((flat_loop_facts h i).1.continuous.comp (Continuous.prodMk_left 0)).continuousOn
    · exact (flat_arc_facts h j).1.continuousOn.comp (Continuous.prodMk_left 0).continuousOn
        fun s hs => ⟨hs.2, h0⟩
  have heq : ∀ {N N' : Set (F × ℝ)} {b b' : Fin n → ℝ × ℝ → F} {a a' : Fin m → ℝ × ℝ → F},
      IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)) →
      IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N' ξ (fun i q => (b' i q, 0)) (fun j q => (a' j q, 0)) →
      ∀ x ∈ (univ : Set (Fin n ⊕ Fin m)) ×ˢ Icc (0 : ℝ) 1,
      ∀ y ∈ (univ : Set (Fin n ⊕ Fin m)) ×ˢ Icc (0 : ℝ) 1,
        (x.1.elim (fun i => b i (x.2, 0)) fun j => a j (x.2, 0)) =
          (y.1.elim (fun i => b i (y.2, 0)) fun j => a j (y.2, 0)) →
        (x.1.elim (fun i => b' i (x.2, 0)) fun j => a' j (x.2, 0)) =
          (y.1.elim (fun i => b' i (y.2, 0)) fun j => a' j (y.2, 0)) := by
    rintro N N' b b' a a' h h' ⟨i | j, s⟩ ⟨-, hs⟩ ⟨i' | j', s'⟩ ⟨-, hs'⟩ he
    · obtain ⟨rfl, -, z, rfl⟩ := h.1.2.2.2.1 i i' s 0 s' 0 habs habs (Prod.ext he rfl)
      exact ((show Function.Periodic (fun s => b' i (s, 0)) 1 from
        fun s => (flat_loop_facts h' i).2.1 s 0).int_mul z s).symm.trans (by simp)
    · exact (h.2.2.2.2.2.1 i j' s 0 habs (s', 0) ⟨hs', h0⟩ (Prod.ext he rfl)).elim
    · exact (h.2.2.2.2.2.1 i' j s' 0 habs (s, 0) ⟨hs, h0⟩ (Prod.ext he.symm rfl)).elim
    · obtain ⟨rfl, hp⟩ := h.2.2.2.2.1 j j' (s, 0) ⟨hs, h0⟩ (s', 0) ⟨hs', h0⟩ (Prod.ext he rfl)
      obtain rfl := (Prod.mk.inj hp).1
      rfl
  have hmem : ∀ x ∈ (univ : Set (Fin n ⊕ Fin m)) ×ˢ Icc (0 : ℝ) 1, ∀ c,
      (x.1.elim (fun i => b' i (x.2, 0)) fun j => a' j (x.2, 0)) ∈ closedCell G c ↔
        (x.1.elim (fun i => b i (x.2, 0)) fun j => a j (x.2, 0)) ∈ closedCell G c := by
    rintro ⟨i | j, s⟩ ⟨-, hs⟩ c
    · simpa only [Sum.elim_inl, hb'] using hgbi i s c
    · simpa only [Sum.elim_inr, ha'] using hgai j s hs c
  have hrest : ∀ x ∈ (univ : Set (Fin n ⊕ Fin m)) ×ˢ Icc (0 : ℝ) 1,
      (x.1.elim (fun i => b i (x.2, 0)) fun j => a j (x.2, 0)) ∈ marks G colour →
      (x.1.elim (fun i => b' i (x.2, 0)) fun j => a' j (x.2, 0)) =
        (x.1.elim (fun i => b i (x.2, 0)) fun j => a j (x.2, 0)) := by
    rintro ⟨i | j, s⟩ ⟨-, hs⟩ hm
    · simp only [Sum.elim_inl, hb', hgb0 i s hm]
    · simp only [Sum.elim_inr, ha', hga0 j s hs hm]
  refine ⟨isCompact_univ.prod isCompact_Icc, hcont h, hcont h',
    fun x hx y hy => ⟨heq h h' x hx y hy, heq h' h x hx y hy⟩, hmem, fun x hx hm => ?_⟩
  refine hrest x hx (hm.elim id fun hm => ?_)
  by_contra hn
  have hxC : (x.1.elim (fun i => b i (x.2, 0)) fun j => a j (x.2, 0)) ∈ coreSet b a := by
    obtain ⟨i | j, s⟩ := x
    exacts [.inl ⟨i, s, rfl⟩, .inr ⟨j, s, hx.2.1, hx.2.2, rfl⟩]
  obtain ⟨e, c, l, hl⟩ := hm
  obtain ⟨h1, h2⟩ := endPoint_mem_closedCell (G := G) (colour := colour) e c l
  exact Sum.inr_ne_inl (cell_unique hC hxC hn ((hmem x hx _).1 (hl ▸ h1))
    ((hmem x hx _).1 (hl ▸ h2)))

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [T2Space F] in
/-- The centre lines of a flat link as the image of a compact set. -/
theorem image_elim_eq_coreSet (hper : ∀ i s, b i (s + 1, 0) = b i (s, 0)) :
    (fun x : (Fin n ⊕ Fin m) × ℝ => x.1.elim (fun i => b i (x.2, 0)) fun j => a j (x.2, 0)) ''
      (univ ×ˢ Icc (0 : ℝ) 1) = coreSet b a := by
  ext x
  constructor
  · rintro ⟨⟨i | j, s⟩, ⟨-, hs⟩, rfl⟩
    exacts [.inl ⟨i, s, rfl⟩, .inr ⟨j, s, hs.1, hs.2, rfl⟩]
  · rintro (⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
    · refine ⟨(.inl i, Int.fract s), ⟨trivial, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
      have h := (show Function.Periodic (fun s => b i (s, 0)) 1 from hper i).sub_int_mul_eq
        (x := s) ⌊s⌋
      rw [mul_one] at h
      exact h
    · exact ⟨(.inr j, s), ⟨trivial, h0, h1⟩, rfl⟩

/-- **Flat links can be pushed into the surface.** -/
theorem exists_pushed {U : Set ℂ} (e : F ≃ₜ U)
    (hN : IsLevelRegion G N) (hξ : G.IsPointCable colour ξ)
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) (fun j q => (a j q, 0)))
    (hP : coreSet b a ⊆ G.pointSurface) (hC : IsCellSystem G colour (coreSet b a)) :
    ∃ (b' : Fin n → ℝ × ℝ → F) (a' : Fin m → ℝ × ℝ → F), IsFlatParam G ξ b' a' ∧
      Directed.RelBandIsotopic ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ
        (bandSet (fun i q => (b i q, (0 : ℝ))) ∪ arcSet fun j q => (a j q, (0 : ℝ)))
        (bandSet (fun i q => (b' i q, (0 : ℝ))) ∪ arcSet fun j q => (a' j q, (0 : ℝ))) ∧
      ∀ C', IsPaired G colour (coreSet b a) C' → IsPaired G colour (coreSet b' a') C' := by
  obtain ⟨η, gb, ga, hη, hnear, hgb, hgbp, hgb4, hgb0, hgbi, hga, hga4, hga0, hgam, hgai⟩ :=
    hN.exists_shifts e hξ h hP hC
  obtain ⟨h₁, hset⟩ := isRelLinkParam_recore h hgb hgbp hgb4 hga hga4 hga0
  have h0T : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the germ along the new centre lines lies in the thickened surface
  have hgerm : IsRelLinkParamOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ (η / 2) 0
      (fun i q => (b i (recore (gb i) q), (0 : ℝ))) fun j q =>
        (a j (recore (ga j) q), (0 : ℝ)) := by
    have h₂ := (h₁.isRelLinkParamOn (η / 2)).mono zero_le_one
    refine ⟨h₂.contMDiff, h₂.periodic, h₂.injective_mfderiv, h₂.band_injective,
      fun i s t ht => ?_, h₂.contMDiffOn, h₂.injective_mfderivWithin, h₂.arc_injective,
      h₂.band_ne_arc, fun j p hp => ?_, h₂.ends, h₂.surjective⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
      rw [interior_prod_eq, interior_Icc, recore_zero_right]
      exact ⟨(hgbi i s).1, by norm_num, by norm_num⟩
    · by_cases he : p.1 = 0 ∨ p.1 = 1
      · have hr : recore (ga j) p = p := by
          rcases he with he | he <;> simp [recore, he, hga0 j, Prod.ext_iff]
        obtain ⟨d, c, y, hc, hy, hd⟩ := flat_arc_ends h hξ j p.1 he
        have h3 : a j p = G.strip d (endCoord c 0, y p.2) := by
          rw [show endCoord c 0 = if c then (1 : ℝ) else 0 by cases c <;> simp [endCoord]]
          exact hd p.2 hp.1.2
        obtain ⟨h4, h5⟩ := mem_boundary_of_notMem (P := G.pointSurface) (x := a j p)
          (.inr (mem_iUnion.2 ⟨d, _, ⟨by cases c <;> simp [endCoord], Ioo_subset_Icc_self
            (hy p.2 hp.1.2)⟩, h3.symm⟩)) (h3 ▸ end_notMem_interior hc (hy p.2 hp.1.2))
        simp only [hr]
        exact ⟨h4, iff_of_true h5 he⟩
      · obtain ⟨hne0, hne1⟩ := not_or.1 he
        have hs : p.1 ∈ Ioo (0 : ℝ) 1 :=
          ⟨hp.1.1.1.lt_of_ne (Ne.symm hne0), hp.1.1.2.lt_of_ne hne1⟩
        have hmem : a j (recore (ga j) p) ∈ interior G.pointSurface := by
          rcases hp.2 with h3 | h3
          · rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl (abs_nonpos_iff.1 h3), recore_zero_right]
            exact (hgai j p.1 hs).1
          · exact hnear j _ ⟨hp.1.1, abs_le.1 (abs_recore_le (hga4 j p.1) (abs_le.2 hp.1.2))⟩
              (h3.imp (fun h3 => ⟨hs.1, by show p.1 < η; linarith⟩)
                fun h3 => ⟨by show 1 - η < p.1; linarith, hs.2⟩)
        obtain ⟨h4, h5⟩ := mem_and_notMem_boundary hmem (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
        exact ⟨h4, iff_of_false h5 he⟩
  obtain ⟨c, w, ht, hfam⟩ := exists_isTaper_isRelFamily_narrow
    (fun i => (h₁.1.1 i).comp contDiff_snd.contMDiff)
    (fun j => (h₁.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    (half_pos hη) fun _ _ => hgerm
  have h₂ := hfam.2.2 0 ⟨le_rfl, zero_le_one⟩
  have hiso := h₁.relBandIsotopic_narrow ht.pos ht.le_one (w := fun _ => w) (fun _ => ht.contDiff)
    (fun _ => ht.width_pos) (fun _ => ht.width_le_one) fun _ => ⟨ht.width_zero, ht.width_one⟩
  rw [hset] at hiso
  have hends : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ d,
      a j (s, ga j s) ∈ closedCell G d ↔ a j (s, 0) ∈ closedCell G d := fun j s hs d => by
    rcases hs.1.eq_or_lt with rfl | h3
    · rw [(hga0 j).1]
    rcases hs.2.eq_or_lt with rfl | h4
    · rw [(hga0 j).2]
    · exact (hgai j s ⟨h3, h4⟩).2 d
  refine ⟨thinBand c fun i q => b i (recore (gb i) q),
    narrowArc (fun _ => w) fun j q => a j (recore (ga j) q), h₂, hiso, fun C' hC' => ?_⟩
  have hm := isMovedInCells_of_shifts h hC hgb0 (fun i s => (hgbi i s).2) hgam hends
    (b' := thinBand c fun i q => b i (recore (gb i) q))
    (a' := narrowArc (fun _ => w) fun j q => a j (recore (ga j) q)) h₂
    (fun i s => by rw [thinBand_apply, mul_zero, recore_zero_right])
    fun j s => by rw [narrowArc_apply, mul_zero, recore_zero_right]
  rw [← image_elim_eq_coreSet fun i s => (flat_loop_facts h i).2.1 s 0] at hC'
  rw [← image_elim_eq_coreSet fun i s => IsFlatParam.periodic h₂ i s 0]
  exact isPaired_of_moved hm hC'

end FurtherTheorems.GraphLikeBasis
