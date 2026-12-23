import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement

/-!
# Agreement of graphs is local

## Main results

* `FurtherTheorems.AnnularNets.agreeOutside_of_local`: graphs agree outside a set if they agree near
  every point off it.
* `FurtherTheorems.AnnularNets.agreeOutside_inter`: graphs that agree outside two closed sets agree
  outside the intersection.
* `FurtherTheorems.AnnularNets.agreeOutside_of_finite`: finitely many points do not matter.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S}

/-- A graph occurs in another outside a set if they agree near every point off it. -/
theorem occursOutside_of_local (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') {K : Set S}
    (h : ∀ x ∉ K, ∃ N ∈ 𝓝 x, G.AgreeOutside G'.toGraphData Nᶜ) :
    G.OccursOutside G'.toGraphData K := by
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hv => ?_⟩
  · -- an inner time of the edge is no vertex of the other graph
    have hnv : ∀ m ∈ Ioo a b, G.edge e m ∉ range G'.vertex := by
      rintro m hm ⟨v', hv'⟩
      obtain ⟨N, hN, -, hN'⟩ := h _ (hn m (Ioo_subset_Icc_self hm))
      obtain ⟨v, hv, -⟩ := hN'.2 v' (by rw [hv']; simpa using mem_of_mem_nhds hN)
      exact (G.edge_mem e m ⟨ha.1.trans_lt hm.1, hm.2.trans_le hb.2⟩).2 ⟨v, hv.trans hv'⟩
    have hcont : Continuous ((Icc a b).domRestrict (G.edge e)) :=
      continuousOn_iff_continuous_domRestrict.1
        ((continuousOn_graph_edge G e).mono (Icc_subset_Icc ha.1 hb.2))
    choose N hN hNa using fun t : Icc a b => h _ (hn t t.2)
    obtain ⟨t, ht0, htm, ⟨m, hm⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc hab.le
      (c := fun i => (Icc a b).domRestrict (G.edge e) ⁻¹' interior (N i))
      (fun i => isOpen_interior.preimage hcont)
      fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hN x)⟩
    have key : ∀ n, (t n : ℝ) = a ∨ IsTraced G.toGraphData G'.toGraphData e a (t n) := by
      intro n
      induction n with
      | zero => exact .inl ht0
      | succ n ih =>
        rcases (htm n.le_succ).eq_or_lt with heq | hlt
        · rwa [← heq]
        have hlt' : (t n : ℝ) < t (n + 1) := hlt
        obtain ⟨i, hi⟩ := hcov n
        have hstep : IsTraced G.toGraphData G'.toGraphData e (t n) (t (n + 1)) :=
          (hNa i).1.1 e _ ⟨ha.1.trans (t n).2.1, (t n).2.2.trans hb.2⟩ _
            ⟨ha.1.trans (t (n + 1)).2.1, (t (n + 1)).2.2.trans hb.2⟩ hlt' fun s hs => by
              have := hi (show (⟨s, (t n).2.1.trans hs.1, hs.2.trans (t (n + 1)).2.2⟩ : Icc a b) ∈
                Icc (t n) (t (n + 1)) from ⟨hs.1, hs.2⟩)
              exact not_not_intro (interior_subset this)
        right
        rcases ih with ih | ih
        · rwa [ih] at hstep
        rcases (t n).2.1.eq_or_lt with h0 | h0
        · rwa [← h0] at hstep
        exact isTraced_append G' h0 hlt' (hnv _ ⟨h0, hlt'.trans_le (t (n + 1)).2.2⟩) ih hstep
    rcases key m with h0 | h0
    · rw [hm m le_rfl] at h0
      exact absurd h0 hab.ne'
    · rwa [hm m le_rfl] at h0
  · obtain ⟨N, hN, hN', -⟩ := h _ hv
    exact hN'.2 v (by simpa using mem_of_mem_nhds hN)

/-- **Agreement is local.** -/
theorem agreeOutside_of_local (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') {K : Set S}
    (h : ∀ x ∉ K, ∃ N ∈ 𝓝 x, G.AgreeOutside G'.toGraphData Nᶜ) :
    G.AgreeOutside G'.toGraphData K :=
  ⟨occursOutside_of_local G G' h, occursOutside_of_local G' G fun x hx =>
    let ⟨N, hN, h₁, h₂⟩ := h x hx
    ⟨N, hN, h₂, h₁⟩⟩

/-- Graphs that agree outside two closed sets agree outside the intersection. -/
theorem agreeOutside_inter (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') {K K' : Set S}
    (hK : IsClosed K) (hK' : IsClosed K') (h : G.AgreeOutside G'.toGraphData K)
    (h' : G.AgreeOutside G'.toGraphData K') : G.AgreeOutside G'.toGraphData (K ∩ K') := by
  refine agreeOutside_of_local G G' fun x hx => ?_
  by_cases hxK : x ∈ K
  · exact ⟨K'ᶜ, hK'.isOpen_compl.mem_nhds fun h => hx ⟨hxK, h⟩, by rwa [compl_compl]⟩
  · exact ⟨Kᶜ, hK.isOpen_compl.mem_nhds hxK, by rwa [compl_compl]⟩

/-- Graphs that agree outside a set and finitely many points which are no vertices agree outside
the set. -/
theorem agreeOutside_of_finite [T2Space S] (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    {K F : Set S} (hF : F.Finite) (hv : Disjoint F (range G.vertex))
    (hv' : Disjoint F (range G'.vertex)) (h : G.AgreeOutside G'.toGraphData (K ∪ F)) :
    G.AgreeOutside G'.toGraphData K := by
  have key : ∀ {U U' : Set S} (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U'),
      Disjoint F (range G.vertex) → Disjoint F (range G'.vertex) →
      G.AgreeOutside G'.toGraphData (K ∪ F) → G.OccursOutside G'.toGraphData K := by
    intro U U' G G' hv hv' h
    refine ⟨fun e a ha b hb hab hK => ?_, fun v hvK => h.1.2 v fun hm => hm.elim hvK
      fun hm => disjoint_left.1 hv hm ⟨v, rfl⟩⟩
    set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ G.edge e t ∈ F} with hTdef
    have hT1 : T ⊆ Ioo 0 1 := fun t ht =>
      ⟨ht.1.1.lt_of_ne fun h0 => disjoint_left.1 hv ht.2 ⟨_, h0 ▸ (G.edge_zero e).symm⟩,
        ht.1.2.lt_of_ne fun h1 => disjoint_left.1 hv ht.2 ⟨_, h1 ▸ (G.edge_one e).symm⟩⟩
    have hT : T.Finite := Set.Finite.of_finite_image
      (hF.subset (image_subset_iff.2 fun t ht => ht.2)) ((G.edge_injOn e).mono hT1)
    suffices key : ∀ n : ℕ, ∀ s u, a ≤ s → s < u → u ≤ b → (T ∩ Ioo s u).ncard = n →
        IsTraced G.toGraphData G'.toGraphData e s u from key _ a b le_rfl hab le_rfl rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s u has hsu hub hn
      by_cases hne : (T ∩ Ioo s u).Nonempty
      · obtain ⟨m, hmT, hm⟩ := hne
        have hlt : ∀ {x y}, Ioo x y ⊆ Ioo s u → m ∉ Ioo x y → (T ∩ Ioo x y).ncard < n :=
          fun hxy hmx => hn ▸ ncard_lt_ncard ⟨inter_subset_inter_right _ hxy,
            fun h => hmx (h ⟨hmT, hm⟩).2⟩ (hT.inter_of_left _)
        exact isTraced_append G' hm.1 hm.2 (disjoint_left.1 hv' hmT.2)
          (ih _ (hlt (Ioo_subset_Ioo_right hm.2.le) fun h => lt_irrefl _ h.2) s m has hm.1
            (hm.2.le.trans hub) rfl)
          (ih _ (hlt (Ioo_subset_Ioo_left hm.1.le) fun h => lt_irrefl _ h.1) m u
            (has.trans hm.1.le) hm.2 hub rfl)
      · have hout : ∀ t ∈ Ioo s u, G.edge e t ∉ K ∪ F := fun t ht hmem =>
          hmem.elim (hK t ⟨has.trans ht.1.le, ht.2.le.trans hub⟩) fun hm => hne ⟨t,
            ⟨⟨ha.1.trans (has.trans ht.1.le), ht.2.le.trans (hub.trans hb.2)⟩, hm⟩, ht⟩
        refine isTraced_of_interior G G' (ha.1.trans has) (hub.trans hb.2) hsu
          (fun t ht => ?_) fun x y hx hxy hy => h.1.1 e x ⟨ha.1.trans (has.trans hx.le),
            hxy.le.trans (hy.le.trans (hub.trans hb.2))⟩ y
              ⟨ha.1.trans (has.trans (hx.trans hxy).le), hy.le.trans (hub.trans hb.2)⟩ hxy
                fun t ht => hout t ⟨hx.trans_le ht.1, ht.2.trans_lt hy⟩
        rintro ⟨v', hv'⟩
        obtain ⟨v, hv, -⟩ := h.2.2 v' (hv' ▸ hout t ht)
        exact (G.edge_mem e t ⟨ha.1.trans_lt (has.trans_lt ht.1),
          ht.2.trans_le (hub.trans hb.2)⟩).2 ⟨v, hv.trans hv'⟩
  exact ⟨key G G' hv hv' h, key G' G hv' hv ⟨h.2, h.1⟩⟩

end FurtherTheorems.AnnularNets
