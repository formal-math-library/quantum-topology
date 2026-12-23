/-
The points of the tuples near a crossing tuple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CompactJoining
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Near a crossing tuple

A crossing tuple has one point at the centre and the others distinct and outside the disc.  There
is a connected set off the closed disc of radius one, reaching into the disc, such that a
connected family of tuples with two points at the centre and no other point in it or inside the
radius `3/2`, that is near the crossing tuple at one time, is the crossing tuple with one more
centre up to the given open set.

## Main results

* `FloerAnalysis.Stab.exists_crossingRegion_of_coord`: the statement for a coordinate.
* `FloerAnalysis.Stab.StabSetup.exists_crossingRegion`: the crossings of a neck.
-/

open Set Metric Topology Filter SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- The points of the disc of radius `r` of the coordinate. -/
def coordDisc {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c₀ : BoundaryCoordinates X 1) (r : ℝ) : Set X :=
  (c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' ball 0 r

/-- The discs are open. -/
theorem isOpen_coordDisc {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c₀ : BoundaryCoordinates X 1) (r : ℝ) : IsOpen (coordDisc c₀ r) :=
  (c₀.coord 0).isOpen_inter_preimage isOpen_ball

/-- The closed discs below radius four are closed. -/
theorem isClosed_closedDisc_of_target {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] (c₀ : BoundaryCoordinates X 1) (hc₀ : (c₀.coord 0).target = ball 0 4) {r : ℝ}
    (hr : r < 4) : IsClosed ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' closedBall 0 r) := by
  rw [← (c₀.coord 0).symm_image_eq_source_inter_preimage (hc₀ ▸ closedBall_subset_ball hr)]
  exact ((isCompact_closedBall _ _).image_of_continuousOn ((c₀.coord 0).continuousOn_symm.mono
    (hc₀ ▸ closedBall_subset_ball hr))).isClosed

/-- The closed discs of the coordinate of a neck are closed. -/
theorem StabSetup.isClosed_closedDisc (S : StabSetup D A J) {r : ℝ} (hr : r < 4) :
    IsClosed ((S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' closedBall 0 r) :=
  isClosed_closedDisc_of_target S.coord S.target hr

open Classical in
/-- A multiset whose elements lie in the pairwise disjoint sets, one in each of the sets, apart
from copies of one point in a further set, is the sum of those copies and a choice of elements. -/
theorem exists_map_add_replicate {X ι : Type*} {M : Multiset X} {p : X} {D : Set X} {s : Finset ι}
    {N : ι → Set X} {n : ℕ} (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (N i) (N j))
    (hD : ∀ a ∈ M, a ∈ D → a = p) (hout : ∀ a ∈ M, a ∉ D → ∃ j ∈ s, a ∈ N j)
    (hDN : ∀ j ∈ s, Disjoint D (N j)) (hn : M.countP (· ∈ D) = n)
    (hone : ∀ j ∈ s, M.countP (· ∈ N j) = 1) :
    ∃ f : ι → X, (∀ j ∈ s, f j ∈ N j) ∧ M = Multiset.replicate n p + s.val.map f := by
  have hf : ∀ j : ι, ∃ a, j ∈ s → a ∈ M ∧ a ∈ N j ∧ M.filter (· ∈ N j) = {a} := fun j => by
    by_cases hj : j ∈ s
    · have h := hone j hj
      rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at h
      obtain ⟨a, ha⟩ := h
      have hm : a ∈ M.filter (· ∈ N j) := ha ▸ Multiset.mem_singleton_self a
      exact ⟨a, fun _ => ⟨(Multiset.mem_filter.1 hm).1, (Multiset.mem_filter.1 hm).2, ha⟩⟩
    · exact ⟨p, fun h => absurd h hj⟩
  choose f hf using hf
  refine ⟨f, fun j hj => (hf j hj).2.1, ?_⟩
  conv_lhs => rw [← Multiset.filter_add_not (· ∈ D) M]
  congr 1
  · refine Multiset.eq_replicate.2 ⟨?_, fun a ha => ?_⟩
    · rw [← Multiset.countP_eq_card_filter, hn]
    · exact hD a (Multiset.mem_filter.1 ha).1 (Multiset.mem_filter.1 ha).2
  · refine Multiset.ext.2 fun a => ?_
    by_cases haD : a ∈ D
    · rw [Multiset.count_filter, if_neg (not_not.2 haD), eq_comm, Multiset.count_eq_zero]
      rintro h
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 h
      exact disjoint_left.1 (hDN j hj) haD (hf j hj).2.1
    by_cases haM : a ∈ M
    · rw [Multiset.count_filter, if_pos haD]
      obtain ⟨j, hj, haj⟩ := hout a haM haD
      have h1 : a ∈ M.filter (· ∈ N j) := Multiset.mem_filter.2 ⟨haM, haj⟩
      rw [(hf j hj).2.2, Multiset.mem_singleton] at h1
      subst h1
      have huniq : ∀ i ∈ s, f j = f i ↔ i = j := fun i hi => by
        refine ⟨fun h => by_contra fun hne => disjoint_left.1 (hdisj i hi j hj hne)
          (h ▸ (hf i hi).2.1 : f j ∈ N i) (hf j hj).2.1, fun h => h ▸ rfl⟩
      rw [← Multiset.count_filter_of_pos (p := fun b => b ∈ N j) haj, (hf j hj).2.2,
        Multiset.count_singleton_self, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
      rw [eq_comm, Finset.card_eq_one]
      exact ⟨j, Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (huniq i h.1).1 h.2, fun h => ⟨h ▸ hj, h ▸ rfl⟩⟩⟩
    · rw [Multiset.count_eq_zero.2 fun h => haM (Multiset.mem_filter.1 h).1, eq_comm,
        Multiset.count_eq_zero]
      rintro h
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 h
      exact haM (hf j hj).1

open Classical in
/-- **The region of a tuple with one point at the centre of a coordinate** and the others
distinct and outside its domain. -/
theorem exists_crossingRegion_of_coord {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] {d : ℕ}
    (c₀ : BoundaryCoordinates X 1)
    (hc₀ : (c₀.coord 0).target = ball 0 4) {O : Set (SymmetricProductSpace X d)} (hO : IsOpen O)
    {ξ : SymmetricProductSpace X d} (hpξ : c₀.point 0 ∈ points ξ) (hnd : (points ξ).Nodup)
    (hfar : ∀ a ∈ points ξ, a ∈ (c₀.coord 0).source → a = c₀.point 0) (hξO : ξ ∈ O) :
    ∃ (W : Set (SymmetricProductSpace X d)) (L : Set X),
      IsOpen W ∧ ξ ∈ W ∧ IsPreconnected L ∧
      (∀ a ∈ L, ¬ (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ ≤ 1)) ∧
      (∃ a ∈ L, a ∈ (c₀.coord 0).source ∧ 1 < ‖c₀.coord 0 a‖ ∧
        ‖c₀.coord 0 a‖ < 3 / 2) ∧
      (∀ x ∈ W, (points x).countP (· ∈ coordDisc c₀ 1) = 1 ∧
        ∀ a ∈ points x, (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ < 1 / 4) ∨
          (a ∉ L ∧ ¬ (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ ≤ 3))) ∧
      ∀ (T : Set (ℝ × ℝ)) (G : ℝ × ℝ → SymmetricProductSpace X (d + 1)),
        IsPreconnected T → ContinuousOn G T →
        (∀ z ∈ T, ∀ a ∈ points (G z), a = c₀.point 0 ∨
          (a ∉ L ∧ a ∉ coordDisc c₀ (3 / 2))) →
        ∀ z₀ ∈ T, (∃ x ∈ W, G z₀ =
          appendPoint (SymmetricProductSpace.map (collapseDisc c₀ 1) x, c₀.point 0)) →
        ∀ z ∈ T, G z ∈ (fun x => appendPoint (x, c₀.point 0)) '' O := by
  set p := c₀.point 0 with hp
  obtain ⟨t, rfl⟩ := mk_surjective ξ
  obtain ⟨i₀, hi₀⟩ := mem_points_mk.1 hpξ
  have hti : Function.Injective t := nodup_points_mk.1 hnd
  have hp0 : p ∈ (c₀.coord 0).source ∧ c₀.coord 0 p = 0 := ⟨c₀.point_mem 0, c₀.coord_point 0⟩
  have hsrc : ∀ j ≠ i₀, t j ∉ (c₀.coord 0).source := fun j hj h =>
    hj (hti ((hfar _ (mem_points_mk.2 ⟨j, rfl⟩) h).trans hi₀.symm))
  -- the neighbourhoods of the other points
  obtain ⟨U, hU, hUd⟩ := (finite_range t).t2_separation
  set D3 := (c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' closedBall 0 3 with hD3
  obtain ⟨Q, hQ, hQt, hQO⟩ : ∃ Q : Fin d → Set X, (∀ j, IsOpen (Q j)) ∧ (∀ j, t j ∈ Q j) ∧
      ∀ s : Fin d → X, (∀ j, s j ∈ Q j) → SymmetricProductSpace.mk s ∈ O := by
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1
      (hO.preimage (SymmetricProductSpace.mk : C(Fin d → X, _)).continuous) t hξO
    refine ⟨fun j => if j ∈ I then u j else univ, fun j => ?_, fun j => ?_, fun s hs => hsub ?_⟩
    · dsimp only; split_ifs with h
      exacts [(hu j h).1, isOpen_univ]
    · dsimp only; split_ifs with h
      exacts [(hu j h).2, mem_univ _]
    · intro j hj
      have := hs j
      simpa [Finset.mem_coe.1 hj] using this
  have hD3c : IsClosed D3 := isClosed_closedDisc_of_target c₀ hc₀ (by norm_num)
  set N : Fin d → Set X := fun j => (U (t j) ∩ Q j) \ D3 with hN
  have hNo : ∀ j, IsOpen (N j) := fun j => (((hU _).2).inter (hQ j)).sdiff hD3c
  have hNt : ∀ j ≠ i₀, t j ∈ N j := fun j hj => ⟨⟨(hU _).1, hQt j⟩, fun h => hsrc j hj h.1⟩
  have hNd : ∀ i j, i ≠ j → Disjoint (N i) (N j) := fun i j hij =>
    (hUd ⟨i, rfl⟩ ⟨j, rfl⟩ (hti.ne hij)).mono (fun _ h => h.1.1) fun _ h => h.1.1
  have hNdisc : ∀ j, ∀ r ≤ (3 : ℝ), Disjoint (coordDisc c₀ r) (N j) := fun j r hr =>
    disjoint_left.2 fun a ha hN => hN.2 ⟨ha.1, mem_closedBall_zero_iff.2
      ((mem_ball_zero_iff.1 ha.2).le.trans hr)⟩
  -- the connected set
  set F : Set X := t '' {j | j ≠ i₀} with hF
  have hD1c : IsClosed ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' closedBall 0 1) :=
    isClosed_closedDisc_of_target c₀ hc₀ (by norm_num)
  set Us : Set X := (univ \ (c₀.coord 0).symm '' closedBall 0 1) \ F with hUs
  have hsymm : (c₀.coord 0).symm '' closedBall 0 1 =
      (c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' closedBall 0 1 :=
    (c₀.coord 0).symm_image_eq_source_inter_preimage
      (hc₀ ▸ closedBall_subset_ball (by norm_num))
  have hFf : F.Finite := (toFinite _).image t
  have hUso : IsOpen Us := (isOpen_univ.sdiff (hsymm ▸ hD1c)).sdiff hFf.isClosed
  have hUsc : IsPreconnected Us :=
    SurfaceHomogeneous.isPreconnected_diff_finite (isOpen_univ.sdiff (hsymm ▸ hD1c))
      (isPreconnected_sdiff_disc _ hc₀ zero_le_one (by norm_num) isOpen_univ
        isPreconnected_univ (subset_univ _)) hFf
  set K : Set X := univ \ (coordDisc c₀ (5 / 4) ∪ ⋃ j ∈ {j | j ≠ i₀}, N j) with hK
  have hKc : IsCompact K := (IsClosed.isCompact (by
    rw [hK, ← compl_eq_univ_sdiff]
    exact ((isOpen_coordDisc _ _).union (isOpen_biUnion fun j _ => hNo j)).isClosed_compl))
  have hKU : K ⊆ Us := by
    rintro a ⟨-, ha⟩
    refine ⟨⟨mem_univ a, fun h => ?_⟩, ?_⟩
    · rw [hsymm] at h
      exact ha (Or.inl ⟨h.1, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 h.2).trans_lt (by norm_num))⟩)
    · rintro ⟨j, hj, rfl⟩
      exact ha (Or.inr (mem_biUnion hj (hNt j hj)))
  set x₀ := (c₀.coord 0).symm (5 / 4 : ℂ) with hx₀
  have h54 : (5 / 4 : ℂ) ∈ (c₀.coord 0).target := by
    rw [hc₀, mem_ball_zero_iff]
    norm_num
  have hx₀s : x₀ ∈ (c₀.coord 0).source := (c₀.coord 0).map_target h54
  have hx₀n : ‖c₀.coord 0 x₀‖ = 5 / 4 := by
    rw [hx₀, (c₀.coord 0).right_inv h54]
    norm_num
  have hx₀U : x₀ ∈ Us := by
    refine ⟨⟨mem_univ _, fun h => ?_⟩, ?_⟩
    · rw [hsymm] at h
      linarith [mem_closedBall_zero_iff.1 h.2]
    · rintro ⟨j, hj, he⟩
      exact hsrc j hj (he ▸ hx₀s)
  obtain ⟨L, hLc, hLp, hLU, hKL, hx₀L⟩ :=
    exists_isCompact_isPreconnected hUso hUsc hKc hKU hx₀U
  have hLdisc : ∀ a ∈ L, ¬ (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ ≤ 1) := fun a ha h =>
    (hLU ha).1.2 (hsymm ▸ ⟨h.1, mem_closedBall_zero_iff.2 h.2⟩)
  set Wp : Fin d → Set X :=
    fun j => if j = i₀ then coordDisc c₀ (1 / 4) else N j \ L with hWp
  refine ⟨SymmetricProductSpace.mk '' univ.pi Wp, L, isOpenMap_mk _ (isOpen_set_pi finite_univ
    fun j _ => ?_), ⟨t, fun j _ => ?_, rfl⟩, hLp, hLdisc,
    ⟨x₀, hx₀L, hx₀s, by rw [hx₀n]; norm_num, by rw [hx₀n]; norm_num⟩, ?_, ?_⟩
  · simp only [hWp]; split_ifs
    exacts [isOpen_coordDisc _ _, (hNo j).sdiff hLc.isClosed]
  · simp only [hWp]; split_ifs with h
    · exact ⟨h ▸ hi₀ ▸
        hp0.1, by rw [mem_preimage, h, hi₀, hp0.2]; exact mem_ball_self (by norm_num)⟩
    · exact ⟨hNt j h, fun hL => (hLU hL).2 ⟨j, h, rfl⟩⟩
  · rintro x ⟨s, hs, rfl⟩
    have hmem : ∀ j, s j ∈ coordDisc c₀ 1 ↔ j = i₀ := fun j => by
      have h := hs j (mem_univ j)
      simp only [hWp] at h
      split_ifs at h with hj
      · exact iff_of_true ⟨h.1, mem_ball_zero_iff.2
          ((mem_ball_zero_iff.1 h.2).trans (by norm_num))⟩ hj
      · exact iff_of_false (fun h' => disjoint_left.1 (hNdisc j 1 (by norm_num)) h' h.1) hj
    refine ⟨?_, fun a ha => ?_⟩
    · rw [points_mk, ← Fin.univ_val_map, Multiset.countP_map,
        ← Finset.filter_val, ← Finset.card_def]
      exact Finset.card_eq_one.2 ⟨i₀, Finset.ext fun j => by simpa using hmem j⟩
    · obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
      have h := hs j (mem_univ j)
      simp only [hWp] at h
      split_ifs at h with hj
      · exact Or.inl ⟨h.1, mem_ball_zero_iff.1 h.2⟩
      · exact Or.inr ⟨h.2, fun h' => h.1.2 ⟨h'.1, mem_closedBall_zero_iff.2 h'.2⟩⟩
  intro T G hT hG hpts z₀ hz₀ ⟨x, ⟨s, hs, hsx⟩, hGz₀⟩ z hz
  set D := coordDisc c₀ (3 / 2) with hD
  have hpD : p ∈ D := ⟨hp0.1, by rw [mem_preimage, hp0.2]; exact mem_ball_self (by norm_num)⟩
  have hpn : ∀ j, p ∉ N j := fun j => disjoint_left.1 (hNdisc j (3 / 2) (by norm_num)) hpD
  -- the points lie in the disjoint open sets
  have hcover : ∀ w ∈ T, ∀ a ∈ points (G w), a = p ∨ ∃ j ≠ i₀, a ∈ N j ∧ a ∉ D := fun w hw a ha =>
    (hpts w hw a ha).imp_right fun ⟨haL, haD⟩ => by
      by_contra hne
      simp only [not_exists, not_and] at hne
      refine haL (hKL ⟨mem_univ a, ?_⟩)
      rintro (h | h)
      · exact haD ⟨h.1, mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 h.2).trans (by norm_num))⟩
      · obtain ⟨j, hj, hjN⟩ := mem_iUnion₂.1 h
        exact hne j hj hjN haD
  have hfrD : ∀ w ∈ T, ∀ a ∈ points (G w), a ∉ frontier D := fun w hw a ha hfr => by
    rw [(isOpen_coordDisc _ _).frontier_eq] at hfr
    rcases hcover w hw a ha with rfl | ⟨j, -, hj, -⟩
    · exact hfr.2 hpD
    · obtain ⟨b, hb, hbD⟩ := mem_closure_iff_nhds.1 hfr.1 _ ((hNo j).mem_nhds hj)
      exact disjoint_left.1 (hNdisc j (3 / 2) (by norm_num)) hbD hb
  have hfrN : ∀ i, ∀ w ∈ T, ∀ a ∈ points (G w), a ∉ frontier (N i) := fun i w hw a ha hfr => by
    rw [(hNo i).frontier_eq] at hfr
    rcases hcover w hw a ha with rfl | ⟨j, -, hj, -⟩
    · obtain ⟨b, hbD, hbN⟩ := mem_closure_iff_nhds.1 hfr.1 _ ((isOpen_coordDisc _ _).mem_nhds hpD)
      exact disjoint_left.1 (hNdisc i (3 / 2) (by norm_num)) hbD hbN
    · rcases eq_or_ne j i with rfl | hji
      · exact hfr.2 hj
      · obtain ⟨b, hb, hbi⟩ := mem_closure_iff_nhds.1 hfr.1 _ ((hNo j).mem_nhds hj)
        exact disjoint_left.1 (hNd j i hji) hb hbi
  -- the numbers at the given time
  have hcol : ∀ j, collapseDisc c₀ 1 (s j) = if j = i₀ then p else s j := fun j => by
    have h := hs j (mem_univ j)
    simp only [hWp] at h
    rw [collapseDisc]
    by_cases hj : j = i₀
    · rw [if_pos hj] at h ⊢
      rw [if_pos ⟨h.1, (mem_ball_zero_iff.1 h.2).trans (by norm_num)⟩]
    · rw [if_neg hj] at h ⊢
      rw [if_neg fun h' => disjoint_left.1 (hNdisc j 1 (by norm_num))
        ⟨h'.1, mem_ball_zero_iff.2 h'.2⟩ h.1]
  have hstart : ∀ B : Set X, (points (G z₀)).countP (· ∈ B) =
      (if p ∈ B then 2 else 0) + ((Finset.univ.erase i₀).filter fun j => s j ∈ B).card := by
    intro B
    rw [hGz₀, points_appendPoint, ← hsx, points_map, points_mk, ← Fin.univ_val_map,
      Multiset.map_map, ← Finset.insert_erase (Finset.mem_univ i₀),
      Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _), Multiset.map_cons,
        Function.comp_apply,
      hcol, if_pos rfl, Finset.erase_insert_eq_erase, Finset.erase_idem]
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_map, ← Finset.filter_val,
      ← Finset.card_def]
    rw [Finset.filter_congr fun j hj => by
      show ((collapseDisc c₀ 1 ∘ s) j ∈ B) ↔ s j ∈ B
      rw [Function.comp_apply, hcol, if_neg (Finset.ne_of_mem_erase hj)]]
    split_ifs <;> omega
  have hsN : ∀ j ≠ i₀, s j ∈ N j ∧ s j ∉ D := fun j hj => by
    have h := hs j (mem_univ j)
    simp only [hWp] at h
    rw [if_neg hj] at h
    exact ⟨h.1, fun h' => disjoint_left.1 (hNdisc j (3 / 2) (by norm_num)) h' h.1⟩
  have hcD : (points (G z)).countP (· ∈ D) = 2 := by
    rw [countP_eq_of_isPreconnected hT hG (isOpen_coordDisc _ _) hfrD hz hz₀, hstart, if_pos hpD,
      Finset.filter_eq_empty_iff.2 fun j hj => (hsN j (Finset.ne_of_mem_erase hj)).2]
    rfl
  have hcN : ∀ i ∈ Finset.univ.erase i₀, (points (G z)).countP (· ∈ N i) = 1 := fun i hi => by
    refine Eq.trans ?_ (Eq.trans (hstart (N i)) ?_)
    · convert countP_eq_of_isPreconnected hT hG (hNo i) (hfrN i) hz hz₀ using 3
    rw [if_neg (hpn i), zero_add]
    refine Finset.card_eq_one.2 ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => by_contra fun hne => disjoint_left.1 (hNd j i hne)
      (hsN j (Finset.ne_of_mem_erase h.1)).1 h.2, ?_⟩
    rintro rfl
    exact ⟨hi, (hsN j (Finset.ne_of_mem_erase hi)).1⟩
  obtain ⟨f, hf, hM⟩ := exists_map_add_replicate (p := p)
    (fun i _ j _ => hNd i j)
    (fun a ha haD => (hcover z hz a ha).resolve_right fun ⟨_, _, _, h⟩ => h haD)
    (fun a ha haD => by
      rcases hcover z hz a ha with rfl | ⟨j, hj, hjN, -⟩
      · exact absurd hpD haD
      · exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, hjN⟩)
    (fun j _ => hNdisc j (3 / 2) (by norm_num)) hcD fun i hi => by convert hcN i hi using 3
  set g : Fin d → X := fun j => if j = i₀ then p else f j with hg
  refine ⟨SymmetricProductSpace.mk g, hQO g fun j => ?_, SymmetricProductSpace.ext ?_⟩
  · simp only [hg]
    split_ifs with h
    · rw [h]
      exact (show p = t i₀ from hi₀.symm) ▸ hQt i₀
    · exact (hf j (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)).1.2
  · rw [points_appendPoint, hM, points_mk, ← Fin.univ_val_map,
      ← Finset.insert_erase (Finset.mem_univ i₀),
      Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _), Multiset.map_cons,
      Finset.erase_insert_eq_erase, Finset.erase_idem]
    rw [show g i₀ = p from if_pos rfl, Multiset.map_congr rfl (g := f) fun j hj => show g j =
      f j from
      if_neg (Finset.ne_of_mem_erase hj)]
    simp [Multiset.replicate_succ]

open Classical in
/-- **The region of a crossing tuple.** -/
theorem StabSetup.exists_crossingRegion (S : StabSetup D A J)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    {ξ : SymmetricProductSpace D.Surface D.d} (hξ : ξ ∈ S.crossings) (hξO : ξ ∈ O) :
    ∃ (W : Set (SymmetricProductSpace D.Surface D.d)) (L : Set D.Surface),
      IsOpen W ∧ ξ ∈ W ∧ IsPreconnected L ∧
      (∀ a ∈ L, ¬ (a ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 a‖ ≤ 1)) ∧
      (∃ a ∈ L, a ∈ (S.coord.coord 0).source ∧ 1 < ‖S.coord.coord 0 a‖ ∧
        ‖S.coord.coord 0 a‖ < 3 / 2) ∧
      (∀ x ∈ W, (points x).countP (· ∈ coordDisc S.coord 1) = 1 ∧
        ∀ a ∈ points x, (a ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 a‖ < 1 / 4) ∨
          (a ∉ L ∧ ¬ (a ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 a‖ ≤ 3))) ∧
      ∀ (T : Set (ℝ × ℝ)) (G : ℝ × ℝ → SymmetricProductSpace D.Surface (D.d + 1)),
        IsPreconnected T → ContinuousOn G T →
        (∀ z ∈ T, ∀ a ∈ points (G z), a = S.coord.point 0 ∨
          (a ∉ L ∧ a ∉ coordDisc S.coord (3 / 2))) →
        ∀ z₀ ∈ T, (∃ x ∈ W, G z₀ =
          appendPoint (SymmetricProductSpace.map (collapseDisc S.coord 1) x, S.coord.point 0)) →
        ∀ z ∈ T, G z ∈ (fun x => appendPoint (x, S.coord.point 0)) '' O :=
  exists_crossingRegion_of_coord S.coord S.target hO (S.points_crossing ξ hξ).1
    (S.points_crossing ξ hξ).2.1 (S.points_crossing ξ hξ).2.2 hξO

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
