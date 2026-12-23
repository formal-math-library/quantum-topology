/-
Short paths across the lower circles off the coarse picture, and domains off the cuts they jump at.
-/
import Canon.Lemmas.FloerAnalysis.ISO.MultiLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleThin

/-!
# Short paths across the lower circles

Every lower circle is crossed once by a short path off the coarse picture, and both ends are
joined to far points by paths off the picture.  Thin families that miss these paths leave a
domain that vanishes at the far points without a jump along the lower circles.  A lifted domain
extends continuously off the cuts of non-zero coefficient.

## Main results

* `FloerAnalysis.Surgery.exists_continuousOn_lift`: the extension.
* `FloerAnalysis.Surgery.coeff_eq_zero_of_shortPaths`: no jump across a short path.
* `FloerAnalysis.Surgery.TriangleFrame.exists_shortPaths`: the paths.
-/

open Set Filter Topology Function Manifold3 FloerAnalysis.Isotopy
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **A lift off the cuts of non-zero coefficient.**  Off a closed set with all these cuts a
lifted domain extends to a continuous function. -/
theorem exists_continuousOn_lift {X κ ι : Type*} [TopologicalSpace X] [Fintype κ] [Fintype ι]
    {F : κ → CutFamily X ι} {φ : X → ℤ} {N : κ → ι → ℤ} {L : C(X, ℝ)}
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) {C : Set X}
    (hC : ∀ a i, N a i ≠ 0 → (F a).curve i ⊆ C) :
    ∃ g : X → ℤ, ContinuousOn g Cᶜ ∧ ∀ x ∉ ⋃ a, (F a).union, g x = φ x := by
  set Ψ : X → ℝ := fun x => L x - ∑ a, (F a).combo (N a) x
  have hcont : ∀ x ∉ C, ContinuousAt Ψ x := fun x hx => by
    refine L.continuous.continuousAt.sub (tendsto_finsetSum _ fun a _ => ?_)
    exact (F a).continuousAt_combo _ fun i hi => by_contra fun h => hx (hC a i h hi)
  have hval : ∀ x ∉ ⋃ a, (F a).union, Ψ x = φ x := fun x hx => by simp [Ψ, hL x hx]
  have hint : ∀ x ∉ C, (⌊Ψ x⌋ : ℝ) = Ψ x := fun x hx => by
    obtain ⟨m, hm⟩ : Ψ x ∈ range ((↑) : ℤ → ℝ) := by
      refine by_contra fun hnot => ?_
      obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1
        ((hcont x hx).eventually_mem
          (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds
          hnot))
      obtain ⟨y, hyU, hy⟩ := (dense_compl_iUnion (F := F)).inter_open_nonempty U hUo ⟨x, hxU⟩
      exact hU y hyU ⟨φ y, (hval y hy).symm⟩
    rw [← hm, Int.floor_intCast]
  refine ⟨fun x => ⌊Ψ x⌋, ?_, fun x hx => by simp [hval x hx]⟩
  refine Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 fun x hx => ?_
  exact ((hcont x hx).continuousWithinAt.congr (fun y hy => hint y hy) (hint x hx))

/-- **No jump across a short path.**  A lifted domain that is constant on the regions and zero at
the points of `Q` has coefficient zero on a cut `k` of the family `a`, when the other families
miss a set with a path that crosses `k` alone and once and whose ends are joined to points of `Q`
off that family and `Z` by every set that misses that set. -/
theorem coeff_eq_zero_of_shortPaths {X κ ι : Type*} [TopologicalSpace X] [Fintype κ] [Fintype ι]
    {F : κ → CutFamily X ι} {φ : X → ℤ} {N : κ → ι → ℤ} {L : C(X, ℝ)}
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) (a : κ) {Z Q C : Set X}
    (hconst : ∀ e ∈ univ \ ((F a).union ∪ otherCuts F a),
      ∀ u ∈ connectedComponentIn (univ \ ((F a).union ∪ otherCuts F a)) e, φ u = φ e)
    (hQ : ∀ u ∈ Q, φ u = 0) (hC : Disjoint (otherCuts F a) C) {k : ι}
    (hpath : ∃ (x y : X) (γ : Path x y), range γ ⊆ C ∧
      crossing ((F a).isCut k) γ = 1 ∧ (∀ j, j ≠ k → crossing ((F a).isCut j) γ = 0) ∧
      ∀ e, e = x ∨ e = y → e ∈ univ \ ((F a).union ∪ Z) ∧
        ∀ D, Disjoint D C → ∃ u ∈ Q, u ∈ connectedComponentIn
          ((univ \ ((F a).union ∪ Z)) \ D) e) :
    N a k = 0 := by
  obtain ⟨x, y, γ, hγC, hk, hj, hend⟩ := hpath
  have hzero : ∀ e, e = x ∨ e = y → e ∉ ⋃ l, (F l).union ∧ φ e = 0 := by
    intro e he
    obtain ⟨u, huQ, hu⟩ := (hend e he).2 _ hC
    have hsub : (univ \ ((F a).union ∪ Z)) \ otherCuts F a ⊆
        univ \ ((F a).union ∪ otherCuts F a) := fun z hz =>
      ⟨trivial, fun h => h.elim (fun h => hz.1.2 (Or.inl h)) hz.2⟩
    have heD := hsub (connectedComponentIn_nonempty_iff.1 ⟨u, hu⟩)
    exact ⟨by rw [← union_otherCuts (F := F) a]; exact heD.2,
      by rw [← hconst e heD u (connectedComponentIn_mono e hsub hu), hQ u huQ]⟩
  have hs := sum_crossing_eq_sub hL (hzero x (Or.inl rfl)).1 (hzero y (Or.inr rfl)).1 γ
    fun τ hτ => disjoint_left.1 hC hτ (hγC (mem_range_self τ))
  rw [Finset.sum_eq_single k (fun j _ hjk => by rw [hj j hjk, mul_zero])
    fun h => absurd (Finset.mem_univ k) h, hk, (hzero x (Or.inl rfl)).2,
    (hzero y (Or.inr rfl)).2] at hs
  simpa using hs

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} (F : TriangleFrame S t) {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

omit [CompactSpace S] in
/-- **The short paths.**  A compact set off the coarse picture holds paths across the lower
circles, one for each circle and crossing it alone and once, whose ends are off the lower circles;
sets that miss it leave the ends joined to far points off the coarse picture. -/
theorem exists_shortPaths (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q)
    {G : CutFamily S (Fin (t + 1))} (hG : ∀ k, G.curve k = range (F.lower k)) :
    ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∀ k, ∃ (x y : S) (γ : Path x y), range γ ⊆ C ∧
        crossing (G.isCut k) γ = 1 ∧ (∀ j, j ≠ k → crossing (G.isCut j) γ = 0) ∧
        ∀ e, e = x ∨ e = y → e ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem) ∧
          ∀ D, Disjoint D C → ∃ u ∈ Q, u ∈ connectedComponentIn
            ((univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) \ D) e := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have hAc : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  have hCc : IsClosed (circleSet F.coarseSystem) := by
    rw [circleSet_coarseSystem]
    exact (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (F.isCurveFamily_meridianSystem.continuous k)).isClosed).union
      (isClosed_iUnion_of_finite fun k =>
        (isCompact_range (F.isCurveFamily_coreLongitude.continuous k)).isClosed)
  set T := univ \ (circleSet F.lower ∪ circleSet F.coarseSystem) with hT
  have hTo : IsOpen T := (isOpen_univ.sdiff (hAc.union hCc))
  have hfin : (circleSet F.lower ∩ circleSet F.coarseSystem).Finite := by
    rw [circleSet_coarseSystem, inter_union_distrib_left]
    exact (finite_curves_inter ha F.isCurveFamily_meridianSystem F.crosses_lower_axes.1).union
      (finite_curves_inter ha F.isCurveFamily_coreLongitude F.crosses_lower_axes.2)
  have hone : ∀ k, ∃ (x y : S) (γ : Path x y), Disjoint (range γ) (circleSet F.coarseSystem) ∧
      crossing (G.isCut k) γ = 1 ∧ (∀ j, j ≠ k → crossing (G.isCut j) γ = 0) ∧ x ∈ T ∧ y ∈ T := by
    intro k
    obtain ⟨p, ⟨s, rfl⟩, hp⟩ : ∃ p ∈ range (F.lower k), p ∉ circleSet F.coarseSystem := by
      by_contra hcon
      push Not at hcon
      have : Infinite Circle := by
        refine infinite_univ_iff.1 (((Ioo_infinite (a := (-1 : ℝ)) (b := 1) (by norm_num)).image
          ?_).mono (subset_univ (Circle.exp '' Ioo (-1) 1)))
        exact (Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three])).mono Ioo_subset_Icc_self
      exact (infinite_range_of_injective (ha.injective k))
        (hfin.subset fun z hz => ⟨mem_iUnion.2 ⟨k, hz⟩, hcon z hz⟩)
    set W : Set S := (circleSet F.coarseSystem ∪ ⋃ j ∈ {j | j ≠ k}, range (F.lower j))ᶜ with hW
    have hWo : IsOpen W := (hCc.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (ha.continuous j)).isClosed)).isOpen_compl
    have hpW : F.lower k s ∈ W := by
      rintro (h | h)
      · exact hp h
      · obtain ⟨j, hj, hjs⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (ha.disjoint (Ne.symm hj)) (mem_range_self s) hjs
    obtain ⟨U, Up, Um, g, hU, hpU, hUW, -, -, -, -, hd, hun, hcp, hcm, hg, hgp, hgm⟩ :=
      (G.isCut k).sides (F.lower k s) (by rw [hG]; exact mem_range_self s) W (hWo.mem_nhds hpW)
    set V := connectedComponentIn U (F.lower k s)
    have hV : V ∈ 𝓝 (F.lower k s) :=
      hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpU)
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 hcp _ hV
    obtain ⟨x, hxV, hx⟩ := mem_closure_iff_nhds.1 hcm _ hV
    have hVc : IsPathConnected V := by
      rw [← hU.connectedComponentIn.isConnected_iff_isPathConnected]
      exact isConnected_connectedComponentIn_iff.2 hpU
    have hJ := hVc.joinedIn x hxV y hyV
    have hmem : ∀ τ, hJ.somePath τ ∈ U := fun τ =>
      connectedComponentIn_subset _ _ (hJ.somePath_mem τ)
    have hoff : ∀ z, z ∈ Up ∨ z ∈ Um → z ∈ T := fun z hz => by
      obtain ⟨hzU, hzk⟩ := hun.subset hz
      refine ⟨trivial, fun h => h.elim (fun hl => ?_) fun hc => hUW hzU (Or.inl hc)⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hl
      rcases eq_or_ne j k with rfl | hne
      · exact hzk (by rw [hG]; exact hj)
      · exact hUW hzU (Or.inr (mem_biUnion hne hj))
    refine ⟨x, y, hJ.somePath, disjoint_left.2 ?_,
      crossing_eq_one (G.isCut k) hg hgp hgm _ hmem (fun h => disjoint_left.1 hd h hx) hy,
      fun j hj => crossing_eq_zero _ _ fun τ h => hUW (hmem τ)
        (Or.inr (mem_biUnion hj (by rwa [← hG j]))),
      hoff x (Or.inr hx), hoff y (Or.inl hy)⟩
    rintro _ ⟨τ, rfl⟩ hc
    exact hUW (hmem τ) (Or.inl hc)
  choose x y γ hγ hk hj hx hy using hone
  have hfarpt : ∀ e ∈ T, ∃ u ∈ Q, u ∈ connectedComponentIn T e := fun e he =>
    let ⟨u, hu, huQ⟩ := hfar.meets e he
    ⟨u, huQ, hu⟩
  choose! u huQ hu using hfarpt
  set E : Set S := range x ∪ range y
  have hET : E ⊆ T := union_subset (range_subset_iff.2 hx) (range_subset_iff.2 hy)
  have hEfin : E.Finite := (finite_range x).union (finite_range y)
  obtain ⟨C₀, hC₀, hC₀T, -, hjoin⟩ := HS.exists_isCompact_joining hTo
    (hEfin.union (hEfin.image u)) (union_subset hET (by
      rintro _ ⟨e, he, rfl⟩
      exact connectedComponentIn_subset _ _ (hu e (hET he))))
  refine ⟨C₀ ∪ ⋃ k, range (γ k), hC₀.union (isCompact_iUnion fun k =>
    isCompact_range (γ k).continuous), ?_, fun k => ⟨x k, y k, γ k,
      (subset_iUnion (fun k => range (γ k)) k).trans subset_union_right, hk k, hj k,
      fun e he => ?_⟩⟩
  · refine Disjoint.union_left (disjoint_left.2 fun z hz hc => (hC₀T hz).2 (Or.inr hc)) ?_
    exact disjoint_iUnion_left.2 hγ
  have heE : e ∈ E := by
    rcases he with rfl | rfl
    exacts [Or.inl (mem_range_self k), Or.inr (mem_range_self k)]
  exact ⟨hET heE, fun D hD => ⟨u e, huQ e (hET heE), hjoin D
    (hD.mono_right subset_union_left) e (Or.inl heE) (u e) (Or.inr (mem_image_of_mem _ heE))
    (hu e (hET heE))⟩⟩

end TriangleFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
