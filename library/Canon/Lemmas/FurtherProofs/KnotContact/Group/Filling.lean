/-
Domains filled with the bounded components of their complements.
-/
import Canon.Lemmas.TopManifold.FlatSide

/-!
# Filling a domain

A compact connected domain with flat boundary in a space that is not compact becomes another one by
adding the components of its complement with compact closures.

## Main results

* `TopManifold.exists_filling`
-/

open Set Topology

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {D : Set M} {x : M}

/-- Near a flat boundary point the complement is connected. -/
theorem IsFlatSideAt.exists_isPreconnected_diff (h : IsFlatSideAt n D x) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ IsPreconnected (O \ D) := by
  obtain ⟨φ, hx, h0, hD⟩ := h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hx)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε,
    φ.isOpen_inter_preimage Metric.isOpen_ball, ⟨hx, Metric.mem_ball_self hε⟩, ?_⟩
  have h1 : IsPreconnected (Metric.ball (φ x) ε ∩
      {z : EuclideanSpace ℝ (Fin n) × ℝ | z.2 < 0}) :=
    ((convex_ball _ _).inter ((convex_Iio (0 : ℝ)).linear_preimage
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))).isPreconnected
  convert h1.image φ.symm (φ.continuousOn_symm.mono fun z hz => hb hz.1) using 1
  ext y
  constructor
  · rintro ⟨⟨hy, hyb⟩, hyD⟩
    exact ⟨φ y, ⟨hyb, show (φ y).2 < 0 from not_le.1 fun h => hyD ((hD hy).1 h)⟩, φ.left_inv hy⟩
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    have hs := φ.map_target (hb hz)
    refine ⟨⟨hs, by rwa [mem_preimage, φ.right_inv (hb hz)]⟩, fun h => ?_⟩
    have := (hD hs).2 h
    rw [φ.right_inv (hb hz)] at this
    exact not_lt.2 (show 0 ≤ z.2 from this) hz0

/-- **Filling a domain.**  A compact connected domain with flat boundary in a connected space that
is not compact becomes a compact connected domain `P` with flat boundary by adding the components
of its complement whose closures are compact: each point outside `P` lies in a connected set outside
`P` with a closure that is not compact. -/
theorem exists_filling [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M]
    (hM : ¬ CompactSpace M) (hD : IsCompact D) (hc : IsConnected D)
    (hflat : ∀ x ∈ frontier D, IsFlatSideAt n D x) :
    ∃ P : Set M, IsCompact P ∧ IsConnected P ∧ D ⊆ P ∧ frontier P ⊆ D ∧ (frontier P).Nonempty ∧
      (∀ x ∈ frontier P, IsFlatSideAt n P x) ∧
      ∀ x ∉ P, ∃ C, IsPreconnected C ∧ x ∈ C ∧ C ⊆ Pᶜ ∧ ¬ IsCompact (closure C) := by
  set Q : M → Set M := connectedComponentIn Dᶜ
  set P : Set M := {x | IsCompact (closure (Q x))}
  have hDc := hD.isClosed
  have hQs (x : M) : Q x ⊆ Dᶜ := connectedComponentIn_subset _ _
  have hDP : D ⊆ P := fun x hx => show IsCompact (closure (Q x)) by
    rw [show Q x = ∅ from connectedComponentIn_eq_empty (not_not_intro hx), closure_empty]
    exact isCompact_empty
  have hQo (x : M) : IsOpen (Q x) := hDc.isOpen_compl.connectedComponentIn
  have hQQ {x y : M} (h : y ∈ Q x) : Q y = Q x := (connectedComponentIn_eq h).symm
  have hxQ {x : M} (h : x ∉ D) : x ∈ Q x := mem_connectedComponentIn h
  have hQP {x y : M} (h : y ∈ Q x) : y ∈ P ↔ x ∈ P := by
    show IsCompact (closure (Q y)) ↔ IsCompact (closure (Q x))
    rw [hQQ h]
  have hPc : IsClosed P := isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx =>
    ⟨Q x, fun y hy h => hx ((hQP hy).1 h), hQo x, hxQ fun h => hx (hDP h)⟩)
  have hfr : frontier D = D \ interior D := hDc.frontier_eq
  -- each component of the complement reaches `D`
  have hmeet {x : M} (h : x ∉ D) : (closure (Q x) ∩ frontier D).Nonempty := by
    have h1 : (closure (Q x) ∩ D).Nonempty := by
      by_contra h0
      have h2 : closure (Q x) ⊆ Q x :=
        isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (hxQ h)) fun y hy hyD => h0 ⟨y, hy, hyD⟩
      have h3 : IsClopen (Q x) := ⟨closure_subset_iff_isClosed.1 h2, hQo x⟩
      obtain ⟨d, hd⟩ := hc.nonempty
      exact hQs x (h3.eq_univ ⟨x, hxQ h⟩ ▸ mem_univ d) hd
    obtain ⟨d, hd, hdD⟩ := h1
    refine ⟨d, hd, hfr ▸ ⟨hdD, fun hi => ?_⟩⟩
    obtain ⟨y, hy, hyQ⟩ := mem_closure_iff.1 hd _ isOpen_interior hi
    exact hQs x hyQ (interior_subset hy)
  choose! O hOo hO hOc using fun x (hx : x ∈ frontier D) => (hflat x hx).exists_isPreconnected_diff
  have hOQ {x y y' : M} (hx : x ∈ frontier D) (hy : y ∈ O x \ D) (hy' : y' ∈ O x \ D) :
      y' ∈ Q y :=
    (hOc x hx).subset_connectedComponentIn hy (fun z hz => hz.2) hy'
  have hPk : IsCompact P := by
    obtain ⟨t, ht, hts⟩ := (hD.of_isClosed_subset isClosed_frontier hDc.frontier_subset
      ).elim_nhds_subcover O fun x hx => (hOo x hx).mem_nhds (hO x hx)
    refine IsCompact.of_isClosed_subset (hD.union (t.isCompact_biUnion
      (f := fun x => ⋃ y ∈ (O x \ D) ∩ P, closure (Q y)) fun x hx => ?_)) hPc fun y hy => ?_
    · rcases ((O x \ D) ∩ P).eq_empty_or_nonempty with h | ⟨y, hy, hyP⟩
      · simp [h]
      · convert (show IsCompact (closure (Q y)) from hyP) using 1
        refine Subset.antisymm (iUnion₂_subset fun z hz => ?_)
          (subset_biUnion_of_mem (u := fun y => closure (Q y)) ⟨hy, hyP⟩)
        rw [hQQ (hOQ (ht x hx) hy hz.1)]
    · refine or_iff_not_imp_left.2 fun hyD => ?_
      obtain ⟨d, hd, hdD⟩ := hmeet hyD
      obtain ⟨x, hx, hdx⟩ := mem_iUnion₂.1 (hts hdD)
      obtain ⟨y', hy', hyQ⟩ := mem_closure_iff.1 hd _ (hOo x (ht x hx)) hdx
      refine mem_iUnion₂.2 ⟨x, hx, mem_iUnion₂.2 ⟨y', ⟨⟨hy', hQs y hyQ⟩, (hQP hyQ).2 hy⟩, ?_⟩⟩
      rw [hQQ hyQ]
      exact subset_closure (hxQ hyD)
  have hPD : frontier P ⊆ D := fun x hx => by
    rw [hPc.frontier_eq] at hx
    by_contra h
    exact hx.2 (mem_interior.2 ⟨Q x, fun y hy => (hQP hy).2 hx.1, hQo x, hxQ h⟩)
  refine ⟨P, hPk, ?_, hDP, hPD, ?_, fun x hx => ?_, fun x hx => ⟨Q x,
    isPreconnected_connectedComponentIn, hxQ fun h => hx (hDP h),
    fun y hy h => hx ((hQP hy).1 h), hx⟩⟩
  · obtain ⟨d, hd⟩ := hc.nonempty
    refine ⟨⟨d, hDP hd⟩, isPreconnected_of_forall d fun y hy => ?_⟩
    by_cases hyD : y ∈ D
    · exact ⟨D, hDP, hd, hyD, hc.isPreconnected⟩
    · obtain ⟨x, hx, hxD⟩ := hmeet hyD
      exact ⟨D ∪ closure (Q y), union_subset hDP
        (hPc.closure_subset_iff.2 fun z hz => (hQP hz).2 hy), Or.inl hd,
        Or.inr (subset_closure (hxQ hyD)), hc.isPreconnected.union x (hDc.frontier_subset hxD) hx
          isPreconnected_connectedComponentIn.closure⟩
  · rw [nonempty_iff_ne_empty]
    intro h
    have h1 := (isClopen_iff_frontier_eq_empty.2 h).eq_univ (hc.nonempty.mono hDP)
    exact hM (isCompact_univ_iff.1 (h1 ▸ hPk))
  · rw [hPc.frontier_eq] at hx
    have hxD : x ∈ frontier D := by
      rw [hfr]
      exact ⟨hPD (hPc.frontier_eq ▸ hx), fun hi => hx.2 (interior_mono hDP hi)⟩
    refine (hflat x hxD).of_eq_near (hOo x hxD) (hO x hxD) fun z hz =>
      ⟨fun h => hDP h, fun h => by_contra fun hzD => hx.2 (mem_interior.2
        ⟨O x, fun w hw => ?_, hOo x hxD, hO x hxD⟩)⟩
    by_cases hwD : w ∈ D
    exacts [hDP hwD, (hQP (hOQ hxD ⟨hz, hzD⟩ ⟨hw, hwD⟩)).2 h]

end TopManifold
