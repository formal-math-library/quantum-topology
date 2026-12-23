/-
Three collared spheres, one of which separates the complement of another.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Data

/-!
# A pair of spheres seen from a third

Let `S` and `X` be non-separating spheres of `M` such that `X` separates `M ∖ S`, and let `Z` be a
sphere which misses both and does not separate `M ∖ S`.  Then `Z` and `X` together do not separate
`M`.

## Main results

* `HandleCalculus.isPreconnected_compl_union`
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {cS cX cZ : S2 × ℝ → M}

/-- If `X` separates the complement of `S`, neither of them separates, and `Z` misses them and
does not separate the complement of `S`, then `Z` and `X` together do not separate. -/
theorem isPreconnected_compl_union (hS : IsSphereChart cS) (hX : IsSphereChart cX)
    (hZ : IsSphereChart cZ) (hXS : Disjoint (range cX) (core cS))
    (hZS : Disjoint (core cZ) (core cS)) (hZX : Disjoint (core cZ) (core cX))
    (hXc : IsPreconnected (core cX)ᶜ)
    {P Q : Set M} (hP : IsOpen P) (hQ : IsOpen Q) (hd : Disjoint P Q)
    (hu : P ∪ Q = (core cS ∪ core cX)ᶜ) (hQc : IsPreconnected Q) (hPne : P.Nonempty)
    (hQne : Q.Nonempty) (hp : ∀ v t, 0 < t → cX (v, t) ∈ P) (hq : ∀ v t, t < 0 → cX (v, t) ∈ Q)
    (hZP : core cZ ⊆ P) (hSZ : IsPreconnected (core cS ∪ core cZ)ᶜ) :
    IsPreconnected (core cZ ∪ core cX)ᶜ := by
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  have hPoff : ∀ x ∈ P, x ∉ core cS ∧ x ∉ core cX := fun x hx =>
    not_or.1 (hu.subset (.inl hx) : x ∈ (core cS ∪ core cX)ᶜ)
  have hQoff : ∀ x ∈ Q, x ∉ core cS ∧ x ∉ core cX := fun x hx =>
    not_or.1 (hu.subset (.inr hx) : x ∈ (core cS ∪ core cX)ᶜ)
  -- the side of `Z` stays connected without `Z`
  have hPZ : IsPreconnected (P \ core cZ) := by
    obtain ⟨c, hc, hcore, hr, hs⟩ := hX.exists_squeeze_into
      (hS.isCompact_core.union hZ.isCompact_core).isClosed.isOpen_compl (by
        rintro x hx (h | h)
        · obtain ⟨w, rfl⟩ := hx
          exact disjoint_left.1 hXS (mem_range_self _) h
        · exact disjoint_left.1 hZX h hx)
    have hcpos : ∀ w (t : ℝ), 0 < t → c (w, t) ∈ P \ core cZ := fun w t ht => by
      obtain ⟨s, hs, hs0, -⟩ := hs w t
      exact ⟨hs ▸ hp w s (hs0 ht), fun h => (hr (mem_range_self _)).1 (.inr h)⟩
    have hcQ : ∀ w (t : ℝ), t < 0 → c (w, t) ∈ Q := fun w t ht => by
      obtain ⟨s, hs, -, hs0⟩ := hs w t
      exact hs ▸ hq w s (hs0 ht)
    have hcc : IsPreconnected (c '' univ ×ˢ Ioi (0 : ℝ)) :=
      (isPreconnected_univ.prod isPreconnected_Ioi).image _
        hc.isOpenEmbedding.continuous.continuousOn
    intro u w hu' hw huw hune hwne
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    set G := P \ core cZ
    have hG : IsOpen G := hP.sdiff hZ.isCompact_core.isClosed
    wlog hcu : (c '' univ ×ˢ Ioi (0 : ℝ) ∩ u).Nonempty generalizing u w
    · refine this w u hw hu' (union_comm u w ▸ huw) hwne hune (inter_comm u w ▸ hemp) ?_
      exact ⟨c (v, 1), ⟨(v, 1), ⟨mem_univ _, mem_Ioi.2 (one_pos (α := ℝ))⟩, rfl⟩,
        (huw (hcpos v 1 one_pos)).resolve_left fun h => hcu
          ⟨c (v, 1), ⟨(v, 1), ⟨mem_univ _, mem_Ioi.2 (one_pos (α := ℝ))⟩, rfl⟩, h⟩⟩
    have hcu' : ∀ y t, 0 < t → c (y, t) ∈ u := fun y t ht => by
      by_contra hn
      obtain ⟨x, hx, hxu, hxw⟩ := hcc u w hu' hw
        (fun x ⟨⟨y, t⟩, ⟨_, ht⟩, hx⟩ => hx ▸ huw (hcpos y t ht)) hcu
        ⟨c (y, t), ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩, (huw (hcpos y t ht)).resolve_left hn⟩
      obtain ⟨⟨y', t'⟩, ⟨-, ht'⟩, rfl⟩ := hx
      exact hemp.subset ⟨hcpos y' t' ht', hxu, hxw⟩
    obtain ⟨x, hx, hxu, hxw⟩ := hSZ (u ∩ G ∪ Q ∪ range c) (w ∩ G)
      (((hu'.inter hG).union hQ).union hc.isOpenEmbedding.isOpen_range) (hw.inter hG)
      (fun x hx => by
        rw [mem_compl_iff, mem_union, not_or] at hx
        by_cases hxX : x ∈ core cX
        · exact .inl (.inr (by
            obtain ⟨y, hy⟩ := hcore.symm.subset hxX
            exact ⟨(y, 0), hy⟩))
        · rcases (hu.symm.subset (not_or.2 ⟨hx.1, hxX⟩) : x ∈ P ∪ Q) with h | h
          · exact (huw ⟨h, hx.2⟩).imp (fun h' => .inl (.inl ⟨h', h, hx.2⟩))
              fun h' => ⟨h', h, hx.2⟩
          · exact .inl (.inl (.inr h)))
      (Set.Nonempty.mono (fun x hx =>
        ⟨not_or.2 ⟨(hPoff x hx.1.1).1, hx.1.2⟩, .inl (.inl ⟨hx.2, hx.1⟩)⟩) hune)
      (Set.Nonempty.mono (fun x hx => ⟨not_or.2 ⟨(hPoff x hx.1.1).1, hx.1.2⟩, hx.2, hx.1⟩) hwne)
    rcases hxu with (⟨h, -⟩ | h) | ⟨⟨y, t⟩, rfl⟩
    · exact hemp.subset ⟨hxw.2, h, hxw.1⟩
    · exact disjoint_left.1 hd hxw.2.1 h
    · rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact disjoint_left.1 hd hxw.2.1 (hcQ y t ht)
      · exact (hPoff _ hxw.2.1).2 (hcore ▸ mem_core c y)
      · exact hemp.subset ⟨hxw.2, hcu' y t ht, hxw.1⟩
  -- the collar of `S` joins the two sides
  obtain ⟨d, hdc, hdcore, hdr, -⟩ := hS.exists_squeeze_into
    (hZ.isCompact_core.union hX.isCompact_core).isClosed.isOpen_compl (by
      rintro x hx (h | h)
      · exact disjoint_left.1 hZS h hx
      · obtain ⟨w, rfl⟩ := h
        exact disjoint_left.1 hXS (mem_range_self _) hx)
  have hboth : (range d ∩ Q).Nonempty ∧ (range d ∩ (P \ core cZ)).Nonempty := by
    have hoff : ∀ x ∈ range d, x ∉ core cS → x ∈ P \ core cZ ∨ x ∈ Q := fun x hx hxS =>
      (hu.symm.subset (not_or.2 ⟨hxS, fun h => (hdr hx).1 (.inr h)⟩) : x ∈ P ∪ Q).imp
        (fun h => ⟨h, fun h' => (hdr hx).1 (.inl h')⟩) id
    have key : ∀ A B : Set M, IsOpen A → IsOpen B → Disjoint A B →
        A ∪ B = (core cS ∪ core cX)ᶜ → A.Nonempty → B.Nonempty → (range d ∩ A).Nonempty := by
      intro A B hA hB hAB huAB hAne hBne
      by_contra hemp
      have hone : ∀ x ∈ range d, x ∈ core cS ∨ x ∈ B := fun x hx =>
        or_iff_not_imp_left.2 fun hxS => (huAB.symm.subset
          (not_or.2 ⟨hxS, fun h => (hdr hx).1 (.inr h)⟩) : x ∈ A ∪ B).resolve_left
            fun h => hemp ⟨x, hx, h⟩
      obtain ⟨x, hx, hxA, hxB⟩ := hXc A (B ∪ range d) hA
        (hB.union hdc.isOpenEmbedding.isOpen_range)
        (fun x hx => by
          by_cases hxS : x ∈ core cS
          · obtain ⟨y, hy⟩ := hdcore.symm.subset hxS
            exact .inr (.inr ⟨(y, 0), hy⟩)
          · exact (huAB.symm.subset (not_or.2 ⟨hxS, hx⟩) : x ∈ A ∪ B).imp_right .inl)
        (hAne.mono fun x hx => ⟨fun h => (huAB.subset (.inl hx)) (.inr h), hx⟩)
        (hBne.mono fun x hx => ⟨fun h => (huAB.subset (.inr hx)) (.inr h), .inl hx⟩)
      rcases hxB with h | h
      · exact disjoint_left.1 hAB hxA h
      · exact (hone x h).elim (fun h' => (huAB.subset (.inl hxA)) (.inl h'))
          fun h' => disjoint_left.1 hAB hxA h'
    obtain ⟨x, hx, hxP⟩ := key P Q hP hQ hd hu hPne hQne
    exact ⟨key Q P hQ hP hd.symm (union_comm P Q ▸ hu) hQne hPne,
      x, hx, hxP, fun h => (hdr hx).1 (.inl h)⟩
  have : PreconnectedSpace (S2 × ℝ) := inferInstance
  have heq : (core cZ ∪ core cX)ᶜ = Q ∪ range d ∪ P \ core cZ := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · rw [mem_compl_iff, mem_union, not_or] at hx
      by_cases hxS : x ∈ core cS
      · obtain ⟨y, hy⟩ := hdcore.symm.subset hxS
        exact .inl (.inr ⟨(y, 0), hy⟩)
      · rcases (hu.symm.subset (not_or.2 ⟨hxS, hx.2⟩) : x ∈ P ∪ Q) with h | h
        exacts [.inr ⟨h, hx.1⟩, .inl (.inl h)]
    · rintro x ((hx | hx) | hx)
      · exact not_or.2 ⟨fun h => disjoint_left.1 hd (hZP h) hx, (hQoff x hx).2⟩
      · exact (hdr hx).1
      · exact not_or.2 ⟨hx.2, (hPoff x hx.1).2⟩
  rw [heq]
  refine (hQc.union' (inter_comm (range d) Q ▸ hboth.1)
    (isPreconnected_range hdc.isOpenEmbedding.continuous)).union' ?_ hPZ
  obtain ⟨x, hx, hx'⟩ := hboth.2
  exact ⟨x, .inr hx, hx'⟩

end HandleCalculus
