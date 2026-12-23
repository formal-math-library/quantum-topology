import Canon.Lemmas.Links2.Proofs.FareySet.ArcGraph

/-!
# Intersection numbers of arcs

The number of translates of one pair of cusps that cross another pair, by which the proofs count the
crossings of two arcs of a punctured surface, is the geometric intersection number of the arcs.

* `Published2.Links.FareySet.intersectionNumber_eq_crossCount`: the comparison.
* `Published2.Links.FareySet.intersectionNumber_eq_zero_iff_miss`: arcs that miss each other.
* `Published2.Links.FareySet.isTaut_of_inMinimalPosition`: arcs in minimal position.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet Published2.ArcGraph Teichmuller

variable {S Sbar E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {j : S → Sbar} {g₀ k : ℕ}
  {α β : ℝ → E} {s t : C × C}

/-- Finitely many translates of the cusps of one arc cross the cusps of another. -/
theorem finite_cr (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    (s : C × C) (ht : IsSimplePair G s(t.1, t.2)) : {g : G | Cr s (g • t)}.Finite := by
  have := T.isFareyAction
  obtain ⟨U, hU⟩ := exists_isEdge hS T ht
  refine Finite.of_injOn (f := fun g : G => s((g • t).1, (g • t).2)) (fun g hg => ?_)
    (fun g _ h _ e => eq_of_samePair ht e) (U.finite_crosses s(s.1, s.2))
  exact ⟨(U.isEdge_smul_iff g).2 hU, hg⟩

/-- Taut arcs have as many common points as translates of the cusps of one cross those of the
other. -/
theorem IsTaut.encard_eq (T : IdealTriangulation G p cusp ι) (h : IsTaut G p cusp α β s t) :
    (range (fun r => p (α r)) ∩ range fun r => p (β r)).encard = {g : G | Cr s (g • t)}.encard := by
  have hp := T.isQuotientCoveringMap
  refine le_antisymm ?_
    (encard_le_and_isTaut T h.left h.right h.injective_left h.injective_right).1
  have hex : ∀ q ∈ range (fun r => p (α r)) ∩ range fun r => p (β r),
      ∃ (g : G) (x y : ℝ), α x = g • β y ∧ p (α x) = q := by
    rintro q ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hy.symm
    exact ⟨g, x, y, hg.symm, rfl⟩
  choose! g x y hg hq using hex
  refine encard_le_encard_of_injOn (f := g) (fun q hqm => h.cr _ _ _ (hg q hqm))
    fun q hqm q' hqm' e => ?_
  have := h.eq _ _ _ _ _ (hg q hqm) (e ▸ hg q' hqm')
  rw [← hq q hqm, ← hq q' hqm', this]

/-- **Intersection numbers.** The number of translates of the cusps of one arc which cross the cusps
of another arc is the geometric intersection number of the two arcs. -/
theorem intersectionNumber_eq_crossCount (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (c d : ArcClass j) (hs : IsLift s (arcEquiv hS T c))
    (ht : IsLift t (arcEquiv hS T d)) : intersectionNumber c.1 d.1 = crossCount G s t := by
  have := T.isFareyAction
  rw [crossCount, (finite_cr hS T s ht.isSimplePair).cast_ncard_eq]
  refine le_antisymm ?_ (le_iInf₂ fun A B => le_iInf fun hAB => ?_)
  · obtain ⟨α, β, h⟩ := exists_isTaut hS T hs.isSimplePair ht.isSimplePair
    rw [← h.encard_eq T]
    exact iInf₂_le_of_le _ _ (iInf_le_of_le ⟨mk_range_eq hS T c hs h.left h.injective_left,
      mk_range_eq hS T d ht h.right h.injective_right⟩ le_rfl)
  · obtain ⟨α, hα, ha, rfl⟩ := exists_isLine_of_isLift hS T c hAB.1 hs
    obtain ⟨β, hβ, hb, rfl⟩ := exists_isLine_of_isLift hS T d hAB.2 ht
    exact (encard_le_and_isTaut T hα hβ ha hb).1

/-- **Missing.** The pair of cusps of one arc misses all translates of the pair of another arc
exactly when the two arcs have geometric intersection number `0`. -/
theorem intersectionNumber_eq_zero_iff_miss (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (c d : ArcClass j) (hs : IsLift s (arcEquiv hS T c))
    (ht : IsLift t (arcEquiv hS T d)) : intersectionNumber c.1 d.1 = 0 ↔ Miss G s t := by
  have := T.isFareyAction
  rw [intersectionNumber_eq_crossCount hS T c d hs ht, crossCount, Nat.cast_eq_zero,
    ncard_eq_zero (finite_cr hS T s ht.isSimplePair), eq_empty_iff_forall_notMem]
  rfl

/-- **Minimal position.** Two arcs in minimal position have one common point for each translate of
the cusps of one that crosses the cusps of the other, and no other common point. -/
theorem isTaut_of_inMinimalPosition (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (c d : ArcClass j) (hα : IsLine cusp α s)
    (hβ : IsLine cusp β t) (ha : Function.Injective fun r => p (α r))
    (hb : Function.Injective fun r => p (β r))
    (hc : IsotopyClass.mk (range fun r => p (α r)) = c.1)
    (hd : IsotopyClass.mk (range fun r => p (β r)) = d.1)
    (h : InMinimalPosition (range fun r => p (α r)) (range fun r => p (β r))) :
    IsTaut G p cusp α β s t := by
  have := T.isFareyAction
  have ht := isLift_orbit hS T d hβ hb hd
  refine (encard_le_and_isTaut T hα hβ ha hb).2 h.1 ?_
  rw [h.2, hc, hd, intersectionNumber_eq_crossCount hS T c d (isLift_orbit hS T c hα ha hc) ht,
    crossCount, (finite_cr hS T s ht.isSimplePair).cast_ncard_eq]

/-- Taut arcs are in minimal position. -/
theorem IsTaut.inMinimalPosition (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (c d : ArcClass j) (h : IsTaut G p cusp α β s t)
    (hs : IsLift s (arcEquiv hS T c)) (ht : IsLift t (arcEquiv hS T d)) :
    InMinimalPosition (range fun r => p (α r)) (range fun r => p (β r)) := by
  have := T.isFareyAction
  have hfin := finite_cr hS T s ht.isSimplePair
  have he := h.encard_eq T
  refine ⟨?_, ?_⟩
  · rw [← encard_lt_top_iff, he]
    exact hfin.encard_lt_top
  · rw [he, mk_range_eq hS T c hs h.left h.injective_left,
      mk_range_eq hS T d ht h.right h.injective_right,
      intersectionNumber_eq_crossCount hS T c d hs ht, crossCount, hfin.cast_ncard_eq]

end Published2.Links.FareySet
