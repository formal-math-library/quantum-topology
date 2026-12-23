/-
The cusps of the fat maps of the proofs and the official illegal turns.
-/
import Canon.Lemmas.Links2.Proofs.GraphMap.Turn
import Canon.Lemmas.Surface.FatGraph.Efficient.Cusps

/-!
# The cusps of the proofs and the official illegal turns

A fat map of the proofs has a cusp at the head of a dart if some power of it folds the reversed dart
together with the next dart of the vertex, without going round a puncture.  These two darts then
form an illegal turn.  The other illegal turns at the heads of darts are those that some power of
the map closes up round a puncture, so without marked vertices there are no others.

## Main statements

* `Published2.Links.FatGraphMap.isIllegal_next_iff_isCusp_or`: cusps and illegal turns, in general.
* `Published2.Links.FatGraphMap.isCusp_iff_isIllegal`: without marked vertices they agree.
* `Published2.Links.FatGraphMap.isIllegal_id_and_not_isCusp`: an illegal turn without a cusp.
-/

open Surface.FatGraph Surface.FatGraph.FatMap

namespace Published2.Links.FatGraphMap

variable {G : Surface.FatGraph} (g : Surface.FatGraph.FatMap G G)

/-- The turn at the head of a dart is illegal exactly if some power of the derivative takes its two
darts to one dart. -/
theorem isIllegal_next_iff (c : G.Dart) :
    (graphMap g.toWalkMap).IsIllegal g.word_ne_nil s(G.τ c, G.next c) ↔
      ∃ n, G.mateDart (g.endImage^[n] (G.τ c, 1)) = (g.endImage^[n] (G.τ c, 1)).1 := by
  have h₁ : G.mateDart (G.τ c, 1) = G.next c := by
    rw [mateDart_of_le (valence_pos _), pow_one]
    rfl
  simp only [mateDart_iterate_endImage, iterate_endImage_fst, h₁]
  refine ⟨fun ⟨_, n, h⟩ => ⟨n, (Sym2.mk_isDiag_iff.1 h).symm⟩, fun ⟨n, h⟩ =>
    ⟨?_, n, Sym2.mk_isDiag_iff.2 h.symm⟩⟩
  have h := sameVertex_iff_source_eq.1 (sameVertex_mateDart (G.τ c, 1))
  rw [h₁] at h
  intro a ha b hb
  rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
  exacts [rfl, h, h.symm, rfl]

variable {g} in
/-- At a cusp of a fat map of the proofs there is an illegal turn. -/
theorem isIllegal_of_isCusp {c : G.Dart} (h : g.IsCusp c) :
    (graphMap g.toWalkMap).IsIllegal g.word_ne_nil s(G.τ c, G.next c) := by
  obtain ⟨n, h⟩ := h
  refine (isIllegal_next_iff g c).2 ⟨n, ?_⟩
  rw [show g.endImage^[n] (G.τ c, 1) = (_, 0) from Prod.ext rfl h, mateDart_of_le (Nat.zero_le _)]
  rfl

/-- **Cusps**: the reversed dart and the next dart of its vertex form an illegal turn exactly if the
fat map of the proofs has a cusp at the head of the dart, or some power of it takes the two darts to
one dart of a marked vertex with the corner between them going round the puncture. -/
theorem isIllegal_next_iff_isCusp_or (c : G.Dart) :
    (graphMap g.toWalkMap).IsIllegal g.word_ne_nil s(G.τ c, G.next c) ↔
      g.IsCusp c ∨ ∃ n, (g.endImage^[n] (G.τ c, 1)).1 ∈ G.marked ∧
        (g.endImage^[n] (G.τ c, 1)).2 ≠ 0 ∧
          G.mateDart (g.endImage^[n] (G.τ c, 1)) = (g.endImage^[n] (G.τ c, 1)).1 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, h⟩ := (isIllegal_next_iff g c).1 h
    by_cases h0 : (g.endImage^[n] (G.τ c, 1)).2 = 0
    · exact .inl ⟨n, h0⟩
    by_cases hm : (g.endImage^[n] (G.τ c, 1)).1 ∈ G.marked
    · exact .inr ⟨n, hm, h0, h⟩
    by_cases h1 : (g.endImage^[n + 1] (G.τ c, 1)).2 = 0
    · exact .inl ⟨n + 1, h1⟩
    rw [Function.iterate_succ_apply'] at h1
    refine .inr ⟨n + 1, ?_, ?_, ?_⟩ <;> rw [Function.iterate_succ_apply']
    · by_contra hm'
      refine h1 ?_
      rw [endImage, g.imageKey_of_notMem hm, h, g.turnKey_of_notMem hm', if_pos rfl]
    · exact h1
    · rw [mateDart_endImage, h]
      rfl
  · rintro (h | ⟨n, -, -, h⟩)
    exacts [isIllegal_of_isCusp h, (isIllegal_next_iff g c).2 ⟨n, h⟩]

/-- Without marked vertices, a fat map of the proofs has a cusp at the head of a dart exactly if the
reversed dart and the next dart of its vertex form an illegal turn. -/
theorem isCusp_iff_isIllegal (hG : G.marked = ∅) (c : G.Dart) :
    g.IsCusp c ↔ (graphMap g.toWalkMap).IsIllegal g.word_ne_nil s(G.τ c, G.next c) := by
  simp [isIllegal_next_iff_isCusp_or, hG]

/-- At a marked vertex of valence one the identity has an illegal turn, from the only dart of the
vertex to itself round the puncture, but no cusp. -/
theorem isIllegal_id_and_not_isCusp {c : G.Dart} (hc : G.next c = G.τ c) (hm : G.τ c ∈ G.marked) :
    (graphMap (FatMap.id G).toWalkMap).IsIllegal (FatMap.id G).word_ne_nil s(G.τ c, G.next c) ∧
      ¬ (FatMap.id G).IsCusp c := by
  have hσ : G.σ (G.τ c) = G.τ c := hc
  have hv : G.valence (G.τ c) = 1 :=
    le_antisymm (steps_le one_pos (by simpa using hσ)) (valence_pos _)
  have hmate : G.mateDart (G.τ c, 1) = G.τ c := by
    rw [mateDart_of_le hv.ge, pow_one, hσ]
  have hfix : (FatMap.id G).endImage (G.τ c, 1) = (G.τ c, 1) := by
    refine Prod.ext rfl ?_
    change (FatMap.id G).imageKey (G.τ c, 1) = 1
    rw [imageKey_of_le _ hm hv.ge, hmate, arcLen_self]
    exact hv
  refine ⟨(isIllegal_next_iff _ c).2 ⟨0, hmate⟩, fun ⟨n, hn⟩ => ?_⟩
  rw [Function.iterate_fixed hfix] at hn
  exact one_ne_zero hn

end Published2.Links.FatGraphMap
