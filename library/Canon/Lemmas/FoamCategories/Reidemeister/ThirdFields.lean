/-
The difference of two maps of a third move has few entries.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdDigon
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdEntries
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdTriple
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdTwoEdges

/-!
# The difference of two maps of a third move has few entries

The entries of the difference of two maps of a third move are made of pieces in the disc, the same
whatever lies outside, and keep the degree of foams.  There are few such maps, so the equations of a
chain map leave no entry but the last one.

* `KhovanovStudies.LasagnaBraid.IsThirdDifference.hasFewEntries`: **the entries.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner FloerLinks.ThirdMove FoamCat

noncomputable section

namespace KhovanovStudies.LasagnaBraid.IsThirdDifference

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {w w' : Fin 3 → Bool} {i j : Fin 3}
  {d : ∀ (P : Placed) o x y, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N false o y}

/-- **The difference of two maps of a third move has few entries.** -/
theorem hasFewEntries (h : IsThirdDifference true w w' i j d) :
    SplitMatch.HasFewEntries (fun i : Σ P : Placed, Fin P.m → Fin 2 => placedMatch i.1 N i.2)
      fun i => d i.1 i.2 where
  a_b := h.exists_integer_edge.1.imp fun z hz i => hz i.1 i.2
  b_c := h.exists_integer_edge.2.imp fun z hz i => hz i.1 i.2
  ab_bc := h.exists_integer_pair.1.imp fun z hz i => hz i.1 i.2
  bc_ab := h.exists_integer_pair.2.imp fun z hz i => hz i.1 i.2
  of_ne := by
    rintro ⟨P, o⟩ x y hxy
    have g := h.isGradedPart x y
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hxy
    exacts [firstLast_eq_zero g rfl P o, middle_eq_zero g rfl P o, firstTwo_eq_zero g rfl P o,
      lastTwo_eq_zero g rfl P o, toFirstTwo_eq_zero g rfl P o, ofLastTwo_eq_zero g rfl P o,
      first_triple_eq_zero g, triple_last_eq_zero g]
  sec i := h.apply_sec i.1 i.2
  ret i := h.ret_apply i.1 i.2
  out e i := eq_zero_out (h.isGradedPart _ _) (h.isGradedPart _ _) (fun P o => h.apply_sec P o _)
    (fun P o => h.apply_sec P o _) (fun P o => e ⟨P, o⟩) i.1 i.2
  into e i := eq_zero_into (h.isGradedPart _ _) (h.isGradedPart _ _) (fun P o => h.ret_apply P o _)
    (fun P o => h.ret_apply P o _) (fun P o => e ⟨P, o⟩) i.1 i.2
  top e i := eq_zero_of_triple (h.isGradedPart _ _) (fun P o => e ⟨P, o⟩) i.1 i.2
  toTop e i := eq_zero_to_triple (h.isGradedPart _ _) (fun P o => e ⟨P, o⟩) i.1 i.2

end KhovanovStudies.LasagnaBraid.IsThirdDifference
