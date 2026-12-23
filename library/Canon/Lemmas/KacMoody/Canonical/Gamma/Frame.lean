/-
Positive frames for orientations of graphs of finite type.
-/
import Canon.Lemmas.KacMoody.Canonical.Gamma.Rank
import Canon.Lemmas.KLR.Positivity.QuiverFrame

/-!
# Positive frames for orientations of graphs of finite type

An orientation of a graph of finite type has no oriented cycles, so its algebras `R(ν)` have
positive frames.

* `KLRAlgebra.hasPositiveFrame_of_isFiniteType`
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} [Fintype I] (D : Digraph I) [hD : Fact (D.toSimpleGraphStrict = ⊥)]

/-- `R(ν)` of an orientation of a graph of finite type has a positive frame over every field of
characteristic zero. -/
theorem hasPositiveFrame_of_isFiniteType
    (h : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type v) [Field k]
    [CharZero k] (ν : Multiset I) :
    Submodule.HasPositiveFrame (grading (graphForm D.toSimpleGraphInclusive)
      (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) ν) := by
  classical
  obtain ⟨r, hr⟩ := exists_rank_of_isFiniteType D h
  refine hasPositiveFrame_orientedDatum _ r (fun i j hij hcard => hr i j hij ?_) _
    (fun i => by unfold graphForm; exact if_pos rfl)
    (fun i j hij => graphForm_oriented D hD.out hij) k ν
  change Nat.card (PLift (D.Adj i j)) ≠ 0 at hcard
  rw [card_plift_prop] at hcard
  by_contra hadj
  exact hcard (if_neg hadj)

end KLRAlgebra
