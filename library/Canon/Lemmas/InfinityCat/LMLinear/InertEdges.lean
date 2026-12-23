import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.LMInert

/-!
# Inert edges over `LM^⊗`

Let `q : O ⟶ LM^⊗` be any map.  An edge of `O` is inert, that is coCartesian over an inert map of
pointed sets, exactly if it is `q`-coCartesian over an inert edge of `LM^⊗`.

## Main results

* `InfinityCat.LMLinear.isInertOver_comp_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open FoundationalLemmas.LocalizationFibre (isCocartesianEdge_iff)

namespace InfinityCat.LMLinear

variable {O : SSet.{u}} {q : O ⟶ lmNerve.{u}}

/-- An edge of `O` is inert exactly if it is coCartesian over an inert edge of `LM^⊗`. -/
theorem isInertOver_comp_iff (e : O _⦋1⦌) :
    IsInertOver (q ≫ lmProj) e ↔ IsInertOver lmProj (q.app _ e) ∧ IsCoCartesianEdge q e := by
  obtain ⟨a, b, f, hf⟩ : ∃ (a b : LM) (f : a ⟶ b), q.app _ e = lmEdge f := by
    obtain ⟨x, hx⟩ : ∃ x, q.app _ e = x := ⟨_, rfl⟩
    obtain ⟨x⟩ := x
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
    exact ⟨a, b, f, hx⟩
  constructor
  · intro h
    have h₁ := h.1
    rw [NatTrans.comp_app_apply, hf] at h₁
    have hi := LM.isCoCartesian_of_inert f h₁
    refine ⟨?_, (isCocartesianEdge_iff _ _).1 (isCocartesianEdge_of_comp_uliftFunctor_nerveMap q
      (LM.toAss ⋙ Ass.toFinPointed) f hi hf h.2)⟩
    rw [hf]
    exact ⟨h₁, isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) f hi⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.1, (isCocartesianEdge_iff _ _).2
      (h₂.comp_of_app ((isCocartesianEdge_iff _ _).1 h₁.2))⟩

end InfinityCat.LMLinear
