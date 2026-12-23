/-
Horizontal composites of 2-morphisms over a discrete space of objects.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Marked

/-!
# Horizontal composites over discrete objects

In a bisimplicial space that is a Segal space in both directions and has discrete objects, two
2-morphisms on the sides of two composition triangles have exactly one horizontal composite. So
there `HigherCat.AdmitsAdjoints.IsHorizontalComposite` is the graph of an operation, as in a
2-category.

## Main results

* `HigherCat.AdmitsAdjoints.existsUnique_isHorizontalComposite`
-/

universe u

open CategoryTheory Simplicial Opposite FurtherTheory.FusionLoops.HigherCat.Bridge

namespace HigherCat.AdmitsAdjoints

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}

/-- **Over discrete objects horizontal composition is an operation**: two 2-morphisms `α` and `β`,
from the sides `d₂ s`, `d₀ s` of a triangle `s` to those of a triangle `t`, have exactly one
horizontal composite. -/
theorem existsUnique_isHorizontalComposite (hr : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    {σ : Y _⦋0⦌ ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj S)}
    (hσ : ∀ b, IsWeakEquivalence (σ.app b)) {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {α β : HoArrow (Y _⦋1⦌)} (hα : α.src = ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (hα' : α.tgt = ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (hβ : β.src = ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (hβ' : β.tgt = ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) t) :
    ∃! γ, IsHorizontalComposite Y s t α β γ := by
  obtain ⟨x, x', a⟩ := α
  obtain ⟨y, y', b⟩ := β
  obtain rfl : x = _ := hα
  obtain rfl : x' = _ := hα'
  obtain rfl : y = _ := hβ
  obtain rfl : y' = _ := hβ'
  have hY := (IsMarked.mk (σ := σ) hr hc hσ).isPinned.bijective_two s t
  obtain ⟨w, hw⟩ := hY.2 (a, b)
  refine ⟨HoArrow.map (Y.δ 1) ⟨s, t, w⟩, ⟨⟨s, t, w⟩, rfl, rfl, ?_, ?_, rfl⟩, ?_⟩
  · exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow (Y _⦋1⦌))) (congrArg Prod.fst hw)
  · exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow (Y _⦋1⦌))) (congrArg Prod.snd hw)
  · rintro γ ⟨⟨s', t', w'⟩, hs, ht, h₂, h₀, rfl⟩
    obtain rfl : s' = s := hs
    obtain rfl : t' = t := ht
    have e₂ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₂).2)).2
    have e₀ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₀).2)).2
    obtain rfl : w' = w := hY.1 ((Prod.ext e₂ e₀ : (_, _) = (a, b)).trans hw.symm)
    rfl

end HigherCat.AdmitsAdjoints
