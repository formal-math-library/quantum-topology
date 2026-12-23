/-
Every diagram has a small translate, which makes a triple without components.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.Signature
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Periodic

/-!
# The triple of a diagram and a small translate

For every two transverse families of attaching circles there is a third, a small translate of the
second, with which they are a triple of surgery on no component.  Its signature is zero.

## Main results

* `FloerAnalysis.exists_isTwoHandleTriple_zero`: the triple.
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

open SmallTranslate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {z : S}

/-- **Every diagram and a small translate of its second family** are a triple without components,
and its signature is zero. -/
theorem exists_isTwoHandleTriple_zero (hS : Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) :
    ∃ c, IsTwoHandleTriple a b c z 0 ∧ ∀ σ, IsTripleSignature a b c z σ ↔ σ = 0 := by
  have := hS.compactSpace
  obtain ⟨G, L, φ, h⟩ := exists_isSetting ha.1 hb.1 ha.2.1 hb.2.1
    (fun i j s t e h0 => hab i j s t e (by simp [crossingSign, h0])) (z := z)
    fun i hi => hb.2.2.2 (mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨η, e, hη, hη', -, -, -, he⟩ := h.exists_translate
  have hT := h.isTwoHandleTriple hS ha hb hab hη hη' e he
  refine ⟨_, hT, fun σ => ⟨fun hσ => ?_, ?_⟩⟩
  · exact hT.1.existsUnique_isTripleSignature.unique hσ
      (hT.1.isTripleSignature_zero (h.algebraicIntersection_translate hη hη'))
  · rintro rfl
    exact hT.1.isTripleSignature_zero (h.algebraicIntersection_translate hη hη')

end FloerAnalysis

end
