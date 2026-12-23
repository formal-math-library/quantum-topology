/-
The added equations of bordered operators at all sections.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation

/-!
# The added equations of a bordered operator

The added equations of a bordered operator are known for test maps.  By continuity they have the
same form for the continuous representatives of all sections.

## Main results

* `ScaledHalfPlane.BorderedOperator.IsAdmissible.snd_apply`
-/

open MeasureTheory Set
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane.BorderedOperator

variable {d : ℕ} {U Q : Type*}

/-- **The added equations** for sections with continuous representatives. -/
theorem IsAdmissible.snd_apply {P : BorderedOperator d U Q} {n : ℕ} {C : ℝ}
    (hP : P.IsAdmissible n C)
    {e : (sections P.marks P.weight P.boundary × (U → ℝ)) →L[ℝ]
      Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ)}
    (he : ∀ v, IsTest P.marks P.boundary v → ∀ ξ : sections P.marks P.weight P.boundary,
      ξ =ᵐ[area P.marks P.weight] jet P.marks v →
        ∀ y i, (e (ξ, y)).2 i = (P.form i).sum fun z ℓ => ℓ (v z))
    (ξ : sections P.marks P.weight P.boundary) {v : ℂ → Fin d → ℂ}
    (hv : ContinuousOn v (upperHalf \ P.marks))
    (hξ : (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v) (y : U → ℝ) (i : Q) :
    (e (ξ, y)).2 i = (P.form i).sum fun z ℓ => ℓ (v z) := by
  obtain ⟨C', -, h⟩ := exists_evaluation d n C
  choose! E hE hE' using h P.marks P.weight hP.isMarking hP.card_le hP.isWeight P.boundary
  have hsum (ξ : sections P.marks P.weight P.boundary) {v : ℂ → Fin d → ℂ}
      (hv : ContinuousOn v (upperHalf \ P.marks))
      (hξ : (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v) :
      ((P.form i).sum fun z ℓ => ℓ (E z ξ)) = (P.form i).sum fun z ℓ => ℓ (v z) :=
    Finsupp.sum_congr fun z hz => congrArg _ (hE' z (hP.form_mem i z hz) ξ v hv hξ)
  let A : Set (sections P.marks P.weight P.boundary) :=
    {ξ | (e (ξ, y)).2 i = (P.form i).sum fun z ℓ => ℓ (E z ξ)}
  have hA : IsClosed A := by
    refine isClosed_eq (by fun_prop) (continuous_finsetSum _ fun z _ => by fun_prop)
  obtain ⟨ξ', h1, h2⟩ := forall_mem_sections (p := fun ζ => ζ ∈ Subtype.val '' A)
    ((Submodule.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap A hA)
    (fun ζ v hv hζ => ⟨⟨ζ, Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨v, hv, hζ⟩)⟩, (he v hv ⟨ζ, _⟩ hζ y i).trans (hsum ⟨ζ, _⟩
        (hv.contDiffOn.continuousOn.mono sdiff_subset) (hζ.fun_comp Prod.fst)).symm, rfl⟩) ξ.1 ξ.2
  rw [← hsum ξ hv hξ, ← Subtype.ext h2]
  exact h1

end ScaledHalfPlane.BorderedOperator

end
