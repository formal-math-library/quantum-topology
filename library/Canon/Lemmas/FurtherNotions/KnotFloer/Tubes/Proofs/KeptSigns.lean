/-
Lemmas only: the signs of the homology stay when a lower system is replaced.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TestFamily
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TestSign
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.TopDegree

/-!
# Replacements that keep the signs

A lower system is joined to another one by isotopies and handleslides.  Suppose that for every
circle that changes some map to the circle has non-zero degree on it alone, and has the same degrees
on the two systems.  Then the signs of the generators that carry homology stay, for every upper
system.

## Main results

* `FurtherNotions.KnotFloer.changesSigns_one`: the signs stay.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {E : PointedDiagram} {a b b' : Fin E.d → Circle → E.Surface} {δ : PointedDegree}

/-- **The signs stay.** -/
theorem changesSigns_one (hδ : IsMoveDegree δ) (hp : HasProductDegree δ) (hk : E.k = 1)
    (hb : IsDiagramFamily E b) (hb' : IsDiagramFamily E b')
    (hj : MOV.SystemsJoined (range E.w) b b')
    (hu : ∀ i, b' i = b i ∨ ∃ u : C(E.Surface, Circle),
      (∀ j, Circle.degree (u.comp ⟨b' j, (hb'.isSmoothEmbedding j).isEmbedding.continuous⟩) =
        Circle.degree (u.comp ⟨b j, (hb.isSmoothEmbedding j).isEmbedding.continuous⟩)) ∧
      ∀ j, Circle.degree (u.comp ⟨b j, (hb.isSmoothEmbedding j).isEmbedding.continuous⟩) ≠ 0 ↔
        j = i) (ha : IsDiagramFamily E a) (hx : CurveFamily.Crosses b a)
    (hx' : CurveFamily.Crosses b' a) (hA : (withCircles hb ha hx).IsAdmissible)
    (hA' : (withCircles hb' ha hx').IsAdmissible) : ChangesSigns δ E b b' a 1 := by
  obtain ⟨v, hv, hxv, hxv', hAv, hAv', ht, ht', hjoin, x₀, hone, hsum⟩ :=
    exists_testFamily hk hb hb' (windingSpan_eq_of_systemsJoined hj) hu
  obtain ⟨ε, hε⟩ := exists_sign_of_joined hδ hp hk hb hb' hj (a := fun i => Bool.rec v a i)
    (Bool.rec hv ha) (Bool.rec hxv hx) (Bool.rec hxv' hx') (Bool.rec hAv hA) (Bool.rec hAv' hA')
  obtain rfl := sign_eq_one (D := withCircles hb hv hxv) (D' := withCircles hb' hv hxv') hδ hk hk
    hAv hAv' (hε false hb hb' hv hxv hxv') hone (ht x₀) ht' hjoin hsum
  exact hε true

end FurtherNotions.KnotFloer
