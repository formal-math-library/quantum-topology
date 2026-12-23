/-
References for the generators with a label.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.CutClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSides

/-!
# References for labels

On a diagram with one basepoint the generators with the label `κ` are closed under discs and under
triangles with torsion corners, and the indices of loops are pairings with the class `κ`.  So there
are references for finitely many settings of lower and upper families with these generators.

## Main results

* `FurtherProofs.FloerNaturality.IsClassPairing.isPairedSystem`: a paired system.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum isAttachingFamily_of_isDiagramFamily)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram}

/-- **The generators with a label are a paired system** for the pairing with the label, for all base
families. -/
theorem IsClassPairing.isPairedSystem (hk : E.k = 1) {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    {κ : H1 E.Surface} (hχ : IsClassPairing χ κ) (m : Fin E.k) (a₀ b₀ : CircleFamily E) :
    IsPairedSystem χ m a₀ b₀ (chernTuples m κ) := by
  have := E.isOfType.compactSpace
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  have hspan : ∀ {a a' a'' : CircleFamily E}, AreEquivalentFamilies (E.w m) a a' →
      AreEquivalentFamilies (E.w m) a a'' →
      windingSpan (range (range ∘ a')) = windingSpan (range (range ∘ a'')) := fun h h' =>
    (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies h).symm.trans
      (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies h')
  refine ⟨fun _ _ _ hab _ _ => isClassClosed_labelGenerators hab,
    fun _ _ _ _ h₁ h₂ h₃ hr hr' _ y hy x v ⟨ψ⟩ =>
      mem_labelGenerators_iff_lower h₁ h₂ h₃ hy ψ (hspan hr hr'),
    fun _ _ _ _ h₁ h₂ h₃ _ hr hr' y hy x v ⟨ψ⟩ =>
      mem_labelGenerators_iff_upper h₁ h₂ h₃ hy ψ (hspan hr hr'), ?_⟩
  intro N c h a b hab _ _ x hx φ μ g hμ hg F G v u L hF hG hL hv
  have ha := h.multi.isCurveFamily_curve a
  have hb := h.multi.isCurveFamily_curve b
  obtain ⟨p, -, hp, -⟩ := exists_hasTurns ha hb hg
  rw [hχ.apply_comboClass hS (isAttachingFamily_of_isDiagramFamily hk (h.isDiagramFamily a) m) hb
    (h.crosses a b hab) hF hG (fun w hw => hg.eventually_eq ha hb hw) hv hp, neg_neg]
  exact congrArg _ (hx φ μ g p ha.continuous hμ hg hp)

/-- **A pairing exists** for the generators with a label. -/
theorem exists_isPairedSystem_chernTuples (hk : E.k = 1) (m : Fin E.k) (κ : H1 E.Surface) :
    ∃ χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ, (∀ g, χ (realClass g) = 0) ∧
      ∀ a₀ b₀ : CircleFamily E, IsPairedSystem χ m a₀ b₀ (chernTuples m κ) := by
  have := E.isOfType.compactSpace
  have hg : E.genus = E.d := by have := E.d_add_one; omega
  obtain ⟨χ, hχ⟩ := exists_isClassPairing (hg ▸ E.isOfType)
    (isAttachingFamily_of_isDiagramFamily hk (Isotopy.isDiagramFamily_lower E) m) κ
  exact ⟨χ, hχ.apply_realClass, hχ.isPairedSystem hk m⟩

end FurtherProofs.FloerNaturality
