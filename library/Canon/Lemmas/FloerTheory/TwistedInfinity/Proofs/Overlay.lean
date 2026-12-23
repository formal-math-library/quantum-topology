/-
Another upper system on the surface of a diagram.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.HomotopicRealisation
import Canon.Lemmas.FloerTheory.TwistedInfinity.Overlay
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems

/-!
# Another upper system on one Heegaard surface

Circles on the surface of a diagram that bound discs in the upper handlebody are, with the lower
circles, those of a diagram with the same handlebodies.

## Main results

* `FloerTheory.TwistedInfinity.exists_isOverlay`: the diagram.
* `FloerTheory.TwistedInfinity.IsOverlay.trans`: another complex structure on its surface.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.MOV

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **Another upper system**: circles on the surface of a diagram, transverse to the lower ones,
that bound discs in the upper handlebody are the upper circles of another diagram. -/
theorem exists_isOverlay (D : AnalyticDiagram o) (hD : 0 < D.genus)
    {b : Fin (D.genus + 1 - 1) → Circle → D.Surface} {z : D.Surface}
    (ha : IsAttachingFamily D.lower z) (hb : IsAttachingFamily b z)
    (hab : IsTransversePair D.lower b)
    (hbd : ∀ j, BoundsDiscIn D.upperBody (D.inclusion ∘ b j)) :
    ∃ (E : AnalyticDiagram o) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface),
      IsOverlay D b z E e := by
  obtain ⟨E, f, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    TorsionNonvanishing.exists_diagram_over D hD (.refl _ _ _) rfl ha hb hab hbd
  exact ⟨E, f, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Families of sets that correspond along a composite. -/
theorem range_range_comp {X Y Z C ι κ μ : Type*} {f : X → Y} {g : Y → Z} {a : ι → C → X}
    {a' : κ → C → Y} {a'' : μ → C → Z} (h : range (fun i => range (f ∘ a i)) = range (range ∘ a'))
    (h' : range (fun i => range (g ∘ a' i)) = range (range ∘ a'')) :
    range (fun i => range (g ∘ f ∘ a i)) = range (range ∘ a'') := by
  rw [← h', show (fun i => range (g ∘ f ∘ a i)) = (g '' ·) ∘ fun i => range (f ∘ a i) from
    funext fun i => range_comp g _, range_comp, h, ← range_comp]
  exact congrArg range (funext fun i => (range_comp g (a' i)).symm)

/-- Another complex structure on the surface of the new diagram. -/
theorem IsOverlay.trans {D E E' : AnalyticDiagram o}
    {b : Fin (D.genus + 1 - 1) → Circle → D.Surface} {z : D.Surface}
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} {e' : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface}
    (h : IsOverlay D b z E e) (h' : IsOverlay E E.upper E.basepoint E' e') :
    IsOverlay D b z E' (e.trans e') where
  genus_eq := h'.genus_eq.trans h.genus_eq
  lowerBody_eq := h'.lowerBody_eq.trans h.lowerBody_eq
  upperBody_eq := h'.upperBody_eq.trans h.upperBody_eq
  inclusion_apply x := (h'.inclusion_apply (e x)).trans (h.inclusion_apply x)
  isOrientationPreservingOn x _ := BP.det_mfderiv_comp_pos (f := e) (g := e')
    (e.contMDiff.mdifferentiable (by simp) x) (e'.contMDiff.mdifferentiable (by simp) _)
    (h.isOrientationPreservingOn x trivial) (h'.isOrientationPreservingOn _ trivial)
  range_lower := range_range_comp h.range_lower h'.range_lower
  range_upper := range_range_comp h.range_upper h'.range_upper
  apply_basepoint := (congrArg e' h.apply_basepoint).trans h'.apply_basepoint

end FloerTheory.TwistedInfinity

end
