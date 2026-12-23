/-
Charts that are linear on simplices.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.DrawnComplex

/-!
# Linear charts

A complex with a chart on a picture has a subdivision with a chart on the same picture that is
linear on simplices.

## Main result

* `FurtherTheory.ChartedSphere.exists_linearChart`
-/

open Set

noncomputable section

universe u

namespace FurtherTheory.ChartedSphere

open DefectTQFT StratifiedComplex

variable {L : Fin 4 → Type u} {c : ℕ} {P : StratifiedComplex L c} {S : Set (Fin 3 → ℝ)}
  {μ : (Fin 3 → ℝ) → Mark L} {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A picture with a chart has one from a complex on whose simplices it is linear. -/
theorem exists_linearChart (φ : P.PictureIso S μ n) :
    ∃ (R : StratifiedComplex L c) (χ : R.PictureIso S μ n) (g : ℕ → Fin 3 → ℝ),
      ∀ x, (χ.toHomeomorph x).1 = evalAt R g x := by
  obtain ⟨Q, g, e, hQ, h⟩ := φ.exists_iso
  have hg : ∀ x, (φ.toHomeomorph (e.toHomeomorph.symm x)).1 = evalAt Q g x := fun x =>
    (h _).trans (congrArg (evalAt Q g) (e.toHomeomorph.apply_symm_apply x))
  exact ⟨Q, ⟨e.toHomeomorph.symm.trans φ.toHomeomorph, Q, g, .refl Q, hQ, hg⟩, g, hg⟩

end FurtherTheory.ChartedSphere

end
