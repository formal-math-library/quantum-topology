/-
Existence of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Smooth
import Canon.Lemmas.Manifold3.Proofs.OpenHandlebodyExists

/-!
# Existence of the four-manifold of a triple

## Main result

* `FloerAnalysis.exists_isTripleManifold`: three families of attaching circles on a closed surface
  have a four-manifold.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- **The four-manifold of a triple exists**, for three families of attaching circles on a closed
surface. -/
theorem exists_isTripleManifold (hS : Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
      (o : Manifold.Orientation (𝓡∂ 4) X) (ι : Fin 3 → S → Manifold3.handlebody d)
      (h : Space ι ≃ₜ X), IsTripleManifold a b c o h := by
  have := hS.compactSpace
  have habc (i : Fin 3) : IsAttachingFamily (![a, b, c] i) z := by fin_cases i <;> assumption
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation S
  choose V _ _ _ _ _ oV k hV using fun i => Manifold3.exists_isOpenHandlebody hS (habc i) oS
  obtain ⟨X, _, _, _, _, _, o, -, -, ι, h, -, -, -, -, -, hX⟩ := exists_isGluing_isTripleManifold
    (fun p => (hoS p).trans (Complex.basisOneI.orientation_reindex _)) hV
  exact ⟨X, _, ‹_›, ‹_›, _, ‹_›, o, ι, h, hX⟩

end FloerAnalysis
