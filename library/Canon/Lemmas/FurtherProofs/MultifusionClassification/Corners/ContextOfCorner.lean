/-
Linear Gray categories of which one corner is a Morita context.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Model

/-!
# Morita contexts and one of their corners

Let one object of a rigid and locally finite semisimple linear Gray category have the properties of
an object of a Morita context.  Then all objects have them: the completed monomial matrices are a
multifusion 2-category with centre `sVect`, and its corners are a Morita context.

## Main results

* `FurtherProofs.MultifusionClassification.InvertibleContext.of_corner`
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat Limits
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

/-- **A linear Gray category is a Morita context as soon as one of its corners is**, if it is rigid
and locally finite semisimple with fusion units and no 2-category of morphisms is zero. -/
theorem InvertibleContext.of_corner {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {X : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}
    (h₁ : ∀ i j (x y : X.toGrayCat.hom i j), Linear.IsFiniteSemisimple k (x ⟶ y))
    (h₂ : ∀ {i j} {x y : X.toGrayCat.hom i j} (f : x ⟶ y), HasAdjoints f)
    (h₃ : X.toGrayCat.HasDuals) (h₄ : ∀ i, IsFusion k (X.toGrayCat.EndUnit i))
    (h₅ : ∀ i j, ∃ x : X.toGrayCat.hom i j, ¬ IsZero (𝟙 x))
    (h₀ : InvertibleContext k (X.reindex fun _ : Fin 1 => 0)) : InvertibleContext k X := by
  have hX : Cells.IsConnectedAt X.toGrayCat 0 :=
    ⟨h₁, h₂, h₃, h₄, h₅, ShortProofs.HigherFusion.WittInvertible.generates_unit h₀ 0⟩
  obtain ⟨S, hS⟩ := exists_isRegular n
  obtain ⟨K, η, -, hη⟩ := exists_multifusion_completion k (SuperVec k).1
  obtain ⟨Z, p, q, hZ⟩ := exists_corners_extend hS hη
  obtain ⟨hp, hq, hZ⟩ := hZ X 0 hX
  have h := (isSplit_extend hS hX hη
    (hX.isDeterminedAt.isEquivalence_lift (h₀.mugerCenter_eq 0))).isInvertible
  exact InvertibleContext.of_isWeakEquivalence_source
    (InvertibleContext.of_isWeakEquivalence h (q.app X) hq hZ) (p.app X) hp h₁ h₂ h₃

end FurtherProofs.MultifusionClassification
