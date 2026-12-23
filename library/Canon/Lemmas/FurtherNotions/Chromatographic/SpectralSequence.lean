import Canon.Lemmas.FurtherNotions.Chromatographic.Filtration
import Canon.Lemmas.FurtherNotions.Chromatographic.Weights
import Canon.StatementNotions.WebsterWilliamson.Pages

/-!
# The chromatographic spectral sequence

The extension of a complex of sheaves with Frobenius maps from open strata is filtered, with the
weight pieces as its graded pieces. Hypercohomology turns this filtration into a spectral sequence.
The parts of the weights of its second page are the cohomology of the complexes of the parts of the
weights, if the Frobenius maps are diagonalisable.

## Main result

* `FurtherNotions.exists_chromatographicSequence`
-/

open CategoryTheory Limits Pretriangulated ComposableArrows
open WebsterWilliamson WebsterWilliamson.FrobeniusSheaf
open StatementNotions.WebsterWilliamson

namespace FurtherNotions

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear
  Functor.rightDerivedPlusCommShift Functor.isTriangulated_rightDerivedFunctorPlus

variable {X : TopCat.{0}} {φ : X ⟶ X}

instance : (hypercohomology φ 0).IsHomological :=
  inferInstanceAs (_ ⋙ _).IsHomological

/-- The shifts of hypercohomology in degree zero are hypercohomology in the other degrees. -/
noncomputable instance : (hypercohomology φ 0).ShiftSequence ℤ :=
  inferInstanceAs ((_ ⋙ DerivedCategory.Plus.homologyFunctor _ 0).ShiftSequence ℤ)

section Piece

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {W : ℤ ⥤ C}
  {S : Triangulated.SpectralObject C ℤ} (hS : IsSubquotients W S) {s t : ℤ} (f : s ⟶ t)

include hS

/-- The subquotient from a step that is zero is the last step. -/
theorem IsSubquotients.nonempty_iso_of_isZero (h : IsZero (W.obj s)) :
    Nonempty (S.ω₁.obj (mk₁ f) ≅ W.obj t) := by
  obtain ⟨p, d, hT, -⟩ := hS
  have : IsIso (p.app (mk₁ f)) := (Triangle.isZero₁_iff_isIso₂ _ (hT f)).1 h
  exact ⟨(asIso (p.app (mk₁ f))).symm⟩

/-- The subquotients of neighbouring steps are the graded pieces. -/
theorem IsSubquotients.nonempty_piece_iso {K : CochainComplex C ℤ} (hW : HasGradedComplex W K)
    (h : s + 1 = t) : Nonempty (S.ω₁.obj (mk₁ f) ≅ (K.X (-t))⟦t⟧) := by
  obtain ⟨p, rfl⟩ : ∃ p, t = -p := ⟨-t, (neg_neg t).symm⟩
  obtain rfl : s = -(p + 1) := by lia
  rw [neg_neg]
  exact (exists_piece_iso hS hW).elim fun e _ ↦ ⟨e p⟩

end Piece

/-- **The chromatographic spectral sequence.** The extension of `E` has a finite filtration by the
weight pieces, given by the spectral object `S` of its subquotients. The parts of the weights of the
second page of the spectral sequence of hypercohomology are those of
`WebsterWilliamson.FrobeniusSheaf.secondPage`. -/
theorem exists_chromatographicSequence (L : List (InvariantClosed φ × Bool))
    (E : DerivedCategory.Plus (FrobeniusSheaf φ))
    (h : ∀ q p, IsDiagonalisable ((hypercohomology φ q).obj ((chromatographicComplex L E).1.X p))) :
    ∃ S : Triangulated.SpectralObject (DerivedCategory.Plus (FrobeniusSheaf φ)) ℤ,
      (∃ a b, ∀ {s t : ℤ} (f : s ⟶ t), s ≤ a → b ≤ t →
        Nonempty (S.ω₁.obj (mk₁ f) ≅ (extension L).obj E)) ∧
      (∀ {s t : ℤ} (f : s ⟶ t), s + 1 = t →
        Nonempty (S.ω₁.obj (mk₁ f) ≅ ((chromatographicComplex L E).1.X (-t))⟦t⟧)) ∧
      ∀ q r l, Nonempty (secondPage L E q r l ≅
        (weightPart r).obj (((S.spectralSequence (hypercohomology φ 0)).page 2).X (l, -q))) := by
  obtain ⟨W, hW, a, b, ha, hb⟩ := exists_hasGradedComplex (chromatographicComplex L E).2
  obtain ⟨S, hS⟩ := exists_isSubquotients W
  refine ⟨S, ⟨a, b, fun {s t} f hs ht ↦ ?_⟩, fun {s t} f hst ↦ ?_, fun q r l ↦ ?_⟩
  · exact (hS.nonempty_iso_of_isZero f (ha s hs)).elim fun i ↦ (hb t ht).map (i ≪≫ ·)
  · exact hS.nonempty_piece_iso f hW hst
  · obtain ⟨e⟩ := nonempty_secondPage_iso hS hW (hypercohomology φ 0) (-l) q
    obtain ⟨i⟩ := nonempty_weightPart_homology_iso r (S :=
      (((hypercohomology φ q).mapHomologicalComplex _).obj (chromatographicComplex L E).1).sc (-l))
      (h _ _) (h _ _)
    rw [neg_neg] at e
    exact ⟨i.symm ≪≫ (weightPart r).mapIso e.symm⟩

end FurtherNotions
