import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# The punctured disc around no point

The disc around the empty tuple of points is empty, hence so is the spectrum of the functions on
each of its punctured parts.

## Main results

* `LanglandsSpectral.isEmpty_testScheme_functions`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The spectrum of the functions on a punctured disc around no point is empty. -/
theorem isEmpty_testScheme_functions (D : PuncturedDiscData X) (hD : D.points = ∅) :
    IsEmpty (testScheme (PuncturedDiscData.functionsFunctor.obj D)).left := by
  have : IsEmpty {p // p ∈ D.points} := ⟨fun p => by simpa [hD] using p.2⟩
  have hI : graphsIdeal D.tuple = ⊤ := by
    rw [graphsIdeal, Finset.univ_eq_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
  have h : ∀ n, Subsingleton Γ((graphsNeighbourhood D.tuple).obj n, ⊤) := fun n ↦ by
    have : IsEmpty ((graphsNeighbourhood D.tuple).obj n) := by
      change IsEmpty (graphsIdeal D.tuple ^ (n + 1)).subscheme
      rw [hI, ← Scheme.IdealSheafData.one_eq_top, one_pow, Scheme.IdealSheafData.one_eq_top]
      infer_instance
    rw [Subsingleton.elim (⊤ : ((graphsNeighbourhood D.tuple).obj n).Opens) ⊥]
    infer_instance
  have : Subsingleton (discRing D.tuple) :=
    ⟨fun a b ↦ Concrete.limit_ext _ a b fun n ↦ (h n.unop).elim _ _⟩
  have h01 : (1 : discRing D.tuple) = 0 := Subsingleton.elim _ _
  have : Subsingleton (PuncturedDiscData.functionsFunctor.obj D : Type u) := by
    refine subsingleton_of_zero_eq_one ?_
    have := congrArg (toPuncturedAt D.tuple D.puncturedLabels).hom h01
    rw [map_one, map_zero] at this
    exact this.symm
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (PuncturedDiscData.functionsFunctor.obj D)))

end LanglandsSpectral
