import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenRestrictions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.ClosedBraidPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DiagramQuotient

/-!
# The two extensions of the constant sheaf from the cell of a crossing

On the quotient stack of the closure of a braid word, let `j` be the inclusion of the big cell of
one crossing, where its minor is a unit, and `i` that of its complement. Over the algebraic closure
of the `ℓ`-adic numbers, `j_* O` is not isomorphic to a complex that `i^*` kills, and `j_! O` is not
isomorphic to one that `i^!` kills.

## Main results

* `FurtherNotions.WebsterWilliamson.not_isZero_closedRestriction_letter`
* `FurtherNotions.WebsterWilliamson.not_isZero_closedSupport_letter`
* `FurtherNotions.WebsterWilliamson.not_isZero_ofLattice_letter`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {X Y : (Adic.constructibleComplex (diagramStack (closedBraid w 1) k) F E).FullSubcategory}
  {a : Fin w.length} {U : OpenPart (diagramStack (closedBraid w 1) k)}

/-- The direct image of the constant sheaf from the cell of a crossing does not vanish on the
complement. -/
theorem not_isZero_closedRestriction_letter
    (hU : ∀ x, x ∈ U.1 F ↔ IsUnit (LabelledDiagram.minor (D := closedBraid w 1) a x))
    (i : (Adic.ofLattice _ F E).obj X ≅ (Adic.ofLattice _ F E).obj Y)
    (e : Nonempty (X.obj ≅ (Adic.directImage F E U).obj
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)))) :
    ¬ IsZero ((Adic.closedRestriction F E U).obj Y.obj) := by
  obtain ⟨p₀, _, h₀⟩ := exists_universal_closedBraid w k F
  obtain ⟨P, hP⟩ := exists_geometricPoint_closedBraid w k F {a}
  obtain ⟨Q, hQ⟩ := exists_geometricPoint_closedBraid w k F ∅
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := nonempty_single_constantSheaf_iso F E U
  exact not_isZero_closedRestriction_of_retract h₀ (P := P) (Q := Q)
    (fun h ↦ (hP a).1 ((hU _).1 h) (by simp)) ((hU _).2 ((hQ a).2 (by simp))) (.ofIso i)
      ((Adic.directImage F E _).mapIso e'.symm ≪≫ e.symm)

/-- The extension by zero of the constant sheaf from the cell of a crossing has sections with
support in the complement. -/
theorem not_isZero_closedSupport_letter
    (hU : ∀ x, x ∈ U.1 F ↔ IsUnit (LabelledDiagram.minor (D := closedBraid w 1) a x))
    (i : (Adic.ofLattice _ F E).obj X ≅ (Adic.ofLattice _ F E).obj Y)
    (e : Nonempty (X.obj ≅ (Adic.extensionByZero F E U).obj
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)))) :
    ¬ IsZero ((Adic.closedSupport F E U).obj Y.obj) := by
  obtain ⟨p₀, _, h₀⟩ := exists_universal_closedBraid w k F
  obtain ⟨P, hP⟩ := exists_geometricPoint_closedBraid w k F {a}
  obtain ⟨Q, hQ⟩ := exists_geometricPoint_closedBraid w k F ∅
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := nonempty_single_constantSheaf_iso F E U
  exact not_isZero_closedSupport_of_retract h₀ (P := P) (Q := Q)
    (fun h ↦ (hP a).1 ((hU _).1 h) (by simp)) ((hU _).2 ((hQ a).2 (by simp))) (.ofIso i)
      (e ≪≫ (Adic.extensionByZero F E _).mapIso e')

/-- A complex is not zero, if it restricts to the constant sheaf on the cells of all crossings. -/
theorem not_isZero_ofLattice_letter
    (hU : ∀ x, (∀ a, IsUnit (LabelledDiagram.minor (D := closedBraid w 1) a x)) → x ∈ U.1 F)
    (e : Nonempty ((Adic.restriction F E U).mapDerivedPlus.obj X.obj ≅
      (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) :
    ¬ IsZero ((Adic.ofLattice _ F E).obj X) := by
  obtain ⟨Q, hQ⟩ := exists_geometricPoint_closedBraid w k F ∅
  exact not_isZero_ofLattice (hU _ fun a ↦ (hQ a).2 (Finset.notMem_empty a)) e

end FurtherNotions.WebsterWilliamson
