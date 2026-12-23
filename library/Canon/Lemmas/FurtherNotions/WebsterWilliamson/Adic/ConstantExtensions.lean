import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingCells
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidExtension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenRestrictions

/-!
# Constructible extensions by zero

The extension by zero of the constant `ℓ`-adic sheaf from the open substack where a function is
invertible is constructible. The big cells of some crossings of a labelled diagram are such an open
substack.

## Main results

* `FurtherNotions.WebsterWilliamson.constructibleComplex_extensionByZero`
* `FurtherNotions.WebsterWilliamson.exists_openPart_eq_crossingCells`
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack
open Supplements.WebsterWilliamson
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) {U U' : OpenPart S}

/-- The extension by zero of the constant sheaf from the open substack where a function is
invertible is constructible. -/
theorem constructibleComplex_extensionByZero [S.IsAlgebraic] [NeZero (ℓ : k)]
    [FiniteDimensional ℚ_[ℓ] E] (c : SemiInvariant S) :
    Adic.constructibleComplex S F E ((Adic.extensionByZero F E c.openPart).obj
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) := by
  have : (Adic.constructibleComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  have key (K) := prop_obj_adicExtension (P := Adic.constructibleComplex S F E) (𝟭 _) (b := false)
    (U := c.openPart) (K := K)
  simp only [Functor.id_obj] at key
  obtain ⟨e₁⟩ := nonempty_constantSheaf_iso (S := S) F E
  obtain ⟨e₂⟩ := nonempty_single_constantSheaf_iso F E c.openPart
  obtain ⟨e⟩ := nonempty_adicClosedPart_closedConstant_iso (F := F) (U := c.openPart) (b := false)
    (u := 1) (u' := 1) (d := 0) ((nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ
      (IntegerRing E)) (scalarAut _ (1 : (IntegerRing E)ˣ)) ∅ c 0).map
        ((Charts.closedPart F _ c.openPart false).mapIso (shiftZero ℤ _).symm ≪≫ ·))
  have h := key _ (constructibleComplex_constant 1 ∅) ((Adic.constructibleComplex S F E).prop_of_iso
    e.symm ((Adic.constructibleComplex S F E).le_shift _ _ (constructibleComplex_constant 1 _)))
  exact (Adic.constructibleComplex S F E).prop_of_iso ((Adic.extensionByZero F E c.openPart).mapIso
    ((Adic.restriction F E c.openPart).mapDerivedPlus.mapIso
      ((Plus.singleFunctor _ 0).mapIso e₁.symm) ≪≫ e₂.symm)) h

omit [Fintype k] in
open LabelledDiagram in
/-- The big cells of the crossings in a set are the open substack where the product of their minors
is invertible. -/
theorem exists_openPart_eq_crossingCells (D : LabelledDiagram) (s : Set D.Crossing) :
    ∃ c : SemiInvariant (diagramStack D k), c.openPart = crossingCells D k s := by
  let t := s.toFinite.toFinset
  refine ⟨⟨fun _ _ _ x ↦ ∏ c ∈ t, minor c x, fun _ _ _ _ _ _ f x ↦ (map_prod f _ _).trans
    (Finset.prod_congr rfl fun c _ ↦ map_minor c f x), fun _ _ _ g x ↦
      Associated.prod _ _ _ fun c _ ↦ associated_minor c g x⟩, Subtype.ext (funext fun A ↦
        funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦ ?_)⟩
  exact IsUnit.prod_iff.trans ((forall_congr' fun c ↦ by rw [Set.Finite.mem_toFinset]).trans
    mem_crossingCells_iff.symm)

end FurtherNotions.WebsterWilliamson
