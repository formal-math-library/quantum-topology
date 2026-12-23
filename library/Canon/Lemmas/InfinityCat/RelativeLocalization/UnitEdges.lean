import Canon.Lemmas.InfinityCat.CartesianBaseChange
import Canon.Lemmas.InfinityCat.RelativeLocalization.FamilySegal

/-!
# CoCartesian edges of a relative localization

When transport is stable, the map to a relative localization of an opfibration sends strongly
coCartesian morphisms to coCartesian edges.

## Main results

* `InfinityCat.RelativeLocalization.isCoCartesianEdge_unit`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity CobordismGeneral.Localisation

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}

/-- **The map to the localization keeps coCartesian edges.** -/
theorem isCoCartesianEdge_unit
    (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W) {S : SSet.{u + 1}} (e : nerve I ⟶ S)
    [IsIso e] (q : nerve D ⟶ S) (hq : nerveMap p ≫ e = q) (W' : Set ((nerve D) _⦋1⦌))
    (hW' : ∀ x, nerveEdges W x ↔ verticalClass q W' x) {a b : D} (φ : a ⟶ b)
    (hφ : p.IsStronglyCocartesian (p.map φ) φ) :
    IsCoCartesianEdge (relativeLocalization.toBase q W')
      ((relativeLocalization.unit q W').app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  have hr := isCoCartesianFibration_relativeLocalization_toBase hp hW e q hq W' hW'
  obtain ⟨E, L₀, q₀, hE, hq₀, hLq, hL₀, hcc, -⟩ :=
    exists_localization_over_large_fibres hp hW e
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  have := hr.1
  have := hq₀.1
  have := quasicategory_of_innerFibration (relativeLocalization.toBase q W')
  have hL' : IsLocalizationAt (nerveEdges W) (relativeLocalization.unit q W') := by
    rw [show nerveEdges W = verticalClass q W' from funext fun x => propext (hW' x)]
    exact isLocalizationAt_relativeLocalization_unit q W'
  have hq' : relativeLocalization.unit q W' ≫ relativeLocalization.toBase q W' = q := by
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (relativeLocalizationData q W').fac).trans (Limits.pushout.inl_desc _ _ _))
  obtain ⟨T, hT, hLT⟩ := exists_isEquivalence_of_isLocalizationAt hL₀ hL'
  obtain ⟨T', hT'q, hTT'⟩ := exists_over_of_areNaturallyEquivalent hr T (r := q₀)
    (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hL₀ inferInstance (by
      rw [← Category.assoc, hLq, hq]
      have h := natEquiv_comp_right hLT (relativeLocalization.toBase q W')
      rw [hq'] at h
      exact h)))
  have hT' := (hT.of_areNaturallyEquivalent hTT').isEquivalenceOver hq₀ hr hT'q
  refine IsCoCartesianEdge.of_areNaturallyEquivalent hr.1 (f := L₀ ≫ T') ?_
    ((CatTransfer.exists_inverse_preserving hq₀ hr hT').2.1 _ (hcc φ hφ))
  exact (hTT'.symm.comp_left L₀).trans (areNaturallyEquivalent_of_natEquiv hLT)

end InfinityCat.RelativeLocalization
