import Canon.Lemmas.FurtherNotions.StableMap.Criterion
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverCharts
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverConnected
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverGenus

/-!
# Double covers as stable maps

## Main results

* `FurtherNotions.StableMap.isStableMap_doubleCover_iff`: which double covers of the projective line are
  stable maps.
-/

open CategoryTheory AlgebraicGeometry Polynomial StatementNotions.GromovWitten

namespace FurtherNotions.StableMap

/-- **A double cover of the projective line is a stable map if and only if it is ramified and its
branch points are at most double.** -/
theorem isStableMap_doubleCover_iff {m : ℕ} {b : ℂ[X]} (hb : b.natDegree ≤ 2 * m) {g d : ℕ} :
    IsStableMap (doubleCover ℂ hb).toLine g d ↔ 0 < m ∧ (∀ a, ¬(X - C a) ^ 3 ∣ b) ∧
      2 * m ≤ b.natDegree + 2 ∧ g = m - 1 ∧ d = 2 := by
  let D := doubleCover ℂ hb
  have hgenus [HasDerivedCategory.{1} D.glued.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] :
      Module.finrank ℂ (Scheme.Modules.cohomologyModule (D.toLine ≫ (projectiveLine ℂ).hom)
        (SheafOfModules.unit D.glued.ringCatSheaf) 1) = m - 1 :=
    D.finrank_cohomology_glued.trans (finrank_quotient_doubleCover hb)
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hasAxesChart_doubleCover_iff hb).1 h.exists_etale
    let : HasDerivedCategory.{1} D.glued.Modules := HasDerivedCategory.standard _
    let : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
    refine ⟨Nat.pos_of_ne_zero ?_, h1, h2, h.genus.symm.trans hgenus,
      (h.degree η hη).symm.trans (finrank_doubleCover hb η)⟩
    rintro rfl
    exact not_connectedSpace_doubleCover hb (fun h0 => h1 0 (h0 ▸ dvd_zero _)) h.connectedSpace
  · rintro ⟨hm, h1, h2, rfl, rfl⟩
    have := connectedSpace_doubleCover hb hm
    exact isStableMap_of_dense D.toLine ((hasAxesChart_doubleCover_iff hb).2 ⟨h1, h2⟩) hgenus hη
      (finrank_doubleCover hb η) fun V hV => dense_preimage_of_flat D.toLine hη hV

end FurtherNotions.StableMap
