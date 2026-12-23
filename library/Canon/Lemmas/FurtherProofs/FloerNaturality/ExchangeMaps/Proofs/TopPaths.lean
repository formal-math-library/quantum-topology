/-
Top generators for every regular path of a diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.TorsionGuards

/-!
# Top generators for every regular path

A pair of families of an admissible multi-diagram which has a top generator over one marked surface
has one for every regular path, over all analytic data.

## Main result

* `FurtherProofs.FloerNaturality.HasTopClass.exists_isTopGenerator_of_isRegularPath`.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

namespace FurtherProofs.FloerNaturality

/-- A diagram with a top generator has one for every regular path. -/
theorem HasTopClass.exists_isTopGenerator_of_isRegularPath [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ}
    {D : MultiDiagram N} {m : Fin D.k} (hk : D.k = 1) (hD : D.IsAdmissible) {i j : Fin N}
    {hij : i ≠ j} (ht : HasTopClass (D.pair i j hij) m) {Δ : MultiAnalyticData D} {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) :
    ∃ θ, IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P θ := by
  obtain ⟨Z, r, hr⟩ := ht
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData (MarkedSurface.refl D.Surface) Δ) hij
  have hg := fun f => hasDomainGuard_of_isAdmissible hk m hij hD le_rfl f subset_rfl
  exact exists_isTopGenerator_common hk (isDiscSetting_of_hasDomainGuard hij
    (isClassClosed_torsionGenerators m hij) (hg _) fun _ => hg _) hR hP
    (HasTop.of_marked (D := D.pair i j hij) hk (hasDomainOrder_of_hasDomainGuard m hij (hg ∅)) r
      ⟨Δ.pairData i j hij, lowPathOf _ hR⟩ hr)

end FurtherProofs.FloerNaturality
