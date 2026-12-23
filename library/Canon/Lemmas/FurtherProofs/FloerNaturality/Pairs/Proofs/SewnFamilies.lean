/-
Circles of several handlebodies on a surface that is sewn to a torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnSettings
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Grid.TorusDiagram

/-!
# Several handlebodies on a sewn surface

Guarded families of circles of several handlebodies off a disc stay guarded families with one more
circle each on a torus in the place of the disc.

## Main result

* `FurtherProofs.FloerNaturality.IsGuardedFamily.addCircle`: guarded families.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy FurtherProofs.NeckTriangles

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Guarded families of several handlebodies** off the disc, with one more circle each on the
torus. -/
theorem IsGuardedFamily.addCircle {E : PointedDiagram} (N : NeckPlace E)
    {c : BoundaryCoordinates E.Surface 1} {l : ℝ} (hc : IsShrunkCoordinate c N.coord l)
    {m : Fin E.k} {ι : Type*} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    {χ' : C(ModelSurface c, AddCircle (1 : ℝ)) →+ ℝ} {β : ι → CircleFamily E}
    {β' : ι → CircleFamily (N.model hc)} {o : ι} {n : ℕ} {a : Fin n → CircleFamily E}
    {σ : Fin n → ι} (h : IsGuardedFamily χ m β o a σ) (ha : ∀ i, N.Misses (a i))
    (hχ : IsPairingOver c χ χ') {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    (hδ' : AreTorusGuarded δ)
    (hβ : ∀ i, IsDiagramFamily E (a i) → AreEquivalentFamilies (E.w m) (β (σ i)) (a i) →
      AreEquivalentFamilies ((N.model hc).w m) (β' (σ i)) (N.addCircle hc (a i) (δ i))) :
    IsGuardedFamily (E := N.model hc) χ' m β' o (fun i => N.addCircle hc (a i) (δ i)) σ where
  areFamilies := h.areFamilies.addCircle N hc ha hδ
  joined i := hβ i (h.areFamilies.isDiagramFamily i) (h.joined i)
  isGuarded := h.isGuarded.addCircle N hc ha hχ hδ' (fun i => (Grid.isSmoothEmbedding_of_velocity'
    (hδ.injective i) (hδ.contMDiff i) (hδ.velocity_ne_zero i)).isEmbedding.continuous) hδ.notMem

end FurtherProofs.FloerNaturality
