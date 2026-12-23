/-
Admissible families of circles on a surface that is sewn to a torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.DiscExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.AdmissibleFamilies

/-!
# Admissible families on a sewn surface

Isotopies carry admissible families of circles of several handlebodies off a closed disc.  With one
more circle each on a torus in the place of the disc they stay admissible.

## Main results

* `FurtherProofs.FloerNaturality.exists_isAdmissibleFamily_closedDisc`: families off a disc.
* `FurtherProofs.FloerNaturality.IsAdmissibleFamily.addCircle`: families on the sewn surface.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy FurtherProofs.NeckTriangles

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1)
include hk

/-- **Admissible families off a closed disc** of three handlebodies. -/
theorem exists_isAdmissibleFamily_closedDisc {β : Fin 3 → CircleFamily E}
    (hβ : ∀ i, MOV.IsSystem {E.w m} (β i)) (L : NeckPlace E) :
    ∃ a, IsAdmissibleFamily m β a ![0, 1, 2] ∧ ∀ i j t, a i j t ∉ L.closedDisc := by
  obtain ⟨a, h⟩ := exists_isAdmissibleFamily hk hβ
  obtain ⟨X, -, h, hoff⟩ := ((isAdmissibleFamily_iff hk 0).1 h).exists_closedDisc
    (fun i => (isDiagramFamily_iff_isSystem hk).2 (range_w_eq_singleton hk E.w m ▸ hβ i)) L
  exact ⟨_, (isAdmissibleFamily_iff hk 0).2 h, hoff⟩

/-- **Admissible families of several handlebodies** off the disc, with one more circle each on the
torus. -/
theorem IsAdmissibleFamily.addCircle (N : NeckPlace E) {c : BoundaryCoordinates E.Surface 1} {l : ℝ}
    (hc : IsShrunkCoordinate c N.coord l) {ι : Type*} {β : ι → CircleFamily E}
    {β' : ι → CircleFamily (N.model hc)} {n : ℕ} {a : Fin n → CircleFamily E} {σ : Fin n → ι}
    (h : IsAdmissibleFamily m β a σ) (ha : ∀ i, N.Misses (a i)) {δ : Fin n → Circle → AngleTorus}
    (hδ : IsTorusSystem δ) (hδ' : AreTorusGuarded δ)
    (hβ : ∀ i, IsDiagramFamily E (a i) → AreEquivalentFamilies (E.w m) (β (σ i)) (a i) →
      AreEquivalentFamilies ((N.model hc).w m) (β' (σ i)) (N.addCircle hc (a i) (δ i))) :
    IsAdmissibleFamily (E := N.model hc) m β' (fun i => N.addCircle hc (a i) (δ i)) σ := by
  have o := σ ⟨0, by have := h.choose.two_le; omega⟩
  exact (isAdmissibleFamily_iff (E := N.model hc) hk o).2 (((isAdmissibleFamily_iff hk o).1
    h).addCircle N hc ha ⟨fun _ => rfl, fun _ => rfl⟩ hδ hδ' hβ)

end FurtherProofs.FloerNaturality
