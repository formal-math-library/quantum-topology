/-
Bend morphisms exist.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendChains
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NestedPlaces

/-!
# Bend morphisms exist

Every vertex that is standard on a disc has a bend morphism over the smaller discs.

## Main results

* `FurtherProofs.FloerNaturality.CircleVertex.IsGood.exists_isBendHom`: the morphism.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {L N : NeckPlace E} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
  {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)}
  (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀') (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')

include hQ hR H in
/-- **Bend morphisms exist** for the vertices that are standard on a larger disc. -/
theorem CircleVertex.IsGood.exists_isBendHom (hL : IsShrunkCoordinate N.coord L.coord (1 / 8))
    {u : CircleVertex m f S Q a₀ b₀} (hu' : u.IsGood L) (hu : u.IsGood N)
    (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') :
    ∃ g, IsBendHom hB hQ' hR' hu v g := by
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (L := L) (N := N) (r := 1 / 4) (l := 1 / 2)
    (by norm_num; exact hL) (by norm_num) (by norm_num)
  obtain ⟨p, hp, h⟩ := hu'.exists_isChainNear hQ hR H hN hB hQ' hM hu
  obtain ⟨g, hg⟩ := h.exists_isBendNear hQ' hR' v
  exact ⟨g, (hp.isBendOver_iff hu.isKeptBy u.path.2.2.1).2 hg⟩

end FurtherProofs.FloerNaturality
