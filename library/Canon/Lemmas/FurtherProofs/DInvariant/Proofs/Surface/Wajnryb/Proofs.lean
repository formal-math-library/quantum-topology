import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Completeness
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.Realised

/-!
# Proof of Wajnryb's presentation

The named curves are realised on the standard surface and carried to every configuration; twists
about one curve are unique, so the words naming a curve give its twist. Genus one is the
presentation of `SL(2, ℤ)` and genus two rests on the six points of the hyperelliptic quotient.
-/

open FreeGroup (of)

open Set

open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

open Wajnryb in
/-- The twists of a configuration in genus three and more present the mapping class group. -/
theorem ClosedOriented.isPresentation_configuration {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}
    (Sg : ClosedOriented S g) (hg : 3 ≤ g) {c : ℕ → Set S}
    {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N)
    {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
    (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    (FreeGroup.lift T).IsPresentation
      (braidRelators (fun i : Fin (2 * g + 1) => c i) ∪ extraRelators g) := by
  obtain ⟨D, E, hE⟩ := exists_homeoModEquiv_model Sg hg hc hN hT
  have hT' : ∀ i : Fin (2 * g + 1), T i = E (D.twist i) := fun i => by
    rw [hE i (by omega), Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  refine isPresentation_of_isComplete Sg hg hc hN hT
    (isRealised_and_relations Sg hg hc hN hT).2 ?_
    (IsComplete.of_mulEquiv (a := D.twist) ?_ E hE)
  · rw [show range T = E.toMonoidHom '' range fun i : Fin (2 * g + 1) => D.twist i from
      (congrArg range (funext hT')).trans (range_comp E.toMonoidHom _)]
    rw [← MonoidHom.map_closure]
    exact (congrArg (Subgroup.map E.toMonoidHom)
      (Canon.StandardSurface.closure_twists_stdCurve_eq_top (g := g) (by omega)
        (T := fun i : Fin (2 * g + 1) => D.twist i) fun i => D.isLeftDehnTwist i (by omega))).trans
      (Subgroup.map_top_of_surjective _ E.surjective)
  · exact (isComplete_model_iff (by omega) D.isLeftDehnTwist).2 (isComplete_outerTwist (by omega))

end FurtherProofs.DInvariant.Surface
