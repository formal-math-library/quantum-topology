import Canon.AlgebraicTopology.StableHomotopy.TrivialAction.HomotopyFixedPointFunctor

/-!
# Homotopy fixed points of Ω-spectra

For a naive `G`-spectrum `X` whose suspension homomorphisms are bijective, such as an Ω-spectrum,
no replacement is needed: `X^{hG}` is `X^{h'G}` in `ho S`, by the map induced by `X → LX`
(Freed–Hopkins §6.2.1).

## Main results

* `FoundationalLemmas.FixedPointValues.isIso_map_fixedPointsMap_unit`
* `FoundationalLemmas.FixedPointValues.nonempty_iso_preHomotopyFixedPoints`
-/

universe u

open CategoryTheory SequentialSpectrum
open FoundationalLemmas.FixedPoints FoundationalLemmas.OmegaReplacement

namespace FoundationalLemmas.FixedPointValues

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] (hG : Topology.IsEuclideanNeighborhoodRetract G) {X : GSpectrum.{u} G}
  (hX : ∀ (k m : ℕ) [Nonempty (Fin m)], Function.Bijective (X.suspensionHom k m))

include hG hX

/-- The map `X^{h'G} → (LX)^{h'G}` is invertible in `ho S` when the suspension homomorphisms of
`X` are bijective. -/
theorem isIso_map_fixedPointsMap_unit :
    IsIso (toHomotopyCategory.map (fixedPointsMap (toEquivariantReplacement X))) :=
  MorphismProperty.Q_inverts weakEquivalences _
    (weakEquivalences_fixedPointsMap hG hX
      (fun k m _ => bijective_suspensionHom_equivariantReplacement X k m)
      _ (borelWeakEquivalences_toEquivariantReplacement X))

/-- The homotopy fixed points of a spectrum with bijective suspension homomorphisms are its
pre-homotopy fixed points. -/
theorem nonempty_iso_preHomotopyFixedPoints :
    Nonempty (toHomotopyCategory.obj X.preHomotopyFixedPoints ≅
      (Action.homotopyFixedPointFunctor G hG).obj
        ((GSpectrum.toBorelHomotopyCategory G).obj X)) :=
  ⟨@asIso _ _ _ _ _ (isIso_map_fixedPointsMap_unit hG hX)⟩

end FoundationalLemmas.FixedPointValues
