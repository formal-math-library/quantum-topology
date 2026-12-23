/-
Structures at which naturality maps exist and are unique up to homotopy.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.StatementNotions.ChainNaturality

/-!
# Systems of naturality maps

At a structure for which any two vertices are joined by a naturality map, unique up to homotopy,
every naturality map is a chain map with a homotopy inverse, any naturality map back.

## Main definitions

* `FurtherProofs.FloerNaturality.HasNaturalityMaps`: existence and uniqueness.

## Main results

* `FurtherProofs.FloerNaturality.HasNaturalityMaps.isHomotopyInverse`: homotopy inverses.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis StatementNotions

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- Any two vertices are joined by a naturality map, unique up to homotopy. -/
structure HasNaturalityMaps (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) :
    Prop where
  /-- Any two vertices are joined by a naturality map. -/
  exists_map : ∀ n m : FloerVertex X f s, ∃ Φ, IsNaturalityMap n m Φ
  /-- Naturality maps between two vertices are homotopic. -/
  areHomotopic : ∀ (n m : FloerVertex X f s) Φ Ψ, IsNaturalityMap n m Φ → IsNaturalityMap n m Ψ →
    n.AreHomotopic m Φ Ψ

namespace HasNaturalityMaps

variable (S : HasNaturalityMaps f s) {n m : FloerVertex X f s} {Φ : n.Chains →ₗ[ZMod 2] m.Chains}
include S

/-- A naturality map is a chain map. -/
theorem isEquivariantChainMap (h : IsNaturalityMap n m Φ) :
    IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential Φ :=
  (S.areHomotopic n m Φ Φ h h).1

/-- A naturality map has a homotopy inverse, any naturality map back. -/
theorem isHomotopyInverse {Ψ : m.Chains →ₗ[ZMod 2] n.Chains} (h : IsNaturalityMap n m Φ)
    (h' : IsNaturalityMap m n Ψ) : n.IsHomotopyInverse m Φ Ψ :=
  ⟨S.isEquivariantChainMap h, S.isEquivariantChainMap h',
    S.areHomotopic n n _ _ (h.trans h') (.refl n), S.areHomotopic m m _ _ (h'.trans h) (.refl m)⟩

end HasNaturalityMaps

end FurtherProofs.FloerNaturality
