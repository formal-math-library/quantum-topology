/-
Surgeries along the subfamilies of disjoint claspers, in closed 3-manifolds and in cobordisms.
-/
import Canon.Clasper.YFiltration
import Canon.FiniteTypeFoundations.FiniteType.YSurgery

/-!
# Families of claspers in closed 3-manifolds and in cobordisms

The generators of the clasper filtration are the alternating sums of the surgeries along the
subfamilies of disjoint claspers.  The surgeries of a closed 3-manifold along such subfamilies, and
those of a cobordism, are described here in the same way.

## Main definitions

* `FurtherTheorems.FiniteTypeHomologySphere.IsScheme N k W`: the closed manifolds `W s` are the
  surgeries of `N` along the subfamilies of disjoint claspers with `k` nodes.
* `FurtherTheorems.FiniteTypeHomologySphere.IsCube k C`: the classes `C s` are those of the surgeries of
  a cobordism along the subfamilies of disjoint claspers with `k` nodes.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.exists_isScheme`: brackets come from schemes.
-/

open FiniteTypeFoundations
open scoped Manifold ContDiff

namespace FurtherTheorems.FiniteTypeHomologySphere

/-- The closed oriented 3-manifolds `W s` are the results of surgery on `N` along the subfamilies
`s` of a family of disjoint connected allowable graph claspers with `k` nodes in total. -/
def IsScheme (N : BordismB.ClosedOrientedManifold 3) (k : ℕ) {m : ℕ}
    (W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3) : Prop :=
  ∃ (S : Fin m → Clasper.GraphClasper N.orientation (∅ : Set N.carrier)) (U : Fin m → Set N.carrier)
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → N.carrier),
    (∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).IsSurgeryTube (U i) (κ i)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∑ i, (S i).numNodes = k ∧
    ∀ s : Finset (Fin m), Clasper.IsTubeSurgery N.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation

/-- The classes `C s` are those of the results of surgery on a cobordism along the subfamilies `s`
of a family of disjoint connected allowable graph claspers with `k` nodes in total. -/
def IsCube {g f : ℕ} (k : ℕ) {m : ℕ} (C : Finset (Fin m) → CobordismClass g f) : Prop :=
  ∃ (M : Cobordism g f) (P : M.InteriorPiece)
    (H : Fin m → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (U : Fin m → Set P.space.carrier)
    (κ : ∀ i, Fin (H i).numEdges × Bool → ℝ × ℂ → P.space.carrier)
    (R : Finset (Fin m) → Cobordism g f),
    (∀ i, IsConnected (H i).carrier ∧ (H i).IsAllowable ∧ (H i).IsSurgeryTube (U i) (κ i)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∑ i, (H i).numNodes = k ∧
    ∀ s : Finset (Fin m), Quot.mk _ (R s) = C s ∧
      M.IsSurgeryAlong P (fun x : (Σ i : s, Fin (H i).numEdges × Bool) => κ x.1 x.2) (R s)

/-- A generator of the clasper filtration is the alternating sum of the manifolds of a scheme. -/
theorem exists_isScheme {M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
    {x : FreeAbelianGroup (Clasper.YClass M)} (hx : Clasper.IsSchemeBracket M k x) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (m : ℕ)
      (W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ s, Clasper.YEquivalent 1 M (W s)), Clasper.YEquivalent 1 M N ∧ IsScheme N k W ∧
      x = ∑ s : Finset (Fin m),
        (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (Clasper.YClass.mk M (W s) (hW s)) := by
  obtain ⟨N, m, S, U, κ, W, hW, hN, hS, hU, hk, hs, rfl⟩ := hx
  exact ⟨N, m, W, hW, hN, ⟨S, U, κ, hS, hU, hk, hs⟩, rfl⟩

end FurtherTheorems.FiniteTypeHomologySphere
