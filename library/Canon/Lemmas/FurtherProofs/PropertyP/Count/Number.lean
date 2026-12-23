/-
The number of solutions on a twisted space with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreePart
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge

/-!
# The number of solutions

The number of solutions on a twisted space with insertions at given places is computed with a
perturbation and insertions in general position.

## Main definitions

* `FurtherProofs.PropertyP.Insertions.IsAt l C`: insertions at the places in the list `l`.
* `FurtherProofs.PropertyP.IsTrivialFarOut X A`: connections which are trivial on the covering far
  out.
* `FurtherProofs.PropertyP.IsCountData X l P C A₀`: data from which the number is computed.
* `FurtherProofs.PropertyP.number`: the number.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Places

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {Y : Piece G q} (l : List (Place Y)) {κ : Type}

/-- The insertions are at the places in the list `l`: their domains are disjoint neighbourhoods of
the surfaces, the surfaces given by their functions are near to these, and outside the domains the
paths run in disjoint sets. -/
structure Insertions.IsAt (C : Insertions Y.frame G (Fin l.length) κ ℂ) : Prop where
  smul_mem_region (i : Fin l.length) (g : G) {x : Y} : x ∈ C.region i → g • x ∈ C.region i
  smul_mem_domain (i : Fin l.length) (g : G) {x : Y} : x ∈ C.domain i → g • x ∈ C.domain i
  domain_subset (i : Fin l.length) : C.domain i ⊆ (l.get i).region
  zeros_subset (i : Fin l.length) : (l.get i).zeros ⊆ C.domain i
  apply_smul (i : Fin l.length) (g : G) {x : Y} : x ∈ C.domain i →
    C.place i (g • x) = C.place i x
  isCompact (i : Fin l.length) : IsCompact {z : ℝ × Y | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain i ∧
    (1 - z.1) • (l.get i).toFun z.2 + z.1 • C.place i z.2 = 0}
  disjoint_domain {i j : Fin l.length} : i ≠ j → Disjoint (C.domain i) (C.domain j)
  disjoint_region {i j : Fin l.length} : i ≠ j →
    Disjoint (C.region i \ C.domain i) (C.region j \ C.domain j)

end Places

variable (X : TwistedSpace) (l : List (Place X.toPiece))

/-- The connection is bounded, and far out on the torus ends it is a transform of the trivial
connection of the covering. -/
structure IsTrivialFarOut (A : Fin 4 → X → ℍ[ℝ]) : Prop where
  isConnection : IsConnection (𝓡 4) pairTwist A
  exists_norm_le : ∃ K, ∀ i x, ‖A i x‖ ≤ K
  exists_gaugeTransform : ∃ (u : X → ℍ[ℝ]) (R : ℝ), ∀ x, R < X.time x →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      (∀ g : Fin 2 → ℤˣ, u (g • x) * pairTwist g = pairTwist g * u x) ∧
        ∀ i, gaugeTransform X.frame u A i x = 0

variable {κ : Type} [Fintype κ]

/-- The number of solutions with insertions at the places `l` may be computed with the perturbation
`P` and the insertions `C`, near the connection `A₀`. -/
structure IsCountData (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
    (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ) (A₀ : Fin 4 → X → ℍ[ℝ]) : Prop where
  hasCompactDomain : P.HasCompactDomain
  exists_isSlicedBy : ∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r), P.IsSlicedBy S
  isAdmissible : C.IsAdmissible P
  isAt : C.IsAt l
  exists_isFreePart : ∃ W, IsFreePart X P W ∧ ∀ i, C.domain i ⊆ W
  isInGeneralPosition : IsInGeneralPosition X.isLocalFrameOn P C
  isTrivialFarOut : IsTrivialFarOut X A₀
  exists_index_eq : ∃ D, IsLinearization X.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * l.length

/-- The number `N` is computed from some data. -/
def IsCount (N : ℤ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
    (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ) (A₀ : Fin 4 → X → ℍ[ℝ]),
    IsCountData X l P C A₀ ∧ insertionCount P C A₀ X.isTwist X.isComplexField = N

open scoped Classical in
/-- **The number of solutions** with insertions at the places in a list. -/
def number : Counting := fun X l => if h : ∃ N, IsCount X l N then h.choose else 0

end FurtherProofs.PropertyP
