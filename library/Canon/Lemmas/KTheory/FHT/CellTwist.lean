/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CharacterTwist
import Canon.Lemmas.KTheory.FHT.CellValues
import Canon.Lemmas.KTheory.FHT.TorusKernel

/-!
# Characters and the classes of parts

Multiplication by a character of the group commutes with pull-backs, extensions by zero,
boundaries of cuts, the shifts of degree between coordinate subspaces and the maps of fields of
projections.  On the one-point compactification of a cell it is the exterior product with the
class of the character.  So the classes of all weights of a cell come from one.

## Main definitions

* `KTheory.CompactOperatorBundle.twistPart`: a class of a part times a character.

## Main results

* `KTheory.CompactOperatorBundle.shiftDown_twistPart`: the shift of degree commutes with it.
* `KTheory.CompactOperatorBundle.cellK_twistPart`: its value on the compactification.
-/

open Topology Set Function
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

section Parts

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {ν : G →* ℂ} (hν : Continuous ν)

/-- **A class of a part times a character.** -/
def twistPart (τ : CompactOperatorBundle G X H P) (S : SubMulAction G X) (j : ℕ) :
    τ.PartK S j →+ τ.PartK S j :=
  AlgAction.twistK0 hν

variable {f : X' → X} {F : P' → P} {S : SubMulAction G X} {S' : SubMulAction G X'}

/-- Pull-back commutes with multiplication by a character. -/
theorem IsBundleMap.pullK_twistPart (hb : IsBundleMap τ' τ f F) (h : MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) (j : ℕ) (x : τ.PartK S j) :
    hb.pullK h hp j (twistPart hν τ S j x) = twistPart hν τ' S' j (hb.pullK h hp j x) :=
  AlgAction.k0Map_twistK0 hν _ _ x

/-- Extension by zero commutes with multiplication by a character. -/
theorem IsBundleMap.pushK_twistPart [T2Space X] (hb : IsBundleMap τ' τ f F) (h : MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f S' S)) (j : ℕ) (x : τ'.PartK S' j) :
    hb.pushK h ho j (twistPart hν τ' S' j x) = twistPart hν τ S j (hb.pushK h ho j x) :=
  AlgAction.k0Map_twistK0 hν _ _ x

/-- The boundary of a cut commutes with multiplication by a character. -/
theorem IsCut.boundary_twistPart [T2Space X] {O U C : SubMulAction G X} [LocallyCompactSpace U]
    (hc : IsCut O U C) (j : ℕ) (x : τ.PartK C (j + 1)) :
    hc.boundary j (twistPart hν τ C (j + 1) x) = twistPart hν τ O j (hc.boundary j x) := by
  delta IsCut.boundary
  exact (hc.isExtension τ).suspendedBoundary_twistK0 hν j x

variable {Q : Type*} [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G X ℂ Q}
  {E : P → H →L[ℂ] H}

/-- The map of a field of projections commutes with multiplication by a character. -/
theorem IsInvariantProjection.lineK_twistPart (hE : τ.IsInvariantProjection E) (j : ℕ)
    (x : σ.PartK S j) :
    hE.lineK σ S j (twistPart hν σ S j x) = twistPart hν τ S j (hE.lineK σ S j x) := by
  delta IsInvariantProjection.lineK
  exact AlgAction.k0Map_twistK0 hν _ _ x

end Parts

section Boxes

variable {G ι H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [Finite ι] [DecidableEq ι]
  (σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q)
  {ν : G →* ℂ} (hν : Continuous ν)

omit [DecidableEq ι] in
/-- Extension between boxes commutes with multiplication by a character. -/
theorem boxPush_twistPart {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (ho : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U) (j : ℕ) (x : σ.PartK (coordBox s) j) :
    σ.boxPush h ho j (twistPart hν σ (coordBox s) j x) =
      twistPart hν σ (coordBox s') j (σ.boxPush h ho j x) :=
  IsBundleMap.pushK_twistPart hν _ _ _ j x

/-- The shift from a point of a line commutes with multiplication by a character. -/
theorem upperBoundary_twistPart {s : ι → Set ℝ} {k : ι} (hs : ∀ i, i ≠ k → IsCellCoord (s i))
    (a : ℝ) (j : ℕ) (x : σ.PartK (coordBox (update s k {a})) (j + 1)) :
    σ.upperBoundary hs a j (twistPart hν σ _ (j + 1) x) =
      twistPart hν σ _ j (σ.upperBoundary hs a j x) := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  simp only [upperBoundary, AddMonoidHom.comp_apply]
  rw [IsCut.boundary_twistPart, boxPush_twistPart]

/-- **The shift of degree commutes with multiplication by a character.** -/
theorem shiftDown_twistPart {Z : Finset ι} {i : ι} (h : i ∉ Z) (j : ℕ)
    (x : σ.PartK (coordBox (axisBox (insert i Z) univ)) (j + 1)) :
    shiftDown h j (twistPart hν σ _ (j + 1) x) = twistPart hν σ _ j (shiftDown h j x) := by
  simp only [shiftDown, boxCast, AddMonoidHom.comp_apply]
  rw [boxPush_twistPart, upperBoundary_twistPart, boxPush_twistPart]

end Boxes

section Cell

variable (G : Type*) {Y Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G (WithTrivialAction G Y) ℂ Q)
  (S : SubMulAction G (WithTrivialAction G Y)) (hS : ∀ y, y ∈ S) (j : ℕ)
  {ν : G →* ℂ} (hν : Continuous ν)

/-- **On the compactification multiplication by a character is the exterior product with its
class.** -/
theorem cellK_twistPart (x : σ.PartK S j) :
    cellK G σ S hS j (twistPart hν σ S j x) =
      exteriorMul (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) (1 : G →* (ℂ →ₐ[ℂ] ℂ))
        (fun _ => continuous_id) (cellK G σ S hS j x) (charClass ν hν) := by
  rw [exteriorMul_charClass]
  exact map_twistClass hν _ _ _

end Cell

end KTheory.CompactOperatorBundle

end
