/-
Collared compact sets of the proofs and bicollars of the library.
-/
import Canon.Lemmas.Links2.Proofs.ThreeManifold.TwoSided
import Canon.Lemmas.Port.Topology.SurfaceTree.Sides
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Collared compact sets of the proofs and the official bicollars

`Port.TwoSidedCut M` and its copy `Canon.TwoSidedCut M` hold a compact subset of `M` with a collar
on both sides. These are the compact subsets of `M` with an official bicollar of their inclusion.

## Main statements

* `Published2.Links.ThreeManifold.portTwoSidedCutEquiv`,
  `Published2.Links.ThreeManifold.twoSidedCutEquiv`: the equivalences.
* `Published2.Links.ThreeManifold.exists_portTwoSidedCut_iff`: the sets that occur are the compact
  two-sided ones.
-/

open Set Topology

namespace Published2.Links.ThreeManifold

variable (M : Type*) [TopologicalSpace M]

/-- The inclusion of a subset. -/
def inclusionMap {M : Type*} [TopologicalSpace M] (S : Set M) : C(S, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The collared compact sets of the proofs are the compact subsets together with an official
bicollar of their inclusion; the set and the collar stay the same. -/
def portTwoSidedCutEquiv : Port.TwoSidedCut M ≃
    Σ S : {S : Set M // IsCompact S}, (inclusionMap S.1).Bicollar where
  toFun C := ⟨⟨C.surface, C.isCompact⟩,
    ⟨⟨C.collar, C.isOpenEmbedding.continuous⟩, C.isOpenEmbedding, C.collar_zero⟩⟩
  invFun B := ⟨B.1.1, B.2.toFun, B.1.2, B.2.isOpenEmbedding, B.2.zero⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same for the other copy of the notion of the proofs. -/
def twoSidedCutEquiv : Canon.TwoSidedCut M ≃
    Σ S : {S : Set M // IsCompact S}, (inclusionMap S.1).Bicollar where
  toFun C := ⟨⟨C.surface, C.isCompact⟩,
    ⟨⟨C.collar, C.isOpenEmbedding.continuous⟩, C.isOpenEmbedding, C.collar_zero⟩⟩
  invFun B := ⟨B.1.1, B.2.toFun, B.1.2, B.2.isOpenEmbedding, B.2.zero⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {M}

/-- The compact sets with a collar in the sense of the proofs are the compact subsets that are
two-sided in the official sense. -/
theorem exists_portTwoSidedCut_iff [T2Space M] {S : Set M} :
    (∃ C : Port.TwoSidedCut M, C.surface = S) ↔ IsCompact S ∧ Manifold3.IsTwoSided S := by
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hφ : φ 0 = ⟨0, by simp⟩ := Subtype.ext (by
    simp [φ, orderIsoIooNegOneOne, Set.codRestrict])
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨C.isCompact, ?_⟩
    convert Manifold3.isTwoSided_range_of_isOpenEmbedding_real C.isOpenEmbedding
    simp [C.collar_zero]
  · rintro ⟨hK, h⟩
    have := isCompact_iff_compactSpace.1 hK
    obtain ⟨c, hc, hc0⟩ := isTwoSided_iff_of_paracompactSpace.2 h
    exact ⟨⟨S, fun p => c (p.1, φ p.2), hK,
      hc.comp ((Homeomorph.refl S).prodCongr φ).isOpenEmbedding, fun s => by rw [hφ, hc0]⟩, rfl⟩

end Published2.Links.ThreeManifold
