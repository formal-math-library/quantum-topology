/-
The middles of a family of bands as one cut, and its tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.BandTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Tree

/-!
# The tree of tori of a family of bands

The middles of a family of bands of tori are one collared surface.  If the fundamental group of the
manifold has no torsion, then it acts on the tree of this surface as on a tree of tori.

## Main definitions

* `UniversalPairing.bandCut`: the middles of the bands as one cut.

## Main results

* `UniversalPairing.exists_finite_surface`: the lifted components of a surface form finitely many
  orbits.
* `UniversalPairing.isTorusTree_bandCut`: the tree of tori.
-/

open Function MulAction NormalSurfaces.TorusUniqueness Set Topology
open LowDimensionalTopology.Chambers
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace UniversalPairing

/-- The lifted components of a surface form finitely many orbits. -/
theorem exists_finite_surface {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (C : TwoSidedCut M) (x₀ : M) :
    ∃ s : Finset (Piece x₀ C.surface), ∀ e, ∃ g : FundamentalGroup M x₀, g • e ∈ s := by
  have := C.locallyPathConnectedSpace_surface
  have := isCompact_iff_compactSpace.1 C.isCompact
  have : Finite (ConnectedComponents C.surface) := finite_of_compact_of_discrete
  let f : ConnectedComponents C.surface → Piece x₀ C.surface := fun k =>
    Piece.of (Quotient.out k).2 (qmk (PathConnectedSpace.somePath x₀ (Quotient.out k : C.surface)))
  refine ⟨(toFinite (range f)).toFinset, fun e => ?_⟩
  obtain ⟨y, hy, q, rfl⟩ := e.exists_of
  let k : ConnectedComponents C.surface := ConnectedComponents.mk ⟨y, hy⟩
  have hk : (Quotient.out k : C.surface) ∈ pathComponent (⟨y, hy⟩ : C.surface) := by
    rw [pathComponent_eq_connectedComponent, ← ConnectedComponents.coe_eq_coe']
    exact Quotient.out_eq k
  obtain ⟨η⟩ := hk
  obtain ⟨g, hg⟩ := exists_smul_of_joinedIn
    ⟨η.map continuous_subtype_val, fun t => (η t).2⟩ hy (Quotient.out k).2 q
    (qmk (PathConnectedSpace.somePath x₀ (Quotient.out k : C.surface)))
  exact ⟨g, by simpa using ⟨k, hg.symm⟩⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] (F : TopBandFamily M)

/-- **The middles of the bands** of a family as one cut. -/
def bandCut : TwoSidedCut M where
  surface := F.middle
  collar := F.exists_collar.choose
  isCompact := F.isCompact_middle
  isOpenEmbedding := F.exists_collar.choose_spec.1
  collar_zero := F.exists_collar.choose_spec.2.1

theorem cutSet_bandCut : cutSet (bandCut F).collar = F.cut :=
  F.exists_collar.choose_spec.2.2.1

theorem ends_bandCut : (bandCut F).collar '' {p | p.2 = 1 ∨ p.2 = -1} = F.ends :=
  F.exists_collar.choose_spec.2.2.2.1

theorem piece_bandCut (x : M) : piece (bandCut F) x = F.piece x := by
  rw [piece, cutSet_bandCut]
  rfl

/-- **The tree of tori of a family of bands.** -/
theorem isTorusTree_bandCut [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) {x₀ : M}
    (htf : ∀ g : FundamentalGroup M x₀, IsOfFinOrder g → g = 1) :
    IsTorusTree (FundamentalGroup M x₀) ((bandCut F).graph x₀) := by
  classical
  set C := bandCut F
  have key : ∀ e : Piece x₀ C.surface, Nonempty (↥(stabilizer (FundamentalGroup M x₀) (C.minus e) ⊓
      stabilizer (FundamentalGroup M x₀) (C.plus e)) ≃* Multiplicative (ℤ × ℤ)) := fun e => by
    obtain ⟨f⟩ := nonempty_stabilizer_mulEquiv (B := C.surface) F.isPi1Injective_middle
      (nonempty_mulEquiv_middle F) e
    refine ⟨(MulEquiv.subgroupCongr (Subgroup.ext fun g => ?_)).trans f⟩
    rw [Subgroup.mem_inf, mem_stabilizer_iff, mem_stabilizer_iff, mem_stabilizer_iff,
      ← C.minus_smul, ← C.plus_smul]
    exact ⟨fun hg => C.ends_injective hloc hg.1 hg.2, fun hg => by simp [hg]⟩
  obtain ⟨s, hs⟩ := exists_finite_surface C x₀
  exact
    { isTree := C.isTree_graph hloc
      smul_adj := fun g _ _ h => C.preservesAdj g h
      smul_ne := fun g a b hab h1 h2 => C.noInversion hloc g hab h1 h2
      finite_edges := by
        refine ⟨s.image (fun e => (C.minus e, C.plus e)) ∪ s.image fun e => (C.plus e, C.minus e),
          fun a b hab => ?_⟩
        rcases (C.graph_adj_iff hloc).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
          obtain ⟨g, hg⟩ := hs e <;>
          refine ⟨g, Finset.mem_union.2 ?_⟩
        · exact .inl (Finset.mem_image.2 ⟨_, hg, by rw [C.minus_smul, C.plus_smul]⟩)
        · exact .inr (Finset.mem_image.2 ⟨_, hg, by rw [C.minus_smul, C.plus_smul]⟩)
      edge := fun {a b} hab => by
        rcases (C.graph_adj_iff hloc).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · exact key e
        · exact inf_comm (stabilizer (FundamentalGroup M x₀) (C.minus e)) _ ▸ key e
      torsionFree := htf }

end UniversalPairing
