/-
Virtual specialness: the assembly.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Canon.Lemmas.Topology.CubeComplex.FreeQuotient
import Canon.GroupTheory.WordHyperbolic

/-!
# Virtual specialness from a cubulation

When a group acts freely and cocompactly on a CAT(0) cube complex and a subgroup of finite index
has special quotient, that subgroup is the fundamental group of a compact connected special cube
complex.  For a closed hyperbolic 3-manifold the cubulation is that of the surface subgroups and
the finite-index subgroup that of Agol's theorem, for which the word hyperbolicity of the
fundamental group is supplied here.

## Main results

* `CubeComplex.IsCATZero.exists_isSpecial_of_quotient`
* `Hyperbolic.exists_isSpecial_mulEquiv_of_cubulation`
-/

universe u v

namespace CubeComplex

/-- A subgroup of finite index of a group acting freely and cocompactly on a CAT(0) cube complex
is the fundamental group of its quotient complex, which is compact, connected and has finitely
many cubes. -/
theorem IsCATZero.exists_isSpecial_of_quotient {G : Type v} [Group G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] {K : CubeComplex X} (hK : K.IsCATZero)
    (h : K.IsCubicalAction G) [IsCancelSMul G X]
    [CompactSpace (MulAction.orbitRel.Quotient G X)] {H : Subgroup G} [H.FiniteIndex]
    {L : CubeComplex (MulAction.orbitRel.Quotient H X)} (hL : L.IsSpecial) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (L : CubeComplex Y) (y : Y),
      ConnectedSpace Y ∧ CompactSpace Y ∧ Finite (Σ n, L.cell n) ∧ L.IsSpecial ∧
        Nonempty (H ≃* FundamentalGroup Y y) := by
  have := hK.1
  have : PathConnectedSpace X := inferInstance
  have : IsCancelSMul H X :=
    ⟨fun a b x hab => Subtype.ext (IsCancelSMul.right_cancel a.1 b.1 x hab)⟩
  have := h.properlyDiscontinuousSMul
  have : CompactSpace (MulAction.orbitRel.Quotient H X) :=
    h.compactSpace_quotient_of_finiteIndex H
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨e⟩ := hK.nonempty_fundamentalGroup_mulEquiv (h.subgroup H)
    (Quotient.mk (MulAction.orbitRel H X) x)
  exact ⟨_, inferInstance, L, _, Quotient.mk_surjective.connectedSpace continuous_quot_mk,
    inferInstance, L.finite_cells_of_compactSpace, hL, ⟨e.symm⟩⟩

end CubeComplex

namespace Hyperbolic

/-- Virtual specialness of a closed hyperbolic 3-manifold, given a free cocompact action of its
fundamental group on a CAT(0) cube complex and the theorem that word-hyperbolic groups acting
properly and cocompactly on one have a subgroup of finite index with special quotient. -/
theorem exists_isSpecial_mulEquiv_of_cubulation {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : Nonempty (CompleteStructure M)) (m : M)
    (hcubulation : ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (FundamentalGroup M m) X)
      (K : CubeComplex X), K.IsCATZero ∧ K.IsCubicalAction (FundamentalGroup M m) ∧
        IsCancelSMul (FundamentalGroup M m) X ∧
        CompactSpace (MulAction.orbitRel.Quotient (FundamentalGroup M m) X))
    (hagol : Group.IsWordHyperbolic (FundamentalGroup M m) → ∀ {X : Type} [TopologicalSpace X]
      [MulAction (FundamentalGroup M m) X] {K : CubeComplex X}, K.IsCATZero →
      K.IsCubicalAction (FundamentalGroup M m) →
      ∀ [ProperlyDiscontinuousSMul (FundamentalGroup M m) X]
        [CompactSpace (MulAction.orbitRel.Quotient (FundamentalGroup M m) X)],
      ∃ H : Subgroup (FundamentalGroup M m), H.FiniteIndex ∧ IsCancelSMul H X ∧
        ∃ L : CubeComplex (MulAction.orbitRel.Quotient H X),
          K.IsQuotientComplex H L ∧ L.IsSpecial) :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (x : X),
      ConnectedSpace X ∧ Finite (Σ n, K.cell n) ∧ K.IsSpecial ∧
        ∃ H : Subgroup (FundamentalGroup M m),
          H.FiniteIndex ∧ Nonempty (H ≃* FundamentalGroup X x) := by
  obtain ⟨S⟩ := hM
  obtain ⟨X, _, _, K, hK, h, hfree, hcomp⟩ := hcubulation
  have := h.properlyDiscontinuousSMul
  obtain ⟨H, hH, -, L, -, hL⟩ := hagol (S.isWordHyperbolic_fundamentalGroup m) hK h
  obtain ⟨Y, _, L', y, hconn, -, hfin, hspecial, hiso⟩ :=
    hK.exists_isSpecial_of_quotient h hL
  exact ⟨Y, _, L', y, hconn, hfin, hspecial, H, hH, hiso⟩

end Hyperbolic
