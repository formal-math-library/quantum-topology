/-
Largeness: the assembly.
-/
import Canon.GroupTheory.LargeGroup
import Canon.GroupTheory.VirtualRetract
import Canon.Lemmas.GroupTheory.WordHyperbolicCriteria
import Canon.Lemmas.Hyperbolic.VirtualProperties.Assembly.VirtuallyFibred
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.Subcover
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.FreeSubgroup
import Canon.Topology.SpecialCubeComplex

/-!
# Largeness from virtual specialness

Let a subgroup of finite index of the group of a closed hyperbolic 3-manifold be the group `G` of a
compact special cube complex.  Then `G` is word-hyperbolic and contains a quasiconvex free
subgroup of rank two.  When the quasiconvex subgroups of `G` are virtual retracts, a subgroup of
finite index of `G`, and so of the manifold's group, maps onto the free group of rank two.

## Main results

* `Hyperbolic.isLarge_fundamentalGroup_of_isSpecial`
-/

namespace Hyperbolic

/-- The fundamental group of a closed hyperbolic 3-manifold is large, given that it virtually is
the group of a compact special cube complex and that, in word-hyperbolic groups of such complexes,
quasiconvex subgroups are virtual retracts. -/
theorem isLarge_fundamentalGroup_of_isSpecial {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : Nonempty (CompleteStructure M)) (m : M)
    (hspecial : ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (x : X),
      ConnectedSpace X ∧ Finite (Σ n, K.cell n) ∧ K.IsSpecial ∧
        ∃ H : Subgroup (FundamentalGroup M m),
          H.FiniteIndex ∧ Nonempty (H ≃* FundamentalGroup X x))
    (hretract : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
      {K : CubeComplex X}, K.IsSpecial → ∀ x : X, Group.IsWordHyperbolic (FundamentalGroup X x) →
        ∀ T : Set (FundamentalGroup X x), T.Finite → Subgroup.closure T = ⊤ →
          ∀ L : Subgroup (FundamentalGroup X x), L.IsQuasiconvex T → L.IsVirtualRetract) :
    Group.IsLarge (FundamentalGroup M m) := by
  obtain ⟨S⟩ := hM
  obtain ⟨X, _, K, x, hXc, hXfin, hK, H, hH, ⟨eX⟩⟩ := hspecial
  have := K.compactSpace_of_finite_cells
  obtain ⟨M', _, -, S', x', -, hM', -, -, -, -, -, -, ⟨e'⟩⟩ := S.exists_covering_of_finiteIndex m H
  have hyp : Group.IsWordHyperbolic (FundamentalGroup X x) :=
    (S'.isWordHyperbolic_fundamentalGroup x').of_mulEquiv (e'.symm.trans eX)
  obtain ⟨T, hT, hgen, -⟩ := id hyp
  obtain ⟨e⟩ := S'.nonempty_mulEquiv_fundamentalGroup x'
  obtain ⟨L, ⟨i⟩, hL⟩ := S'.exists_free_quasiconvex_subgroup (eX.symm.trans (e'.trans e))
  obtain ⟨P, hLP, r, hP, hr⟩ := hretract hK x hyp T hT hgen L (hL T hT hgen)
  let Q : Subgroup H := P.comap eX.toMonoidHom
  let f : Q →* FreeGroup (Fin 2) := i.symm.toMonoidHom.comp
    (r.comp (eX.toMonoidHom.subgroupComap P))
  have hQ : Q.index ≠ 0 := by
    rw [Subgroup.index_comap_of_surjective P eX.surjective]
    exact hP.index_ne_zero
  refine ⟨Q.map H.subtype, f.comp (Q.equivMapOfInjective H.subtype H.subtype_injective).symm,
    Subgroup.finiteIndex_iff.2 (by
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hQ hH.index_ne_zero), fun y => ?_⟩
  have hy : eX.symm (i y).1 ∈ Q := by simpa [Q] using hLP (i y).2
  refine ⟨Q.equivMapOfInjective H.subtype H.subtype_injective ⟨eX.symm (i y).1, hy⟩, ?_⟩
  simp only [MonoidHom.comp_apply, MonoidHom.coe_coe, MulEquiv.symm_apply_apply, f]
  have h : eX.toMonoidHom.subgroupComap P ⟨eX.symm (i y).1, hy⟩ = Subgroup.inclusion hLP (i y) :=
    Subtype.ext (eX.apply_symm_apply _)
  show i.symm (r (eX.toMonoidHom.subgroupComap P _)) = y
  rw [h, hr]
  simp

end Hyperbolic
