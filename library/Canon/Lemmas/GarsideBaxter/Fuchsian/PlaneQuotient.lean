/-
A free action on the upper half-plane of a group with a non-zero second homology class has a
compact set meeting all orbits.
-/
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.GroupHomology.SingularTwo
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Free actions on the plane and second homology

Let a group act freely and properly discontinuously on the upper half-plane.  The orbit space is a
connected surface whose fundamental group is the group.  If it is not compact its second homology
vanishes, so by Hopf's theorem no two-cycle of the group takes a non-zero value on a product of two
homomorphisms to the integers.

## Main results

* `GarsideBaxter.Fuchsian.exists_isCompact_forall_exists_smul_mem`
-/

open scoped UpperHalfPlane Topology
open Set CategoryTheory groupHomology AlgebraicTopology

noncomputable section

namespace GarsideBaxter.Fuchsian

/-- The coordinates `(im, re)` of the upper half-plane, an open map into the closed half-space. -/
def toHalfSpace (z : ℍ) : EuclideanHalfSpace 2 :=
  ⟨Complex.orthonormalBasisOneI.repr (-Complex.I * z), by
    simpa using z.im_pos.le⟩

/-- The upper half-plane is an open part of the closed half-space of the plane. -/
theorem isOpenEmbedding_toHalfSpace : Topology.IsOpenEmbedding toHalfSpace := by
  have h : Topology.IsOpenEmbedding fun z : ℍ =>
      Complex.orthonormalBasisOneI.repr (-Complex.I * z) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)).isOpenEmbedding.comp
        UpperHalfPlane.isOpenEmbedding_coe)
  have hc : Continuous toHalfSpace := h.continuous.subtype_mk _
  refine ⟨Topology.IsEmbedding.of_comp hc continuous_subtype_val h.isEmbedding, ?_⟩
  have hr : range toHalfSpace = Subtype.val ⁻¹' range fun z : ℍ =>
      Complex.orthonormalBasisOneI.repr (-Complex.I * z) := by
    ext p
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  rw [hr]
  exact h.isOpen_range.preimage continuous_subtype_val

variable {G : Type} [Group G] [MulAction G ℍ]

/-- The orbit space of a free properly discontinuous action on the upper half-plane is a
surface. -/
theorem exists_chart_orbitSpace
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G ℍ)) G)
    (y : MulAction.orbitRel.Quotient G ℍ) :
    ∃ (U : Set (MulAction.orbitRel.Quotient G ℍ)) (φ : U → EuclideanHalfSpace 2),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ := by
  obtain ⟨z, rfl⟩ := hp.surjective y
  obtain ⟨e, hz, he⟩ := hp.isCoveringMap.isLocalHomeomorph z
  exact ⟨e.target, toHalfSpace ∘ fun y => e.symm y, e.open_target,
    (congrFun he z).symm ▸ e.map_source hz,
    isOpenEmbedding_toHalfSpace.comp e.symm.isOpenEmbedding_restrict⟩

/-- A group with a two-cycle of non-zero value that acts freely and properly discontinuously on
the upper half-plane has a compact set meeting all orbits. -/
theorem exists_isCompact_forall_exists_smul_mem [ContinuousConstSMul G ℍ]
    [ProperlyDiscontinuousSMul G ℍ] [IsCancelSMul G ℍ]
    (z : cycles₂ (Rep.trivial ℤ G ℤ)) (A B : G →* Multiplicative ℤ)
    (hz : homPairing A B z.1 ≠ 0) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ x : ℍ, ∃ g : G, g • x ∈ K := by
  classical
  have hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G ℍ)) G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  by_cases hM : CompactSpace (MulAction.orbitRel.Quotient G ℍ)
  · choose V hVc hV using fun x : ℍ => exists_compact_mem_nhds x
    obtain ⟨t, ht⟩ := hM.isCompact_univ.elim_finite_subcover
      (fun x => Quotient.mk (MulAction.orbitRel G ℍ) '' interior (V x))
      (fun x => hp.isOpenQuotientMap.isOpenMap _ isOpen_interior) fun y _ => by
        obtain ⟨x, rfl⟩ := hp.surjective y
        exact mem_iUnion.2 ⟨x, x, mem_interior_iff_mem_nhds.2 (hV x), rfl⟩
    refine ⟨⋃ x ∈ t, V x, t.isCompact_biUnion fun x _ => hVc x, fun x => ?_⟩
    obtain ⟨a, ha, w, hw, hwx⟩ := mem_iUnion₂.1 (ht (mem_univ (Quotient.mk _ x)))
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hwx
    exact ⟨g, mem_iUnion₂.2 ⟨a, ha, (show g • x = w from hg) ▸ interior_subset hw⟩⟩
  exfalso
  let M := MulAction.orbitRel.Quotient G ℍ
  have : NoncompactSpace M := not_compactSpace_iff.1 hM
  have : PathConnectedSpace M := hp.surjective.pathConnectedSpace hp.continuous
  let x : M := Quotient.mk _ UpperHalfPlane.I
  let ψ : FundamentalGroup M x ≃* G := hp.deckEquiv ⟨UpperHalfPlane.I, rfl⟩
  let p : ∀ a : M, Path x a := Function.update (fun a => PathConnectedSpace.somePath x a) x
    (Path.refl x)
  obtain ⟨c, hc⟩ := FundamentalGroup.singularClass_edgeLabel_surjective p
    (Function.update_self ..) (H2π (Rep.trivial ℤ (FundamentalGroup M x) ℤ)
      (mapCycles₂ ψ.symm.toMonoidHom (trivialResHom ψ.symm.toMonoidHom) z))
  -- the class of the cycle in the homology of the orbit space vanishes
  have hsub : Subsingleton ((singularChainComplexB ℤ M).homology 2) :=
    subsingleton_singularHomology_of_noncompactSpace ℤ (exists_chart_orbitSpace hp)
      (ModuleCat.of ℤ (ULift ℤ)) ULift.moduleEquiv
  obtain ⟨w, hw⟩ := (cycleClass_symm_eq_iff (X := M) c.1 0 (LinearMap.mem_ker.1 c.2)
    (map_zero _)).1 (hsub.elim _ _)
  rw [sub_zero] at hw
  rw [singularClass_boundary _ c hw] at hc
  have h0 := homPairing_eq_of_H2π_eq (A.comp ψ.toMonoidHom) (B.comp ψ.toMonoidHom)
    (z := (0 : cycles₂ (Rep.trivial ℤ (FundamentalGroup M x) ℤ))) ((map_zero _).trans hc)
  refine hz ?_
  have hmap : ∀ y : G × G →₀ ℤ,
      (chainsMap₂ ψ.symm.toMonoidHom (trivialResHom ψ.symm.toMonoidHom)).hom y =
        Finsupp.mapDomain (Prod.map ψ.symm ψ.symm) y := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, hu, hv]; exact Finsupp.mapDomain_add.symm
    | single q n => simp [trivialResHom, Finsupp.mapDomain_single]
  rw [coe_mapCycles₂, hmap] at h0
  rw [show Prod.map ψ.symm ψ.symm = Prod.map ψ.symm.toMonoidHom ψ.symm.toMonoidHom from rfl,
    homPairing_mapDomain] at h0
  simpa [MonoidHom.comp_assoc] using h0.symm

end GarsideBaxter.Fuchsian
