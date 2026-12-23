/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.JetOrbitCostalk
import Canon.Lemmas.LanglandsSatake.Exact.SocleCostalk
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# Costalks of intersection cohomology modules on smaller orbits

An intersection cohomology module has no submodule supported on the boundary of its orbit. So on a
smaller orbit its costalks begin one degree later than those of a general module invariant under
the jets.

## Main results

* `LanglandsSatake.isGE_costalk_of_isIntersectionCohomology`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory DerivedGeometry LanglandsStatement ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient sectionsAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X} {N : ℕ} {l ν : X →+ ℤ}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient N k)))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]
  [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
  [QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]

include hG in
/-- **Costalks of intersection cohomology.** On a smaller orbit the costalks of an intersection
cohomology module begin one degree later than those of a general invariant module. -/
theorem isGE_costalk_of_isIntersectionCohomology (hl : P.IsDominant l) (hν : P.IsDominant ν)
    (h : ν ≠ l) {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsIntersectionCohomology P N l M)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ ρ.latticeAmbient N k)
    (hx : x.left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P N ν) :
    ((shriekPullback x).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE
      (ν P.twoRho + 1) := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  have := ρ.smooth_latticeAmbient_jets (k := k) N
  have := ρ.smooth_ambientAction N
  have := ρ.smooth_ambientProjection N
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := {}
  have hxc : IsClosed ({x.left (IsLocalRing.closedPoint k)} : Set (ρ.latticeAmbient N k).left) :=
    (pointEquivClosedPoint (ρ.latticeAmbient N k).hom ⟨x.left, Over.w x⟩).2
  have hne : (ρ.schubertPoints P N ν).Nonempty :=
    have hmem := (ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨hx, hxc⟩
    hmem.elim fun g hg => ⟨_, g, hg.1, rfl⟩
  obtain ⟨δ, hδ, hdim⟩ := exists_le_topologicalKrullDim_schubertVariety hG P ρ hν hne
  have hsub : ρ.schubertVariety P N ν ⊆ closure ((ρ.ambientAction N).left ''
      ((ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹'
        {x.left (IsLocalRing.closedPoint k)})) :=
    closure_mono (schubertPoints_subset_image_fibre hG P ρ hν hx hxc)
  have hpre := ρ.isPreirreducible_preimage_projection (K := JetAlgebra k H (2 * N)) N hxc
  obtain ⟨_, z, hz, -⟩ := hne.mono (schubertPoints_subset_image_fibre hG P ρ hν hx hxc)
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober ⟨⟨z, hz⟩, hpre⟩ (hxc.preimage
    (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left.continuous)
  rw [← hξ, closure_image_closure (ρ.ambientAction N).left.continuous, Set.image_singleton]
    at hsub
  have hpx : (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ξ =
      x.left (IsLocalRing.closedPoint k) := hξ.mem
  have hcell := ρ.preimage_ambientAction_schubertCell (N := N) hG P hl
  have hη : (ρ.ambientAction N).left ξ ∉ ρ.schubertCell P N l := fun hξl => by
    have hpξ : (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ξ ∈ ρ.schubertCell P N l :=
      hcell.subset hξl
    rw [hpx] at hpξ
    exact Set.disjoint_left.1 (ρ.disjoint_schubertCell hG P hν hl h) hx hpξ
  rw [← hδ]
  refine isGE_shriekPullback_of_isInvariantAlong_of_socle
    (MatrixRealisation.IsIntersectionCohomology.isInvariantAlong hG P ρ hl hM) x hpx (hsub hx.1)
    (hdim.trans (topologicalKrullDim_mono hsub)) fun m hm => ?_
  by_cases hcl : (ρ.ambientAction N).left ξ ∈ closure (ρ.schubertCell P N l)
  · exact eq_zero_of_maximalIdeal_smul hM.2.1.1.1 (fun Q hQ hQ0 => (hM.2.2.2.1 Q hQ hQ0).1)
      (fun hO => hO (subset_closure ⟨hcl, hη⟩)) m hm
  · exact (AddCommGrpCat.subsingleton_of_isZero
      (Semipurity.isZero_stalkAb_of_isZeroOn hM.2.2.1 hcl)).elim m 0

end LanglandsSatake

end
