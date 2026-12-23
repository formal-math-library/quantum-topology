/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.RationalPoints.HomogeneousSubset
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.Irreducible
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.SatakeCategory.IntermediateUniqueness
import Canon.LanglandsStatement.Satake.IntersectionCohomology

/-!
# Intersection cohomology modules of Schubert cells

The translations by jets move any closed point of a Schubert cell to any other and keep the cell,
so the cell is smooth; it is irreducible as the orbit is. So, when `t^m` has level `N`, the module
`IC_m` on the ambient of level `N` exists, is simple and is unique, and `IC_l` and `IC_m` differ
for `l ≠ m`, as their cells are disjoint.

## Main results

* `MatrixRealisation.exists_smooth_immersion_schubertCell`,
  `MatrixRealisation.isIrreducible_schubertCell`.
* `MatrixRealisation.exists_isIntersectionCohomology`.
* `MatrixRealisation.IsIntersectionCohomology.isSimpleDModule`,
  `MatrixRealisation.IsIntersectionCohomology.nonempty_iso`,
  `MatrixRealisation.IsIntersectionCohomology.eq_of_iso`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Topology

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The translation by the jet of an arc sends the points of an orbit to the points of the same
orbit. -/
theorem jetTranslation_mem_levelPoints (h : ArcGroup k H k) {z : (ρ.latticeAmbient N k).left}
    (hz : z ∈ ρ.levelPoints N (P.arcOrbit m)) :
    (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left z ∈
      ρ.levelPoints N (P.arcOrbit m) := by
  obtain ⟨g, ⟨hg, a, ha⟩, rfl⟩ := hz
  refine ⟨ArcGroup.toLoopGroup k H k h * g, ⟨ρ.isBounded_toLoopGroup_mul hg h, h * a, ?_⟩,
    (ρ.jetTranslation_loopClosedPoint N h fun j => ((ρ.isBounded_iff N).1 hg j).1).symm⟩
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha
  refine loopQuotientPoint_ground_eq_iff.2 ⟨b, ?_⟩
  rw [map_mul, hb]
  group

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A point of the orbit has level `N` exactly when `t^m` has. -/
theorem schubertPoints_nonempty_iff :
    (ρ.schubertPoints P N m).Nonempty ↔ ρ.IsBounded N (P.loopPoint m) :=
  ⟨fun ⟨_, hy⟩ => (ρ.exists_jetTranslation_of_mem_schubertPoints N P hy).1,
    fun hm => ⟨_, _, ⟨hm, 1, by simp⟩, rfl⟩⟩

include hG

/-- **A Schubert cell is a smooth subscheme of the ambient.** -/
theorem exists_smooth_immersion_schubertCell (hm : P.IsDominant m) :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (f : Z ⟶ ρ.latticeAmbient N k),
      Smooth Z.hom ∧ IsImmersion f.left ∧ Set.range f.left = ρ.schubertCell P N m := by
  have := ρ.smooth_latticeAmbient N k
  have hY := ρ.isLocallyClosed_schubertCell P (N := N) m
  have hpts := ρ.schubertCell_inter_closedPoints hG P (N := N) hm
  refine exists_smooth_immersion_of_transitive hY fun x hx y hy => ?_
  rw [hpts] at hx hy
  obtain ⟨g, ⟨hg, a, ha⟩, rfl⟩ := hx
  obtain ⟨g', ⟨hg', a', ha'⟩, rfl⟩ := hy
  let σ := ρ.jetTranslation N (ArcGroup.jetPoint (a' * a⁻¹) (2 * N))
  refine ⟨σ, fun z hz => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have hcl : σ.hom.left z ∈ closedPoints (ρ.latticeAmbient N k).left := by
      rw [mem_closedPoints_iff, ← Set.image_singleton (f := σ.hom.left)]
      have : IsIso σ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map σ.hom))
      exact σ.hom.left.homeomorph.isClosedMap _ (mem_closedPoints_iff.1 hz)
    obtain ⟨u, ⟨hu, b, hb⟩, huz⟩ := hpts.subset ⟨h, hcl⟩
    have hmem : ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k (a' * a⁻¹)⁻¹ * u) ∈
        ρ.levelPoints N (P.arcOrbit m) := by
      refine ⟨_, ⟨ρ.isBounded_toLoopGroup_mul hu _, (a' * a⁻¹)⁻¹ * b, ?_⟩, rfl⟩
      obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hb
      refine loopQuotientPoint_ground_eq_iff.2 ⟨c, ?_⟩
      rw [map_mul, hc]
      group
    have hz' : ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k (a' * a⁻¹)⁻¹ * u) = z := by
      have : IsIso σ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map σ.hom))
      refine σ.hom.left.homeomorph.injective ?_
      change σ.hom.left _ = σ.hom.left z
      rw [ρ.jetTranslation_loopClosedPoint N _ fun j =>
        ((ρ.isBounded_iff N).1 (ρ.isBounded_toLoopGroup_mul hu _) j).1,
        ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, huz]
    exact (hpts.superset (hz' ▸ hmem)).1
  · exact (hpts.superset (ρ.jetTranslation_mem_levelPoints P _ (hpts.subset ⟨h, hz⟩))).1
  · rw [ρ.jetTranslation_loopClosedPoint N _ fun j => ((ρ.isBounded_iff N).1 hg j).1]
    refine (ρ.loopClosedPoint_eq_iff_class hG P (ρ.isBounded_toLoopGroup_mul hg _) hg').2 ?_
    obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 ha
    refine Eq.trans ?_ ha'
    refine loopQuotientPoint_ground_eq_iff.2 ⟨c⁻¹, ?_⟩
    rw [map_mul, map_inv, map_inv, hc]
    group

/-- **A Schubert cell is irreducible.** -/
theorem isIrreducible_schubertCell (hm : P.IsDominant m) (hb : ρ.IsBounded N (P.loopPoint m)) :
    IsIrreducible (ρ.schubertCell P N m) := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have hpts := ρ.schubertCell_inter_closedPoints hG P (N := N) hm
  have hlevel : IsIrreducible (ρ.levelPoints N (P.arcOrbit m)) := by
    refine ⟨⟨_, _, ⟨hb, 1, by simp⟩, rfl⟩,
      isPreirreducible_iff_isClosed_union_isClosed.2 fun z₁ z₂ h₁ h₂ h => ?_⟩
    have key : ∀ z, IsClosed z → P.arcOrbit m ⊆ loopQuotientPoint k H (CommAlgCat.of k k) ''
        {g | ρ.IsBounded N g ∧ ρ.loopClosedPoint N g ∈ z} → ρ.levelPoints N (P.arcOrbit m) ⊆ z := by
      rintro z - hsub _ ⟨g, ⟨hg, hgm⟩, rfl⟩
      obtain ⟨g', ⟨hg', hz⟩, he⟩ := hsub hgm
      rwa [← (ρ.loopClosedPoint_eq_iff_class hG P hg' hg).2 he]
    refine (isPreirreducible_iff_isClosed_union_isClosed.1 (P.isIrreducible_arcOrbit m).2 _ _
      (ρ.isClosed_image_loopClosedPoint_mem hG P (N := N) h₁)
      (ρ.isClosed_image_loopClosedPoint_mem hG P (N := N) h₂) ?_).imp (key _ h₁) (key _ h₂)
    intro q hq
    obtain ⟨g, hg, rfl⟩ := ρ.exists_isBounded_of_mem_closure hG P
      ((ρ.schubertPoints_nonempty_iff P).2 hb) (subset_closure hq)
    exact (h ⟨g, ⟨hg, hq⟩, rfl⟩).imp (fun h => ⟨g, ⟨hg, h⟩, rfl⟩) fun h => ⟨g, ⟨hg, h⟩, rfl⟩
  have hsub : ρ.levelPoints N (P.arcOrbit m) ⊆ ρ.schubertCell P N m :=
    hpts.superset.trans Set.inter_subset_left
  refine isIrreducible_iff_closure.1 ?_
  rw [subset_antisymm (closure_minimal Set.sdiff_subset isClosed_closure : closure
    (ρ.schubertCell P N m) ⊆ closure (ρ.levelPoints N (P.arcOrbit m))) (closure_mono hsub)]
  exact hlevel.closure

/-- **Existence of `IC_m`.** -/
theorem exists_isIntersectionCohomology (hm : P.IsDominant m)
    (hb : ρ.IsBounded N (P.loopPoint m)) : ∃ M, ρ.IsIntersectionCohomology P N m M := by
  have := ρ.smooth_latticeAmbient N k
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  obtain ⟨Z, f, _, _, hf⟩ := ρ.exists_smooth_immersion_schubertCell hG P (N := N) hm
  obtain ⟨M, hM⟩ := exists_isIntermediateExtensionOfStructure_of_isImmersion f
  exact ⟨M, hb, hf ▸ hM⟩

variable {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- `IC_m` is simple. -/
theorem IsIntersectionCohomology.isSimpleDModule (hm : P.IsDominant m)
    (hM : ρ.IsIntersectionCohomology P N m M) : IsSimpleDModule M :=
  haveI := ρ.smooth_latticeAmbient N k
  hM.2.isSimpleDModule (ρ.isLocallyClosed_schubertCell P m)
    (ρ.isIrreducible_schubertCell hG P hm hM.1)

/-- `IC_m` is unique. -/
theorem IsIntersectionCohomology.nonempty_iso (hm : P.IsDominant m)
    (hM : ρ.IsIntersectionCohomology P N m M) (hM' : ρ.IsIntersectionCohomology P N m M') :
    Nonempty (M ≅ M') :=
  haveI := ρ.smooth_latticeAmbient N k
  hM.2.nonempty_iso (ρ.isLocallyClosed_schubertCell P m)
    (ρ.isIrreducible_schubertCell hG P hm hM.1) hM'.2

/-- `IC_l` and `IC_m` are isomorphic only for `l = m`. -/
theorem IsIntersectionCohomology.eq_of_iso {l : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (hM : ρ.IsIntersectionCohomology P N l M)
    (hM' : ρ.IsIntersectionCohomology P N m M') (e : M ≅ M') : l = m := by
  have := ρ.smooth_latticeAmbient N k
  by_contra hne
  have hirr := ρ.isIrreducible_schubertCell hG P hl hM.1
  have hsub : ρ.schubertCell P N l ⊆ closure (ρ.schubertCell P N m) :=
    hM.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P l) hirr isClosed_closure
      (hM'.2.2.1.of_iso e.symm)
  have hsub' : ρ.schubertCell P N m ⊆ closure (ρ.schubertCell P N l) :=
    hM'.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P m)
      (ρ.isIrreducible_schubertCell hG P hm hM'.1) isClosed_closure (hM.2.2.1.of_iso e)
  obtain ⟨y, hy⟩ := (ρ.isIrreducible_schubertCell hG P hm hM'.1).nonempty
  obtain ⟨x, hx⟩ := hirr.nonempty
  obtain ⟨z, hz, hzl, hzm⟩ := hirr.closure.isPreirreducible _ _
    (ρ.isLocallyClosed_schubertCell P (N := N) l).isOpen_coborder
    (ρ.isLocallyClosed_schubertCell P (N := N) m).isOpen_coborder
    ⟨x, subset_closure hx, subset_coborder hx⟩ ⟨y, hsub' hy, subset_coborder hy⟩
  exact Set.disjoint_left.1 (ρ.disjoint_schubertCell hG P hl hm hne)
    (closure_inter_coborder.le ⟨hz, hzl⟩)
    (closure_inter_coborder.le ⟨closure_minimal hsub isClosed_closure hz, hzm⟩)

end LanglandsStatement.MatrixRealisation

end
