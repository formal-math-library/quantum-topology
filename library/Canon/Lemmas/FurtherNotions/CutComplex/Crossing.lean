/-
Cut systems with cuts that cross once.
-/
import Canon.Lemmas.FurtherTheory.CutSystem.DualMap
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.FurtherNotions.CutComplex.Families
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.InteriorType
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Cuts that cross once

Two cut systems are different if a cut of the one crosses a cut of the other once: no isotopy pulls
these two apart.

## Main results

* `FurtherNotions.CutComplex.exists_annulus`: a cut is the middle circle of an open annulus.
* `FurtherNotions.CutComplex.mk_ne_of_crossOnce`
-/

open Set Topology
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C D : Set (Set S)} {c d : Set S}

/-- A simple closed curve in the interior of an e-surface is the middle circle of an open
annulus. -/
theorem exists_annulus (X : ESurface I S) (hc : IsSimpleClosedCurve c)
    (hb : Disjoint c (I.boundary S)) :
    ∃ A : Circle × ℝ → S, IsOpenEmbedding A ∧ A '' (univ ×ˢ {0}) = c := by
  have := X.t2Space
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  let O : TopologicalSpace.Opens S := ⟨(I.boundary S)ᶜ,
    (ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).isOpen_compl⟩
  obtain ⟨γ, hγ, rfl⟩ := hc
  have hmem : ∀ z, γ z ∈ O := fun z => disjoint_left.1 hb (mem_range_self z)
  have hγO : IsEmbedding fun z => (⟨γ z, hmem z⟩ : O) := hγ.codRestrict _ hmem
  have hO : ∀ y : O, ∃ e : OpenPartialHomeomorph O ℂ, y ∈ e.source := fun y => by
    obtain ⟨e, he⟩ := (isPlanarAt_iff_of_isOpenEmbedding O.isOpen.isOpenEmbedding_subtypeVal).1
      (isPlanarAt_of_isInteriorPoint I X.finrank_eq_two
        ((I.isInteriorPoint_or_isBoundaryPoint y).resolve_right y.2))
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
      by simpa using he⟩
  obtain ⟨b, hbc, hbi, hbo, -, hb0⟩ := MarkedSurface.exists_collar_circle
    (X.orientation.restrictOpens O) X.finrank_eq_two hγO
    (fun z => IsSimpleClosedCurve.planarAt hO ⟨_, hγO, rfl⟩ (mem_range_self z)) isOpen_univ
    (subset_univ _)
  -- the open part of the collar
  let σ := orderIsoIooNegOneOne ℝ
  have hσ : (σ 0 : ℝ) = 0 := by simp [σ, orderIsoIooNegOneOne, Set.codRestrict]
  let f : Circle × ℝ → ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) := fun q =>
    ⟨(q.1, σ q.2), mem_univ _, Ioo_subset_Icc_self (σ q.2).2⟩
  have hf : IsEmbedding f := .of_comp (by fun_prop) continuous_subtype_val
    (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.comp σ.toHomeomorph.isEmbedding))
  have : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  have hbe : IsEmbedding ((univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ)).domRestrict b) :=
    ((continuousOn_iff_continuous_domRestrict.1 hbc).isClosedEmbedding
      (injOn_iff_injective.1 hbi)).isEmbedding
  have hr : range (fun q : Circle × ℝ => b (q.1, σ q.2)) = b '' (univ ×ˢ Ioo (-1) 1) := by
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, ⟨mem_univ _, (σ q.2).2⟩, rfl⟩) ?_
    rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(z, σ.symm ⟨t, ht⟩), by simp⟩
  refine ⟨fun q => b (q.1, σ q.2),
    O.isOpen.isOpenEmbedding_subtypeVal.comp ⟨hbe.comp hf, hr ▸ hbo⟩, ?_⟩
  rw [prod_singleton, image_image, image_univ]
  exact congrArg range (funext fun z => congrArg Subtype.val
    ((congrArg (fun t => b (z, t)) hσ).trans (hb0 z)))

/-- Cut systems with cuts that cross once are different. -/
theorem mk_ne_of_crossOnce (hC : X.IsCutSystem C) (hD : X.IsCutSystem D) (hc : c ∈ C) (hd : d ∈ D)
    (h : CrossOnce c d) : ESurface.CutSystem.mk C hC ≠ ESurface.CutSystem.mk D hD := by
  have := X.t2Space
  obtain ⟨A, hA, rfl⟩ := exists_annulus X (hD.isSimpleClosedCurve d hd) (hD.disjoint_boundary d hd)
  intro he
  obtain ⟨k, hk, hkD⟩ := exists_homeomorph_of_mk_eq he
  have hkc : k '' c ∈ D := hkD ▸ mem_image_of_mem _ hc
  by_cases hcd : k '' c = A '' (univ ×ˢ {0})
  · exact FurtherTheory.CurveSurgery.not_isotopic_of_crossOnce hA h (hcd ▸ hk c).symm
  · have h1 := FurtherTheory.CurveSurgery.one_le_geometricIntersection_of_crossOnce hA
      (hC.isSimpleClosedCurve c hc) h
    rw [geometricIntersection_eq_zero_of_disjoint (hk c) (hD.pairwise_disjoint hkc hd hcd)] at h1
    simp at h1

end FurtherNotions.CutComplex
