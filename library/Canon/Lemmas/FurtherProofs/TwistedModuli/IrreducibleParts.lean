/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Connected
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Connected parts of the complex points of a scheme

The complex points of an irreducible closed subset of a scheme locally of finite type over `ℂ` form
a connected space.  So a part of the points of a closed subset that is open and closed in it
consists of the points of a closed subset.

## Main results

* `TwistedModuli.isPreconnected_pointsIn`: integral schemes.
* `TwistedModuli.exists_isClosed_of_isClopen`: parts that are open and closed.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Set StatementNotions.SchemePoints

noncomputable section

namespace TwistedModuli

variable {X : Over (Spec (CommRingCat.of ℂ))}

/-- The point of the scheme under a complex point depends continuously on it. -/
theorem continuous_basePoint : Continuous (basePoint : analyticPoints X → X.left) :=
  continuous_def.2 fun U hU => by
    have h : basePoint ⁻¹' U = pointsIn (X := X) ⟨U, hU⟩ :=
      ext fun p => (mem_pointsIn_iff (U := ⟨U, hU⟩) (p := p)).symm
    rw [h]
    exact isOpen_pointsIn _

/-- The complex points of a closed subscheme are those over its image. -/
theorem range_map_eq_preimage {Z : Over (Spec (CommRingCat.of ℂ))} (i : Z ⟶ X)
    [IsClosedImmersion i.left] :
    range (FurtherTheory.AnalyticPoints.map i) = basePoint ⁻¹' range i.left := by
  rw [FurtherTheory.AnalyticPoints.range_map_eq_compl]
  ext p
  exact (not_congr mem_pointsIn_iff).trans not_not

variable [LocallyOfFiniteType X.hom]

/-- A locally closed set that is not empty has a complex point. -/
theorem exists_basePoint_mem {T : Set X.left} (hT : IsLocallyClosed T) (hne : T.Nonempty) :
    ∃ p : analyticPoints X, basePoint p ∈ T := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hxT, hx⟩ := nonempty_inter_closedPoints hne hT
  let p : analyticPoints X :=
    ⟨pointOfClosedPoint X.hom x hx, (pointOfClosedPoint_comp X.hom x hx).trans (by simp)⟩
  have hp : basePoint p = x := pointOfClosedPoint_apply X.hom x hx _
  exact ⟨p, hp ▸ hxT⟩

/-- An open set that is not empty has a complex point. -/
theorem nonempty_pointsIn {U : X.left.Opens} (hU : (U : Set X.left).Nonempty) :
    (pointsIn U).Nonempty :=
  (exists_basePoint_mem U.2.isLocallyClosed hU).imp fun _ hp => mem_pointsIn_iff.2 hp

/-- **The complex points of an open set of an integral scheme are connected.** -/
theorem isPreconnected_pointsIn [IsIntegral X.left] (U : X.left.Opens) :
    IsPreconnected (pointsIn U) := by
  have haff {V : X.left.Opens} (hV : IsAffineOpen V) (hne : (V : Set X.left).Nonempty) :
      IsPreconnected (pointsIn V) := by
    obtain ⟨n, π, hπ, hC⟩ := exists_presentation hV
    have : Nonempty V := hne.to_subtype
    have : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
    have h1 := FurtherNotions.WeightFiltration.isPreconnected_zeros (P := RingHom.ker π) 1
    have h2 : {a : Fin n → ℂ | ∀ q ∈ RingHom.ker π, MvPolynomial.eval a q = 0} =
        {a | (∀ q ∈ RingHom.ker π, MvPolynomial.eval a q = 0) ∧ MvPolynomial.eval a 1 ≠ 0} := by
      simp
    rw [← h2] at h1
    have := isPreconnected_iff_preconnectedSpace.1 h1
    exact isPreconnected_iff_preconnectedSpace.2
      ((chart hV hπ hC).symm.surjective.denseRange.preconnectedSpace
        (chart hV hπ hC).symm.continuous)
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  obtain ⟨V, hV, hpV, hVU⟩ := exists_isAffineOpen_mem_and_subset (mem_pointsIn_iff.1 hp)
  obtain ⟨V', hV', hqV', hVU'⟩ := exists_isAffineOpen_mem_and_subset (mem_pointsIn_iff.1 hq)
  obtain ⟨r, hr⟩ := nonempty_pointsIn (X := X) (U := V ⊓ V')
    (nonempty_preirreducible_inter V.2 V'.2 ⟨_, hpV⟩ ⟨_, hqV'⟩)
  rw [pointsIn_inf] at hr
  exact ⟨pointsIn V ∪ pointsIn V', union_subset (pointsIn_mono hVU) (pointsIn_mono hVU'),
    .inl (mem_pointsIn_iff.2 hpV), .inr (mem_pointsIn_iff.2 hqV'),
    (haff hV ⟨_, hpV⟩).union r hr.1 hr.2 (haff hV' ⟨_, hqV'⟩)⟩

/-- The complex points of an irreducible closed set are connected. -/
theorem isPreconnected_preimage_basePoint {T : Set X.left} (hT : IsIrreducible T)
    (hc : IsClosed T) : IsPreconnected (basePoint (X := X) ⁻¹' T) := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hT hc
  obtain ⟨Z, i, hi, hZ, hr⟩ := Scheme.exists_isClosedImmersion_range_eq_closure η
  let f : Over.mk (i ≫ X.hom) ⟶ X := Over.homMk i
  have : IsClosedImmersion f.left := hi
  have : LocallyOfFiniteType (Over.mk (i ≫ X.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ X.hom))
  have : IsIntegral (Over.mk (i ≫ X.hom)).left := hZ
  have h1 := (isPreconnected_pointsIn (X := Over.mk (i ≫ X.hom)) ⊤).image _
    (FurtherTheory.AnalyticPoints.continuous_map f).continuousOn
  rw [pointsIn_top, image_univ, range_map_eq_preimage] at h1
  exact (hη.symm.trans hr.symm : T = range i) ▸ h1

/-- **A part of the complex points of a closed set that is open and closed in it** consists of the
points of a closed set. -/
theorem exists_isClosed_of_isClopen [QuasiCompact X.hom] {V : Set X.left} (hV : IsClosed V)
    {W W' : Set (analyticPoints X)} (hW : IsClosed W) (hW' : IsClosed W') (hd : Disjoint W W')
    (h : basePoint ⁻¹' V = W ∪ W') :
    ∃ T ⊆ V, IsClosed T ∧ basePoint ⁻¹' T = W := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  obtain ⟨S, hS, hc, hirr, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hV
  have key : ∀ t ∈ S, basePoint (X := X) ⁻¹' t ⊆ W ∨ basePoint (X := X) ⁻¹' t ⊆ W' := fun t ht =>
    isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_preimage_basePoint (hirr t ht) (hc t ht)) W W' hW hW'
      (h ▸ preimage_mono (subset_sUnion_of_mem ht)) (by rw [hd.inter_eq, inter_empty])
  refine ⟨⋃₀ {t ∈ S | basePoint (X := X) ⁻¹' t ⊆ W}, sUnion_subset_sUnion fun _ => And.left, ?_,
    Subset.antisymm ?_ fun p hp => ?_⟩
  · rw [sUnion_eq_biUnion]
    exact (hS.subset fun _ => And.left).isClosed_biUnion fun t ht => hc t ht.1
  · rintro p ⟨t, ht, hp⟩
    exact ht.2 hp
  · obtain ⟨t, ht, hpt⟩ : basePoint p ∈ ⋃₀ S := h.ge (.inl hp)
    exact ⟨t, ⟨ht, (key t ht).resolve_right fun h' => disjoint_left.1 hd hp (h' hpt)⟩, hpt⟩

end TwistedModuli
