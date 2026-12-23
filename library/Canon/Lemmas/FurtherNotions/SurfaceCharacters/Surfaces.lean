/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Domain
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Lemmas.Skein.CharacterRing.SurfaceReduced
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.ClosedRetractGroup
import Canon.Lemmas.Surface.EulerPositive
import Canon.Lemmas.Surface.FundamentalGroupReducedGeneral
import Canon.Lemmas.Surface.KleinGroup
import Canon.Lemmas.Surface.StandardCup

/-!
# The skein algebra of the group of a compact surface is an integral domain

Przytycki and Sikora prove that the skein algebra of the group of a compact surface has no zero
divisors if the surface is orientable, or if it is not and its Euler characteristic is even and
negative (Theorem 4.7), and conclude that the `SL₂(ℂ)`-character variety of such a group is
irreducible (Corollary 7.4).  This file proves both over `ℂ`.

The group of a compact oriented surface is a retract of the group of a closed oriented surface
(`Surface.exists_retract_surfaceRelator`).  The group of a surface with boundary is a retract of the
group of a piece of the interior with a free boundary circle, which is free of finite rank.  A
closed surface which is not orientable is a sphere with crosscaps (`Surface.exists_closedType`),
four at least by the condition on the Euler characteristic, and the relator of its group is a
quadratic word.

## Main results

* `FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_fundamentalGroup`: the skein algebra of
  the group is a domain.
* `FurtherNotions.SurfaceCharacters.isDomain_characterCoordinateRing_fundamentalGroup`: the character
  variety is irreducible.
-/

open scoped Manifold ContDiff
open Set Function CharacterVariety Topology

namespace FurtherNotions.SurfaceCharacters

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S]
  [CompactSpace S]

/-- **The skein algebra over `ℂ` of the group of a compact oriented surface is a domain.** -/
theorem isDomain_groupSkeinAlgebra_of_orientation (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation J S) (x : S) :
    IsDomain (GroupSkeinAlgebra ℂ (FundamentalGroup S x)) := by
  obtain ⟨g, i, r, h⟩ := Surface.exists_retract_surfaceRelator hE o x
  exact isDomain_of_retract i r h (isDomain_groupSkeinAlgebra_surfaceRelator g)

/-- **The group of a compact surface is a retract of the groups of its large pieces.**  The interior
of a compact connected surface `S` is a copy of a surface `M` without boundary over the half-plane,
which has a compact subset `K` such that the fundamental group of `S` is a retract of that of every
subset of `M` which contains `K`. -/
theorem exists_retract_subset [ConnectedSpace S] (hE : Module.finrank ℝ E = 2) (x : S) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SigmaCompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M) (_ : BoundarylessManifold (𝓡∂ 2) M) (h : M → S) (K : Set M),
      IsOpenEmbedding h ∧ range h = J.interior S ∧ IsCompact K ∧ ∀ U : Set M, K ⊆ U →
        ∃ (u : U) (i : FundamentalGroup S x →* FundamentalGroup U u)
          (r : FundamentalGroup U u →* FundamentalGroup S x), ∀ a, r (i a) = a := by
  -- the push into the interior
  obtain ⟨φ, hφ, hφ0, -, hφint⟩ := Manifold.exists_inward_push (I := J)
    (isCompact_univ : IsCompact (univ : Set S))
  have hc : Continuous fun p : ℝ × S => φ p.1 p.2 := hφ.continuous
  let φ₁ : C(S, S) := ⟨φ 1, hc.comp (continuous_const.prodMk continuous_id)⟩
  -- the interior as a small surface
  obtain ⟨M, _, _, _, _, _, _, h, hh, hrange, hconn⟩ :=
    Manifold.exists_interior_model_unoriented (J := J) (F := S) hE
  have hsub : range (φ 1) ⊆ range h := by
    rw [hrange]
    rintro _ ⟨z, rfl⟩
    exact hφint 1 one_pos z (mem_univ z)
  have hK : IsCompact (h ⁻¹' range (φ 1)) :=
    (hh.toIsEmbedding.isInducing.isCompact_preimage_iff hsub).2 (isCompact_range φ₁.continuous)
  refine ⟨M, inferInstance, inferInstance, inferInstance, hconn inferInstance, inferInstance,
    inferInstance, inferInstance, h, h ⁻¹' range (φ 1), hh, hrange, hK, fun U hU => ?_⟩
  -- the push factors through the subset
  let b : C(U, S) := ⟨fun u => h u, hh.continuous.comp continuous_subtype_val⟩
  have hb : IsInducing b := hh.toIsEmbedding.isInducing.comp .subtypeVal
  have hex : ∀ z : S, ∃ u : U, b u = φ 1 z := fun z => by
    obtain ⟨m, hm⟩ := hsub (mem_range_self z)
    exact ⟨⟨m, hU ⟨z, hm.symm⟩⟩, hm⟩
  choose a₀ ha₀ using hex
  let a : C(S, U) := ⟨a₀, hb.continuous_iff.2 (by
    have h1 : (b : U → S) ∘ a₀ = φ 1 := funext ha₀
    rw [h1]
    exact φ₁.continuous)⟩
  have hba : b.comp a = φ₁ := ContinuousMap.ext ha₀
  -- the push is homotopic to the identity, so it induces an isomorphism
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id S) φ₁ :=
    { toFun := fun p => φ (p.1 : ℝ) p.2
      continuous_toFun := hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)
      map_zero_left := fun z => by
        show φ ((0 : unitInterval) : ℝ) z = z
        rw [Set.Icc.coe_zero, hφ0]
      map_one_left := fun z => by
        show φ ((1 : unitInterval) : ℝ) z = φ 1 z
        rw [Set.Icc.coe_one] }
  let e : ContinuousMap.HomotopyEquiv S S :=
    ⟨φ₁, ContinuousMap.id S, ⟨H₁.symm⟩, ⟨H₁.symm⟩⟩
  let T := FundamentalGroup.mulEquivOfHomotopyEquiv e x
  have hT : ∀ p, T p = FundamentalGroup.map φ₁ x p := fun p => by
    induction p using Quotient.inductionOn with
    | _ γ => rfl
  have hbx : b (a x) = φ₁ x := ha₀ x
  refine ⟨a x, FundamentalGroup.map a x,
    T.symm.toMonoidHom.comp (FundamentalGroup.mapOfEq b hbx), fun p => ?_⟩
  show T.symm (FundamentalGroup.mapOfEq b hbx (FundamentalGroup.map a x p)) = p
  rw [FundamentalGroup.mapOfEq_map hba x hbx p, ← hT, T.symm_apply_apply]

/-- **The skein algebra over `ℂ` of the group of a compact surface with boundary is a domain**: the
group is a retract of a free group of finite rank. -/
theorem isDomain_groupSkeinAlgebra_of_notMem_interior [ConnectedSpace S]
    (hE : Module.finrank ℝ E = 2) {y : S} (hy : y ∉ J.interior S) (x : S) :
    IsDomain (GroupSkeinAlgebra ℂ (FundamentalGroup S x)) := by
  classical
  obtain ⟨M, _, _, _, _, _, _, _, h, K, hh, hrange, hK, hretract⟩ :=
    exists_retract_subset (J := J) hE x
  obtain ⟨P, _, _, _, g, a, b, d, γfold, γtube, γfree, q, hP, hq, hKq, hd⟩ :=
    Surface.exists_glued_domain hK
  -- a circle is free, as the surface has boundary
  have hd0 : 0 < d := by
    by_contra h0
    have h1 := hd (by omega)
    have h2 : CompactSpace M := ⟨h1 ▸ isCompact_range hq.continuous⟩
    have h3 : IsClopen (range h) := ⟨(isCompact_range hh.continuous).isClosed, hh.isOpen_range⟩
    exact hy (hrange ▸ h3.eq_univ (range_nonempty h) ▸ mem_univ y)
  obtain ⟨u, i, r, hri⟩ := hretract _ hKq
  refine isDomain_of_retract i r hri ?_
  obtain ⟨sg, ⟨e⟩⟩ :=
    hq.rangeFactorization.exists_mulEquiv_presentedGroup hP rangeFactorization_surjective u
  obtain ⟨e'⟩ := Surface.nonempty_mulEquiv_freeGroup_gluingWord (Surface.gluingBlocks g a sg d)
    (Surface.isGluingSystem_gluingBlocks g a sg d).1
    (d := Sum.inr (Sum.inr (Sum.inr ⟨0, hd0⟩))) (by simp [Surface.gluingBlocks])
  exact isDomain_of_mulEquiv (e.trans e') (isDomain_groupSkeinAlgebra_freeGroup _)

end General

/-- **The skein algebra over `ℂ` of the group of a closed non-orientable surface of genus at least
four is a domain.** -/
theorem isDomain_groupSkeinAlgebra_of_isNonorientableOfGenus {S : Type*} [TopologicalSpace S]
    [T2Space S] {k : ℕ} (hS : Surface.IsNonorientableOfGenus S k) (hk : 4 ≤ k) (x : S) :
    IsDomain (GroupSkeinAlgebra ℂ (FundamentalGroup S x)) := by
  classical
  obtain ⟨Y, _, _, hY, hN⟩ := Surface.FoldedSphere.exists_model (k := k) (by omega)
  obtain ⟨h⟩ := hS.nonempty_homeomorph hN
  obtain ⟨P, _, _, _, γf, γt, q, hP, hq, hsurj⟩ := hY
  obtain ⟨sg, ⟨ψ⟩⟩ := hq.exists_mulEquiv_presentedGroup hP hsurj (h x)
  let η : FundamentalGroup S x ≃* FundamentalGroup Y (h x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective h x)
  have hsys := Surface.isGluingSystem_gluingBlocks 0 k sg 0
  have hfree : ∀ d, Surface.GluingBlock.free d ∉ Surface.gluingBlocks 0 k sg 0 := fun d => by
    simp [Surface.gluingBlocks]
  obtain ⟨e⟩ := Surface.nonempty_mulEquiv_presentedGroup_gluingWord _ hsys.1 hfree
  refine isDomain_of_mulEquiv ((η.trans ψ).trans e) (isDomain_groupSkeinAlgebra_quadraticWord
    (Surface.isQuadraticSystem_flatMap_normal _ hsys hfree) ?_)
  simp [Surface.GluingIndex]
  omega

/-- The Euler characteristic of a closed non-orientable surface of genus `k`, in any universe. -/
theorem eulerCharacteristic_of_isNonorientableOfGenus {S : Type*} [TopologicalSpace S] {k : ℕ}
    (hS : Surface.IsNonorientableOfGenus S k) [T2Space S] :
    AlgebraicTopology.eulerCharacteristic S = 2 - k := by
  obtain ⟨Y, _, _, -, hN⟩ := Surface.FoldedSphere.exists_model hS.1
  obtain ⟨h⟩ := hS.nonempty_homeomorph hN
  rw [AlgebraicTopology.eulerCharacteristic_congr h, hN.eulerCharacteristic_eq]

/-- **The skein algebra over `ℂ` of the group of a compact connected surface is a domain** if the
surface is orientable, or if its Euler characteristic is even and negative. -/
theorem isDomain_groupSkeinAlgebra_fundamentalGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] (x : S)
    (hS : Manifold.IsOrientableB J S ∨ (Even (AlgebraicTopology.eulerCharacteristic S) ∧
      AlgebraicTopology.eulerCharacteristic S < 0)) :
    IsDomain (GroupSkeinAlgebra ℂ (FundamentalGroup S x)) := by
  rcases hS with ⟨⟨o⟩⟩ | ⟨heven, hneg⟩
  · exact isDomain_groupSkeinAlgebra_of_orientation hE o x
  by_cases hint : ∀ y, y ∈ J.interior S
  swap
  · push Not at hint
    obtain ⟨y, hy⟩ := hint
    exact isDomain_groupSkeinAlgebra_of_notMem_interior hE hy x
  -- a closed surface, of a type given by the classification
  choose e he using fun y => Surface.isPlanarAt_of_isInteriorPoint J hE (hint y)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun y => ⟨y, rfl⟩ }
  let _ : ChartedSpace ℂ (EuclideanSpace ℝ (Fin 2)) :=
    (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
      |>.toOpenPartialHomeomorph).singletonChartedSpace rfl
  let _ : ChartedSpace ℂ S := ChartedSpace.comp ℂ (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨b, k, hk⟩ := Surface.exists_closedType S
  cases b with
  | true =>
    replace hk : Surface.IsOfType S k 0 0 := by simpa using hk
    obtain ⟨-, ⟨h⟩⟩ := hk.homeomorph_standard_of_isPlanarAt fun y => ⟨e y, he y⟩
    obtain ⟨f⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv k (h x)
    exact isDomain_of_mulEquiv ((MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective h x)).trans f)
      (isDomain_groupSkeinAlgebra_surfaceRelator k)
  | false =>
    replace hk : Surface.IsNonorientableOfGenus S k := by simpa using hk
    rw [eulerCharacteristic_of_isNonorientableOfGenus hk] at heven hneg
    obtain ⟨m, hm⟩ := heven
    exact isDomain_groupSkeinAlgebra_of_isNonorientableOfGenus hk (by omega) x

/-- **The `SL₂(ℂ)`-character variety of the group of a compact connected surface is irreducible** if
the surface is orientable, or if its Euler characteristic is even and negative: the ring of regular
functions on the set of characters is a domain. -/
theorem isDomain_characterCoordinateRing_fundamentalGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] (x : S)
    (hS : Manifold.IsOrientableB J S ∨ (Even (AlgebraicTopology.eulerCharacteristic S) ∧
      AlgebraicTopology.eulerCharacteristic S < 0)) :
    IsDomain (characterCoordinateRing (FundamentalGroup S x)) := by
  have hdom := isDomain_groupSkeinAlgebra_fundamentalGroup hE x hS
  obtain ⟨-, -, ⟨φ, -⟩, -⟩ :=
    Skein.isReduced_charRing_and_skeinModule_of_isReduced (J := J) hE x inferInstance
  exact φ.symm.injective.isDomain φ.symm.toRingHom

end FurtherNotions.SurfaceCharacters
