/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.KTheory.FHT.PontryaginRelation
import Canon.Lemmas.KTheory.FHT.TubeProductIff

/-!
# The Pontryagin product exists

By the Thom isomorphism a class on the target of a tube of the multiplication comes from exactly one
class of the group.  So two classes have exactly one Pontryagin product, for every compact group and
every twisting with an isomorphism over the multiplication.

## Main results

* `KTheory.ConjugationTwisting.existsUnique_isPontryaginProduct`: existence and uniqueness.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

namespace CompactOperatorBundle

variable {G V W X Y H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [MulAction G W] [ContinuousSMul G W] {r : W → ℝ} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (f : EquivariantMap G Y X) (S : SpinorModule G V q) (T : SpinorModule G W r)

/-- Each class comes from a class under two Thom homomorphisms. -/
theorem exists_isThomImage_isThomImage
    (z : (τ.pullback (compFst (V := W) (compFst (V := V) f))).twistedK) :
    ∃ (y : (τ.pullback f).twistedK) (u : (τ.pullback (compFst (V := V) f)).twistedK),
      τ.IsThomImage f S y.1 u.1 ∧ τ.IsThomImage (compFst (V := V) f) T u.1 z.1 := by
  obtain ⟨u, rfl⟩ := (τ.thomHom_bijective (compFst (V := V) f) T).2 z
  obtain ⟨y, rfl⟩ := (τ.thomHom_bijective f S).2 u
  exact ⟨y, _, τ.isThomImage_thomHom f S y, τ.isThomImage_thomHom (compFst (V := V) f) T _⟩

variable {τ f S T}

/-- A class that two Thom homomorphisms take to zero is zero. -/
theorem eq_zero_of_isThomImage_isThomImage {y : (τ.pullback f).twistedK}
    {u : (τ.pullback (compFst (V := V) f)).twistedK} (hu : τ.IsThomImage f S y.1 u.1)
    (h : τ.IsThomImage (compFst (V := V) f) T u.1 0) : y = 0 := by
  obtain rfl : τ.thomHom f S y = u :=
    Subtype.ext ((τ.isThomImage_thomHom f S y).unique hu)
  have h0 : τ.thomHom (compFst (V := V) f) T (τ.thomHom f S y) = 0 := Subtype.ext
    ((τ.isThomImage_thomHom (compFst (V := V) f) T _).unique h)
  refine (τ.thomHom_bijective f S).1 (((τ.thomHom_bijective (compFst (V := V) f) T).1 ?_).trans
    (map_zero _).symm)
  rw [h0, map_zero]

end CompactOperatorBundle

namespace ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

open CompactOperatorBundle

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- Two classes have a product through a tube. -/
theorem exists_isTubeProduct (μ : MultiplicationIso τ) (S : SpinOrientation G d)
    (a b : τ.TwistedKDegree d) : ∃ y, IsTubeProduct τ μ S a b y := by
  have hπ := exists_equivariantProjection (G := G)
  have hw := exists_tubeMap_isOpenEmbedding (d := d) hπ.choose_spec.1 hπ.choose_spec.2
  have hs := hw.choose_spec.choose_spec
  have hab := ((suspendedSquare μ d).existsUnique_isProduct IsHomeomorph.id (augmentation_val a)
    (augmentation_val b)).exists
  have hx := exists_isThomImage (τ := τ) (f := pairMul d) S.matrices
    hab.choose_spec.augmentation_product
  have hz := τ.pushOpen_mem_twistedK (sourceMap d) (targetMap d) _ hs.2.2.1 hs.2.1
    hx.choose_spec.augmentation_eq_zero
  have hy := τ.exists_isThomImage_isThomImage (EquivariantMap.fst :
    EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) S.matrices S.lie ⟨_, hz⟩
  exact ⟨hy.choose, _, _, hs.2.1, hs.2.2.1, _, _, _, _, hπ.choose_spec.1, hπ.choose_spec.2,
    hs.2.2.2.2, hab.choose_spec, hx.choose_spec, hy.choose_spec.choose_spec.1,
    hy.choose_spec.choose_spec.2, rfl⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- **Two classes have exactly one Pontryagin product**, for every compact group. -/
theorem existsUnique_isPontryaginProduct {μ : MultiplicationIso τ} (hμ : μ.IsAssociative)
    (hd : d = Module.finrank ℝ (AdjointSpace G)) (S : SpinOrientation G d)
    (a b : τ.TwistedKDegree d) : ∃! y, IsPontryaginProduct τ μ S a b y := by
  simp only [FurtherNotions.PontryaginProduct.isPontryaginProduct_iff hμ hd]
  refine existsUnique_of_exists_of_unique (exists_isTubeProduct μ S a b) fun y y' h h' =>
    h.unique (fun u uB hu h0 => ?_) h'
  exact eq_zero_of_isThomImage_isThomImage (u := ⟨uB, hu.augmentation_eq_zero⟩) hu h0

end ConjugationTwisting

end KTheory

end
