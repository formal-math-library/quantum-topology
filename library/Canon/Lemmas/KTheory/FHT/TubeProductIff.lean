/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ExteriorProduct
import Canon.Lemmas.KTheory.FHT.TubeProduct

/-!
# Pontryagin products through any tube

The Pontryagin product of two classes is formed with the orthogonal projection on the Lie algebra
and all tubes of small radius.  Any equivariant projection and any tube of the standard form give
the same classes, as the push-forwards along any two of them agree.

## Main results

* `FurtherNotions.PontryaginProduct.isPontryaginProduct_iff`: the two forms agree.
-/

noncomputable section

open Topology Filter KTheory CompactOperatorBundle ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace FurtherNotions.PontryaginProduct

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- The orthogonal projection fixes the Lie algebra. -/
theorem lieProjection_out (A : AdjointSpace G) : lieProjection G A.out = A := by
  refine Subtype.ext ((entries (G := G)).injective ?_)
  refine ((entries (G := G)).apply_symm_apply _).trans ?_
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_map_of_mem A.2)

/-- The tube scales the matrices by a positive function. -/
theorem exists_scale_mulTube {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : MatrixConj G → ℝ, ∀ q : PairSpace G d × MatrixConj G,
      ((mulTube δ).1 q).1.1.2 = q.1.1.2 ∧ ((mulTube δ).1 q).2.2 = q.1.2.2 ∧
      ((mulTube δ).1 q).1.2.out = toMatrix G q.1.1.1.out *
        (1 + Real.exp (f q.2) • (q.2.out - (lieProjection G q.2).out.out)) ∧
      ((mulTube δ).1 q).2.1 = Real.exp (f q.2) • lieProjection G q.2 := by
  refine ⟨fun A => Real.log (δ / (1 + ‖A.out‖)), fun q => ⟨rfl, rfl, ?_, ?_⟩⟩
  · rw [Real.exp_log (by positivity)]
    show toMatrix G q.1.1.1.out * (1 + (squeeze δ q.2.out -
      (lieProjection G ((δ / (1 + ‖q.2.out‖)) • q.2)).out.out)) = _
    rw [map_smul, smul_sub]
    rfl
  · rw [Real.exp_log (by positivity)]
    exact (lieProjection G).map_smul _ q.2

/-- The tubes of small radius are open embeddings. -/
theorem exists_isOpenEmbedding_mulTube [CompactSpace G] : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
    IsOpenEmbedding (mulTube (G := G) (d := d) δ).1 := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    exists_tubeMap_of_le (d := d) (lieProjection_out (G := G)) lieProjection_smul
  refine ⟨δ₀, hδ₀, fun δ hδ hle => ?_⟩
  obtain ⟨k, hk, -, hkq, -⟩ := h δ hδ hle
  rwa [show (mulTube (G := G) (d := d) δ).1 = k.1 from ContinuousMap.ext fun q => (hkq q).symm]

section exterior

variable {K X₁ X V H P : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [TopologicalSpace X₁] [MulAction K X₁] [ContinuousSMul K X₁]
  [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V]
  {q : V → ℝ} {τ : CompactOperatorBundle K X H P}

/-- The class that the Thom homomorphism gives is the product with the Thom class. -/
theorem isThomImage_thomHom (f : EquivariantMap K X₁ X) (S : SpinorModule K V q)
    (x : (τ.pullback f).twistedK) : τ.IsThomImage f S x.1 (τ.thomHom f S x).1 :=
  Pairing.isProduct_exteriorProduct _ _ x S.compactThomClass

/-- A product of a class with the Thom class is its image under the Thom homomorphism. -/
theorem thomHom_eq_of_isThomImage {f : EquivariantMap K X₁ X} {S : SpinorModule K V q}
    {x : (τ.pullback f).twistedK} {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    (h : τ.IsThomImage f S x.1 z) : (τ.thomHom f S x).1 = z :=
  ((τ.scalarPairing f).existsUnique_isProduct IsHomeomorph.id x.2 S.compactThomClass.2).unique
    (isThomImage_thomHom f S x) h

end exterior

variable [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d} {a b y : τ.TwistedKDegree d}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- A Pontryagin product is a product through a tube. -/
theorem isTubeProduct_of_isPontryaginProduct (h : IsPontryaginProduct τ μ S a b y) :
    IsTubeProduct τ μ S a b y := by
  obtain ⟨δ, ⟨hδ, h⟩, hpos⟩ := (h.2.2.and self_mem_nhdsWithin).exists
  exact ⟨lieProjection G, mulTube δ, hδ, targetMap_mulTube δ, _, _, _, _, lieProjection_out,
    lieProjection_smul, exists_scale_mulTube hpos, Pairing.isProduct_exteriorProduct _ _ a b,
    isThomImage_thomHom _ _ _, isThomImage_thomHom _ _ y, isThomImage_thomHom _ _ _, h⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- A product through a tube is a Pontryagin product. -/
theorem isPontryaginProduct_of_isTubeProduct (hμ : μ.IsAssociative)
    (hd : d = Module.finrank ℝ (AdjointSpace G)) (h : IsTubeProduct τ μ S a b y) :
    IsPontryaginProduct τ μ S a b y := by
  obtain ⟨π, j, hj, hjX, ab, abB, yB, z, hπ₁, hπ₂, hf, hab, habB, hyB, hz, hpush⟩ := h
  let x : (τ.pullback (pairMul d)).twistedK :=
    (suspendedSquare μ d).exteriorProduct IsHomeomorph.id a b
  obtain rfl : x.1 = ab := ((suspendedSquare μ d).existsUnique_isProduct IsHomeomorph.id a.2
    b.2).unique (Pairing.isProduct_exteriorProduct _ _ a b) hab
  have h1 : (τ.thomHom (pairMul d) S.matrices x).1 = abB :=
    thomHom_eq_of_isThomImage habB
  have h2 : (τ.thomHom (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) S.matrices y).1 = yB :=
    thomHom_eq_of_isThomImage hyB
  have h3 : (τ.thomHom (baseMap d) S.lie (τ.thomHom (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) S.matrices y)).1 = z :=
    thomHom_eq_of_isThomImage (h2.symm ▸ hz)
  subst h1
  obtain ⟨δ₀, hδ₀, hm⟩ := exists_isOpenEmbedding_mulTube (G := G) (d := d)
  refine ⟨hμ, hd, mem_of_superset (Ioc_mem_nhdsGT hδ₀) fun δ hδ =>
    ⟨hm δ hδ.1 hδ.2, Eq.trans ?_ (hpush.trans h3.symm)⟩⟩
  exact pushOpen_eq_of_witness (τ := τ) lieProjection_out lieProjection_smul hπ₁ hπ₂
    (hm δ hδ.1 hδ.2) hj (targetMap_mulTube δ) hjX (exists_scale_mulTube hδ.1) hf
    (τ.thomHom (pairMul d) S.matrices x).2

/-- **Pontryagin products may be formed through any tube** of the standard form, with any
equivariant projection on the Lie algebra. -/
theorem isPontryaginProduct_iff (hμ : μ.IsAssociative)
    (hd : d = Module.finrank ℝ (AdjointSpace G)) :
    IsPontryaginProduct τ μ S a b y ↔ IsTubeProduct τ μ S a b y :=
  ⟨isTubeProduct_of_isPontryaginProduct, isPontryaginProduct_of_isTubeProduct hμ hd⟩

end FurtherNotions.PontryaginProduct
