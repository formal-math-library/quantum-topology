/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Pontryagin.ChangeOfDegree
import Canon.Lemmas.KTheory.Pontryagin.Existence

/-!
# Pontryagin products in different degrees

The Pontryagin product of a compact group `G` of dimension `d` exists in the degree `-W` of every
representation `W` of dimension `d` for which `𝔤 × W` has spinors, for example `W = 𝔤`.  If also
`𝔤 × ℝ^d` has spinors, then the Thom isomorphisms of the two representations identify the product in
the degree `-W` with that in the degree `-d`.

## Main definitions

* `KTheory.ConjugationTwisting.IsThomTransfer`: classes that correspond by the Thom isomorphisms.

## Main results

* `KTheory.ConjugationTwisting.isPontryaginProductIn_iff`: the products of corresponding classes
  correspond.
* `KTheory.ConjugationTwisting.exists_addEquiv_isPontryaginProduct`: the twisted groups in the
  degrees `-W` and `-d` are isomorphic, with their products.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {W : Type*} [TopologicalSpace W] [MulAction G W]

variable (G W) in
/-- The exchange of `W` and `ℝ^d` in `(G × W) × (𝔤 × ℝ^d)`. -/
def exchangeDegrees (d : ℕ) : EquivariantMap G ((Conjugation G × W) × ThomSpace G d)
    (Suspended G (Conjugation G) d × (AdjointSpace G × W)) :=
  ⟨⟨fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2)), by fun_prop⟩, fun _ _ => rfl⟩

/-- The exchange is a homeomorphism. -/
theorem isHomeomorph_exchangeDegrees {d : ℕ} : IsHomeomorph (exchangeDegrees G W d).1 :=
  (Homeomorph.mk ⟨(exchangeDegrees G W d).1, fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2)),
    fun _ => rfl, fun _ => rfl⟩ (exchangeDegrees G W d).1.continuous (by fun_prop)).isHomeomorph

variable [CompactSpace G]

variable (G W) in
/-- The tubes of small radius are open embeddings. -/
theorem eventually_isOpenEmbedding_repTube :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsOpenEmbedding (repTube G W δ).1 := by
  obtain ⟨δ₀, h₀, h⟩ := exists_isOpenEmbedding_repTube G W
  filter_upwards [Ioc_mem_nhdsGT h₀] with δ hδ
  simpa using HalfPlanes.isOpenEmbedding_of_family (j := fun t : Set.Icc (0 : ℝ) 1 =>
    (repTube G W ((1 - t) * δ + t * δ)).1) (h δ δ hδ.1 hδ.2 hδ.1 hδ.2) 0

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} [ContinuousSMul G W] [T2Space W]
  [AddCommGroup W] [Module ℝ W] {q : AdjointSpace G × W → ℝ} {d : ℕ}

/-- The class `a` in the degree `-W` and the class `a'` in the degree `-d` **correspond by the Thom
isomorphisms**: the product of `a` with the Thom class of `𝔤 × ℝ^d` is `(-1)^d` times that of `a'`
with the Thom class of `𝔤 × W`, as classes over `G × W × 𝔤 × ℝ^d`. -/
def IsThomTransfer (S : SpinorModule G (AdjointSpace G × W) q) (T : SpinOrientation G d)
    (a : TwistedKRep τ W) (a' : τ.TwistedKDegree d) : Prop :=
  IsExtension (exchangeDegrees G W d)
    (τ.thomHom (EquivariantMap.fst : EquivariantMap G (Conjugation G × W) _) T.lie a)
    (τ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d) _) S
      ((-1 : ℤ) ^ d • a'))

/-- The products of corresponding classes correspond. -/
theorem isPontryaginProductIn_iff (μ : MultiplicationIso τ)
    (hd : d = Module.finrank ℝ (AdjointSpace G))
    (hW : Module.finrank ℝ W = Module.finrank ℝ (AdjointSpace G))
    {S : SpinorModule G (AdjointSpace G × W) q} {T : SpinOrientation G d} {a b y : TwistedKRep τ W}
    {a' b' y' : τ.TwistedKDegree d} (ha : IsThomTransfer S T a a') (hb : IsThomTransfer S T b b')
    (hy : IsThomTransfer S T y y') :
    IsPontryaginProductIn μ S T.matrices a b y ↔ IsPontryaginProduct τ μ T a' b' y' := by
  have hS := S.isClosedEmbedding_clifford
  have := hS.isEmbedding.t2Space
  have := hS.isInducing.topologicalAddGroup S.clifford
  have := hS.isInducing.continuousSMul continuous_id fun {c v} => map_smul S.clifford c v
  have := S.finiteDimensional
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ (AdjointSpace G × W)
  have hT := T.lie.isClosedEmbedding_clifford
  have := hT.isEmbedding.t2Space
  have := hT.isInducing.topologicalAddGroup T.lie.clifford
  have := hT.isInducing.continuousSMul continuous_id fun {c v} => map_smul T.lie.clifford c v
  have := T.lie.finiteDimensional
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ (ThomSpace G d)
  have hl : IsInducing (LinearMap.inl ℝ (AdjointSpace G) W) := isInducing_prodMkLeft 0
  have := hl.topologicalAddGroup (LinearMap.inl ℝ (AdjointSpace G) W)
  have := hl.continuousSMul continuous_id fun {c v} =>
    map_smul (LinearMap.inl ℝ (AdjointSpace G) W) c v
  have hr : IsInducing (LinearMap.inr ℝ (AdjointSpace G) W) := isInducing_prodMkRight 0
  have := hr.topologicalAddGroup (LinearMap.inr ℝ (AdjointSpace G) W)
  have := hr.continuousSMul continuous_id fun {c v} =>
    map_smul (LinearMap.inr ℝ (AdjointSpace G) W) c v
  have h : Module.finrank ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) = d :=
    finrank_euclideanSpace_fin
  rw [isPontryaginProduct_iff_isPontryaginProductIn]
  refine and_congr_right fun _ => and_congr (by rw [h, hW, hd]) (Filter.eventually_congr ?_)
  filter_upwards [eventually_isOpenEmbedding_repTube G W,
    eventually_isOpenEmbedding_repTube G (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))]
    with δ hs ht
  have key := isExtension_thomHom_iff (V := AdjointSpace G) (W := W) (n := d)
    (a := (EquivariantMap.fst : EquivariantMap G (Conjugation G × W) (Conjugation G)))
    (b := (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)))
    (R := T.matrices) (S := S) (T := T.lie) isHomeomorph_exchangeDegrees μ (c := repMul G W)
    (fun _ => rfl) (d := repMul G (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))) (fun _ => rfl)
    (s := repTube G W δ) hs (fun _ => rfl)
    (t := repTube G (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) δ) ht (fun _ => rfl)
    (fun _ => rfl) ha hb hy
  exact Iff.trans ⟨fun h => ⟨fun _ => rfl, hs, h.2⟩, fun h => ⟨hs, h.2.2⟩⟩
    (key.trans ⟨fun h => ⟨ht, h.2.2⟩, fun h => ⟨fun _ => rfl, ht, h.2⟩⟩)

/-- **The products in all degrees agree**: for every representation `W` with the dimension `d` of
the group and spinors of `𝔤 × W` and of `𝔤 × ℝ^d`, the Thom isomorphisms identify the twisted group
in the degree `-W`, with its product, with the twisted group in the degree `-d`, with its
product. -/
theorem exists_addEquiv_isPontryaginProduct (μ : MultiplicationIso τ)
    (hd : d = Module.finrank ℝ (AdjointSpace G))
    (hW : Module.finrank ℝ W = Module.finrank ℝ (AdjointSpace G))
    (S : SpinorModule G (AdjointSpace G × W) q) (T : SpinOrientation G d) :
    ∃ Θ : TwistedKRep τ W ≃+ τ.TwistedKDegree d, (∀ a, IsThomTransfer S T a (Θ a)) ∧
      ∀ a b y, IsPontryaginProductIn μ S T.matrices a b y ↔
        IsPontryaginProduct τ μ T (Θ a) (Θ b) (Θ y) := by
  have h := IsExtension.exists_thomHom (τ := τ) (j := exchangeDegrees G W d)
    (a := (EquivariantMap.fst : EquivariantMap G (Conjugation G × W) (Conjugation G)))
    (b := (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)))
    (fun _ => rfl) isHomeomorph_exchangeDegrees T.lie S d
  obtain ⟨Θ, h⟩ := h
  exact ⟨Θ, h, fun a b y => isPontryaginProductIn_iff μ hd hW (h a) (h b) (h y)⟩

end KTheory.ConjugationTwisting
