/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FiniteSheets
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Products through a tube, for a finite group

For a finite group of unitary matrices, the tube about the group in the space of matrices is a disc
about each of its elements.  So a class of pairs of elements is pushed forward along the
multiplication by adding up its ranks.

## Main results

* `Matrix.exists_path_isUnit`: invertible complex matrices are joined to one.
* `KTheory.CompactOperatorBundle.Pairing.IsProduct.rankAt_eq_mul`: the ranks of exterior products.
* `KTheory.ConjugationTwisting.rankAt_of_tube_of_finite`: the ranks of a push-forward along the
  multiplication of a finite group.
-/

noncomputable section

open Topology Set Polynomial
open scoped Matrix.Norms.L2Operator

/-- An invertible complex matrix is joined to one by invertible matrices. -/
theorem Matrix.exists_path_isUnit {n : Type*} [Fintype n] [DecidableEq n] {u : Matrix n n ℂ}
    (hu : IsUnit u) : ∃ γ : ℝ → Matrix n n ℂ, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = u ∧
      ∀ t, IsUnit (γ t) := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ[X], ∀ z, p.eval z = (1 - z • (1 - u)).det :=
    ⟨(1 - (X : ℂ[X]) • (1 - u).map C).det, fun z => by
      rw [← coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases h : i = j
      · simp [h]
      · simp [h, mul_comm z]⟩
  have h0 : p.eval 0 ≠ 0 := by simp [hp]
  have h1 : p.eval 1 ≠ 0 := by simpa [hp] using ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  have hp0 : p ≠ 0 := fun h => h0 (by rw [h, eval_zero])
  have hj := (p.roots.toFinset.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)).joinedIn 0 (by simp [h0]) 1
      (by simp [h1])
  refine ⟨fun t => 1 - hj.somePath.extend t • (1 - u), by fun_prop, by simp, by simp, fun t => ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← hp]
  exact fun h => hj.somePath_mem (projIcc 0 1 zero_le_one t) (by
    simpa [Path.extend, IccExtend, hp0] using h)

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section product

open CompactOperatorBundle

variable {G X₁ X₂ X P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] {τ₁ : CompactOperatorBundle G X₁ ℂ P₁}
  {τ₂ : CompactOperatorBundle G X₂ ℂ P₂} {τ : CompactOperatorBundle G X ℂ P}
  {f : EquivariantMap G (X₁ × X₂) X} {μ : Pairing τ₁ τ₂ τ f}

/-- The ranks of an exterior product over the points of the bases. -/
theorem CompactOperatorBundle.Pairing.IsProduct.rankAt_eq_mul {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action} (h : μ.IsProduct x y z)
    {r₁ : X₁ → ℂ} (h₁ : ∀ p, τ₁.rankAt p x = r₁ (τ₁.proj p)) {r₂ : X₂ → ℂ}
    (h₂ : ∀ p, τ₂.rankAt p y = r₂ (τ₂.proj p)) {p : P} {q : X₁ × X₂} (hp : f.1 q = τ.proj p) :
    τ.rankAt p z = r₁ q.1 * r₂ q.2 := by
  obtain ⟨p₁, e₁⟩ := τ₁.surjective_proj q.1
  obtain ⟨p₂, e₂⟩ := τ₂.surjective_proj q.2
  rw [rankAt_eq_of_proj_eq (q := μ.frame p₁ p₂) (by rw [μ.proj_frame, e₁, e₂, hp]), h.rankAt_eq,
    h₁, h₂, e₁, e₂]

end product

namespace ConjugationTwisting

open CompactOperatorBundle

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- The matrices near an invertible matrix are a space isotopic to that of all matrices. -/
theorem exists_isotopy_squeeze {u : Matrix n n ℂ} (hu : IsUnit u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : Icc (0 : ℝ) 1 → MatrixConj G → MatrixConj G,
      IsOpenEmbedding (fun y : MatrixConj G × Icc (0 : ℝ) 1 => (φ y.2 y.1, y.2)) ∧
      (∀ t, IsOpenEmbedding (φ t)) ∧ (∀ A, φ 0 A = A) ∧
      ∀ A, (φ 1 A).out = u * (1 + squeeze δ A.out) := by
  obtain ⟨γ, hγ, h0, h1, hγu⟩ := Matrix.exists_path_isUnit hu
  let φ : ℝ → MatrixConj G → MatrixConj G := fun t A =>
    MatrixConj.mk (γ t * (t • 1 + ((1 - t) • A.out + t • squeeze δ A.out)))
  have hφ : Continuous fun q : MatrixConj G × ℝ => φ q.2 q.1 := by
    have hs : Continuous fun q : Matrix n n ℂ × ℝ => squeeze δ q.1 :=
      continuous_squeeze.comp continuous_fst
    exact (show Continuous fun q : Matrix n n ℂ × ℝ => γ q.2 * (q.2 • 1 + ((1 - q.2) • q.1 +
      q.2 • squeeze δ q.1)) by fun_prop)
  have h := isOpenEmbedding_family hasModel_matrixConj hasModel_matrixConj rfl φ hφ
    fun t ht A B hAB => injective_comb_squeeze (E := Matrix n n ℂ) hδ ht
      (add_left_cancel ((hγu t).mul_left_cancel hAB))
  refine ⟨fun t => φ t, h.1, h.2, fun A => ?_, fun A => ?_⟩
  · change γ (0 : ℝ) * ((0 : ℝ) • 1 + ((1 - 0 : ℝ) • A.out + (0 : ℝ) • squeeze δ A.out)) = A.out
    simp [h0]
  · change γ (1 : ℝ) * ((1 : ℝ) • 1 + ((1 - 1 : ℝ) • A.out + (1 : ℝ) • squeeze δ A.out)) = _
    simp [h1]

variable [Fintype G] {P : Type*} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) ℂ P} {S : SpinOrientation G 0}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **The ranks of a push-forward along the multiplication of a finite group** are the sums of the
ranks over the pairs with the same product, up to the sign of the spinors. -/
theorem rankAt_of_tube_of_finite (k : Fin (2 ^ S.lie.m))
    {J : EquivariantMap G (PairSpace G 0 × MatrixConj G)
      ((Suspended G (Conjugation G) 0 × MatrixConj G) × ThomSpace G 0)}
    (hJ : ∀ q, (targetMap 0).1 (J.1 q) = (sourceMap 0).1 q) (hJo : IsOpenEmbedding J.1) {δ : ℝ}
    (hδ : 0 < δ) {u : PairSpace G 0 → Matrix n n ℂ} (hu : ∀ y, IsUnit (u y))
    (hJu : ∀ q, (J.1 q).1.2.out = u q.1 * (1 + squeeze δ q.2.out))
    {x : equivariantK0 (τ.pullback (pairMul 0)).action}
    {z : equivariantK0 (τ.pullback (sourceMap (G := G) 0)).action}
    (hx : τ.IsThomImage (pairMul 0) S.matrices x z) {y : equivariantK0 (τ.suspension 0).action}
    {w : equivariantK0 (τ.pullback (baseMap (G := G) 0)).action}
    (hy : τ.IsThomImage (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) 0)
      (Conjugation G)) S.matrices y w)
    {v : equivariantK0 (τ.pullback (targetMap (G := G) 0)).action}
    (hw : τ.IsThomImage (baseMap (G := G) 0) S.lie w v)
    (hv : τ.pushOpen (sourceMap 0) (targetMap 0) J hJ hJo z = v)
    {r : G → G → ℂ} (hr : ∀ p : τ.PullbackFrames (pairMul 0),
      (τ.pullback (pairMul 0)).rankAt p x = r p.1.1.1.1.out p.1.1.2.1.out)
    (p : τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) 0) (Conjugation G))) :
    (τ.suspension 0).rankAt p y =
      (if S.lie.even k then 1 else -1) * ∑ g, r g (g⁻¹ * p.1.1.1.out) := by
  subst hv
  classical
  have : Finite (Conjugation G) := inferInstanceAs (Finite G)
  have : Subsingleton (AdjointSpace G) :=
    QuantisationTheory.SurfaceCorrespondence.subsingleton_adjointSpace_of_finite
  have hE : Subsingleton (WithTrivialAction G (EuclideanSpace ℝ (Fin 0))) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have := Fintype.ofFinite (PairSpace G 0)
  choose φ hφ hφt h₀ h₁ using fun y => exists_isotopy_squeeze (G := G) (hu y) hδ
  let m : PairSpace G 0 → Suspended G (Conjugation G) 0 := fun y =>
    (Conjugation.mk (y.1.1.out * y.2.1.out), y.1.2)
  have h := rankAt_of_isThomImage_pushOpen (m := m) k (fun _ => rfl) hJ hJo hφ hφt h₀
    (fun y A => Prod.ext (Prod.ext (hJ (y, A)) (Subsingleton.elim _ _))
      ((hJu (y, A)).trans (h₁ y A).symm)) hx hy hw (r := fun y => r y.1.1.out y.2.1.out) hr p
  refine h.trans (congrArg _ ?_)
  have hm : ∀ y, m y = p.1.1 → y.2.1.out = y.1.1.out⁻¹ * p.1.1.1.out := fun y hy =>
    eq_inv_mul_of_mul_eq (congrArg (fun s : Suspended G (Conjugation G) 0 => s.1.out) hy)
  refine Finset.sum_nbij' (fun y => y.1.1.out) (fun g => ((Conjugation.mk g, p.1.1.2),
    (Conjugation.mk (g⁻¹ * p.1.1.1.out), p.1.1.2))) (fun _ _ => Finset.mem_univ _)
    (fun g _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext (mul_inv_cancel_left g _) rfl⟩)
    (fun y hy => Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
      (Prod.ext (hm y (Finset.mem_filter.1 hy).2).symm (Subsingleton.elim _ _))) (fun _ _ => rfl)
    fun y hy => congrArg (r y.1.1.out) (hm y (Finset.mem_filter.1 hy).2)

end ConjugationTwisting

end KTheory
