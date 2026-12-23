/-
Smooth singular homology of compact manifolds with boundary.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.InwardSpeed
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Geometry.Manifold.InteriorRetraction

/-!
# Smooth homology of compact manifolds with boundary

A compact manifold with boundary is pushed by a smooth homotopy into its interior, which is a
smooth retract of an open set of a Euclidean space.  So every singular cycle is homologous to a
smooth one, and a smooth cycle of degree two or three that bounds a singular chain bounds a
smooth one.

## Main results

* `Manifold.exists_homotopy_interior`: the homotopy into the interior.
* `Manifold.exists_toSingularChain_homologous_of_boundary`: smooth representatives.
* `Manifold.exists_chainBoundary_eq_two_of_boundary`,
  `Manifold.exists_chainBoundary_eq_three_of_boundary`: smooth from singular boundaries.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Set TopologicalSpace

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]

/-- A compact manifold with boundary has a smooth homotopy from the identity to a map into the
interior. -/
theorem exists_homotopy_interior [T2Space X] [CompactSpace X] :
    ∃ (G : ℝ × X → X) (φ : X → interiorOpens n X),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ G ∧ ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ φ ∧
      (∀ x, G (0, x) = x) ∧ ∀ x, G (1, x) = φ x := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨi, -⟩ := exists_contMDiff_normalSpeed_pos (n := n) (M := X)
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ 1) ∞ fun p : ℝ × X => halfLineMk (p.1 * p.1) :=
    contMDiff_halfLineMk_comp ((contDiff_id.mul contDiff_id).contMDiff.comp contMDiff_fst)
      fun p => mul_self_nonneg p.1
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞
      fun p : ℝ × X => Ψ (halfLineMk (p.1 * p.1), p.2) := hΨ.comp (ht.prodMk contMDiff_snd)
  have h1 : ∀ x, Ψ (halfLineMk ((1 : ℝ) * 1), x) ∈ interiorOpens n X := fun x =>
    hΨi _ x (by rw [halfLineCoord_mk_of_nonneg (by norm_num)]; norm_num)
  refine ⟨_, fun x => ⟨_, h1 x⟩, hG, fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ?_,
    fun x => ?_, fun x => rfl⟩
  · exact hG.contMDiffAt.comp x (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  · show Ψ (halfLineMk ((0 : ℝ) * 0), x) = x
    rw [mul_zero, hΨ0]

/-- Every singular cycle of positive degree of a compact manifold with boundary is homologous to
a smooth cycle. -/
theorem exists_toSingularChain_homologous_of_boundary [T2Space X] [CompactSpace X] {k : ℕ}
    {z : singularChain X (k + 1)} (hz : singularChainBoundary X (k + 1) z = 0) :
    ∃ c : SmoothSimplex (𝓡∂ n) X (k + 1) →₀ ℤ, chainBoundary k c = 0 ∧
      ∃ w, singularChainBoundary X (k + 2) w = toSingularChain (k + 1) c - z := by
  obtain ⟨G, φ, hG, hφ, h0, h1⟩ := exists_homotopy_interior (n := n) (X := X)
  cases isEmpty_or_nonempty X with
  | inl =>
    have hz0 : z = 0 := Finsupp.ext fun σ =>
      isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
    exact ⟨0, map_zero _, 0, by rw [map_zero, map_zero, hz0, sub_zero]⟩
  | inr =>
    obtain ⟨p₀⟩ := ‹Nonempty X›
    have : Nonempty (interiorOpens n X) := ⟨φ p₀⟩
    obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_interior_retraction (n := n) (X := X)
    let φc : C(X, interiorOpens n X) := ⟨φ, hφ.continuous⟩
    let vc : C(interiorOpens n X, X) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨e, he, w, hw⟩ := exists_toSingularChain_homologous hι hU hr hmem hrι
      (z := singularChainPush (k + 1) φc z)
      (by rw [singularChainBoundary_singularChainPush, hz, map_zero])
    refine ⟨pushChain (J := 𝓡∂ n) contMDiff_subtype_val (k + 1) e, ?_, ?_⟩
    · rw [chainBoundary_pushChain, he, map_zero]
    let H : C(unitInterval × X, X) := ⟨fun p => G ((p.1 : ℝ), p.2),
      hG.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
    refine ⟨singularChainPush (k + 2) vc w + prismOperator H (k + 1) z, ?_⟩
    have hs0 : homotopySlice H 0 = ContinuousMap.id X := by
      ext x
      exact h0 x
    have hs1 : homotopySlice H 1 = vc.comp φc := by
      ext x
      exact h1 x
    have hid : singularChainPush (k + 1) (ContinuousMap.id X) z = z := by
      have h : singularSimplexMap (k + 1) (ContinuousMap.id X) = id :=
        funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
      simp only [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
    rw [map_add, singularChainBoundary_singularChainPush, singularChainBoundary_prismOperator_succ,
      hz, map_zero, sub_zero, hs0, hs1, hid, toSingularChain_pushChain]
    show singularChainPush (k + 1) vc (singularChainBoundary _ (k + 2) w) + _ = _
    rw [hw, map_sub, singularChainPush_comp]
    abel

/-- A smooth cycle that bounds a singular chain has a smoothly bounding image in the interior. -/
theorem exists_chainBoundary_eq_pushChain [T2Space X] [CompactSpace X] [Nonempty X]
    {φ : X → interiorOpens n X} (hφ : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ φ) {k : ℕ}
    {c : SmoothSimplex (𝓡∂ n) X (k + 1) →₀ ℤ} {w : singularChain X (k + 2)}
    (hw : singularChainBoundary X (k + 2) w = toSingularChain (k + 1) c) :
    ∃ v, chainBoundary (k + 1) v =
      pushChain (f := fun x => (φ x).1) (contMDiff_subtype_val.comp hφ) (k + 1) c := by
  obtain ⟨p₀⟩ := ‹Nonempty X›
  have : Nonempty (interiorOpens n X) := ⟨φ p₀⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_interior_retraction (n := n) (X := X)
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι
    (c := pushChain hφ (k + 1) c) (w := singularChainPush (k + 2) ⟨φ, hφ.continuous⟩ w)
    (by
      rw [singularChainBoundary_singularChainPush, toSingularChain_pushChain]
      exact congrArg _ hw)
  refine ⟨pushChain (J := 𝓡∂ n) contMDiff_subtype_val (k + 2) v, ?_⟩
  rw [chainBoundary_pushChain, hv, pushChain_pushChain]

/-- A smooth two-cycle of a compact manifold with boundary that bounds a singular chain bounds a
smooth chain. -/
theorem exists_chainBoundary_eq_two_of_boundary [T2Space X] [CompactSpace X]
    {c : SmoothSimplex (𝓡∂ n) X 2 →₀ ℤ} {w : singularChain X 3}
    (hw : singularChainBoundary X 3 w = toSingularChain 2 c) :
    ∃ v, chainBoundary 2 v = c := by
  cases isEmpty_or_nonempty X with
  | inl => exact ⟨0, by rw [map_zero, smoothChain_eq_zero c]⟩
  | inr =>
    obtain ⟨G, φ, hG, hφ, h0, h1⟩ := exists_homotopy_interior (n := n) (X := X)
    obtain ⟨v, hv⟩ := exists_chainBoundary_eq_pushChain hφ hw
    have hc : chainBoundary 1 c = 0 := toSingularChain_injective 1 (by
      rw [← singularChainBoundary_toSingularChain, ← hw,
        singularChainBoundary_singularChainBoundary, map_zero])
    refine ⟨v - pushChain hG 3 (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) c), ?_⟩
    rw [map_sub, hv, chainBoundary_pushChain_crossOne_two hG hc,
      pushChain_congr _ (contMDiff_subtype_val.comp hφ) h1, pushChain_congr _ contMDiff_id h0,
      pushChain_eq_self contMDiff_id (fun _ => rfl)]
    exact sub_sub_cancel _ _

/-- A smooth three-cycle of a compact manifold with boundary that bounds a singular chain bounds
a smooth chain. -/
theorem exists_chainBoundary_eq_three_of_boundary [T2Space X] [CompactSpace X]
    {c : SmoothSimplex (𝓡∂ n) X 3 →₀ ℤ} {w : singularChain X 4}
    (hw : singularChainBoundary X 4 w = toSingularChain 3 c) :
    ∃ v, chainBoundary 3 v = c := by
  cases isEmpty_or_nonempty X with
  | inl => exact ⟨0, by rw [map_zero, smoothChain_eq_zero c]⟩
  | inr =>
    obtain ⟨G, φ, hG, hφ, h0, h1⟩ := exists_homotopy_interior (n := n) (X := X)
    obtain ⟨v, hv⟩ := exists_chainBoundary_eq_pushChain hφ hw
    have hc : chainBoundary 2 c = 0 := toSingularChain_injective 2 (by
      rw [← singularChainBoundary_toSingularChain, ← hw,
        singularChainBoundary_singularChainBoundary, map_zero])
    refine ⟨v - pushChain hG 4 (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) c), ?_⟩
    have h := chainBoundary_pushChain_crossOne_three hG c
    rw [hc, map_zero, map_zero, add_zero] at h
    rw [map_sub, hv, h,
      pushChain_congr _ (contMDiff_subtype_val.comp hφ) h1, pushChain_congr _ contMDiff_id h0,
      pushChain_eq_self contMDiff_id (fun _ => rfl)]
    exact sub_sub_cancel _ _

end Manifold
