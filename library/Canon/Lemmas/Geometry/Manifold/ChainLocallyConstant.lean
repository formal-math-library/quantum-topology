/-
Cycles of dimension two pushed forward by locally constant maps.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothSingularCycles
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Cycles of dimension two and locally constant maps

A locally constant map takes a smooth simplex to a constant one, and the boundary of the constant
two-simplex at a point is the constant one-simplex there, so it takes every cycle of dimension
two to the zero chain.

## Main results

* `Manifold.pushChain_two_eq_zero_of_isLocallyConstant`
-/

open scoped Manifold ContDiff

universe u v

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

omit [IsManifold J ∞ N] in
/-- The constant simplices at different points are different. -/
theorem SmoothSimplex.const_injective (k : ℕ) :
    Function.Injective (SmoothSimplex.const J N k) := fun _ _ h =>
  congrFun (congrArg Subtype.val h) (stdSimplex.vertex 0)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The image of a simplex by a locally constant map is constant. -/
theorem SmoothSimplex.map_eq_const_of_isLocallyConstant {f : M → N} (hf : ContMDiff I J ∞ f)
    (hc : IsLocallyConstant f) {k : ℕ} (σ : SmoothSimplex I M k) :
    σ.map hf = SmoothSimplex.const J N k (f (σ.1 (stdSimplex.vertex 0))) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected
  exact Subtype.ext (funext fun x =>
    (hc.comp_continuous σ.continuous).apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ x) (Set.mem_univ _))

/-- A locally constant map takes every cycle of dimension two to the zero chain. -/
theorem pushChain_two_eq_zero_of_isLocallyConstant {f : M → N} (hf : ContMDiff I J ∞ f)
    (hc : IsLocallyConstant f) {y : SmoothSimplex I M 2 →₀ ℤ} (hy : chainBoundary 1 y = 0) :
    pushChain hf 2 y = 0 := by
  set n : N →₀ ℤ := Finsupp.mapDomain (fun σ => f (σ.1 (stdSimplex.vertex 0))) y
  have hpush : pushChain hf 2 y = Finsupp.mapDomain (SmoothSimplex.const J N 2) n := by
    rw [pushChain, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun σ _ => σ.map_eq_const_of_isLocallyConstant hf hc
  have hbd : ∀ n : N →₀ ℤ, chainBoundary (I := J) 1
      (Finsupp.mapDomain (SmoothSimplex.const J N 2) n) =
        Finsupp.mapDomain (SmoothSimplex.const J N 1) n := fun n => by
    induction n using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb, Finsupp.mapDomain_add]
    | single p a =>
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, ← mul_one a, ← smul_eq_mul,
        ← Finsupp.smul_single, map_smul, chainBoundary_single, ← Finsupp.smul_single]
      refine congrArg (a • ·) ?_
      simp only [SmoothSimplex.comap_const, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num
  have h0 : Finsupp.mapDomain (SmoothSimplex.const J N 1) n = 0 := by
    rw [← hbd, ← hpush, chainBoundary_pushChain, hy, map_zero]
  rw [hpush, Finsupp.mapDomain_injective (SmoothSimplex.const_injective 1)
    (h0.trans Finsupp.mapDomain_zero.symm), Finsupp.mapDomain_zero]

end Manifold
