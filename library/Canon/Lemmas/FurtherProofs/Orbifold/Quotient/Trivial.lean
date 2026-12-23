/-
Trivial bundles over manifolds with actions of finite groups.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Bundle

/-!
# Actions on trivial bundles

A finite group which acts on a manifold and by isometries on a vector space acts on the trivial
bundle over the manifold with this fibre.

## Main result

* `FurtherProofs.Orbifold.IsFiniteQuotient.isAction_trivial`
-/

open scoped ContDiff

namespace FurtherProofs.Orbifold.IsFiniteQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [Group G]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MulAction G N]
  {X : Type*} [TopologicalSpace X] {p : N → X} {h : IsFiniteQuotient I G p} {n : ℕ}
  {T : InstantonKnot.MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A group acts on the trivial bundle by isometries of the fibre. -/
theorem isAction_trivial (hT : ∀ g, T.IsIsometry T (h.move g)) {U : G → V ≃ₗᵢ[ℝ] V}
    (hU : ∀ g k v, U (g * k) v = U g (U k v)) :
    IsAction hT (InstantonKnot.MetricBundle.trivial T V) fun g _ => U g where
  mul_apply g k _ := hU g k
  isCovered g _ _ _ _ _ _ :=
    contMDiffAt_const (c := ((U g).toContinuousLinearEquiv : V →L[ℝ] V))
  readMap_form {g _ _ x} i v _ _ := (map_zero _).trans ((congrArg₂ (· + ·)
    (Manifold.frameDeriv_fun_const T.frame i (U g v) x)
      (Finset.sum_eq_zero fun _ _ => smul_zero _)).trans (add_zero 0)).symm

end FurtherProofs.Orbifold.IsFiniteQuotient
