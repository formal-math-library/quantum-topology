/-
The Chern–Simons form along maps that pull the connection back from a curve.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.TotalSpace

/-!
# The Chern–Simons form and connections pulled back from a manifold of low dimension

A smooth map into the total space that pulls the connection back to a form coming from a manifold
of dimension at most two pulls the Chern–Simons three-form back to zero. This covers the
boundary curves of surfaces and the cylinders over them.

## Main results

* `PrincipalBundle.pullback_chernSimonsForm_eq_zero`: the vanishing.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IB I IP}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] {HS : Type}
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S]
  [ChartedSpace HS S]

/-- **The Chern–Simons form vanishes along maps that pull the connection back from a manifold of
low dimension.** -/
theorem pullback_chernSimonsForm_eq_zero (hdim : Module.finrank ℝ ES ≤ 2)
    (pol : LieGroup.invariantForms I G (1 + 1)) (Θ : P.connections I IP hP)
    {g : M → P.E} (hg : ContMDiff IM IP ∞ g) {g₀ : S → P.E} (hg₀ : ContMDiff IS IP ∞ g₀)
    {pr : M → S} (hpr : ContMDiff IM IS ∞ pr)
    (h : ∀ m, Θ.1 (g m) ∘L mfderiv IM IP g m =
      Θ.1 ((g₀ ∘ pr) m) ∘L mfderiv IM IP (g₀ ∘ pr) m) :
    Manifold.pullback IM IP g (P.chernSimonsForm I IP (k := 1) pol Θ) = 0 := by
  rw [pullback_chernSimonsForm_congr pol Θ Θ hg (hg₀.comp hpr)
      fun m v => DFunLike.congr_fun (h m) v,
    Manifold.pullback_comp (hg₀.mdifferentiable (by simp)) (hpr.mdifferentiable (by simp)),
    Manifold.form_eq_zero_of_finrank_lt (I := IS) (by omega) (Manifold.pullback IS IP g₀ _),
    Manifold.pullback_zero]

end PrincipalBundle
