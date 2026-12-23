/-
The covariant curl of one-forms as a symmetric operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.GradientLipschitz

/-!
# The covariant curl

## Main definition

* `FurtherProofs.InstantonKnot.curlOperator`: the operator `*d_B` on the one-forms.

## Main results

* `FurtherProofs.InstantonKnot.isSymmetric_curlOperator`: it is symmetric.
* `FurtherProofs.InstantonKnot.exists_isFrameBound_curlOperator_sub`: its dependence on the
  connection `B` is of order zero.
-/

open InstantonWeb GaugeAnalysis
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}
  {B B' : FrameOneForm A}

variable (g) in
/-- The covariant curl `*d_B` of one-forms. -/
def curlOperator (hA : A.IsOriented) (hB : P.IsConnection B) :
    OneFormSpace g P →ₗ[ℝ] OneFormSpace g P :=
  have h : ∀ (b c : OneFormSpace g P) (r : ℝ), freePart g B (0, (r • b + c).form) =
      r • freePart g B (0, b.form) + freePart g B (0, c.form) := fun b c r => by
    rw [← freePart_smul_add g hA hB (inr_mem_pairForms.2 b.isOneForm)
      (inr_mem_pairForms.2 c.isOneForm)]
    simp
  { toFun := fun b => OneFormSpace.mk g (freePart g B (0, b.form)).2
      (freePart_mem g hA hB (inr_mem_pairForms.2 b.isOneForm)).2
    map_add' := fun b c => OneFormSpace.ext (by simpa using congrArg Prod.snd (h b c 1))
    map_smul' := fun r b => OneFormSpace.ext (by
      have h0 : freePart g B ((0 : FrameZeroForm A), (0 : FrameOneForm A)) = 0 := freePart_zero g B
      simpa [h0] using congrArg Prod.snd (h b 0 r)) }

/-- The curl in a chart. -/
theorem curlOperator_form (hA : A.IsOriented) (hB : P.IsConnection B) (b : OneFormSpace g P)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    (curlOperator g hA hB b).form i x μ = starTwo g (covCurl B b.form) i x μ := by
  show (freePart g B (0, b.form)).2 i x μ = _
  simp [freePart, hx, covDeriv, pderiv]

/-- The curl is symmetric. -/
theorem isSymmetric_curlOperator [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (hA : A.IsOriented) (hB : P.IsConnection B) :
    (curlOperator g hA hB).IsSymmetric := fun a b => by
  have h1 : ∀ (u : FramePair A) (c : FrameOneForm A),
      pairProduct (bifoldRiemannMetric g) g P (0, u.2) (0, c) =
        pairProduct (bifoldRiemannMetric g) g P u (0, c) := fun u c => by
    funext p
    simp [pairProduct, pairDensity, innerEnd]
  have h2 : ∀ (u : FramePair A) (c : FrameOneForm A),
      pairProduct (bifoldRiemannMetric g) g P (0, c) (0, u.2) =
        pairProduct (bifoldRiemannMetric g) g P (0, c) u := fun u c => by
    funext p
    simp [pairProduct, pairDensity, innerEnd]
  have h := integral_pairProduct_freePart_symm (bifoldRiemannMetric g) g hA hB
    (inr_mem_pairForms.2 a.isOneForm) (inr_mem_pairForms.2 b.isOneForm)
  rw [← h1 (freePart g B (0, a.form)), ← h2 (freePart g B (0, b.form))] at h
  exact h

/-- The curls of two connections differ by an operator of order zero, which is bounded in the
uniform norm by their distance. -/
theorem exists_isFrameBound_curlOperator_sub (g : BifoldMetric A) (P : BifoldBundle A)
    (hA : A.IsOriented) (s : Finset (Patch A)) : ∃ K, 0 ≤ K ∧ ∀ (B B' : FrameOneForm A)
      (hB : P.IsConnection B) (hB' : P.IsConnection B') (R : ℝ), 0 ≤ R → IsFrameBound s (B - B') R →
        ∀ (b : OneFormSpace g P) (N : ℝ), 0 ≤ N → IsFrameBound s b.form N →
          IsFrameBound s ((curlOperator g hA hB - curlOperator g hA hB') b).form (K * R * N) := by
  have h : ∀ (a : Patch A) μ d, ∃ C, ∀ x ∈ closure (cube 3 (1 / 2)),
      ‖(√(g.gram a.index (a.toFun x)).det)⁻¹ * g.gram a.index (a.toFun x) μ d‖ ≤ C := fun a μ d =>
    (Patch.isCompact_closure_cube (1 / 2)).exists_bound_of_continuousOn
      ((((contDiffOn_sqrt_det g a.index).continuousOn.inv₀ fun y hy => (sqrt_det_pos g hy).ne').mul
        (g.contDiffOn_gram a.index μ d).continuousOn).comp
          (a.contDiffOn_toFun.continuousOn.mono (closure_halfCube_subset a))
            fun x hx => (a.mapsTo (closure_halfCube_subset a hx)).1)
  choose C hC using h
  refine ⟨∑ a ∈ s, ∑ μ, ∑ d, |C a μ d| * 4, by positivity,
    fun B B' hB hB' R hR hc b N hN hb a ha x hx μ => ?_⟩
  have hy := (a.mapsTo (closure_halfCube_subset a hx)).1
  set y := a.toFun x
  have e : ((curlOperator g hA hB - curlOperator g hA hB') b).form a.index y μ =
      ∑ d, ((√(g.gram a.index y).det)⁻¹ * g.gram a.index y μ d) •
        (((B - B') a.index y (d + 1) * b.form a.index y (d + 2) -
          b.form a.index y (d + 2) * (B - B') a.index y (d + 1)) -
        ((B - B') a.index y (d + 2) * b.form a.index y (d + 1) -
          b.form a.index y (d + 1) * (B - B') a.index y (d + 2))) := by
    rw [LinearMap.sub_apply, OneFormSpace.form_sub]
    simp only [Pi.sub_apply, curlOperator_form hA hB b hy, curlOperator_form hA hB' b hy, starTwo,
      Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← smul_sub]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    simp only [covCurl, sub_mul, mul_sub]
    abel
  have hm : ∀ μ ν, ‖(B - B') a.index y μ * b.form a.index y ν‖ ≤ R * N ∧
      ‖b.form a.index y ν * (B - B') a.index y μ‖ ≤ R * N := fun μ ν =>
    ⟨(norm_mul_le _ _).trans (mul_le_mul (hc a ha x hx μ) (hb a ha x hx ν) (norm_nonneg _) hR),
      (norm_mul_le _ _).trans ((mul_le_mul (hb a ha x hx ν) (hc a ha x hx μ) (norm_nonneg _)
        hN).trans_eq (mul_comm _ _))⟩
  rw [e, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum
    (f := fun μ => ∑ d, |C a μ d| * 4) (fun _ _ => by positivity) (Finset.mem_univ μ)).trans
      (Finset.single_le_sum (f := fun a => ∑ μ, ∑ d, |C a μ d| * 4) (fun _ _ => by positivity) ha))
        (mul_nonneg hR hN))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_smul, mul_assoc]
  refine mul_le_mul ((hC a μ d x hx).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
  refine (norm_sub_le_of_le (norm_sub_le_of_le (hm _ _).1 (hm _ _).2)
    (norm_sub_le_of_le (hm _ _).1 (hm _ _).2)).trans_eq (by ring)

end FurtherProofs.InstantonKnot
