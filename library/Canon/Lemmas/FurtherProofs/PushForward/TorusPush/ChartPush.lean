/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.Chart
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.Maps

/-!
# The field of lines over the squares around the unit

Over the squares around the unit of the tori the field of lines at the frames over the second torus
is joined to a constant line, by contracting the squares of the first torus.

## Main results

* `KTheory.CompactOperatorBundle.TorusFrames.k0Map_chart_eq`: the homotopy.
-/

noncomputable section

open Topology InnerProductSpace
open scoped ZeroAtInfty

namespace KTheory.CompactOperatorBundle.TorusFrames

variable {K B H P κ W V : Type} [TopologicalSpace B] [T2Space B] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MulAction K B] [ContinuousSMul K B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K B H P} [Fintype κ]
  [AddCommGroup W] [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
  [DistribMulAction K W] [ContinuousSMul K W] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [T2Space V] [MulAction K V] [ContinuousSMul K V] (D : τ.TorusFrames κ W V) {v₀ : H}
  {L : W × TorusPair K κ → H →L[ℂ] H} (hL : Continuous L) (hi : ∀ q, L q * L q = L q)
  (hb : ∀ q, ‖L q‖ ≤ 1) (hc : ∀ q, IsCompactOperator (L q))
  (hLk : ∀ (k : K) q, L (k • q) = (D.π k : H →L[ℂ] H) * L q * star (D.π k : H →L[ℂ] H))
  (hL₁ : ∀ w x₂, L (w, WithTrivialAction.mk (1, x₂)) = rankOne ℂ v₀ v₀)
  {r : ℝ → ℝ} (hr : Continuous r) (hmono : StrictMono r) (hπ : ∀ t, |r t| < Real.pi)

variable (K κ W r) in
/-- The contraction of the squares of the first torus. -/
def contractSquares (q : ℝ × TorusPlane K κ × W) : W × TorusPair K κ :=
  (q.2.2, WithTrivialAction.mk (fun i => Circle.exp (q.1 * r (q.2.1.out.1 i)),
    fun i => Circle.exp (r (q.2.1.out.2 i))))

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype κ]
  [AddCommGroup W] [T2Space W] [LocallyCompactSpace W] [DistribMulAction K W]
  [ContinuousSMul K W] in
include hr in
/-- The contraction is continuous. -/
theorem continuous_contractSquares : Continuous (contractSquares K κ W r) := by
  refine Continuous.prodMk (continuous_snd.comp continuous_snd) ?_
  exact show Continuous fun q : ℝ × ((κ → ℝ) × (κ → ℝ)) × W =>
    ((fun i => Circle.exp (q.1 * r (q.2.1.1 i)), fun i => Circle.exp (r (q.2.1.2 i))) :
      (κ → Circle) × (κ → Circle)) by fun_prop

/-- The squares around the unit of the tori, times a representation. -/
abbrev chartMap (W : Type) [TopologicalSpace W] [MulAction K W] :
    EquivariantMap K (TorusPlane K κ × W) (TorusPair K κ × W) :=
  ⟨⟨Prod.map (torusChart K κ hr).1 (id : W → W),
    (isOpenEmbedding_torusChart hr hmono hπ W).continuous⟩, fun _ _ => rfl⟩

omit [T2Space W] in
/-- The constant line is preserved. -/
theorem isEquivariant_const (hv₀ : ‖v₀‖ = 1)
    (hT : ∀ k, rankOne ℂ v₀ v₀ = (D.π k : H →L[ℂ] H) * rankOne ℂ v₀ v₀ * star (D.π k : H →L[ℂ] H)) :
    ((AlgAction.trivialAction K ℂ).zeroAtInftySpace (TorusPlane K κ × W)).IsEquivariant
      (τ.prodSpace V).sectionsAction
      (projectionPush (D.isOpenEmbedding_comp (chartMap hr hmono hπ W)
          (isOpenEmbedding_torusChart hr hmono hπ W)) (D.continuous_comp (chartMap hr hmono hπ W))
        (fun y => D.proj_baseFrame ((chartMap hr hmono hπ W).1 y).swap) (CocompactMap.id _)
        continuous_const (fun _ => (isIdempotentElem_rankOne_self hv₀).eq)
        (fun _ => by rw [norm_rankOne, hv₀, one_mul])
        fun _ => isCompactOperator_rankOne_apply v₀ v₀) :=
  isEquivariant_projectionPush _ _ _ _ (D.embedding_comp_smul _) (D.smul_baseFrame_comp _)
    (fun _ _ => rfl) _ _ _ _ fun k _ => hT k

omit [T2Space W] in
include hL₁ in
/-- **The field of lines over the squares counts as the constant line.** -/
theorem k0Map_chart_eq (hv₀ : ‖v₀‖ = 1)
    (hT : ∀ k, rankOne ℂ v₀ v₀ = (D.π k : H →L[ℂ] H) * rankOne ℂ v₀ v₀ * star (D.π k : H →L[ℂ] H))
    (y : ((AlgAction.trivialAction K ℂ).zeroAtInftySpace (TorusPlane K κ × W)).k0) :
    AlgAction.k0Map _ (D.isEquivariant_comp hL hi hb hc hLk (chartMap hr hmono hπ W)
        (isOpenEmbedding_torusChart hr hmono hπ W)) y =
      AlgAction.k0Map _ (D.isEquivariant_const hr hmono hπ hv₀ hT) y := by
  have h := DFunLike.congr_fun (k0Map_projectionPush_eq
    (D.isOpenEmbedding_comp (chartMap hr hmono hπ W) (isOpenEmbedding_torusChart hr hmono hπ W))
    (D.continuous_comp (chartMap hr hmono hπ W))
    (fun y => D.proj_baseFrame ((chartMap hr hmono hπ W).1 y).swap) (CocompactMap.id _)
    (D.embedding_comp_smul _) (D.smul_baseFrame_comp _) (fun _ _ => rfl)
    (L := fun t q => L (contractSquares K κ W r (t, q)))
    (hL.comp (continuous_contractSquares hr)) (fun _ _ => hi _) (fun _ _ => hb _) (fun _ _ => hc _)
    (fun t k q => hLk k (contractSquares K κ W r (t, q))) 1 0) y
  refine (AlgAction.k0Map_congr _ _ (fun f => ?_) y).trans (h.trans
    (AlgAction.k0Map_congr _ _ (fun f => ?_) y))
  · refine Sections.ext_frames (fun y => D.proj_baseFrame ((chartMap hr hmono hπ W).1 y).swap)
      (fun q => ?_) fun r hr => ?_
    · rw [projectionPush_frame, projectionPush_frame]
      refine congrArg (fun p => f q • L p) (Eq.symm ?_)
      change contractSquares K κ W r (1, q) = ((chartMap hr hmono hπ W).1 q).swap
      simp only [contractSquares, one_mul]
      rfl
    · rw [projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hr, projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hr]
  · refine Sections.ext_frames (fun y => D.proj_baseFrame ((chartMap hr hmono hπ W).1 y).swap)
      (fun q => ?_) fun r hr => ?_
    · rw [projectionPush_frame, projectionPush_frame]
      refine congrArg (f q • ·) (show L (contractSquares K κ W r (0, q)) = _ from ?_)
      simp only [contractSquares, zero_mul, Circle.exp_zero]
      exact hL₁ _ _
    · rw [projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hr, projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hr]

end KTheory.CompactOperatorBundle.TorusFrames

end
