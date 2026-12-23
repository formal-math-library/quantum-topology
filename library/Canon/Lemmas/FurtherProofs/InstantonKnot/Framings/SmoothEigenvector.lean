/-
Weak eigenvectors of a solvable operator plus a term of order zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath

/-!
# Weak eigenvectors are vectors

A weak eigenvector of a solvable operator plus a term which is bounded in every order gains one
order from its equation, so it has every order.  Where the points of every order are vectors, it is
one, and the equation holds there.

## Main results

* `FurtherProofs.InstantonKnot.IsWeakEigenvector.exists_coe_eq`
-/

open Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SpectralFlow.SolvableOperator (scaleMap scaleMap_embed ext_embed)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- **Weak eigenvectors are vectors.** -/
theorem IsWeakEigenvector.exists_coe_eq (hc : HasSmoothCore hT) {Q Q' : End ℝ S}
    (hQ : ∀ n, hT.IsScaleBounded n n Q) (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {m τ : ℝ}
    {x y : Completion S} (h : IsWeakEigenvector (-T + Q') m τ x y) :
    ∃ v w : S, (v : Completion S) = x ∧ (w : Completion S) = y ∧
      Q v - T v = m • v - τ • w ∧ Q w - T w = m • w + τ • v := by
  set B := scaleMap (hQ 0)
  have hB (v : S) : B v = Q v := scaleMap_embed (hQ 0) v
  have hBn (n : ℕ) (x : Completion S) :
      B ((hT.inclusion ^ n) x) = (hT.inclusion ^ n) (scaleMap (hQ n) x) := by
    refine DFunLike.congr_fun (ext_embed (hT := hT) (m := n) (f := B.comp (hT.inclusion ^ n))
      (f' := (hT.inclusion ^ n).comp (scaleMap (hQ n))) fun u => ?_) x
    simp only [ContinuousLinearMap.comp_apply, scaleMap_embed, inclusion_pow_embed_self, hB]
  have hadj (x : Completion S) (v : S) :
      ⟪x, (Q' v : Completion S)⟫ = ⟪B x, (v : Completion S)⟫ := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u => rw [hB, Completion.inner_coe, Completion.inner_coe, hQQ']
  have key {x g : Completion S}
      (h : ∀ v : S, ⟪x, (T v : Completion S)⟫ = ⟪g, (v : Completion S)⟫) :
      x = hT.inclusion (g - hT.shiftConst • x) := by
    refine Completion.denseRange_coe.eq_of_inner_left ℝ fun v => ?_
    rw [inner_inclusion, SolvableOperator.inclusion_coe, inner_sub_left, ← h,
      real_inner_smul_left, ← real_inner_smul_right, ← inner_sub_right, ← Completion.coe_smul,
      ← Completion.coe_sub, ← SolvableOperator.shiftEquiv_apply, LinearEquiv.apply_symm_apply]
  unfold IsWeakEigenvector at h
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Completion.coe_add, Completion.coe_neg,
    inner_add_right, inner_neg_right, hadj] at h
  have hx := key (x := x) (g := B x - m • x + τ • y) fun v => by
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    linarith [(h v).1]
  have hy := key (x := y) (g := B y - m • y - τ • x) fun v => by
    simp only [inner_sub_left, real_inner_smul_left]
    linarith [(h v).2]
  have hn (n : ℕ) : x ∈ (hT.inclusion ^ n).range ∧ y ∈ (hT.inclusion ^ n).range := by
    induction n with
    | zero => exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    | succ n ih =>
      have h1 {x : Completion S} : x ∈ (hT.inclusion ^ n).range → B x ∈ (hT.inclusion ^ n).range :=
        fun ⟨u, hu⟩ => ⟨scaleMap (hQ n) u, (hBn n u).symm.trans (congrArg B hu)⟩
      have h2 {x g : Completion S} (hx : x = hT.inclusion g) (hg : g ∈ (hT.inclusion ^ n).range) :
          x ∈ (hT.inclusion ^ (n + 1)).range := by
        obtain ⟨u, rfl⟩ := hg
        exact ⟨u, (congrArg (fun f => f u) (pow_succ' hT.inclusion n)).trans hx.symm⟩
      have h3 {x : Completion S} (c : ℝ) := (hT.inclusion ^ n).range.smul_mem (x := x) c
      have h4 {x y : Completion S} := (hT.inclusion ^ n).range.sub_mem (x := x) (y := y)
      exact ⟨h2 hx (h4 (Submodule.add_mem _ (h4 (h1 ih.1) (h3 _ ih.1)) (h3 _ ih.2)) (h3 _ ih.1)),
        h2 hy (h4 (h4 (h4 (h1 ih.2) (h3 _ ih.2)) (h3 _ ih.1)) (h3 _ ih.2))⟩
  obtain ⟨v, rfl⟩ := hc x fun n => (hn n).1
  obtain ⟨w, rfl⟩ := hc y fun n => (hn n).2
  simp only [hB, Completion.inner_coe] at h
  refine ⟨v, w, rfl, rfl, ?_, ?_⟩
  · refine ext_inner_right ℝ fun u => ?_
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    linarith [(h u).1, hT.isSymmetric v u]
  · refine ext_inner_right ℝ fun u => ?_
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith [(h u).2, hT.isSymmetric w u]

end FurtherProofs.InstantonKnot

end
