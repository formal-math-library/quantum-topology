/-
Lower bounds for `d/dt + T + Q` on paths, where `Q` is any bounded operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathPlancherel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathBound
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Weights for operators which are not symmetric

Let `T` be a regular operator on an inner product space and let `Q` be bounded, with a formal
adjoint `Q'`.  The operator `d/dt + T + Q - m` and its formal adjoint are bounded below on paths
with compact support if no eigenvalue of `T + Q` has the real part `m`.  This holds for all small
`m` except perhaps zero.

## Main definition

* `FurtherProofs.InstantonKnot.IsWeakEigenvector`: complex eigenvectors in the completion.

## Main results

* `FurtherProofs.InstantonKnot.exists_isPathBounded`: the lower bounds.
* `FurtherProofs.InstantonKnot.exists_isPathBounded_sub_smul`: the lower bounds for small weights.
-/

open Module Set UniformSpace
open FarTopology.InstantonClosed.Cylinder
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q Q' : End ℝ S} {C : ℝ}

/-- The vectors `x` and `y` are the real and the imaginary part of a weak solution of
`L w = (m + i ω) w`, where `L'` is the formal adjoint of `L`. -/
def IsWeakEigenvector (L' : End ℝ S) (m ω : ℝ) (x y : Completion S) : Prop :=
  ∀ v : S, ⟪x, (L' v : Completion S)⟫ = m * ⟪x, (v : Completion S)⟫ - ω * ⟪y, (v : Completion S)⟫ ∧
    ⟪y, (L' v : Completion S)⟫ = m * ⟪y, (v : Completion S)⟫ + ω * ⟪x, (v : Completion S)⟫

/-- A bounded operator on the completion, with its adjoint. -/
private theorem exists_completion (hQ : ∀ u, ‖Q u‖ ≤ C * ‖u‖) (hQQ' : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q' v⟫) :
    ∃ B : Completion S →L[ℝ] Completion S, (∀ u : S, B u = Q u) ∧
      ∀ u : S, ContinuousLinearMap.adjoint B u = Q' u := by
  have h1 (u : S) : (Q.mkContinuous C hQ).completion (u : Completion S) = Q u :=
    ContinuousLinearMap.completion_apply_coe _ u
  refine ⟨(Q.mkContinuous C hQ).completion, h1, fun u => ?_⟩
  refine Completion.denseRange_coe.eq_of_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, h1, Completion.inner_coe, Completion.inner_coe, hQQ']

variable {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {e : ι → S} {lam : ι → ℝ}

section

variable (hb : ∀ k, (e k : Completion S) = b k) (he : ∀ k, T (e k) = lam k • e k)
include hb he

private theorem isDiagonal_coe (hT : T.IsSymmetric) (u : S) :
    IsDiagonal b lam u (T u) := fun k => by
  rw [← hb, Completion.inner_coe, Completion.inner_coe, ← hT, he, real_inner_smul_left]

variable {B : Completion S →L[ℝ] Completion S}
  (hB : ∀ u : S, ContinuousLinearMap.adjoint B u = Q' u)
include hB

/-- Weak eigenvectors in the coefficients of an eigenbasis of `T`. -/
theorem isWeakEigenvector_iff (hT : T.IsSymmetric) {m ω : ℝ} {x y : Completion S} :
    IsWeakEigenvector (T + Q') m ω x y ↔ ∃ p q, IsDiagonal b lam x p ∧ IsDiagonal b lam y q ∧
      p + B x = m • x - ω • y ∧ q + B y = m • y + ω • x := by
  have h1 (x : Completion S) (v : S) :
      ⟪x, ((T + Q') v : S)⟫ = ⟪x, (T v : Completion S)⟫ + ⟪B x, (v : Completion S)⟫ := by
    rw [LinearMap.add_apply, Completion.coe_add, inner_add_right, ← hB,
      ContinuousLinearMap.adjoint_inner_right]
  refine ⟨fun h => ⟨m • x - ω • y - B x, m • y + ω • x - B y, fun k => ?_, fun k => ?_,
    sub_add_cancel _ _, sub_add_cancel _ _⟩, ?_⟩
  · have h2 := (h (e k)).1
    rw [h1, he, Completion.coe_smul, hb, inner_smul_right] at h2
    rw [real_inner_comm, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm x (b k)]
    linarith
  · have h2 := (h (e k)).2
    rw [h1, he, Completion.coe_smul, hb, inner_smul_right] at h2
    rw [real_inner_comm, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm y (b k)]
    linarith
  · rintro ⟨p, q, hx, hy, h2, h3⟩ v
    have h4 := isDiagonal_coe hb he hT v
    rw [h1, h1, ← hx.inner_eq h4, ← hy.inner_eq h4, ← inner_add_left, ← inner_add_left, h2, h3]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, and_self]

end

/-- The lower bound for an operator whose coefficients are known. -/
private theorem IsClear.mul_integral_le [Countable ι] {B : Completion S →L[ℝ] Completion S} {c : ℝ}
    (h : IsClear b lam B c) {D : End ℝ S} (hD : ∀ k (u : S), ⟪b k, (D u : Completion S)⟫ =
      lam k * ⟪b k, (u : Completion S)⟫ + ⟪b k, B u⟫) {u u' : ℝ → S}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : Continuous u') (hDu : Continuous fun t => D (u t))
    (hs : HasCompactSupport u) : c ^ 2 * ∫ t, ‖u t‖ ^ 2 ≤ ∫ t, ‖u' t + D (u t)‖ ^ 2 := by
  have h1 : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have h2 := h.mul_integral_norm_sq_le (v := fun t => (u t : Completion S))
    (f := fun t => ((u' t + D (u t) : S) : Completion S)) (fun k t => ?_)
    ((Completion.continuous_coe S).comp (hu'.add hDu)) ((Completion.continuous_coe S).comp h1)
      (hs.comp_left (g := ((↑) : S → Completion S)) Completion.coe_zero)
  · simpa only [Completion.norm_coe] using h2
  · refine ((innerSL ℝ (b k) ∘L Completion.toComplL).hasFDerivAt.comp_hasDerivAt t
      (hu t)).congr_deriv ?_
    have h3 := hD k (u t)
    simp only [ContinuousLinearMap.comp_apply, Completion.coe_toComplL, innerSL_apply_apply,
      Completion.coe_add, inner_sub_right, inner_add_right]
    linarith

/-- **The lower bounds**, for weights which are no real parts of eigenvalues. -/
theorem exists_isPathBounded (hT : SpectralFlow.RegularOperator T) (hQ : ∀ u, ‖Q u‖ ≤ C * ‖u‖)
    (hQQ' : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q' v⟫) {M : Set ℝ} (hM : IsCompact M)
    (h : ∀ m ∈ M, ∀ ω x y, IsWeakEigenvector (T + Q') m ω x y → x = 0 ∧ y = 0) :
    ∃ c > 0, ∀ m ∈ M,
      IsPathBounded (T + Q - m • LinearMap.id) (T + Q' - m • LinearMap.id) c := by
  obtain ⟨ι, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT
  obtain ⟨B, hB, hB'⟩ := exists_completion hQ hQQ'
  obtain ⟨c, hc, h1⟩ := exists_isClear (b := b) hfin hM (B := B) fun m hm ω => by
    rintro ⟨x, y, p, q, h0, h2⟩
    exact h0 (h m hm ω x y ((isWeakEigenvector_iff hb he hB' hT.isSymmetric).2 ⟨p, q, h2⟩))
  have := countable_of_eigenvalues hfin
  have h2 (k : ι) (u : S) : ⟪b k, (T u : Completion S)⟫ = lam k * ⟪b k, (u : Completion S)⟫ :=
    isDiagonal_coe hb he hT.isSymmetric u k
  refine ⟨c, hc, fun m hm => ⟨fun v w => ?_, fun hu hu' hDu _ hs =>
    (h1 m hm).mul_integral_le (fun k u => ?_) hu hu' hDu hs, fun {u u'} hu hu' _ hDu' hs => ?_⟩⟩
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hT.isSymmetric v w, hQQ']
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, Completion.coe_sub,
      Completion.coe_add, Completion.coe_smul, inner_sub_right, inner_add_right, h2, hB]
    ring
  · have h3 := ((h1 m hm).adjoint hfin hc).neg.mul_integral_le (D := -(T + Q' - m • LinearMap.id))
      (fun k u => ?_) hu hu' hDu'.neg hs
    · simpa only [LinearMap.neg_apply, ← sub_eq_add_neg] using h3
    · have h4 : ContinuousLinearMap.adjoint (m • ContinuousLinearMap.id ℝ (Completion S))
          (u : Completion S) = m • (u : Completion S) := by
        refine ext_inner_left ℝ fun v => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, _root_.smul_apply,
          real_inner_smul_left, ContinuousLinearMap.id_apply]
      simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, _root_.neg_apply, map_sub, _root_.sub_apply,
        Completion.coe_neg, Completion.coe_sub, Completion.coe_add, Completion.coe_smul,
        inner_neg_right, inner_sub_right, inner_add_right, h2, hB', Pi.neg_apply, h4]
      ring

/-- **Small real parts of eigenvalues** vanish. -/
theorem exists_forall_isWeakEigenvector (hT : SpectralFlow.RegularOperator T)
    (hQ : ∀ u, ‖Q u‖ ≤ C * ‖u‖) (hQQ' : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q' v⟫) :
    ∃ γ > 0, ∀ m ω x y, m ≠ 0 → |m| ≤ γ → IsWeakEigenvector (T + Q') m ω x y → x = 0 ∧ y = 0 := by
  obtain ⟨ι, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT
  obtain ⟨B, hB, hB'⟩ := exists_completion hQ hQQ'
  obtain ⟨γ, hγ, h⟩ := exists_forall_not_isEigenvalueAt (b := b) hfin B
  refine ⟨γ, hγ, fun m ω x y hm hmγ hxy => by_contra fun h0 => h m ω hm hmγ ?_⟩
  obtain ⟨p, q, h1⟩ := (isWeakEigenvector_iff hb he hB' hT.isSymmetric).1 hxy
  exact ⟨x, y, p, q, h0, h1⟩

/-- **The lower bounds for small weights**, uniformly away from zero. -/
theorem exists_isPathBounded_sub_smul (hT : SpectralFlow.RegularOperator T)
    (hQ : ∀ u, ‖Q u‖ ≤ C * ‖u‖) (hQQ' : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q' v⟫) :
    ∃ γ > 0, ∀ η > 0, ∃ c > 0, ∀ m : ℝ, η ≤ |m| → |m| ≤ γ →
      IsPathBounded (T + Q - m • LinearMap.id) (T + Q' - m • LinearMap.id) c := by
  obtain ⟨γ, hγ, h⟩ := exists_forall_isWeakEigenvector hT hQ hQQ'
  refine ⟨γ, hγ, fun η hη => ?_⟩
  have hM : IsCompact {m : ℝ | η ≤ |m| ∧ |m| ≤ γ} :=
    (isCompact_closedBall (0 : ℝ) γ).of_isClosed_subset ((isClosed_le continuous_const
      continuous_abs).inter (isClosed_le continuous_abs continuous_const)) fun m hm =>
        mem_closedBall_zero_iff.2 hm.2
  obtain ⟨c, hc, h1⟩ := exists_isPathBounded hT hQ hQQ' hM fun m hm ω x y =>
    h m ω x y (abs_pos.1 (hη.trans_le hm.1)) hm.2
  exact ⟨c, hc, fun m h2 h3 => h1 m ⟨h2, h3⟩⟩

end FurtherProofs.InstantonKnot
