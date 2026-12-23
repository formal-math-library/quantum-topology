/-
Paths of operators of order zero given by their derivatives in time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath

/-!
# Operators of order zero which move

A path of operators on the smooth sections is a term of order zero of the equation on paths if it is
bounded in all high orders and its derivatives in time are bounded from each order to a lower one.

## Main results

* `FurtherProofs.InstantonKnot.isBddSmooth_of_denseRange`: paths of bounded operators with
  derivatives at the points of a dense subspace.
* `FurtherProofs.InstantonKnot.isOrderZero_of_hasDerivAt`: terms of order zero.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Operators

variable {S X Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {e : S →ₗ[ℝ] X} (he : DenseRange e)

include he

/-- Bounds of an operator on a dense subspace. -/
theorem opNorm_le_of_denseRange {f : X →L[ℝ] Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, ‖f (e u)‖ ≤ C * ‖e u‖) : ‖f‖ ≤ C :=
  f.opNorm_le_bound hC fun x => he.induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) h

/-- **Paths of bounded operators** are differentiable in norm if they have bounded derivatives at
the points of a dense subspace, one more than is asked. -/
theorem isBddSmooth_of_denseRange {L : ℕ → ℝ → X →L[ℝ] Y} (j : ℕ)
    (hd : ∀ i ≤ j, ∀ t u, HasDerivAt (fun s => L i s (e u)) (L (i + 1) t (e u)) t)
    (hb : ∀ i ≤ j + 1, ∃ C, ∀ t, ‖L i t‖ ≤ C) : IsBddSmooth j (L 0) := by
  have hlip : ∀ {M M' : ℝ → X →L[ℝ] Y}, (∀ t u, HasDerivAt (fun s => M s (e u)) (M' t (e u)) t) →
      (∃ C, ∀ t, ‖M' t‖ ≤ C) → ∃ C, 0 ≤ C ∧ ∀ s t, ‖M s - M t‖ ≤ C * |s - t| := by
    intro M M' hM hC
    obtain ⟨C, hC⟩ := hC
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine ⟨C, hC0, fun s t => opNorm_le_of_denseRange he (by positivity) fun u => ?_⟩
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => M s (e u))
      (C := C * ‖e u‖) (fun r _ => (hM r u).hasDerivWithinAt)
      (fun r _ => ((M' r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC r) (norm_nonneg _)))
      (mem_univ t) (mem_univ s)
    rw [Real.norm_eq_abs] at h
    exact h.trans_eq (by ring)
  induction j generalizing L with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := hlip (hd 0 le_rfl) (hb 1 le_rfl)
    refine ⟨continuous_iff_continuousAt.2 fun t => ?_, hb 0 (Nat.zero_le 1)⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun s => hC s t) ?_)
    have h : Continuous fun s : ℝ => C * |s - t| := by fun_prop
    simpa using h.tendsto t
  | succ j ih =>
    refine ⟨hb 0 (Nat.zero_le _), L 1, fun t => ?_,
      ih (fun i hi => hd (i + 1) (by omega)) fun i hi => hb (i + 1) (by omega)⟩
    obtain ⟨C, hC0, hC⟩ := hlip (hd 1 (by omega)) (hb 2 (by omega))
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun s => |s - t| * |s - t|)
      (Asymptotics.IsBigO.of_bound C (.of_forall fun s => ?_)) ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_abs, ← mul_assoc]
      refine opNorm_le_of_denseRange he (by positivity) fun u => ?_
      have h := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => L 0 r (e u) - (r - t) • L 1 t (e u)) (C := C * |s - t| * ‖e u‖)
        (f' := fun r => L 1 r (e u) - L 1 t (e u)) (fun r _ => ?_) (fun r hr => ?_)
        left_mem_uIcc right_mem_uIcc
      · rw [Real.norm_eq_abs, sub_self, zero_smul, sub_zero] at h
        refine (congrArg norm ?_).trans_le (h.trans_eq (by ring))
        simp only [_root_.sub_apply, _root_.smul_apply]
        abel
      · exact ((hd 0 (Nat.zero_le _) r u).sub
          (((hasDerivAt_id r).sub_const t).smul_const (L 1 t (e u)))).congr_deriv
            (by rw [one_smul]) |>.hasDerivWithinAt
      · refine ((L 1 r - L 1 t).le_opNorm (e u)).trans (mul_le_mul_of_nonneg_right
          ((hC r t).trans (mul_le_mul_of_nonneg_left ?_ hC0)) (norm_nonneg _))
        exact abs_sub_left_of_mem_uIcc hr
    · have h : Asymptotics.IsLittleO (𝓝 t) (fun s : ℝ => |s - t| * |s - t|)
          fun s => (1 : ℝ) * (s - t) := by
        refine Asymptotics.IsLittleO.mul_isBigO ?_ (Asymptotics.IsBigO.of_bound 1
          (.of_forall fun s => by rw [Real.norm_eq_abs, abs_abs, one_mul, Real.norm_eq_abs]))
        rw [Asymptotics.isLittleO_one_iff]
        have h : Continuous fun s : ℝ => |s - t| := by fun_prop
        simpa using h.tendsto t
      simpa only [one_mul] using h

end Operators

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- **Terms of order zero** from their derivatives in time. -/
theorem isOrderZero_of_hasDerivAt {K : ℕ → ℝ → End ℝ S} {k : ℕ}
    {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hB : ∀ t (u : S), B t (u : Completion S) = (K 0 t u : Completion S))
    (hd : ∀ n j t u, HasDerivAt (fun s => hT.embed n (K j s u)) (hT.embed n (K (j + 1) t u)) t)
    (hb : ∀ n, k ≤ n → ∀ j, ∃ C, ∀ t u, ‖hT.embed n (K j t u)‖ ≤ C * ‖hT.embed (n + j) u‖) :
    IsOrderZero hT (K 0) B := by
  classical
  have hs : ∀ n, k ≤ n → ∀ j t, hT.IsScaleBounded (n + j) n (K j t) := fun n hn j t =>
    (hb n hn j).imp fun C hC u => by simpa only [SolvableOperator.norm_embed] using hC t u
  set L : ℕ → ℝ → Completion S →L[ℝ] Completion S := fun n t =>
    if hn : k ≤ n then SolvableOperator.scaleMap (hs n hn 0 t) else 0
  have hL : ∀ n, k ≤ n → ∀ t u, L n t (hT.embed n u) = hT.embed n (K 0 t u) := fun n hn t u => by
    simp only [L, dif_pos hn]
    exact SolvableOperator.scaleMap_embed (hs n hn 0 t) u
  have hnorm : ∀ {a b : ℕ} {P : ℝ → End ℝ S} {C : ℝ} {Λ : ℝ → Completion S →L[ℝ] Completion S},
      (∀ t u, Λ t (hT.embed a u) = hT.embed b (P t u)) →
        (∀ t u, ‖hT.embed b (P t u)‖ ≤ C * ‖hT.embed a u‖) → ∃ C, ∀ t, ‖Λ t‖ ≤ C :=
    fun {a b P C Λ} h1 h2 => ⟨max C 0, fun t => opNorm_le_of_denseRange (hT.denseRange_embed a)
      (le_max_right _ _) fun u => (congrArg norm (h1 t u)).trans_le ((h2 t u).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))⟩
  refine ⟨hB, k, L, fun n hn => ?_, fun n hn j => ?_, fun n hn t x => ?_⟩
  · obtain ⟨C, hC⟩ := hb n hn 0
    exact hnorm (hL n hn) hC
  · set M : ℕ → ℝ → Completion S →L[ℝ] Completion S := fun i t =>
      if hi : i ≤ j + 1 then SolvableOperator.scaleMap (hs n hn i t) ∘L
        hT.inclusion ^ (j + 1 - i) else 0
    have hM : ∀ i ≤ j + 1, ∀ t u, M i t (hT.embed (n + (j + 1)) u) = hT.embed n (K i t u) :=
      fun i hi t u => by
        simp only [M, dif_pos hi, ContinuousLinearMap.comp_apply]
        rw [show n + (j + 1) = n + i + (j + 1 - i) by omega, hT.inclusion_pow_embed]
        exact SolvableOperator.scaleMap_embed (hs n hn i t) u
    have h0 : (fun t => L n t ∘L hT.inclusion ^ (j + 1)) = M 0 := funext fun t =>
      SolvableOperator.ext_embed (hT := hT) (m := n + (j + 1)) fun u => by
        rw [ContinuousLinearMap.comp_apply, hT.inclusion_pow_embed, hL n hn, hM 0 (Nat.zero_le _)]
    rw [h0]
    refine isBddSmooth_of_denseRange (hT.denseRange_embed (n + (j + 1))) j (fun i hi t u => ?_)
      fun i hi => ?_
    · rw [hM (i + 1) (by omega)]
      exact (hd n i t u).congr_of_eventuallyEq (.of_forall fun s => hM i (by omega) s u)
    · obtain ⟨C, hC⟩ := hb n hn i
      obtain ⟨D, hD0, hD⟩ := hT.exists_norm_pow_le (m := n + i) (n := n + (j + 1)) (by omega)
      refine hnorm (C := max C 0 * D) (hM i hi) fun t u => (hC t u).trans ?_
      rw [mul_assoc]
      refine mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) (le_max_right _ _)
      simpa only [SolvableOperator.norm_embed] using hD u
  · refine DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := n)
      (f := (hT.inclusion ^ n).comp (L n t)) (f' := (B t).comp (hT.inclusion ^ n)) fun u => ?_) x
    simp only [ContinuousLinearMap.comp_apply, hL n hn, inclusion_pow_embed_self, hB]

end FurtherProofs.InstantonKnot
