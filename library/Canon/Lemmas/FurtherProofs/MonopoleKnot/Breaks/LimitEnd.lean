/-
The limit of a sequence of monopoles at an end where trajectories are lost.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.EndPieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Rest
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying

/-!
# The limit at an end

A sequence of monopoles on an end with regular data tends to a broken trajectory.  The limit of the
sequence on compact sets is the first piece of it, so it tends exponentially to the first of the
monopoles between the pieces.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.exists_isAsymptotic`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T}
  {u : ℕ → M → PairSpace} {a : M → PairSpace} (hu : ∀ p, Tendsto (fun n => u n p) atTop (𝓝 (a p)))
include hu

/-- The slices of a limit of pairs are the limits of the slices. -/
theorem Neck.time_slice_eq_of_tendsto (N : S.Neck) {t : ℝ}
    {z : ℕ → MonopoleFloer.Field N.datum.Slice} {x : MonopoleFloer.Field N.datum.Slice}
    (hz : ∀ n, N.time (u n) t = 0 ∧ N.slice (u n) t = z n ∧ IsSmoothField (z n))
    (hx : IsSmoothField x)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, fieldNorm N.datum.frame 2 (z n - x) ≤ ε) :
    N.time a t = 0 ∧ N.slice a t = x := by
  obtain ⟨C, hC, h1⟩ := exists_norm_le_fieldNorm N.datum.isLocalFrameOn
  have h2 (n : ℕ) : N.time (u n - a) t = -N.time a t ∧ N.slice (u n - a) t = z n - N.slice a t := by
    have h3 := N.time_slice_add (u n - a) a t
    rw [sub_add_cancel, (hz n).1, (hz n).2.1] at h3
    exact ⟨eq_neg_of_add_eq_zero_left h3.1.symm, eq_sub_of_add_eq h3.2.symm⟩
  have h3 (y : N.datum.Slice) : Tendsto (fun n => (z n).1 y) atTop (𝓝 (x.1 y)) ∧
      Tendsto (fun n => (z n).2 y) atTop (𝓝 (x.2 y)) := by
    have h3 (n : ℕ) := h1 (z n - x) (isSmoothField_sub (hz n).2.2 hx) y
    have h4 := (tendsto_fieldNorm_zero h).const_mul C
    rw [mul_zero] at h4
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (h3 n).1) h4), tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h3 n).2) h4)⟩
  have h4 (y : N.datum.Slice) : N.time a t y ^ 2 +
      (∑ i, (x.1 y i - (N.slice a t).1 y i) ^ 2) / 4 + ‖x.2 y - (N.slice a t).2 y‖ ^ 2 = 0 := by
    refine tendsto_nhds_unique (f := fun n => ‖(u n - a) (N.map (t, y))‖ ^ 2) (l := atTop) ?_ ?_
    · simp only [N.norm_sq_map, h2]
      simp only [Pi.neg_apply, neg_sq]
      exact (tendsto_const_nhds.add ((tendsto_finsetSum _ fun i _ =>
        ((tendsto_pi_nhds.1 (h3 y).1 i).sub_const _).pow 2).div_const 4)).add
          (((h3 y).2.sub_const _).norm.pow 2)
    · have h5 := (tendsto_iff_norm_sub_tendsto_zero.1 (hu (N.map (t, y)))).pow 2
      rwa [zero_pow two_ne_zero] at h5
  have h5 (y : N.datum.Slice) : N.time a t y ^ 2 = 0 ∧
      ∑ i, (x.1 y i - (N.slice a t).1 y i) ^ 2 = 0 ∧ ‖x.2 y - (N.slice a t).2 y‖ ^ 2 = 0 := by
    have h6 := sq_nonneg (N.time a t y)
    have h7 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (x.1 y i - (N.slice a t).1 y i)
    have h8 := sq_nonneg ‖x.2 y - (N.slice a t).2 y‖
    refine ⟨?_, ?_, ?_⟩ <;> linarith [h4 y]
  refine ⟨funext fun y => sq_eq_zero_iff.1 (h5 y).1, Prod.ext (funext fun y => funext fun i => ?_)
    (funext fun y => (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (h5 y).2.2))).symm)⟩
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 (h5 y).2.1 i
    (Finset.mem_univ i)
  exact (sub_eq_zero.1 (sq_eq_zero_iff.1 h6)).symm

omit hu in
/-- **Trajectories on an end** which tend to a zero of the gradient do so exponentially. -/
theorem End.exists_isAsymptotic {e : S.End} (he : e.datum.IsRegular)
    {z : ℝ → MonopoleFloer.Field e.datum.Slice} {b c r : ℝ} (hz : IsSmoothFamily z)
    (hf : IsFlowOn e.datum.isLocalFrameOn e.datum.field (fun _ => e.datum.perturbation)
      {t | b ≤ e.sign * t} fun t => z (e.sign * t)) {x : MonopoleFloer.Field e.datum.Slice}
    (hx : IsStationary e.datum.isLocalFrameOn e.datum.field e.datum.perturbation x)
    (h : TendsToField e.datum.frame atTop z x)
    (ha : ∀ t ≥ r, e.time a (e.sign * t) = 0 ∧ e.slice a (e.sign * t) = z (t - c)) :
    ∃ δ > 0, e.IsAsymptotic a x r δ := by
  have h0 := he.isMorse.isMorseAt x (mem_univ x) hx
  obtain ⟨δ, hδ, h1⟩ := h0.exists_pathNormNat_sub_le_of_tendsToField
    e.datum.contMDiff_field e.datum.field_ne_zero e.datum.isTame e.sign_mul_self hz hf h
  refine ⟨δ, hδ, fun t ht => ?_, fun k => ?_⟩
  · have h2 := (ha _ ht.le).1
    rwa [← mul_assoc, e.sign_mul_self, one_mul] at h2
  · obtain ⟨C, hC⟩ := h1 k (r - c)
    refine ⟨C * Real.exp (δ * c), fun s hs => ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    refine (pathNormNat_congr k fun t ht => ?_).trans_le
      ((hC (s - c) (by linarith)).trans_eq (by ring_nf))
    filter_upwards [lt_mem_nhds (show r - s < t by linarith [ht.1])] with q hq
    rw [(ha _ (by linarith)).2, sub_add_eq_add_sub]

/-- **The limit on compact sets** tends exponentially to the first of the pairs between the
pieces. -/
theorem End.IsBrokenLimit.exists_isAsymptotic {e : S.End} {t₀ : ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice} {m : ℕ} {τ : Fin (m + 1) → ℕ → ℝ}
    {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
    {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}
    (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x) (he : e.datum.IsRegular) :
    ∃ δ > 0, e.IsAsymptotic a (x 1) t₀ δ := by
  have hw := h.isSmoothFamily 0
  refine End.exists_isAsymptotic he (b := 0) hw ⟨(h.isFlowOn_piece 0).1, fun t ht =>
    (h.isFlowOn_piece 0).2 t fun _ => ht⟩ (h.isStationary he 0) (h.tendsToField_atTop 0)
      (c := t₀) fun t ht => ?_
  refine e.time_slice_eq_of_tendsto hu (z := fun n => z n t) (fun n => ⟨h.time_eq_zero n t ht
    le_top, h.slice_eq n t ht le_top, isSmoothField_slice (h.isSmoothFamily_path n) t⟩)
    (isSmoothField_slice hw _) fun ε hε => ?_
  have h1 (s : ℝ) (hs : 0 ≤ s) : s ∈ {s | ∀ᶠ n in atTop, τ 0 n + s ∈
      {s : ℝ | t₀ ≤ s ∧ (s : EReal) ≤ ⊤}} := h.eventually_mem 0 fun _ => hs
  have h2 := (h.tendsToPath 0).eventually_fieldNorm_le e.datum.isLocalFrameOn
    (fun n => isSmoothFamily_comp (h.isSmoothFamily_path n) (contDiff_const.add contDiff_id)) hw
    (h1 (t - t₀) (by linarith)) (h1 (t - t₀ + 1) (by linarith)) le_rfl 2 hε
  filter_upwards [h2] with n hn
  have h3 := hn (t - t₀) ⟨le_rfl, by linarith⟩
  rwa [h.first, add_sub_cancel] at h3

end FurtherProofs.MonopoleKnot.SpincBundle
