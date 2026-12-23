/-
Terms of evolution equations which depend on two times, with derivatives that may lose orders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.OrderBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DiagonalPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionDifference

/-!
# Sliding terms

The terms of an evolution equation may depend on two times, which run with the same speed from
different beginnings and may be infinite.  If the terms are continuous in both times as operators of
order zero and bounded in every order, then the equations look like each other where their times
are near: solutions converge in every order if their square means and the right hand sides do.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSlidingTerm hT k B`: the terms `k p q` for `p` and `q` in
  `[-∞, ∞]` and their extensions `B (p, q)`.
* `FurtherProofs.InstantonKnot.orderSize hT n`: the norm of order `n`.

## Main result

* `FurtherProofs.InstantonKnot.IsSlidingTerm.looksLike`: equations with near times.
-/

open Filter Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {k : EReal → EReal → End ℝ S}
  {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)}

/-- The terms `k p q` for two times in `[-∞, ∞]` have extensions `B (p, q)` which depend
continuously on the times.  They have order zero along the diagonals and are bounded in every order.
-/
structure IsSlidingTerm (hT : SolvableOperator T) (k : EReal → EReal → End ℝ S)
    (B : C(EReal × EReal, Completion S →L[ℝ] Completion S)) : Prop where
  isOrderZero (p q : EReal) : IsOrderZero hT (fun t => k (t + p) (t + q)) (diagonal B p q)
  exists_norm_embed_le (n : ℕ) : ∃ C, ∀ p q v, ‖hT.embed n (k p q v)‖ ≤ C * ‖hT.embed n v‖

variable (hT) in
/-- The norm of order `n`. -/
def orderSize (n : ℕ) : Seminorm ℝ S :=
  (normSeminorm ℝ (Completion S)).comp (hT.embed n)

namespace IsSlidingTerm

variable (h : IsSlidingTerm hT k B)

include h

/-- **Terms with near times** are near each other on bounded intervals, in every order. -/
private theorem eventually_norm_embed_sub_lt {x : ℝ → S} (n : ℕ)
    (hx : Continuous fun t => hT.embed (2 * n) (x t)) {ε : ℝ} (hε : 0 < ε) (p₀ q₀ : EReal) (R : ℝ) :
    ∀ᶠ z in 𝓝 (p₀, q₀), ∀ t ∈ Icc (-R) R,
      ‖hT.embed n (k (t + z.1) (t + z.2) (x t) - k (t + p₀) (t + q₀) (x t))‖ < ε := by
  obtain ⟨C, hC⟩ := h.exists_norm_embed_le (2 * n)
  have hx0 : Continuous fun t => (x t : Completion S) :=
    ((hT.inclusion ^ (2 * n)).continuous.comp hx).congr fun t => inclusion_pow_embed_self hT _ _
  have hc (π : EReal × EReal → EReal) (hπ : Continuous π) :
      Continuous fun z : (EReal × EReal) × ℝ => (z.2 : EReal) + π z.1 :=
    continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (g := fun a : EReal × EReal => a.1 + a.2)
        (f := fun z : (EReal × EReal) × ℝ => ((z.2 : EReal), π z.1))
        (EReal.continuousAt_add (.inl (EReal.coe_ne_top z.2)) (.inl (EReal.coe_ne_bot z.2)))
        ((continuous_coe_real_ereal.comp continuous_snd).prodMk
          (hπ.comp continuous_fst)).continuousAt
  let g (z : (EReal × EReal) × ℝ) : Completion S := B (z.2 + z.1.1, z.2 + z.1.2) (x z.2)
  have hg : Continuous g := (B.continuous.comp ((hc _ continuous_fst).prodMk
    (hc _ continuous_snd))).clm_apply (hx0.comp continuous_snd)
  have h1 (p q : EReal) (t : ℝ) :
      B (t + p, t + q) (x t) = (k (t + p) (t + q) (x t) : Completion S) :=
    (h.isOrderZero p q).apply_coe t (x t)
  have h2 : Continuous fun z : (EReal × EReal) × ℝ =>
      ‖g z - g ((p₀, q₀), z.2)‖ * (2 * (C * ‖hT.embed (2 * n) (x z.2)‖)) :=
    (hg.sub (hg.comp (continuous_const.prodMk continuous_snd))).norm.mul
      (((hx.comp continuous_snd).norm.const_mul C).const_mul 2)
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  filter_upwards [h2.continuousAt.eventually_lt (x₀ := ((p₀, q₀), t)) continuousAt_const
    (by simpa using pow_pos hε 2)] with z hz
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ((norm_embed_sq_le n _).trans_lt (lt_of_le_of_lt
    (mul_le_mul (le_of_eq ?_) ?_ (norm_nonneg _) (norm_nonneg _)) hz))
  · rw [← Completion.norm_coe, Completion.coe_sub]
    exact congrArg norm (congrArg₂ (· - ·) (h1 z.1.1 z.1.2 z.2).symm (h1 p₀ q₀ z.2).symm)
  · rw [map_sub, two_mul (C * _)]
    exact (norm_sub_le _ _).trans (add_le_add (hC (z.2 + z.1.1) (z.2 + z.1.2) (x z.2))
      (hC (z.2 + p₀) (z.2 + q₀) (x z.2)))

/-- **Equations with near times** look like each other in every order. -/
theorem looksLike (hc : HasSmoothCore hT) (n : ℕ) {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → S} (hΦ : ∀ u m, ContDiff ℝ ∞ fun t => hT.embed m (Φ u t))
    {D : EReal → EReal → X → X}
    (hD : ∀ p q (v w : U), D p q v = w → SolvesPath T (fun t => k (t + p) (t + q)) (Φ w) (Φ v))
    {l : Filter ι} {p q c : ι → ℝ} {p₀ q₀ : EReal} (r : ι → ℝ)
    (hp : Tendsto (fun i => ((p i + c i : ℝ) : EReal)) l (𝓝 p₀))
    (hq : Tendsto (fun i => ((q i + c i : ℝ) : EReal)) l (𝓝 q₀)) :
    LooksLike Φ (orderSize hT n) l (fun i => D (p i) (q i)) c r U (D p₀ q₀) := by
  choose M hM using h.exists_norm_embed_le
  obtain ⟨C, hC, hC'⟩ := exists_norm_embed_le_of_solvesPath hc (∑ j ∈ Finset.range (n + 1), |M j|) n
  intro w w₁ hw hw₁ u g hu hnorm hg t₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < ε / (2 * (C + 1)) := by positivity
  filter_upwards [hu, hnorm.eventually_le (|t₀| + 1) hη, hg.eventually_le (|t₀| + 1) (half_pos hη),
    (hp.prodMk_nhds hq).eventually (h.eventually_norm_embed_sub_lt n (hΦ w (2 * n)).continuous
      (half_pos hη) p₀ q₀ (|t₀| + 1))] with i hu h1 h2 h3
  have hcast (t : ℝ) (f : ι → ℝ) :
      ((t + c i : ℝ) : EReal) + f i = t + ((f i + c i : ℝ) : EReal) := by
    rw [← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring
  have h4 := hC' (t := t₀) (m := ε / (2 * (C + 1))) (fun j hj s v => ?_) (fun j => ?_)
    ((hD _ _ _ _ hu).smul_sub (hD _ _ _ _ hw₁) (r i) (c i)) fun s hs => ?_
  · rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
    refine (h4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      hη.le)).trans_lt ?_
    have h7 : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by field_simp
    linarith
  · exact (hM j _ _ v).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))) (norm_nonneg _))
  · simp only [map_sub, map_smul]
    exact (((hΦ (u i) j).comp (contDiff_id.add contDiff_const)).const_smul (r i)).sub (hΦ w j)
  · have h4 : s ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) := abs_le.1 (by
      linarith [abs_sub_abs_le_abs_sub s t₀])
    refine ⟨h1 s h4, ?_⟩
    rw [map_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (h2 s h4) ?_).trans_eq (add_halves _))
    rw [hcast, hcast]
    exact (h3 s h4).le

end IsSlidingTerm

end FurtherProofs.InstantonKnot
