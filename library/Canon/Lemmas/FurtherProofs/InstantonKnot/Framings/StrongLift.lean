/-
Regularity of weak solutions for terms of order zero whose derivatives in time lose orders.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Regularity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm

/-!
# Regularity for terms which move

In the equation `v' - T v + B(t) v = f` over a solvable operator `T` let the term `B(t)` be bounded
in all high orders, uniformly in the time, and let each of its derivatives in time be bounded from
some higher order.  Such are the terms of perturbations along a path of connections.  Then a bounded
weak solution with a smooth right hand side is bounded in every order with all derivatives in time.

## Main results

* `FurtherProofs.InstantonKnot.exists_lift_of_paths`: the gain of orders.
* `FurtherProofs.InstantonKnot.exists_smooth_lift_of_lossy`: every order.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- **Gain of orders.**  A bounded solution has a lift to an order, if its right hand side has one
and the term of order zero acts on the paths of this order. -/
theorem exists_lift_of_paths {n : ℕ} {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    {L : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S)}
    (hL : ∀ g t, (hT.inclusion ^ n) (L g t) = B t ((hT.inclusion ^ n) (g t)))
    {f v : ℝ →ᵇ Completion S}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (hT.inclusion ^ n) (f t)) v) :
    ∃ u : ℝ →ᵇ Completion S, ∀ t, (hT.inclusion ^ n) (u t) = v t := by
  classical
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, hρ⟩ := exists_scaleBasis hT
  set R := hT.inclusion ^ n with hR
  set ρ : ι → ℝ := fun k => (lam k - hT.shiftConst)⁻¹ ^ n
  have hρn (k : ι) (x : Completion S) : ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫ := by
    have h (m : ℕ) (x : Completion S) : ⟪b k, (hT.inclusion ^ m) x⟫ =
        (lam k - hT.shiftConst)⁻¹ ^ m * ⟪b k, x⟫ := by
      induction m generalizing x with
      | zero => simp
      | succ m ih => rw [pow_succ' hT.inclusion, mul_apply_eq_comp, hρ, ih, pow_succ', mul_assoc]
    exact h n x
  have hρ0 (k : ι) : ρ k ≠ 0 := fun h0 => by
    have h1 : R (b k) = 0 := ext_inner (b := b) fun j => by
      rw [hρn, inner_zero_right, orthonormal_iff_ite.1 b.orthonormal]
      split_ifs with hj
      · rw [hj, h0, zero_mul]
      · rw [mul_zero]
    exact b.orthonormal.ne_zero k (hT.injective_inclusion_pow n (h1.trans (map_zero R).symm))
  -- the eigenvalues in a window are moved to its end
  set N := 4 * (‖B‖ + ‖L‖ + 1)
  have hN : 0 < N := by positivity
  obtain ⟨F, hF⟩ := hfin N
  set lam' : ι → ℝ := fun k => if k ∈ F then N else -lam k with hlam'
  have hgap (k : ι) : N ≤ |lam' k| := by
    simp only [hlam']
    split_ifs with h
    exacts [le_abs_self N, (hF k h).trans_eq (abs_neg _).symm]
  have hfin' (M : ℝ) : ∃ K : Finset ι, ∀ k ∉ K, M ≤ |lam' k| := by
    obtain ⟨K, hK⟩ := hfin M
    refine ⟨K ∪ F, fun k hk => ?_⟩
    rw [Finset.notMem_union] at hk
    simpa only [hlam', if_neg hk.2, abs_neg] using hK k hk.1
  set G := diagGreen (b := b) hN hgap hfin'
  have hG : ‖G‖ ≤ 2 / N := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hext {f : ℝ → Completion S} {v v' : ℝ →ᵇ Completion S} (h : IsSolution b lam' f v)
      (h' : IsSolution b lam' f v') : v = v' := IsSolution.ext hN hgap h h'
  set RR : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S) :=
    mulOp (BoundedContinuousFunction.const ℝ R)
  have hGR (g : ℝ →ᵇ Completion S) : G (RR g) = RR (G g) := by
    refine hext (isSolution_diagGreen hN hgap hfin' (RR g)) fun k t => ?_
    have h := (isSolution_diagGreen (b := b) hN hgap hfin' g k t).const_mul (ρ k)
    simp only [RR, mulOp_apply, BoundedContinuousFunction.const_apply, hρn]
    exact h.congr_deriv (by ring)
  set Q : Completion S →L[ℝ] Completion S :=
    ∑ k ∈ F, ((ρ k)⁻¹ * (N + lam k)) • (innerSL ℝ (b k)).smulRight (b k) with hQ
  have hRQ (k : ι) (x : Completion S) :
      ⟪b k, R (Q x)⟫ = if k ∈ F then (N + lam k) * ⟪b k, x⟫ else 0 := by
    rw [hρn, hQ]
    simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
    rw [Finset.sum_congr rfl fun j _ => by rw [mul_ite, mul_one, mul_zero, mul_ite, mul_zero],
      Finset.sum_ite_eq F k]
    split_ifs
    · rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hρ0 k), one_mul]
    · rw [mul_zero]
  set q := mulOp (BoundedContinuousFunction.const ℝ Q) v
  have hsol : v = G (RR (f + q) - mulOp B v) := by
    refine hext (f := ⇑(RR (f + q) - mulOp B v)) (fun k t => ?_)
      (isSolution_diagGreen hN hgap hfin' _)
    have h := hv (ev k) t
    simp only [toCompletion_apply, hb, LinearMap.neg_apply, LinearMap.comp_apply, heig,
      Completion.coe_smul, inner_neg_right, inner_smul_right, real_inner_comm (b k)] at h
    refine h.congr_deriv ?_
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, mulOp_apply, RR, q,
      BoundedContinuousFunction.const_apply, BoundedContinuousFunction.coe_add, Pi.add_apply,
      map_add, inner_sub_right, inner_add_right, hRQ, hlam']
    split_ifs <;> ring
  -- the equation in the order
  have hsmall {C : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S)} (hC : ‖C‖ ≤ ‖B‖ + ‖L‖) :
      ‖G ∘L C‖ ≤ 1 / 2 := by
    refine (G.opNorm_comp_le C).trans ((mul_le_mul hG hC (norm_nonneg C) (by positivity)).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    linarith [norm_nonneg B, norm_nonneg L]
  have hL1 : ‖-(G ∘L L)‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg]
    exact (hsmall (le_add_of_nonneg_left (norm_nonneg B))).trans_lt (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u + G (L u) = G (f + q) := by
    have h := congrArg (fun C : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S) => C (G (f + q)))
      (Units.oneSub (-(G ∘L L)) hL1).mul_inv
    refine ⟨(↑(Units.oneSub (-(G ∘L L)) hL1)⁻¹ :
      (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S)) (G (f + q)), ?_⟩
    rwa [Units.val_oneSub, sub_neg_eq_add, mul_apply_eq_comp, add_apply] at h
  have hLR : RR (L u) = mulOp B (RR u) := BoundedContinuousFunction.ext fun t => hL u t
  have hd : RR u - v = -(G ∘L mulOp B) (RR u - v) := by
    have h1 : RR u + G (mulOp B (RR u)) = v + G (mulOp B v) := by
      rw [← hLR, hGR, ← map_add, hu, ← hGR, ← sub_eq_iff_eq_add, ← map_sub]
      exact hsol.symm
    rw [ContinuousLinearMap.comp_apply, map_sub, map_sub, neg_sub, sub_eq_sub_iff_add_eq_add,
      h1, add_comm]
  have h0 : RR u - v = 0 := norm_le_zero_iff.1 (by
    have h1 := ((G ∘L mulOp B).le_opNorm (RR u - v)).trans (mul_le_mul_of_nonneg_right
      (hsmall ((norm_mulOp_le B).trans (le_add_of_nonneg_right (norm_nonneg L)))) (norm_nonneg _))
    rw [← norm_neg, ← hd] at h1
    linarith)
  exact ⟨u, fun t => congrArg (fun g : ℝ →ᵇ Completion S => g t) (sub_eq_zero.1 h0)⟩

/-- Operators which are bounded, and continuous in the time on a dense set, act on paths. -/
theorem exists_pathOperator {L : ℝ → Completion S →L[ℝ] Completion S} {C : ℝ}
    (hC : ∀ t, ‖L t‖ ≤ C) (hL : Continuous fun t => L t ∘L hT.inclusion) :
    ∃ K : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S), ∀ g t, K g t = L t (g t) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 (x : Completion S) : Continuous fun t => L t x := by
    refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
    obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x (ε / (C + 1))
      (by positivity)
    refine ⟨_, hL.clm_apply (continuous_const (y := hT.embed 1 y)), fun t => hU ?_⟩
    rw [ContinuousLinearMap.comp_apply, hT.inclusion_embed 0, hT.embed_zero, dist_eq_norm,
      ← map_sub]
    refine ((L t).le_of_opNorm_le (hC t) _).trans_lt ?_
    rw [dist_eq_norm] at hy
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' (by positivity)).1 hy)
  have h2 (g : ℝ →ᵇ Completion S) : Continuous fun t => L t (g t) := by
    refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h3 : Tendsto (fun s => C * ‖g s - g t‖ + ‖L s (g t) - L t (g t)‖) (𝓝 t) (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (g.continuous.tendsto t)).const_mul C).add
        (tendsto_iff_norm_sub_tendsto_zero.1 ((h1 (g t)).tendsto t))
    refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) h3
    rw [← sub_add_sub_cancel (L s (g s)) (L s (g t)), ← map_sub]
    exact (norm_add_le _ _).trans (add_le_add_left ((L s).le_of_opNorm_le (hC s) _) _)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun g => .ofNormedAddCommGroup (fun t => L t (g t)) (h2 g) (C * ‖g‖) fun t =>
        ((L t).le_of_opNorm_le (hC t) _).trans (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) hC0)
      map_add' := fun g g' => by ext t; simp
      map_smul' := fun c g => by ext t; simp } C fun g =>
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) fun t =>
        ((L t).le_of_opNorm_le (hC t) _).trans (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) hC0),
    fun g t => rfl⟩

/-- **Every order.**  A bounded weak solution with a smooth right hand side is bounded in every
order with all derivatives in time. -/
theorem exists_smooth_lift_of_lossy {k : ℕ} {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    {L : ℕ → ℝ → Completion S →L[ℝ] Completion S} (hLb : ∀ n, k ≤ n → ∃ C, ∀ t, ‖L n t‖ ≤ C)
    (hLs : ∀ n, k ≤ n → ∀ j, IsBddSmooth j fun t => L n t ∘L hT.inclusion ^ (j + 1))
    (hL : ∀ n, k ≤ n → ∀ t x, (hT.inclusion ^ n) (L n t x) = B t ((hT.inclusion ^ n) x))
    {q : ℝ → S} (hq : IsBddFieldPath hT q) {v : ℝ →ᵇ Completion S}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (q t : Completion S)) v) (n : ℕ) :
    ∃ u : ℝ → Completion S, (∀ t, (hT.inclusion ^ n) (u t) = v t) ∧ ∀ j, IsBddSmooth j u := by
  set R := hT.inclusion
  have hinj (a : ℕ) : Function.Injective (R ^ a) := hT.injective_inclusion_pow a
  have hadd (a b : ℕ) (x : Completion S) : (R ^ a) ((R ^ b) x) = (R ^ (a + b)) x := by
    rw [pow_add, mul_apply_eq_comp]
  have main : ∀ j m, ∃ u : ℝ → Completion S, (∀ t, (R ^ m) (u t) = v t) ∧ IsBddSmooth j u := by
    intro j
    induction j with
    | zero =>
      intro m
      obtain ⟨C, hC⟩ := hLb (m + k) (Nat.le_add_left k m)
      obtain ⟨K, hK⟩ := exists_pathOperator hT hC
        (by simpa using (hLs (m + k) (Nat.le_add_left k m) 0).continuous)
      obtain ⟨Cq, hCq⟩ := (hq (m + k) 0).exists_bound
      obtain ⟨u, hu⟩ := exists_lift_of_paths hT (n := m + k) (L := K)
        (fun g t => by rw [hK]; exact hL (m + k) (Nat.le_add_left k m) t (g t))
        (f := .ofNormedAddCommGroup _ (hq (m + k) 0).continuous Cq hCq)
        (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          inclusion_pow_embed_self] using hv)
      exact ⟨fun t => (R ^ k) (u t), fun t => (hadd m k (u t)).trans (hu t),
        IsBddSmooth.map (j := 0) ⟨u.continuous, ‖u‖, u.norm_coe_le_norm⟩ (R ^ k)⟩
    | succ j ih =>
      intro m
      have hk : k ≤ m + k := Nat.le_add_left k m
      obtain ⟨u, hu, huj⟩ := ih (m + k)
      obtain ⟨u₁, hu₁, hu₁j⟩ := ih (m + k + 1)
      obtain ⟨w, hw, hwj⟩ := ih (m + k + (j + 1))
      have hwu (t : ℝ) : (R ^ (j + 1)) (w t) = u t :=
        hinj (m + k) ((hadd (m + k) (j + 1) (w t)).trans ((hw t).trans (hu t).symm))
      set g := fun t => hT.embed (m + k) (q t) + (u₁ t + hT.shiftConst • R (u₁ t)) -
        (L (m + k) t ∘L R ^ (j + 1)) (w t) with hg
      have hgj : IsBddSmooth j g := ((hq (m + k) j).add (hu₁j.add
        (hu₁j.map (hT.shiftConst • R)))).sub ((hLs (m + k) hk j).clmApply hwj)
      have hd : ∀ t, HasDerivAt u (g t) t := hasDerivAt_of_weak Completion.denseRange_coe
        (i := toCompletion) (hinj (m + k)) hgj.continuous fun φ t => by
          simp only [hu]
          refine (hv φ t).congr_deriv ?_
          have h1 : ⟪v t, ((T φ : S) : Completion S)⟫ =
              ⟪(R ^ (m + k)) (u₁ t + hT.shiftConst • R (u₁ t)), (φ : Completion S)⟫ := by
            have h2 : ((T φ : S) : Completion S) =
                ((hT.shiftEquiv φ : S) : Completion S) + hT.shiftConst • (φ : Completion S) := by
              rw [← Completion.coe_smul, ← Completion.coe_add, SolvableOperator.shiftEquiv_apply,
                sub_add_cancel]
            have h3 (x : Completion S) :
                ⟪R x, ((hT.shiftEquiv φ : S) : Completion S)⟫ = ⟪x, (φ : Completion S)⟫ := by
              rw [inner_inclusion hT, SolvableOperator.inclusion_coe, LinearEquiv.symm_apply_apply]
            rw [h2, ← hu₁ t, pow_succ', mul_apply_eq_comp, inner_add_right, h3, map_add,
              map_smul, inner_add_left, inner_smul_right, real_inner_smul_left,
              ← mul_apply_eq_comp (R ^ (m + k)), ← pow_succ, pow_succ', mul_apply_eq_comp]
          have h4 : (R ^ (m + k)) (hT.embed (m + k) (q t)) = (q t : Completion S) :=
            inclusion_pow_embed_self hT (m + k) (q t)
          simp only [hg, ContinuousLinearMap.comp_apply, hwu, map_add (R ^ (m + k)),
            map_sub (R ^ (m + k)), hL (m + k) hk, hu, h4, inner_sub_left,
            inner_add_left, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
            inner_neg_right, h1]
          ring
      exact ⟨fun t => (R ^ k) (u t), fun t => (hadd m k (u t)).trans (hu t),
        IsBddSmooth.map (j := j + 1) ⟨huj.exists_bound, g, hd, hgj⟩ (R ^ k)⟩
  obtain ⟨u, hu, -⟩ := main 0 n
  refine ⟨u, hu, fun j => ?_⟩
  obtain ⟨u', hu', hj⟩ := main j n
  rwa [show u = u' from funext fun t => hinj n ((hu t).trans (hu' t).symm)]

end FurtherProofs.InstantonKnot
