/-
The high modes of solutions with terms of order zero.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.HighModes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath

/-!
# The high modes of solutions

Let `x' = T x - K(t) x + f` with maps `K(t)` which are bounded in the orders zero and one.  The
product of `f` with a cut-off is the right hand side of a bounded solution `u` of the equation with
a constant instead of `K(t)`.  The modes of `x - u` with eigenvalues beyond `2 ^ j` are at most of
the size `(j + 1) / 4 ^ j`.

## Main results

* `FurtherProofs.InstantonKnot.exists_solvesPath_shift`: the solution `u`.
* `FurtherProofs.InstantonKnot.exists_norm_sub_modes_le`: the modes of the difference.
-/

open Set Filter Topology Metric Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- The coefficients of a path which solves. -/
theorem SolvesPath.isSolution {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {ev : ι → S}
    {lam : ι → ℝ} (hb : ∀ k, (ev k : Completion S) = b k) (heig : ∀ k, T (ev k) = lam k • ev k)
    (hsym : T.IsSymmetric) {K : ℝ → End ℝ S} {f p : ℝ → S} (h : SolvesPath T K f p) :
    IsSolution b (fun k => -lam k) (fun t => ((f t - K t (p t) : S) : Completion S))
      fun t => (p t : Completion S) := fun k t => by
  refine ((hasDerivAt_const t (b k)).inner ℝ (h t)).congr_deriv ?_
  simp only [inner_zero_left, add_zero, ← hb, Completion.inner_coe]
  rw [add_sub_right_comm, inner_add_right, ← hsym, heig, real_inner_smul_left]
  ring

/-- **Bounded solutions of the shifted equation** for right hand sides with compact support. -/
theorem exists_solvesPath_shift (hc : HasSmoothCore hT) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → S} {m : ℝ},
    (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t)) → HasCompactSupport f → (∀ t, ‖f t‖ ≤ m) →
      ∃ u : ℝ → S, (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (u t)) ∧
        SolvesPath T (fun _ => hT.shiftConst • LinearMap.id) f u ∧ ∀ t, ‖u t‖ ≤ C * m := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, hρ⟩ := exists_scaleBasis hT
  set c := hT.shiftConst
  have h0 (k) : c - lam k ≠ 0 := fun h => b.orthonormal.ne_zero k (by
    have h1 := hρ k (hT.shiftEquiv (ev k) : Completion S)
    rw [hT.inclusion_coe, LinearEquiv.symm_apply_apply, hb, ← neg_sub, h, neg_zero, inv_zero,
      zero_mul] at h1
    exact inner_self_eq_zero.1 h1)
  have hfin' (N) : ∃ F : Finset ι, ∀ k ∉ F, N ≤ |c - lam k| := by
    obtain ⟨F, hF⟩ := hfin (N + |c|)
    refine ⟨F, fun k hk => ?_⟩
    have h1 := abs_sub_abs_le_abs_sub (lam k) c
    rw [abs_sub_comm] at h1
    linarith [hF k hk]
  obtain ⟨μ, hμ, hgap⟩ := exists_gap h0 hfin'
  refine ⟨2 / μ, by positivity, fun {f m} hf hs hm => ?_⟩
  have hw0 (t : ℝ) : weightExponent 0 0 t = 0 := by simp [weightExponent]
  have hs' (n : ℕ) : HasCompactSupport fun t => hT.embed n (f t) :=
    hs.comp_left (map_zero _)
  have hfw : f ∈ weightedPaths hT 0 0 := fun n j => by
    simpa only [hw0, Real.exp_zero, one_smul] using
      isBddSmooth_of_hasCompactSupport (hf n) (hs' n) j
  have hfc : Continuous fun t => (f t : Completion S) := by
    simpa only [hT.embed_zero] using (hf 0).continuous
  let g : ℝ →ᵇ Completion S := BoundedContinuousFunction.ofNormedAddCommGroup _ hfc m fun t => by
    rw [Completion.norm_coe]
    exact hm t
  obtain ⟨v, hv, hvn⟩ := exists_isSolution (b := b) hμ hgap hfin' g
  let B : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    BoundedContinuousFunction.const ℝ (c • ContinuousLinearMap.id ℝ (Completion S))
  have hK : IsOrderZero hT (fun _ => c • LinearMap.id) B :=
    isOrderZero_of_isBddSmooth (k := 0) (L := fun _ _ => c • ContinuousLinearMap.id ℝ _)
      (fun t u => (Completion.coe_smul c u).symm) (fun n _ j => by
        simpa using (isBddSmooth_of_eventually_const (contDiff_const (c := (1 : ℝ)))
          (fun _ _ => rfl) (fun _ _ => rfl) j).map (ContinuousLinearMap.toSpanSingleton ℝ
            (c • ContinuousLinearMap.id ℝ (Completion S))))
      fun n _ t x => (hT.inclusion ^ n).map_smul c x
  have hw := hv.isWeak (i := toCompletion) (A := c • toCompletion - toCompletion ∘ₗ T) (e := ev) hb
    (fun k => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, heig, map_smul,
        toCompletion_apply, hb, sub_smul])
    fun φ ψ => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        toCompletion_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Completion.inner_coe, hT.isSymmetric φ ψ]
      rfl
  obtain ⟨u, hu, hup, huv⟩ := hK.exists_mem_weightedPaths hc hfw (x := v)
    ⟨v.continuous, ‖v‖, fun t => by
      simpa only [hw0, Real.exp_zero, one_smul] using v.norm_coe_le_norm t⟩
    fun φ t => (hw φ t).congr_deriv (by
      simp only [B, g, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, inner_sub_right, inner_smul_right, inner_neg_right,
        zero_apply, inner_zero_left, BoundedContinuousFunction.const_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_smul_left, conj_trivial]
      show ⟪(f t : Completion S), toCompletion φ⟫ - _ - _ = _
      ring)
  refine ⟨u, fun n => contDiff_of_forall_isBddSmooth fun j => ?_, hup, fun t => ?_⟩
  · simpa only [hw0, Real.exp_zero, one_smul] using hu n j
  · rw [← Completion.norm_coe, huv]
    refine (v.norm_coe_le_norm t).trans (hvn.trans ?_)
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      ((norm_nonneg _).trans (hm 0)) _

/-- The right hand side of a smooth solution is continuous. -/
theorem SolvesPath.continuous {K : ℝ → End ℝ S} {f p : ℝ → S} (h : SolvesPath T K f p)
    (hp : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) :
    Continuous fun t => ((f t - K t (p t) : S) : Completion S) := by
  have h0 : ContDiff ℝ ∞ fun t => (p t : Completion S) := by simpa only [hT.embed_zero] using hp 0
  have h1 : (fun t => ((f t - K t (p t) : S) : Completion S)) = fun t =>
      deriv (fun s => (p s : Completion S)) t -
        (hT.embed 1 (p t) + hT.shiftConst • hT.embed 0 (p t)) := funext fun t => by
    rw [(h t).deriv, hT.embed_apply, hT.embed_zero, pow_one, hT.shiftEquiv_apply,
      ← Completion.coe_smul, ← Completion.coe_add, ← Completion.coe_sub]
    congr 1
    abel
  rw [h1]
  exact (h0.continuous_deriv (by simp)).sub
    ((hp 1).continuous.add ((hp 0).continuous.fun_const_smul _))

variable {ι : Type} {b : HilbertBasis ι ℝ (Completion S)} {ev : ι → S} {lam : ι → ℝ}
  (hb : ∀ k, (ev k : Completion S) = b k) (heig : ∀ k, T (ev k) = lam k • ev k) {F : ℕ → Finset ι}
  (hF : ∀ j k, k ∈ F j ↔ |lam k| < 2 ^ j)

include hb heig hF

/-- **The high modes of solutions.**  Up to a solution of a simpler equation the modes of a solution
decay twice as fast as its square mean bounds say. -/
theorem exists_norm_sub_modes_le (hc : HasSmoothCore hT) {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {K : ℝ → End ℝ S} {x f : ℝ → S} {a : ℝ},
      (∀ s v, ‖K s v‖ ≤ M * ‖v‖ ∧ ‖T (K s v)‖ ≤ M * (‖v‖ + ‖T v‖)) →
      (∀ n, ContDiff ℝ ∞ fun s => hT.embed n (x s)) →
      (∀ n, ContDiff ℝ ∞ fun s => hT.embed n (f s)) → SolvesPath T K f x →
      (∀ s, |s| ≤ 1 → ‖x s‖ ≤ a ∧ ‖f s‖ ≤ a) →
        ∃ (θ : ℝ → ℝ) (u : ℝ → S), (∀ s, θ s ∈ Icc 0 1) ∧
          (∀ n, ContDiff ℝ ∞ fun s => hT.embed n (u s)) ∧
          SolvesPath T (fun _ => hT.shiftConst • LinearMap.id) (fun s => θ s • f s) u ∧
          (∀ s, ‖u s‖ ≤ C * a) ∧ ‖x 0 - u 0‖ ≤ C * a ∧
          ∀ j : ℕ, ‖x 0 - u 0 - modes ev (F j) (x 0 - u 0)‖ ≤ C * a * (j + 1) / 4 ^ j := by
  set c := hT.shiftConst
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_sub_cut_le b (fun k => -lam k) one_pos
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_sub_cut_le b (fun k => -lam k) one_half_pos
  obtain ⟨C₃, hC₃, h₃⟩ := exists_solvesPath_shift hc
  set A₁ := (1 + C₁) * (2 + M)
  set A₂ := C₁ * (1 + (|c| + 1) * C₃)
  set A₃ := 3 * M * A₁ + |c| * A₂ + A₁ + A₂
  refine ⟨C₂ * A₃ + 1 + C₃, by positivity, fun {K x f a} hK hx hf hs ha => ?_⟩
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (by simp)).1
  have hF' (j : ℕ) (k) (hk : k ∉ F j) : (2 : ℝ) ^ j ≤ |-lam k| := by
    rw [abs_neg]
    exact not_lt.1 fun h => hk ((hF j k).2 h)
  have htail (j : ℕ) (y : Completion S) : ‖y - cut b (F j) y‖ ≤ ‖y‖ := norm_sub_cut_le_self _ _
  have hcx : Continuous fun t => (x t : Completion S) := by
    simpa only [hT.embed_zero] using (hx 0).continuous
  -- the modes of the solution
  have hx₁ (s : ℝ) (hs' : |s| ≤ 1 / 2) (j : ℕ) :
      ‖x s - modes ev (F j) (x s)‖ ≤ A₁ * a / 2 ^ j := by
    rw [norm_sub_modes hb]
    refine (h₁ (F j) (hs.isSolution hb heig hT.isSymmetric) (hs.continuous hx) hcx (by positivity)
      (hF' j) (a := (2 + M) * a) (fun r hr => ⟨(htail j _).trans ?_, (htail j _).trans ?_⟩) s
        hs').trans ?_
    · rw [Completion.norm_coe]
      refine (norm_sub_le _ _).trans ((add_le_add (ha r hr).2 ((hK r _).1.trans
        (mul_le_mul_of_nonneg_left (ha r hr).1 hM))).trans ?_)
      nlinarith
    · rw [Completion.norm_coe]
      refine (ha r hr).1.trans ?_
      nlinarith [mul_nonneg hM ha0]
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ha0
  have hK₁ (s : ℝ) (hs' : |s| ≤ 1 / 2) (j : ℕ) :
      ‖K s (x s) - modes ev (F j) (K s (x s))‖ ≤ 3 * M * (A₁ * a) * (j + 1) / 2 ^ j := by
    refine norm_sub_modes_apply_le hb heig hF hT.isSymmetric hM (fun v => (hK s v).1)
      (fun v => (hK s v).2) (hx₁ s hs') ((ha s (by linarith)).1.trans ?_) j
    refine le_mul_of_one_le_left ha0 ?_
    nlinarith [mul_nonneg hC₁.le hM]
  -- the solution of the simpler equation
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, one_half_pos, one_half_lt_one⟩
  have hχ (s : ℝ) : ‖χ s • f s‖ ≤ a := by
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    rcases le_or_gt |s| 1 with h | h
    · exact (mul_le_mul χ.le_one (ha s h).2 (norm_nonneg _) zero_le_one).trans_eq (one_mul a)
    · rw [χ.zero_of_le_dist (by simpa using h.le), zero_mul]
      exact ha0
  obtain ⟨u, hu, hup, hub⟩ := h₃ (f := fun s => χ s • f s) (m := a)
    (fun n => by simpa only [map_smul] using χ.contDiff.fun_smul (hf n))
    χ.hasCompactSupport.smul_right hχ
  have hcu : Continuous fun t => (u t : Completion S) := by
    simpa only [hT.embed_zero] using (hu 0).continuous
  have hg₂ (s : ℝ) : ‖χ s • f s - c • u s‖ ≤ (1 + |c| * C₃) * a := by
    refine (norm_sub_le _ _).trans ((add_le_add (hχ s) ((norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hub s) (norm_nonneg c)))).trans_eq ?_)
    rw [Real.norm_eq_abs]
    ring
  have hu₁ (s : ℝ) (hs' : |s| ≤ 1 / 2) (j : ℕ) : ‖u s - modes ev (F j) (u s)‖ ≤ A₂ * a / 2 ^ j := by
    rw [norm_sub_modes hb]
    refine (h₁ (F j) (hup.isSolution hb heig hT.isSymmetric) (hup.continuous hu) hcu (by positivity)
      (hF' j) (a := (1 + (|c| + 1) * C₃) * a) (fun r hr => ⟨(htail j _).trans ?_,
        (htail j _).trans ?_⟩) s hs').trans_eq (by rw [mul_assoc])
    · rw [Completion.norm_coe]
      exact (hg₂ r).trans (mul_le_mul_of_nonneg_right (by linarith) ha0)
    · rw [Completion.norm_coe]
      refine (hub r).trans (mul_le_mul_of_nonneg_right ?_ ha0)
      nlinarith [mul_nonneg (abs_nonneg c) hC₃]
  -- the difference
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  refine ⟨χ, u, fun s => ⟨χ.nonneg, χ.le_one⟩, hu, hup, fun s => (hub s).trans ?_,
    (norm_sub_le _ _).trans ((add_le_add (ha 0 (by simp)).1 (hub 0)).trans ?_), fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ha0
  · nlinarith [mul_nonneg (mul_nonneg hC₂.le (show 0 ≤ A₃ by positivity)) ha0]
  have hj0 : 0 ≤ (j : ℝ) := j.cast_nonneg
  have hj : 0 ≤ (j : ℝ) + 1 := by positivity
  have hcut (y z : Completion S) : y - z - cut b (F j) (y - z) =
      (y - cut b (F j) y) - (z - cut b (F j) z) := by
    rw [map_sub]
    abel
  have hz := (hs.isSolution hb heig hT.isSymmetric).sub (hup.isSolution hb heig hT.isSymmetric)
  have h := h₂ (F j) hz ((hs.continuous hx).sub (hup.continuous hu)) (hcx.sub hcu)
    (by positivity) (hF' j) (a := A₃ * a * (j + 1) / 2 ^ j) (fun r hr => ⟨?_, ?_⟩) 0 (by norm_num)
  · rw [norm_sub_modes hb, Completion.coe_sub]
    refine h.trans ?_
    rw [← mul_div_assoc, div_div, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, ← mul_assoc,
      ← mul_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ ha0) (by positivity)) (by positivity)
    linarith
  · have h1 : χ r = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hr)
    have h2 : ((fun t => ((f t - K t (x t) : S) : Completion S)) - fun t =>
        ((χ t • f t - (c • LinearMap.id : End ℝ S) (u t) : S) : Completion S)) r =
          c • (u r : Completion S) - (K r (x r) : Completion S) := by
      rw [Pi.sub_apply, ← Completion.coe_sub, ← Completion.coe_smul, ← Completion.coe_sub, h1]
      congr 1
      simp
    rw [h2, hcut, map_smul, ← smul_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, ← norm_sub_modes hb, ← norm_sub_modes hb, Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hu₁ r hr j) (abs_nonneg c))
      (hK₁ r hr j)).trans ?_
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) hA₂) ha0) hj0,
      mul_nonneg (mul_nonneg hA₁ ha0) hj, mul_nonneg (mul_nonneg hA₂ ha0) hj]
  · rw [Pi.sub_apply, hcut]
    refine (norm_sub_le _ _).trans ?_
    rw [← norm_sub_modes hb, ← norm_sub_modes hb]
    refine (add_le_add (hx₁ r hr j) (hu₁ r hr j)).trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hA₁ ha0) hj0,
      mul_nonneg (mul_nonneg hA₂ ha0) hj0,
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) hA₂) ha0) hj,
      mul_nonneg (mul_nonneg (mul_nonneg hM hA₁) ha0) hj]

end FurtherProofs.InstantonKnot
