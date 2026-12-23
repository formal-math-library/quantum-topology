/-
The modes of vectors and of solutions outside bounded sets of eigenvalues.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.DiagonalGreen
import Canon.Lemmas.SpectralFlow.RegularScale.Completion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# High modes

Let `T` be a symmetric operator with an eigenbasis.  The modes of a vector with eigenvalues beyond a
large number are small when the image of the vector is bounded, and the modes of a solution of
`v' = T v + f` are as small as those of `f`, divided by this number.

## Main definition

* `FurtherProofs.InstantonKnot.modes ev F w`: the modes in `F` of the vector `w`.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_sub_cut_le`: the high modes of solutions.
* `FurtherProofs.InstantonKnot.norm_sub_modes_apply_le`: the high modes of the values of maps.
-/

open Set Filter Topology Metric Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

section Hilbert

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}

/-- Modes with bounded factors. -/
theorem norm_sum_mul_le {a : ι → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) {G : Finset ι} (ha : ∀ k ∈ G, |a k| ≤ Λ)
    (x : H) : ‖∑ k ∈ G, (a k * ⟪b k, x⟫) • b k‖ ≤ Λ * ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum, mul_pow]
  refine (Finset.sum_le_sum fun k hk => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_left (sum_inner_sq_le (b := b) G x) (sq_nonneg Λ)))
  have h1 := ha k hk
  have h2 : a k ^ 2 ≤ Λ ^ 2 := sq_le_sq.2 (h1.trans (le_abs_self Λ))
  simp only [conj_trivial]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ⟪b k, x⟫)]

/-- The modes outside `F` are small for vectors with a small image. -/
theorem norm_sub_cut_le_div {lam : ι → ℝ} {x y : H} (hxy : ∀ k, ⟪b k, y⟫ = lam k * ⟪b k, x⟫)
    {N : ℝ} (hN : 0 < N) {F : Finset ι} (hF : ∀ k ∉ F, N ≤ |lam k|) :
    ‖x - cut b F x‖ ≤ ‖y‖ / N := by
  classical
  refine norm_le_of_sum_sq_le (b := b) (by positivity) fun G => ?_
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) ((Finset.sum_div _ _ _).symm.trans_le
    ((div_le_div_of_nonneg_right (sum_inner_sq_le (b := b) G y) (sq_nonneg N)).trans_eq
      (div_pow _ _ _).symm))
  rw [inner_sub_right, inner_cut]
  split_ifs with hk
  · rw [sub_self, zero_pow two_ne_zero]
    positivity
  · rw [sub_zero, le_div_iff₀ (by positivity), hxy, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (by rw [abs_of_pos hN]; exact hF k hk))
      (sq_nonneg _)

/-- The modes outside `F` of any vector. -/
theorem norm_sub_cut_le_self (F : Finset ι) (x : H) : ‖x - cut b F x‖ ≤ ‖x‖ := by
  classical
  refine norm_le_of_sum_sq_le (b := b) (norm_nonneg x) fun G => ?_
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_inner_sq_le (b := b) G x)
  rw [inner_sub_right, inner_cut]
  split_ifs
  · rw [sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [sub_zero]

/-- **The high modes of a solution** in an interval are small on half of it. -/
theorem exists_norm_sub_cut_le (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f v : ℝ → H} {N a : ℝ}
      (F : Finset ι), IsSolution b lam f v → Continuous f → Continuous v → 0 < N →
      (∀ k ∉ F, N ≤ |lam k|) →
      (∀ s, |s| ≤ ρ → ‖f s - cut b F (f s)‖ ≤ a ∧ ‖v s - cut b F (v s)‖ ≤ a) →
      ∀ s, |s| ≤ ρ / 2 → ‖v s - cut b F (v s)‖ ≤ C * a / N := by
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχd : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hχs : HasCompactSupport (deriv χ) := χ.hasCompactSupport.deriv
  obtain ⟨c, hc⟩ := hχd.bounded_above_of_compact_support hχs
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  refine ⟨2 * (1 + c), by positivity, fun {f v N a} F hs hf hv hN hF ha s hsρ => ?_⟩
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (by simpa using hρ.le)).1
  set g : ℝ → H := fun s => χ s • f s + deriv χ s • v s
  set w : ℝ → H := fun s => χ s • v s
  have hg : Continuous g := (χ.continuous.smul hf).add (hχd.smul hv)
  have hgs : HasCompactSupport g := (χ.hasCompactSupport.smul_right).add (hχs.smul_right)
  have hw : Continuous w := χ.continuous.smul hv
  have hws : HasCompactSupport w := χ.hasCompactSupport.smul_right
  obtain ⟨C₀, hC₀⟩ := hg.bounded_above_of_compact_support hgs
  obtain ⟨C', hC'⟩ := hw.bounded_above_of_compact_support hws
  have hsol : IsSolution b lam g w := fun k t => by
    have h1 := ((hχ.differentiable (by simp)) t).hasDerivAt.mul (hs k t)
    simp only [g, w, inner_add_right, real_inner_smul_right]
    exact h1.congr_deriv (by ring)
  have h1 := hsol.norm_sub_cut_le F hN hF hg hC₀ (C := (1 + c) * a) (fun t => ?_) hC' s
  · have h2 : w s = v s := by
      show χ s • v s = v s
      rw [χ.one_of_mem_closedBall (by simpa using hsρ), one_smul]
    rw [h2] at h1
    exact h1.trans_eq (by ring)
  · have h2 : g t - cut b F (g t) =
        χ t • (f t - cut b F (f t)) + deriv χ t • (v t - cut b F (v t)) := by
      simp only [g, map_add, map_smul, smul_sub]
      abel
    rw [h2]
    rcases le_or_gt |t| ρ with ht | ht
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, add_mul, Real.norm_of_nonneg χ.nonneg]
      exact add_le_add (mul_le_mul χ.le_one (ha t ht).1 (norm_nonneg _) zero_le_one)
        (mul_le_mul (hc t) (ha t ht).2 (norm_nonneg _) hc0)
    · have h3 : t ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        simpa using ht
      rw [image_eq_zero_of_notMem_tsupport h3, image_eq_zero_of_notMem_tsupport fun h4 =>
        h3 (tsupport_deriv_subset h4)]
      simpa using by positivity

end Hilbert

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion S)} {ev : ι → S} {lam : ι → ℝ}

/-- The sum of the modes in `F` of a vector. -/
def modes (ev : ι → S) (F : Finset ι) (w : S) : S := ∑ k ∈ F, ⟪ev k, w⟫ • ev k

section Bounds

variable (hb : ∀ k, (ev k : Completion S) = b k) (heig : ∀ k, T (ev k) = lam k • ev k)

section Modes

include hb

/-- The modes in the completion. -/
theorem coe_modes (F : Finset ι) (w : S) :
    ((modes ev F w : S) : Completion S) = cut b F (w : Completion S) := by
  rw [cut_apply, modes, ← Completion.coe_toComplₗᵢ (𝕜 := ℝ), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Completion.coe_toComplₗᵢ, hb, ← Completion.inner_coe, hb]

/-- The other modes in the completion. -/
theorem norm_sub_modes (F : Finset ι) (w : S) :
    ‖w - modes ev F w‖ = ‖(w : Completion S) - cut b F (w : Completion S)‖ := by
  rw [← coe_modes hb, ← Completion.coe_sub, Completion.norm_coe]

/-- Finitely many modes of a vector. -/
theorem norm_modes_le (F : Finset ι) (w : S) : ‖modes ev F w‖ ≤ ‖w‖ := by
  have h := norm_sum_mul_le (b := b) (a := fun _ => 1) (G := F) zero_le_one (by simp)
    (w : Completion S)
  simp only [one_mul, ← cut_apply] at h
  rwa [← coe_modes hb, Completion.norm_coe, Completion.norm_coe] at h

include heig

/-- The image of modes with bounded eigenvalues. -/
theorem norm_apply_modes_le {G : Finset ι} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hG : ∀ k ∈ G, |lam k| ≤ Λ)
    (w : S) : ‖T (modes ev G w)‖ ≤ Λ * ‖w‖ := by
  have h := norm_sum_mul_le (b := b) hΛ hG (w : Completion S)
  rw [Completion.norm_coe] at h
  refine le_trans (le_of_eq ?_) h
  rw [← Completion.norm_coe, modes, map_sum, ← Completion.coe_toComplₗᵢ (𝕜 := ℝ), map_sum]
  refine congrArg norm (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_smul, heig, smul_smul, map_smul, Completion.coe_toComplₗᵢ, hb, ← hb,
    Completion.inner_coe, mul_comm]

/-- The modes with large eigenvalues. -/
theorem norm_sub_modes_le (hsym : T.IsSymmetric) {N : ℝ} (hN : 0 < N) {F : Finset ι}
    (hF : ∀ k ∉ F, N ≤ |lam k|) (w : S) : ‖w - modes ev F w‖ ≤ ‖T w‖ / N := by
  rw [norm_sub_modes hb]
  refine (norm_sub_cut_le_div (lam := lam) (y := ((T w : S) : Completion S)) (fun k => ?_) hN
    hF).trans_eq (by rw [Completion.norm_coe])
  rw [← hb, Completion.inner_coe, Completion.inner_coe, ← hsym, heig, real_inner_smul_left]

end Modes

section Scale

variable (hT : SolvableOperator T)

include heig

/-- The modes are the same in every order. -/
theorem shiftEquiv_pow_modes (F : Finset ι) (n : ℕ) (w : S) :
    (hT.shiftEquiv ^ n) (modes ev F w) = modes ev F ((hT.shiftEquiv ^ n) w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]
    simp only [modes, SolvableOperator.shiftEquiv_apply, map_sum, map_smul, heig, inner_sub_right,
      ← hT.isSymmetric (ev _), real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    module

include hb

/-- The modes with large eigenvalues are small in every order. -/
theorem norm_embed_sub_modes_le {N : ℝ} (hN : 0 < N) {F : Finset ι} (hF : ∀ k ∉ F, N ≤ |lam k|)
    (n : ℕ) (w : S) :
    ‖hT.embed n (w - modes ev F w)‖ ≤ ‖T ((hT.shiftEquiv ^ n) w)‖ / N := by
  rw [hT.norm_embed, map_sub, shiftEquiv_pow_modes heig]
  exact norm_sub_modes_le hb heig hT.isSymmetric hN hF _

end Scale

section Octaves

variable {F : ℕ → Finset ι} (hF : ∀ j k, k ∈ F j ↔ |lam k| < 2 ^ j)

include hb hF

/-- The modes of one octave. -/
theorem exists_modes_succ_sub (j : ℕ) (w : S) : ∃ G : Finset ι, (∀ k ∈ G, |lam k| ≤ 2 ^ (j + 1)) ∧
    modes ev (F (j + 1)) w - modes ev (F j) w = modes ev G (w - modes ev (F j) w) := by
  classical
  have hsub : F j ⊆ F (j + 1) := fun k hk => (hF _ _).2 (((hF _ _).1 hk).trans_le
    (pow_le_pow_right₀ one_le_two j.le_succ))
  refine ⟨F (j + 1) \ F j, fun k hk => ((hF _ _).1 (Finset.mem_sdiff.1 hk).1).le, ?_⟩
  rw [modes, modes, sub_eq_iff_eq_add, ← Finset.sum_sdiff hsub]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k hk => ?_)
  have h1 : ⟪ev k, modes ev (F j) w⟫ = 0 := by
    rw [← Completion.inner_coe, hb, coe_modes hb, inner_cut, if_neg (Finset.mem_sdiff.1 hk).2]
  rw [inner_sub_right]
  change _ = (_ - ⟪ev k, modes ev (F j) w⟫) • _
  rw [h1, sub_zero]

include heig

/-- **A map which is bounded in the orders zero and one** keeps the decay of the modes, up to the
number of the octave. -/
theorem norm_sub_modes_apply_le (hsym : T.IsSymmetric) {K : End ℝ S} {M a : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ v, ‖K v‖ ≤ M * ‖v‖) (h1 : ∀ v, ‖T (K v)‖ ≤ M * (‖v‖ + ‖T v‖)) {w : S}
    (hw : ∀ j, ‖w - modes ev (F j) w‖ ≤ a / 2 ^ j) (hwa : ‖w‖ ≤ a) (j : ℕ) :
    ‖K w - modes ev (F j) (K w)‖ ≤ 3 * M * a * (j + 1) / 2 ^ j := by
  have ha : 0 ≤ a := (norm_nonneg w).trans hwa
  -- the low modes
  have hlow (j : ℕ) : ‖T (modes ev (F j) w)‖ ≤ (1 + 2 * j) * a := by
    induction j with
    | zero =>
      have h2 := norm_apply_modes_le hb heig zero_le_one
        (fun k hk => ((hF 0 k).1 hk).le.trans_eq (pow_zero 2)) w
      simpa using h2.trans_eq (one_mul _) |>.trans hwa
    | succ j ih =>
      obtain ⟨G, hG, hGw⟩ := exists_modes_succ_sub hb hF j w
      have h2 := norm_apply_modes_le hb heig (by positivity) hG (w - modes ev (F j) w)
      have h3 : (2 : ℝ) ^ (j + 1) * ‖w - modes ev (F j) w‖ ≤ 2 * a := by
        refine (mul_le_mul_of_nonneg_left (hw j) (by positivity)).trans_eq ?_
        rw [pow_succ]
        field_simp
      rw [← hGw] at h2
      rw [← sub_add_cancel (modes ev (F (j + 1)) w) (modes ev (F j) w), map_add]
      refine (norm_add_le _ _).trans ((add_le_add (h2.trans h3) ih).trans_eq ?_)
      push_cast
      ring
  -- the two parts
  set v := modes ev (F j) w
  have h2 : K w - modes ev (F j) (K w) = (K (w - v) - modes ev (F j) (K (w - v))) +
      (K v - modes ev (F j) (K v)) := by
    have h3 : K w = K (w - v) + K v := by rw [← map_add, sub_add_cancel]
    have h4 (x y : S) : modes ev (F j) (x + y) = modes ev (F j) x + modes ev (F j) y := by
      simp only [modes, inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [h3, h4]
    abel
  have h5 : ‖K (w - v) - modes ev (F j) (K (w - v))‖ ≤ M * (a / 2 ^ j) := by
    rw [norm_sub_modes hb]
    refine (norm_sub_cut_le_self _ _).trans ?_
    rw [Completion.norm_coe]
    exact (h0 _).trans (mul_le_mul_of_nonneg_left (hw j) hM)
  have h6 : ‖K v - modes ev (F j) (K v)‖ ≤ M * (a + (1 + 2 * j) * a) / 2 ^ j := by
    refine (norm_sub_modes_le hb heig hsym (N := 2 ^ j) (by positivity)
      (fun k hk => not_lt.1 fun h => hk ((hF _ _).2 h)) _).trans ?_
    refine div_le_div_of_nonneg_right ((h1 v).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add ((norm_modes_le hb _ _).trans hwa) (hlow j)) hM
  rw [h2]
  refine (norm_add_le _ _).trans ((add_le_add h5 h6).trans ?_)
  rw [← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_nonneg hM ha, mul_nonneg (mul_nonneg hM ha) (Nat.cast_nonneg (α := ℝ) j)]

end Octaves

end Bounds

end FurtherProofs.InstantonKnot
