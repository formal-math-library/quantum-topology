import Canon.Lemmas.KZAssociator.Shift
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Formal solutions that depend on a parameter

The formal solution `P(z) = ∑ coef a ρ d i z ^ i` of `z P' = a P - P a + z r(z) P` is studied
when the coefficients `ρ k` of `r` depend on a parameter `t`.  If the dependence is uniform,
in the sense that the coefficients are dominated by a convergent sequence that does not depend
on `t`, then `P(z)` depends continuously on `t`, and holomorphically when the `ρ k` do; its
derivative with respect to `t` is again the sum of a power series in `z`, and solves the
differential equation obtained by differentiating the equation of `P`.
-/

namespace KZAssociator

open Finset Filter Topology

section Uniform

variable {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

/-- The sequence of the norms of a convergent sequence is convergent. -/
theorem SConv.norm {c : ℕ → ℂ} (hc : SConv c) : SConv fun i => ((‖c i‖ : ℝ) : ℂ) :=
  hc.of_le fun i => by rw [Complex.norm_real, norm_norm]

/-- A family of sequences of vectors has weak radius of convergence at least one, uniformly
over the parameters in `s`: every linear functional of the sequences of the family is dominated
by one convergent scalar sequence. -/
def UWConv {ι : Type*} (s : Set ι) (u : ι → ℕ → M) : Prop :=
  ∀ ℓ : M →ₗ[ℂ] ℂ, ∃ m : ℕ → ℂ, SConv m ∧ ∀ t ∈ s, ∀ i, ‖ℓ (u t i)‖ ≤ ‖m i‖

namespace UWConv

variable {ι : Type*} {s : Set ι} {u v : ι → ℕ → M}

theorem wConv (hu : UWConv s u) {t : ι} (ht : t ∈ s) : WConv (u t) := fun ℓ => by
  obtain ⟨m, hm, h⟩ := hu ℓ
  exact hm.of_le (h t ht)

theorem mono (hu : UWConv s u) {s' : Set ι} (h : s' ⊆ s) : UWConv s' u := fun ℓ => by
  obtain ⟨m, hm, hb⟩ := hu ℓ
  exact ⟨m, hm, fun t ht i => hb t (h ht) i⟩

theorem comp {κ : Type*} {s' : Set κ} (hu : UWConv s u) (f : κ → ι) (hf : ∀ k ∈ s', f k ∈ s) :
    UWConv s' fun k => u (f k) := fun ℓ => by
  obtain ⟨m, hm, hb⟩ := hu ℓ
  exact ⟨m, hm, fun k hk i => hb (f k) (hf k hk) i⟩

theorem congr (hu : UWConv s u) (h : ∀ t ∈ s, ∀ i, v t i = u t i) : UWConv s v := fun ℓ => by
  obtain ⟨m, hm, hb⟩ := hu ℓ
  exact ⟨m, hm, fun t ht i => by rw [h t ht i]; exact hb t ht i⟩

theorem linear (φ : M →ₗ[ℂ] N) (hu : UWConv s u) : UWConv s fun t i => φ (u t i) :=
  fun ℓ => hu (ℓ.comp φ)

theorem add (hu : UWConv s u) (hv : UWConv s v) : UWConv s fun t i => u t i + v t i :=
  fun ℓ => by
    obtain ⟨m, hm, hb⟩ := hu ℓ
    obtain ⟨m', hm', hb'⟩ := hv ℓ
    refine ⟨fun i => ((‖m i‖ : ℝ) : ℂ) + ((‖m' i‖ : ℝ) : ℂ), hm.norm.add hm'.norm,
      fun t ht i => ?_⟩
    have e : ‖((‖m i‖ : ℝ) : ℂ) + ((‖m' i‖ : ℝ) : ℂ)‖ = ‖m i‖ + ‖m' i‖ := by
      rw [← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [map_add, e]
    exact (norm_add_le _ _).trans (add_le_add (hb t ht i) (hb' t ht i))

theorem neg (hu : UWConv s u) : UWConv s fun t i => -u t i := fun ℓ => by
  obtain ⟨m, hm, hb⟩ := hu ℓ
  exact ⟨m, hm, fun t ht i => by rw [map_neg, norm_neg]; exact hb t ht i⟩

theorem sub (hu : UWConv s u) (hv : UWConv s v) : UWConv s fun t i => u t i - v t i := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem shift (hu : UWConv s u) : UWConv s fun t i => u t (i + 1) := fun ℓ => by
  obtain ⟨m, hm, hb⟩ := hu ℓ
  exact ⟨fun i => m (i + 1), hm.shift, fun t ht i => hb t ht (i + 1)⟩

/-- A family is uniformly convergent as soon as the family of shifted sequences is and the
first terms vanish. -/
theorem unshift (hu : UWConv s fun t i => u t (i + 1)) (h0 : ∀ t ∈ s, u t 0 = 0) :
    UWConv s u := fun ℓ => by
  obtain ⟨m, hm, hb⟩ := hu ℓ
  refine ⟨fun i => if i = 0 then 0 else m (i - 1),
    SConv.unshift (c := fun i => if i = 0 then 0 else m (i - 1))
      (hm.of_le fun i => by simp), fun t ht i => ?_⟩
  rcases i with _ | i
  · rw [h0 t ht, map_zero, norm_zero]
    exact norm_nonneg _
  · simpa using hb t ht i

/-- Multiplying the terms by scalars of norm at most one keeps the uniform convergence. -/
theorem smul_of_le (hu : UWConv s u) {c : ι → ℕ → ℂ} (hc : ∀ t ∈ s, ∀ i, ‖c t i‖ ≤ 1) :
    UWConv s fun t i => c t i • u t i := fun ℓ => by
  obtain ⟨m, hm, hb⟩ := hu ℓ
  refine ⟨m, hm, fun t ht i => ?_⟩
  rw [map_smul, smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc t ht i)).trans (hb t ht i)

/-- A family with bounded terms is uniformly convergent. -/
theorem of_bounded (h : ∀ ℓ : M →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ t ∈ s, ∀ i, ‖ℓ (u t i)‖ ≤ C) :
    UWConv s u := fun ℓ => by
  obtain ⟨C, hC⟩ := h ℓ
  refine ⟨fun _ => ((|C| : ℝ) : ℂ), SConv.of_bounded (C := |C|) fun i => ?_, fun t ht i => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
    exact (hC t ht i).trans (le_abs_self C)

/-- The Cauchy product through a bilinear map of two uniformly convergent families, the first
with values in a finite-dimensional subspace, is uniformly convergent. -/
theorem conv (B : M →ₗ[ℂ] N →ₗ[ℂ] P) (V : Submodule ℂ M) [FiniteDimensional ℂ V]
    (hu : UWConv s u) (huV : ∀ t i, u t i ∈ V) {w : ι → ℕ → N} (hw : UWConv s w) :
    UWConv s fun t n => ∑ p ∈ antidiagonal n, B (u t p.1) (w t p.2) := by
  intro ℓ
  obtain ⟨k, φ, b, -, hexp⟩ := exists_coordinates V
  choose m hm hmb using fun j => hu (φ j)
  choose m' hm' hmb' using fun j => hw (ℓ.comp (B (b j)))
  have hS : SConv fun n => ∑ j, ∑ p ∈ antidiagonal n,
      ((‖m j p.1‖ : ℝ) : ℂ) * ((‖m' j p.2‖ : ℝ) : ℂ) :=
    SConv.sum Finset.univ
      (C := fun j n => ∑ p ∈ antidiagonal n, ((‖m j p.1‖ : ℝ) : ℂ) * ((‖m' j p.2‖ : ℝ) : ℂ))
      fun j _ => SConv.conv (c := fun i => ((‖m j i‖ : ℝ) : ℂ))
        (c' := fun i => ((‖m' j i‖ : ℝ) : ℂ)) (hm j).norm (hm' j).norm
  refine ⟨_, hS, fun t ht n => ?_⟩
  have h1 : ℓ (∑ p ∈ antidiagonal n, B (u t p.1) (w t p.2)) =
      ∑ j, ∑ p ∈ antidiagonal n, φ j (u t p.1) * ℓ (B (b j) (w t p.2)) := by
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_lhs => rw [hexp (u t p.1) (huV t p.1)]
    simp [map_sum, LinearMap.sum_apply]
  have h2 : (∑ j, ∑ p ∈ antidiagonal n, ((‖m j p.1‖ : ℝ) : ℂ) * ((‖m' j p.2‖ : ℝ) : ℂ)) =
      ((∑ j, ∑ p ∈ antidiagonal n, ‖m j p.1‖ * ‖m' j p.2‖ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have h3 : ‖∑ j, ∑ p ∈ antidiagonal n, ((‖m j p.1‖ : ℝ) : ℂ) * ((‖m' j p.2‖ : ℝ) : ℂ)‖ =
      ∑ j, ∑ p ∈ antidiagonal n, ‖m j p.1‖ * ‖m' j p.2‖ := by
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [h1]
  refine le_trans ?_ h3.ge
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hmb j t ht p.1) (hmb' j t ht p.2) (norm_nonneg _) (norm_nonneg _)

end UWConv

/-- The sum of a power series with vector coefficients depends continuously on a parameter on
which the coefficients depend continuously and uniformly. -/
theorem wTendsto_psum_param (V : Submodule ℂ M) [FiniteDimensional ℂ V] {ι : Type*}
    {l : Filter ι} {s : Set ι} {u : ι → ℕ → M} {u₀ : ℕ → M} (hu : UWConv s u)
    (huV : ∀ t i, u t i ∈ V) (hu₀V : ∀ i, u₀ i ∈ V) (hu₀ : WConv u₀)
    (hl : ∀ᶠ t in l, t ∈ s) (hlim : ∀ i, WTendsto (fun t => u t i) l (u₀ i)) {z : ℂ}
    (hz : ‖z‖ < 1) : WTendsto (fun t => psum (u t) z) l (psum u₀ z) := by
  intro ℓ
  obtain ⟨m, hm, hb⟩ := hu ℓ
  rw [apply_psum V hu₀V hu₀ hz]
  have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := l)
    (f := fun t i => ℓ (u t i) * z ^ i) (g := fun i => ℓ (u₀ i) * z ^ i)
    (bound := fun i => ‖m i * z ^ i‖) (hm.summable_norm hz)
    (fun i => (hlim i ℓ).mul_const _)
    (hl.mono fun t ht i => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb t ht i) (norm_nonneg _))
  refine h1.congr' (hl.mono fun t ht => ?_)
  exact (apply_psum V (huV t) (hu.wConv ht) hz ℓ).symm

/-- The sum of a power series with vector coefficients is holomorphic in a complex parameter
on which the coefficients depend holomorphically and uniformly; the derivatives of the
coefficients form a convergent sequence, and the sum may be differentiated term by term. -/
theorem wHasDerivAt_psum_param (V : Submodule ℂ M) [FiniteDimensional ℂ V] {s : Set ℂ}
    (hs : IsOpen s) {u u' : ℂ → ℕ → M} (hu : UWConv s u) (huV : ∀ t i, u t i ∈ V)
    (hu'V : ∀ t i, u' t i ∈ V)
    (hd : ∀ t ∈ s, ∀ i, WHasDerivAt (fun t => u t i) (u' t i) t) {t : ℂ} (ht : t ∈ s) :
    WConv (u' t) ∧ ∀ z : ℂ, ‖z‖ < 1 →
      WHasDerivAt (fun t => psum (u t) z) (psum (u' t) z) t := by
  have key : ∀ (ℓ : M →ₗ[ℂ] ℂ) (z : ℂ), ‖z‖ < 1 →
      HasSum (fun i => ℓ (u' t i) * z ^ i)
        (deriv (fun w => ∑' i, ℓ (u w i) * z ^ i) t) ∧
      DifferentiableAt ℂ (fun w => ∑' i, ℓ (u w i) * z ^ i) t := by
    intro ℓ z hz
    obtain ⟨m, hm, hb⟩ := hu ℓ
    have hdiff : ∀ i, DifferentiableOn ℂ (fun w => ℓ (u w i) * z ^ i) s := fun i w hw =>
      (((hd w hw i ℓ).mul_const (z ^ i)).differentiableAt).differentiableWithinAt
    have hle : ∀ (i : ℕ) (w : ℂ), w ∈ s → ‖ℓ (u w i) * z ^ i‖ ≤ ‖m i * z ^ i‖ := fun i w hw => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb w hw i) (norm_nonneg _)
    have h1 := Complex.hasSum_deriv_of_summable_norm (hm.summable_norm hz) hdiff hs hle ht
    have h2 := Complex.differentiableOn_tsum_of_summable_norm (hm.summable_norm hz) hdiff hs hle
    refine ⟨?_, (h2 t ht).differentiableAt (hs.mem_nhds ht)⟩
    have e : (fun i => deriv (fun w => ℓ (u w i) * z ^ i) t) = fun i => ℓ (u' t i) * z ^ i := by
      funext i
      exact ((hd t ht i ℓ).mul_const (z ^ i)).deriv
    rwa [e] at h1
  have hW : WConv (u' t) := fun ℓ r hr0 hr1 => by
    have hr : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
    have h := summable_norm_iff.2 (key ℓ r hr).1.summable
    refine h.congr fun i => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  refine ⟨hW, fun z hz ℓ => ?_⟩
  obtain ⟨h1, h2⟩ := key ℓ z hz
  have h3 : ℓ (psum (u' t) z) = deriv (fun w => ∑' i, ℓ (u w i) * z ^ i) t := by
    rw [apply_psum V (hu'V t) hW hz]
    exact h1.tsum_eq
  rw [h3]
  refine h2.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds ht] with w hw
  exact apply_psum V (huV w) (hu.wConv hw) hz ℓ

end Uniform

section Coefficients

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A}

/-- If the coefficients `ρ k` are uniformly convergent in a parameter, so are the coefficients
of the formal solution in each degree. -/
theorem uwConv_coef [∀ d, FiniteDimensional ℂ (𝒜 d)] (a : 𝒜 1) {ι : Type*} {s : Set ι}
    {ρ : ι → ℕ → 𝒜 1} (hρ : UWConv s fun t k => (ρ t k : A)) (d : ℕ) :
    UWConv s fun t => coef a (ρ t) d := by
  induction d with
  | zero =>
    refine UWConv.of_bounded fun ℓ => ⟨‖ℓ 1‖, fun t _ i => ?_⟩
    rcases i with _ | i
    · rw [coef_zero_zero]
    · rw [coef_zero_succ, map_zero, norm_zero]
      exact norm_nonneg _
  | succ d ih =>
    refine UWConv.unshift ?_ fun t _ => coef_succ_zero a (ρ t) d
    have h1 : UWConv s fun t i => (a : A) * coef a (ρ t) d (i + 1) -
        coef a (ρ t) d (i + 1) * (a : A) +
        ∑ p ∈ antidiagonal i, (ρ t p.1 : A) * coef a (ρ t) d p.2 :=
      ((ih.shift.linear (LinearMap.mulLeft ℂ (a : A))).sub
        (ih.shift.linear (LinearMap.mulRight ℂ (a : A)))).add
        (hρ.conv (LinearMap.mul ℂ A) (𝒜 1) (fun t k => (ρ t k).2) ih)
    have h2 := h1.smul_of_le (c := fun _ i => ((i : ℂ) + 1)⁻¹) fun _ _ i => by
      have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i))
    exact h2.congr fun t _ i => coef_succ_succ a (ρ t) d i

/-- The derivatives of the coefficients of the formal solution with respect to a parameter on
which the coefficients `ρ k` depend, with derivatives `ρ' k`: they are given by the recursion
obtained by differentiating the recursion of the coefficients. -/
noncomputable def dcoef (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) : ℕ → ℕ → A
  | 0, _ => 0
  | _ + 1, 0 => 0
  | d + 1, i + 1 => ((i : ℂ) + 1)⁻¹ • ((a : A) * dcoef a ρ ρ' d (i + 1) -
      dcoef a ρ ρ' d (i + 1) * (a : A) + ∑ p ∈ antidiagonal i,
        ((ρ' p.1 : A) * coef a ρ d p.2 + (ρ p.1 : A) * dcoef a ρ ρ' d p.2))

theorem dcoef_zero (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) (i : ℕ) : dcoef a ρ ρ' 0 i = 0 := by
  rw [dcoef]

theorem dcoef_succ_zero (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) (d : ℕ) : dcoef a ρ ρ' (d + 1) 0 = 0 := by
  rw [dcoef]

theorem dcoef_succ_succ (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) (d i : ℕ) :
    dcoef a ρ ρ' (d + 1) (i + 1) = ((i : ℂ) + 1)⁻¹ • ((a : A) * dcoef a ρ ρ' d (i + 1) -
      dcoef a ρ ρ' d (i + 1) * (a : A) + ∑ p ∈ antidiagonal i,
        ((ρ' p.1 : A) * coef a ρ d p.2 + (ρ p.1 : A) * dcoef a ρ ρ' d p.2)) := by
  rw [dcoef]

/-- The constant coefficients of the derivative vanish. -/
theorem dcoef_apply_zero (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) (d : ℕ) : dcoef a ρ ρ' d 0 = 0 := by
  rcases d with _ | d
  · exact dcoef_zero a ρ ρ' 0
  · exact dcoef_succ_zero a ρ ρ' d

/-- The differentiated recursion in the form used for differentiation in `z`. -/
theorem succ_smul_dcoef (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) (d i : ℕ) :
    ((i : ℂ) + 1) • dcoef a ρ ρ' (d + 1) (i + 1) = (a : A) * dcoef a ρ ρ' d (i + 1) -
      dcoef a ρ ρ' d (i + 1) * (a : A) + ∑ p ∈ antidiagonal i,
        ((ρ' p.1 : A) * coef a ρ d p.2 + (ρ p.1 : A) * dcoef a ρ ρ' d p.2) := by
  have h : ((i : ℂ) + 1) ≠ 0 := by
    have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero i)
  rw [dcoef_succ_succ, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The power series of the derivatives in each degree has radius of convergence at least
one. -/
theorem wConv_dcoef [∀ d, FiniteDimensional ℂ (𝒜 d)] (a : 𝒜 1) {ρ ρ' : ℕ → 𝒜 1}
    (hρ : WConv fun k => (ρ k : A)) (hρ' : WConv fun k => (ρ' k : A)) (d : ℕ) :
    WConv (dcoef a ρ ρ' d) := by
  induction d with
  | zero => exact WConv.of_eq_zero fun i => dcoef_zero a ρ ρ' (i + 1)
  | succ d ih =>
    refine WConv.unshift ?_
    have hc := wConv_coef a hρ d
    have h1 : WConv fun i => (a : A) * dcoef a ρ ρ' d (i + 1) - dcoef a ρ ρ' d (i + 1) * (a : A) +
        (∑ p ∈ antidiagonal i, (ρ' p.1 : A) * coef a ρ d p.2 +
          ∑ p ∈ antidiagonal i, (ρ p.1 : A) * dcoef a ρ ρ' d p.2) :=
      ((ih.shift.linear (LinearMap.mulLeft ℂ (a : A))).sub
        (ih.shift.linear (LinearMap.mulRight ℂ (a : A)))).add
        ((hρ'.conv (LinearMap.mul ℂ A) (𝒜 1) (fun k => (ρ' k).2) hc).add
          (hρ.conv (LinearMap.mul ℂ A) (𝒜 1) (fun k => (ρ k).2) ih))
    have h2 := h1.smul_of_le (s := fun i => ((i : ℂ) + 1)⁻¹) fun i => by
      have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i))
    exact fun ℓ => (h2 ℓ).of_le fun i => by
      show ‖ℓ (dcoef a ρ ρ' (d + 1) (i + 1))‖ ≤ _
      rw [dcoef_succ_succ, Finset.sum_add_distrib]

variable [SetLike.GradedMonoid 𝒜]

theorem dcoef_mem (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) (d i : ℕ) : dcoef a ρ ρ' d i ∈ 𝒜 d := by
  induction d generalizing i with
  | zero =>
    rw [dcoef_zero]
    exact Submodule.zero_mem _
  | succ d ih =>
    rcases i with _ | i
    · rw [dcoef_succ_zero]
      exact Submodule.zero_mem _
    · rw [dcoef_succ_succ]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_)
        (Submodule.sum_mem _ fun p _ => Submodule.add_mem _ ?_ ?_))
      · have h := SetLike.mul_mem_graded a.2 (ih (i + 1))
        rwa [add_comm] at h
      · exact SetLike.mul_mem_graded (ih (i + 1)) a.2
      · have h := SetLike.mul_mem_graded (ρ' p.1).2 (coef_mem a ρ d p.2)
        rwa [add_comm] at h
      · have h := SetLike.mul_mem_graded (ρ p.1).2 (ih p.2)
        rwa [add_comm] at h

omit [SetLike.GradedMonoid 𝒜] in
/-- The coefficients of the formal solution are differentiable in a complex parameter on which
the `ρ k` depend differentiably, with derivatives `dcoef`. -/
theorem wHasDerivAt_coef [FiniteDimensional ℂ (𝒜 1)] (a : 𝒜 1) {ρ : ℂ → ℕ → 𝒜 1}
    {ρ' : ℕ → 𝒜 1} {t : ℂ} (hρ : ∀ k, WHasDerivAt (fun t => (ρ t k : A)) (ρ' k) t) (d i : ℕ) :
    WHasDerivAt (fun t => coef a (ρ t) d i) (dcoef a (ρ t) ρ' d i) t := by
  induction d generalizing i with
  | zero =>
    rw [dcoef_zero]
    rcases i with _ | i
    · simp only [coef_zero_zero]
      exact WHasDerivAt.const _ _
    · simp only [coef_zero_succ]
      exact WHasDerivAt.const _ _
  | succ d ih =>
    rcases i with _ | i
    · simp only [coef_succ_zero, dcoef_succ_zero]
      exact WHasDerivAt.const _ _
    · simp only [coef_succ_succ, dcoef_succ_succ]
      refine WHasDerivAt.const_smul _ ?_
      refine (((ih (i + 1)).linear (LinearMap.mulLeft ℂ (a : A))).sub
        ((ih (i + 1)).linear (LinearMap.mulRight ℂ (a : A)))).add ?_
      exact WHasDerivAt.sum _ fun p _ =>
        (hρ p.1).bilin (LinearMap.mul ℂ A) (𝒜 1) (fun y => (ρ y p.1).2) (ρ' p.1).2 (ih p.2)

omit [SetLike.GradedMonoid 𝒜] in
/-- The coefficients of the formal solution depend continuously on a parameter on which the
`ρ k` depend continuously. -/
theorem wTendsto_coef [FiniteDimensional ℂ (𝒜 1)] (a : 𝒜 1) {ι : Type*} {l : Filter ι}
    {ρ : ι → ℕ → 𝒜 1} {ρ₀ : ℕ → 𝒜 1}
    (hρ : ∀ k, WTendsto (fun t => (ρ t k : A)) l (ρ₀ k)) (d i : ℕ) :
    WTendsto (fun t => coef a (ρ t) d i) l (coef a ρ₀ d i) := by
  induction d generalizing i with
  | zero =>
    rcases i with _ | i
    · simp only [coef_zero_zero]
      exact WTendsto.const _ _
    · simp only [coef_zero_succ]
      exact WTendsto.const _ _
  | succ d ih =>
    rcases i with _ | i
    · simp only [coef_succ_zero]
      exact WTendsto.const _ _
    · simp only [coef_succ_succ]
      refine WTendsto.smul tendsto_const_nhds ?_
      refine (((ih (i + 1)).linear (LinearMap.mulLeft ℂ (a : A))).sub
        ((ih (i + 1)).linear (LinearMap.mulRight ℂ (a : A)))).add ?_
      exact WTendsto.sum _ fun p _ =>
        (hρ p.1).bilin (LinearMap.mul ℂ A) (𝒜 1) (fun y => (ρ y p.1).2) (ρ₀ p.1).2 (ih p.2)

end Coefficients

section Solution

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The derivative `∑ dcoef a ρ ρ' d i z ^ i` of the formal solution with respect to a
parameter on which the coefficients `ρ k` depend, with derivatives `ρ' k`. -/
noncomputable def dsolP (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) (z : ℂ) : GradedCompletion 𝒜 :=
  ofComponents 𝒜 (fun d => psum (dcoef a ρ ρ' d) z) fun d =>
    psum_mem (𝒜 d) (dcoef_mem a ρ ρ' d) z

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem component_dsolP (a : 𝒜 1) (ρ ρ' : ℕ → 𝒜 1) (z : ℂ) (d : ℕ) :
    GradedCompletion.component 𝒜 d (dsolP a ρ ρ' z) = psum (dcoef a ρ ρ' d) z :=
  component_ofComponents _ _ d

/-- The formal solution depends continuously on a parameter on which the coefficients `ρ k`
depend continuously and uniformly. -/
theorem dTendsto_solP_param (a : 𝒜 1) {ι : Type*} {l : Filter ι} {s : Set ι}
    {ρ : ι → ℕ → 𝒜 1} {ρ₀ : ℕ → 𝒜 1} (hρ : UWConv s fun t k => (ρ t k : A))
    (hρ₀ : WConv fun k => (ρ₀ k : A)) (hl : ∀ᶠ t in l, t ∈ s)
    (hlim : ∀ k, WTendsto (fun t => (ρ t k : A)) l (ρ₀ k)) {z : ℂ} (hz : ‖z‖ < 1) :
    DTendsto 𝒜 (fun t => solP a (ρ t) z) l (solP a ρ₀ z) := by
  intro d
  simp only [component_solP]
  exact wTendsto_psum_param (𝒜 d) (uwConv_coef a hρ d) (fun t => coef_mem a (ρ t) d)
    (coef_mem a ρ₀ d) (wConv_coef a hρ₀ d) hl (fun i => wTendsto_coef a hlim d i) hz

/-- The formal solution is holomorphic in a complex parameter on which the coefficients `ρ k`
depend holomorphically and uniformly, with derivative `dsolP`. -/
theorem dHasDerivAt_solP_param (a : 𝒜 1) {s : Set ℂ} (hs : IsOpen s) {ρ ρ' : ℂ → ℕ → 𝒜 1}
    (hρ : UWConv s fun t k => (ρ t k : A))
    (hd : ∀ t ∈ s, ∀ k, WHasDerivAt (fun t => (ρ t k : A)) (ρ' t k) t) {t : ℂ} (ht : t ∈ s)
    {z : ℂ} (hz : ‖z‖ < 1) :
    DHasDerivAt 𝒜 (fun t => solP a (ρ t) z) (dsolP a (ρ t) (ρ' t) z) t := by
  intro d
  simp only [component_solP, component_dsolP]
  exact (wHasDerivAt_psum_param (𝒜 d) hs (uwConv_coef a hρ d) (fun t => coef_mem a (ρ t) d)
    (fun t => dcoef_mem a (ρ t) (ρ' t) d) (fun t ht i => wHasDerivAt_coef a (hd t ht) d i)
    ht).2 z hz

omit [SetLike.GradedMonoid 𝒜] in
/-- The derivatives of uniformly convergent holomorphic coefficients `ρ k` form a convergent
sequence. -/
theorem wConv_deriv_param {s : Set ℂ} (hs : IsOpen s) {ρ ρ' : ℂ → ℕ → 𝒜 1}
    (hρ : UWConv s fun t k => (ρ t k : A))
    (hd : ∀ t ∈ s, ∀ k, WHasDerivAt (fun t => (ρ t k : A)) (ρ' t k) t) {t : ℂ} (ht : t ∈ s) :
    WConv fun k => (ρ' t k : A) :=
  (wHasDerivAt_psum_param (𝒜 1) hs hρ (fun t k => (ρ t k).2) (fun t k => (ρ' t k).2) hd ht).1

/-- The differential equation in `z` of the derivative `Ṗ` of the formal solution with respect
to the parameter: `Ṗ' = (a Ṗ - Ṗ a) / z + r(z) Ṗ + ṙ(z) P` inside the punctured unit disc. -/
theorem dHasDerivAt_dsolP (a : 𝒜 1) {ρ ρ' : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A))
    (hρ' : WConv fun k => (ρ' k : A)) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    DHasDerivAt 𝒜 (dsolP a ρ ρ')
      (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * dsolP a ρ ρ' z -
          dsolP a ρ ρ' z * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z) * dsolP a ρ ρ' z +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ' z) * solP a ρ z) z := by
  intro d
  simp only [component_dsolP]
  rcases d with _ | d
  · have h0 : GradedCompletion.component 𝒜 0
        (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * dsolP a ρ ρ' z -
          dsolP a ρ ρ' z * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z) * dsolP a ρ ρ' z +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ' z) * solP a ρ z) = 0 := by
      rw [map_add, map_add, map_smul, map_sub, component_zero_ofHomogeneous_one_mul,
        component_zero_mul_ofHomogeneous_one, component_zero_ofHomogeneous_one_mul,
        component_zero_ofHomogeneous_one_mul, sub_zero, smul_zero, add_zero, add_zero]
    rw [h0]
    have h1 : psum (dcoef a ρ ρ' 0) = fun _ => (0 : A) := by
      funext w
      rw [psum_of_eq_zero (fun i => dcoef_zero a ρ ρ' (i + 1)), dcoef_zero]
    rw [h1]
    exact WHasDerivAt.const _ _
  · have hd := wHasDerivAt_psum (𝒜 (d + 1)) (dcoef_mem a ρ ρ' (d + 1))
      (wConv_dcoef a hρ hρ' (d + 1)) hz
    have hc := wConv_coef a hρ d
    have hcm := coef_mem a ρ d
    have hdc := wConv_dcoef a hρ hρ' d
    have hdcm := dcoef_mem a ρ ρ' d
    have h1 : psum (fun i => ((i : ℂ) + 1) • dcoef a ρ ρ' (d + 1) (i + 1)) z =
        (a : A) * psum (fun i => dcoef a ρ ρ' d (i + 1)) z -
          psum (fun i => dcoef a ρ ρ' d (i + 1)) z * (a : A) +
          ((res ρ' z : A) * psum (coef a ρ d) z + (res ρ z : A) * psum (dcoef a ρ ρ' d) z) := by
      simp only [succ_smul_dcoef, Finset.sum_add_distrib]
      have hA : ∀ i, (a : A) * dcoef a ρ ρ' d (i + 1) - dcoef a ρ ρ' d (i + 1) * (a : A) ∈
          𝒜 (d + 1) :=
        fun i => Submodule.sub_mem _ (by
          have h := SetLike.mul_mem_graded a.2 (hdcm (i + 1))
          rwa [add_comm] at h) (SetLike.mul_mem_graded (hdcm (i + 1)) a.2)
      have hB1 : ∀ i, ∑ p ∈ antidiagonal i, (ρ' p.1 : A) * coef a ρ d p.2 ∈ 𝒜 (d + 1) :=
        fun i => Submodule.sum_mem _ fun p _ => by
          have h := SetLike.mul_mem_graded (ρ' p.1).2 (hcm p.2)
          rwa [add_comm] at h
      have hB2 : ∀ i, ∑ p ∈ antidiagonal i, (ρ p.1 : A) * dcoef a ρ ρ' d p.2 ∈ 𝒜 (d + 1) :=
        fun i => Submodule.sum_mem _ fun p _ => by
          have h := SetLike.mul_mem_graded (ρ p.1).2 (hdcm p.2)
          rwa [add_comm] at h
      have hsub : WConv fun i => (a : A) * dcoef a ρ ρ' d (i + 1) -
          dcoef a ρ ρ' d (i + 1) * (a : A) :=
        (hdc.shift.linear (LinearMap.mulLeft ℂ (a : A))).sub
          (hdc.shift.linear (LinearMap.mulRight ℂ (a : A)))
      have hconv1 : WConv fun i => ∑ p ∈ antidiagonal i, (ρ' p.1 : A) * coef a ρ d p.2 :=
        hρ'.conv (LinearMap.mul ℂ A) (𝒜 1) (fun k => (ρ' k).2) hc
      have hconv2 : WConv fun i => ∑ p ∈ antidiagonal i, (ρ p.1 : A) * dcoef a ρ ρ' d p.2 :=
        hρ.conv (LinearMap.mul ℂ A) (𝒜 1) (fun k => (ρ k).2) hdc
      rw [psum_add (𝒜 (d + 1)) hA hsub (fun i => Submodule.add_mem _ (hB1 i) (hB2 i))
        (hconv1.add hconv2) hz, psum_add (𝒜 (d + 1)) hB1 hconv1 hB2 hconv2 hz]
      have e1 : psum (fun i => (a : A) * dcoef a ρ ρ' d (i + 1) -
          dcoef a ρ ρ' d (i + 1) * (a : A)) z =
          (a : A) * psum (fun i => dcoef a ρ ρ' d (i + 1)) z -
            psum (fun i => dcoef a ρ ρ' d (i + 1)) z * (a : A) :=
        psum_linear (𝒜 d) (fun i => hdcm (i + 1)) hdc.shift hz
          (LinearMap.mulLeft ℂ (a : A) - LinearMap.mulRight ℂ (a : A))
      have e2 : psum (fun i => ∑ p ∈ antidiagonal i, (ρ' p.1 : A) * coef a ρ d p.2) z =
          (res ρ' z : A) * psum (coef a ρ d) z :=
        psum_conv (𝒜 1) (LinearMap.mul ℂ A) (fun k => (ρ' k).2) hρ' (𝒜 d) hcm hc hz
      have e3 : psum (fun i => ∑ p ∈ antidiagonal i, (ρ p.1 : A) * dcoef a ρ ρ' d p.2) z =
          (res ρ z : A) * psum (dcoef a ρ ρ' d) z :=
        psum_conv (𝒜 1) (LinearMap.mul ℂ A) (fun k => (ρ k).2) hρ (𝒜 d) hdcm hdc hz
      rw [e1, e2, e3]
    have h2 : psum (fun i => dcoef a ρ ρ' d (i + 1)) z = z⁻¹ • psum (dcoef a ρ ρ' d) z := by
      rw [psum_shift (𝒜 d) hdcm hdc hz, dcoef_apply_zero, zero_add, smul_smul,
        inv_mul_cancel₀ hz0, one_smul]
    have h3 : GradedCompletion.component 𝒜 (d + 1)
        (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * dsolP a ρ ρ' z -
          dsolP a ρ ρ' z * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z) * dsolP a ρ ρ' z +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ' z) * solP a ρ z) =
        psum (fun i => ((i : ℂ) + 1) • dcoef a ρ ρ' (d + 1) (i + 1)) z := by
      rw [h1, h2, map_add, map_add, map_smul, map_sub, component_ofHomogeneous_one_mul,
        component_mul_ofHomogeneous_one, component_ofHomogeneous_one_mul,
        component_ofHomogeneous_one_mul, component_dsolP, component_solP,
        mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    rw [h3]
    exact hd

/-- The derivative of the formal solution with respect to the parameter tends to `0` as
`z → 0`. -/
theorem dTendsto_dsolP_zero (a : 𝒜 1) {ρ ρ' : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A))
    (hρ' : WConv fun k => (ρ' k : A)) : DTendsto 𝒜 (dsolP a ρ ρ') (𝓝 0) 0 := by
  intro d
  have h := (wHasDerivAt_psum (𝒜 d) (dcoef_mem a ρ ρ' d) (wConv_dcoef a hρ hρ' d)
    (z := 0) (by simp)).wTendsto
  rw [psum_zero, dcoef_apply_zero] at h
  simpa only [component_dsolP, map_zero] using h

end Solution

end KZAssociator
