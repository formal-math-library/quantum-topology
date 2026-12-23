/-
Continuous arguments of functions with values in the complex numbers.
-/
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Continuous arguments

A continuous function without zeros on the real line has a continuous argument, and two of them
differ by a constant on each connected set.  If the function has a limit which is not zero, then so
has its argument.

## Main definition

* `KnotContact.HasArg z r`: the number `r` is an argument of `z`.

## Main results

* `KnotContact.exists_hasArg`: continuous arguments exist.
* `KnotContact.HasArg.sub_eq_sub`: they are unique up to a constant.
* `KnotContact.HasArg.exists_tendsto`: they have limits.
-/

open Set Filter Topology Real

noncomputable section

namespace KnotContact

/-- `r` is an argument of the number `z`, which is not zero. -/
def HasArg (z : ℂ) (r : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ z = ρ * Complex.exp (r * Complex.I)

namespace HasArg

variable {z w : ℂ} {r s : ℝ}

theorem norm_eq (h : HasArg z r) : z = ‖z‖ * Complex.exp (r * Complex.I) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg hρ.le]

theorem of_norm_eq (h0 : z ≠ 0) (h : z = ‖z‖ * Complex.exp (r * Complex.I)) : HasArg z r :=
  ⟨‖z‖, norm_pos_iff.2 h0, h⟩

theorem ne_zero (h : HasArg z r) : z ≠ 0 := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  exact mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)

theorem mul (h : HasArg z r) (h' : HasArg w s) : HasArg (z * w) (r + s) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  obtain ⟨σ, hσ, rfl⟩ := h'
  refine ⟨ρ * σ, mul_pos hρ hσ, ?_⟩
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
  ring

theorem two_mul (h : HasArg z r) : HasArg (2 * z) r := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  refine ⟨2 * ρ, by positivity, ?_⟩
  push_cast
  ring

theorem exp_eq (h : HasArg z r) (h' : HasArg z s) :
    Complex.exp (r * Complex.I) = Complex.exp (s * Complex.I) :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h.ne_zero))
    (h.norm_eq.symm.trans h'.norm_eq)

theorem exists_eq_add (h : HasArg z r) (h' : HasArg z s) : ∃ n : ℤ, r = s + 2 * π * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h.exp_eq h')
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.im hn
  simp at h1
  linarith

theorem sub_pi (h : HasArg z r) : HasArg (-z) (r - π) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, mul_neg]

theorem arg (h0 : z ≠ 0) : HasArg z (Complex.arg z) :=
  of_norm_eq h0 (Complex.norm_mul_exp_arg_mul_I z).symm

theorem of_mul (h : HasArg (z * w) r) (h' : HasArg z s) : HasArg w (r - s) := by
  obtain ⟨ρ, hρ, hr⟩ := h
  obtain ⟨σ, hσ, rfl⟩ := h'
  refine ⟨ρ / σ, div_pos hρ hσ, ?_⟩
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, div_mul_div_comm, ← hr,
    mul_div_cancel_left₀ _ (mul_ne_zero hσ' (Complex.exp_ne_zero _))]

end HasArg

/-- A continuous function without zeros has a continuous argument. -/
theorem exists_hasArg {f : ℝ → ℂ} (hf : Continuous f) (h0 : ∀ s, f s ≠ 0) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ∀ s, HasArg (f s) (ψ s) := by
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_log_of_starConvex (A := univ)
    (starConvex_univ (0 : ℝ)) (mem_univ _) hf.continuousOn fun s _ => h0 s
  refine ⟨fun s => (L s).im, Complex.continuous_im.comp (continuousOn_univ.1 hL), fun s =>
    ⟨Real.exp (L s).re, Real.exp_pos _, ?_⟩⟩
  rw [← he s (mem_univ s), Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- Two continuous arguments differ by a constant. -/
theorem HasArg.sub_eq_sub {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℂ} {φ ψ : X → ℝ} (hφ : ContinuousOn φ S) (hψ : ContinuousOn ψ S)
    (h : ∀ s ∈ S, HasArg (f s) (φ s)) (h' : ∀ s ∈ S, HasArg (f s) (ψ s)) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : φ y - φ x = ψ y - ψ x := by
  have h1 := Complex.log_sub_log_eq_of_isPreconnected hS
    (ℓ₁ := fun s => φ s * Complex.I) (ℓ₂ := fun s => ψ s * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn hφ).mul continuousOn_const)
    ((Complex.continuous_ofReal.comp_continuousOn hψ).mul continuousOn_const)
    (fun s hs => (h s hs).exp_eq (h' s hs)) hx hy
  have h2 := congrArg Complex.im h1
  simpa using h2

/-- A continuous argument of a function with a limit has a limit. -/
theorem HasArg.exists_tendsto {f : ℝ → ℂ} {ψ : ℝ → ℝ} (hf : Continuous f) (hψ : Continuous ψ)
    (h : ∀ s, HasArg (f s) (ψ s)) {F : Filter ℝ} [F.NeBot] {l : ℂ} (hl : l ≠ 0)
    (hF : Tendsto f F (𝓝 l)) (hS : ∀ T ∈ F, ∃ S ∈ F, S ⊆ T ∧ IsPreconnected S) :
    ∃ x, Tendsto ψ F (𝓝 x) := by
  have h1 : Tendsto (fun s => l⁻¹ * f s) F (𝓝 1) := by simpa [hl] using hF.const_mul l⁻¹
  obtain ⟨S, hSF, hST, hS⟩ := hS _ (h1 (Complex.isOpen_slitPlane.mem_nhds
    Complex.one_mem_slitPlane))
  obtain ⟨s₀, hs₀⟩ := Filter.nonempty_of_mem hSF
  have h2 : ∀ s ∈ S, ψ s = Complex.arg (l⁻¹ * f s) + (ψ s₀ - Complex.arg (l⁻¹ * f s₀)) := by
    intro s hs
    have h3 := HasArg.sub_eq_sub hS hψ.continuousOn
      (ψ := fun s => Complex.arg l + Complex.arg (l⁻¹ * f s))
      (continuousOn_const.add fun s hs => (ContinuousAt.comp (f := fun s => l⁻¹ * f s)
        (Complex.continuousAt_arg (hST hs)) (by fun_prop)).continuousWithinAt) (fun s _ => h s)
      (fun s hs => by
        simpa [hl] using (HasArg.arg hl).mul (HasArg.arg (Complex.slitPlane_ne_zero (hST hs))))
      hs₀ hs
    linarith
  exact ⟨_, (((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1).add_const
    _).congr' (mem_of_superset hSF fun s hs => (h2 s hs).symm)⟩

end KnotContact
