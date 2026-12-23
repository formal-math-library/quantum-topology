/-
The Maslov class of a solid torus in the resolved conifold and the Maslov indices of its loops.
-/
import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.Geometry.Conifold.EndMaslov

/-!
# The Maslov class and the Maslov indices of loops

The Maslov index of a loop in a Lagrangian solid torus counts how often the square of the phase of
the holomorphic volume form turns along the loop.  The Maslov class is zero if and only if all these
indices are.

* `ConifoldTransition.hasZeroMaslovClass_iff`
-/

open scoped Real ContDiff

namespace ConifoldTransition

open Complex

/-- A continuous nowhere vanishing function on the solid torus has a periodic argument if and only
if the argument of its square does not change along any loop. -/
theorem exists_periodic_angle_iff {Ω : ℝ × ℂ → ℂ} (hc : Continuous Ω) (hne : ∀ x, Ω x ≠ 0) :
    (∃ θ : ℝ × ℂ → ℝ, Continuous θ ∧ (∀ t v, θ (t + 2 * π, v) = θ (t, v)) ∧
      ∀ x, Ω x = (‖Ω x‖ : ℂ) * exp (θ x * I)) ↔
    ∀ (γ : ℝ → ℝ × ℂ) (α : ℝ → ℝ), Continuous γ → Continuous α →
      (∃ n : ℤ, γ 1 = ((γ 0).1 + n * (2 * π), (γ 0).2)) →
      (∀ t, Ω (γ t) ^ 2 = (‖Ω (γ t)‖ : ℂ) ^ 2 * exp (α t * I)) → α 1 = α 0 := by
  constructor
  · rintro ⟨θ, hθ, hθp, h⟩ γ α hγ hα ⟨n, hn⟩ hγα
    have h1 := eq_of_continuous_of_forall_exists_int_mul
      (g := fun t : ℝ => ((2 * θ (γ t) - α t : ℝ) : ℂ) * I) (by fun_prop) (fun t => by
        refine exp_eq_one_iff.1 ?_
        have h2 : (‖Ω (γ t)‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2
          (hne _)))
        have h3 := hγα t
        rw [h, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm, mul_pow] at h3
        have h4 := mul_left_cancel₀ h2 h3
        rw [← exp_nat_mul] at h4
        rw [ofReal_sub, sub_mul, exp_sub, ← h4, div_eq_one_iff_eq (exp_ne_zero _)]
        congr 1
        push_cast
        ring) 1 0
    have h2 : θ (γ 1) = θ (γ 0) := by
      have h3 : Function.Periodic (fun t => θ (t, (γ 0).2)) (2 * π) := fun t => hθp t _
      rw [hn]
      exact h3.int_mul n _
    have h3 := ofReal_injective (mul_right_cancel₀ I_ne_zero h1)
    linarith
  · intro h
    have hu : IsSimplyConnected (Set.univ : Set (ℝ × ℂ)) := by
      have : ContractibleSpace (Set.univ : Set (ℝ × ℂ)) :=
        (convex_univ (𝕜 := ℝ)).contractibleSpace ⟨0, trivial⟩
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨L, hL, hLΩ⟩ := exists_continuousOn_eqOn_exp_comp hu isOpen_univ hc.continuousOn
      (by rintro ⟨x, -, hx⟩; exact hne x hx)
    rw [continuousOn_univ] at hL
    have hexp : ∀ x, Ω x = (‖Ω x‖ : ℂ) * exp ((L x).im * I) := fun x => by
      rw [← hLΩ (Set.mem_univ x), Function.comp_apply, norm_exp, ofReal_exp, ← Complex.exp_add,
        re_add_im]
    refine ⟨fun x => (L x).im, by fun_prop, fun t v => ?_, hexp⟩
    have h1 := h (fun s => (t + s * (2 * π), v)) (fun s => 2 * (L (t + s * (2 * π), v)).im)
      (by fun_prop) (by fun_prop) ⟨1, by simp⟩ fun s => by
        conv_lhs => rw [hexp, mul_pow, ← exp_nat_mul]
        congr 2
        push_cast
        ring
    simpa using h1

/-- **The Maslov class of a solid torus is zero** if and only if the Maslov indices of all its loops
are: the argument of the square of the holomorphic volume form does not change along any loop. -/
theorem hasZeroMaslovClass_iff {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hi : ContDiff ℝ ∞ i) (hr : ∀ x, i x ∈ resolvedConifold)
    (hp : ∀ t v, i (t + 2 * π, v) = i (t, v)) {Ω : ℝ × ℂ → ℂ}
    (hΩ : ∀ x, Ω x = holomorphicVolume (i x)
      ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1), fderiv ℝ i x (0, I)]) (h0 : ∀ x, Ω x ≠ 0) :
    HasZeroMaslovClass i ↔ ∀ (γ : ℝ → ℝ × ℂ) (α : ℝ → ℝ), Continuous γ → Continuous α →
      (∃ n : ℤ, γ 1 = ((γ 0).1 + n * (2 * π), (γ 0).2)) →
      (∀ t, Ω (γ t) ^ 2 = (‖Ω (γ t)‖ : ℂ) ^ 2 * exp (α t * I)) → α 1 = α 0 := by
  have hc : Continuous Ω := by
    have h1 (u : ℝ × ℂ) : Continuous fun x => fderiv ℝ i x u :=
      (hi.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [funext hΩ]
    refine continuous_holomorphicVolume_of hi.continuous (continuous_pi fun k => ?_)
    fin_cases k
    exacts [h1 _, h1 _, h1 _]
  rw [← exists_periodic_angle_iff hc h0]
  constructor
  · rintro ⟨-, -, -, θ, hθ, hθp, h⟩
    exact ⟨θ, hθ, hθp, fun x => by rw [hΩ]; exact (h x).2⟩
  · rintro ⟨θ, hθ, hθp, h⟩
    exact ⟨hi, hr, hp, θ, hθ, hθp, fun x => by rw [← hΩ]; exact ⟨h0 x, h x⟩⟩

end ConifoldTransition
