import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A periodic continuous argument

A continuous nowhere vanishing function on `ℝ × ℂ`, periodic with period `2 * π` in the first
variable, has a continuous periodic argument as soon as its values on the core `ℝ × {0}` stay
in one open half-plane: they then do not wind around the origin.

* `ConifoldTransition.exists_periodic_angle`
-/

open scoped Real

namespace ConifoldTransition

open Complex

/-- A continuous nowhere vanishing function on `ℝ × ℂ`, periodic in the first variable, whose
values on `ℝ × {0}` lie in the open half-plane around `w`, has a continuous periodic
argument. -/
theorem exists_periodic_angle {Ω : ℝ × ℂ → ℂ} (hc : Continuous Ω) (hne : ∀ x, Ω x ≠ 0)
    (hp : ∀ t v, Ω (t + 2 * π, v) = Ω (t, v)) {w : ℂ}
    (hw : ∀ t, 0 < (Ω (t, 0) * starRingEnd ℂ w).re) :
    ∃ θ : ℝ × ℂ → ℝ, Continuous θ ∧ (∀ t v, θ (t + 2 * π, v) = θ (t, v)) ∧
      ∀ x, Ω x = (‖Ω x‖ : ℂ) * Complex.exp (θ x * Complex.I) := by
  have hu : IsSimplyConnected (Set.univ : Set (ℝ × ℂ)) := by
    have : ContractibleSpace (Set.univ : Set (ℝ × ℂ)) :=
      (convex_univ (𝕜 := ℝ)).contractibleSpace ⟨0, trivial⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, hLΩ⟩ := exists_continuousOn_eqOn_exp_comp hu isOpen_univ hc.continuousOn
    (by rintro ⟨x, -, hx⟩; exact hne x hx)
  rw [continuousOn_univ] at hL
  have hexp : ∀ x, exp (L x) = Ω x := fun x => hLΩ (Set.mem_univ x)
  -- the jump over one period is constant
  have hd : ∀ x y : ℝ × ℂ,
      L (x.1 + 2 * π, x.2) - L x = L (y.1 + 2 * π, y.2) - L y :=
    eq_of_continuous_of_forall_exists_int_mul (by fun_prop) fun x => exp_eq_one_iff.1 <| by
      rw [exp_sub, hexp, hexp, hp x.1 x.2, div_self (hne x)]
  -- on the core `L` differs from a periodic logarithm by a constant
  have hcore : ∀ s t : ℝ, L (s, 0) - log (Ω (s, 0) * starRingEnd ℂ w) =
      L (t, 0) - log (Ω (t, 0) * starRingEnd ℂ w) := by
    intro s t
    have hw₀ : starRingEnd ℂ w ≠ 0 := by
      intro h
      simpa [h] using hw 0
    refine add_right_cancel (b := log (starRingEnd ℂ w)) (eq_of_continuous_of_forall_exists_int_mul
      ?_ (fun u => exp_eq_one_iff.1 ?_) s t
      (g := fun u : ℝ => L (u, 0) - log (Ω (u, 0) * starRingEnd ℂ w) + log (starRingEnd ℂ w)))
    · refine (Continuous.sub (by fun_prop) (continuous_iff_continuousAt.2 fun u => ?_)).add
        continuous_const
      exact (continuousAt_clog (Or.inl (hw u))).comp
        (f := fun u : ℝ => Ω (u, 0) * starRingEnd ℂ w) (by fun_prop)
    · have h : Ω (u, 0) * starRingEnd ℂ w ≠ 0 := mul_ne_zero (hne _) hw₀
      rw [exp_add, exp_sub, hexp, exp_log h, exp_log hw₀]
      field_simp [hne (u, 0), hw₀]
  refine ⟨fun x => (L x).im, by fun_prop, fun t v => ?_, fun x => ?_⟩
  · have h₀ := hcore (0 + 2 * π) 0
    rw [hp] at h₀
    have h : L (t + 2 * π, v) = L (t, v) := by
      linear_combination hd (t, v) (0, 0) + h₀
    exact congrArg Complex.im h
  · conv_lhs => rw [← hexp, ← re_add_im (L x), Complex.exp_add]
    rw [← hexp, norm_exp, ofReal_exp]

end ConifoldTransition
