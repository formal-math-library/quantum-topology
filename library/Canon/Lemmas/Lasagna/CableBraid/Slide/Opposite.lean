/-
The sweep of the opposite exchange.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Sweep

/-!
# Opposite sweeps

The sweep of the opposite exchange has the same radii at all times, so the same shadow; its
heights differ from those of the sweep only on the pair.

## Main results

* `Lasagna.CableBraid.Exchange.Sweep.radius_opposite`, `isFine_opposite`,
  `height_opposite_of_ne`.
-/

open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lasagna.CableBraid.Exchange.Sweep

variable {m : ℕ} {W : Winding m} {n : ℕ} {X : Exchange W n} (S : X.Sweep)

/-- The sweep of the opposite exchange with the same profile and width. -/
def opposite : X.opposite.Sweep := ⟨S.profile, S.width, S.width_pos, S.width_le⟩

/-- The opposite offsets are the conjugate ones. -/
theorem offset_opposite (u : ℝ) (a : Fin n) (τ : ℝ) :
    (S.opposite.state u).offset a τ = conj ((S.state u).offset a τ) := by
  by_cases h1 : a = X.fst
  · subst h1
    rw [show (S.opposite.state u).offset X.fst τ = _ from (S.opposite.state u).offset_fst τ,
      (S.state u).offset_fst τ]
    refine Complex.ext ?_ ?_ <;>
      simp [turnPoint, state, opposite, Exchange.opposite, Exchange.liftSign]
  by_cases h2 : a = X.snd
  · subst h2
    rw [show (S.opposite.state u).offset X.snd τ = _ from (S.opposite.state u).offset_snd τ,
      (S.state u).offset_snd τ]
    refine Complex.ext ?_ ?_ <;>
      simp [turnPoint, state, opposite, Exchange.opposite, Exchange.liftSign]
  · rw [(S.state u).offset_of_ne h1 h2, State.offset_of_ne (X := X.opposite) _ h1 h2,
      Complex.conj_ofReal]
    rfl

theorem turns_opposite (u : ℝ) : (S.opposite.winding u).turns = (S.winding u).turns := rfl

/-- The two sweeps have one shadow. -/
theorem radius_opposite (u : ℝ) : (S.opposite.winding u).radius = (S.winding u).radius := by
  funext a t
  show W.radius _ _ + ((S.opposite.state u).offset a _).re =
    W.radius _ _ + ((S.state u).offset a _).re
  rw [offset_opposite, Complex.conj_re]
  rfl

/-- Parallels outside the pair keep their heights. -/
theorem height_opposite_of_ne (u : ℝ) {a : Fin n} (h : a ≠ X.fst) (h' : a ≠ X.snd) (t : ℝ) :
    (S.opposite.winding u).height a t = (S.winding u).height a t := by
  show W.height _ _ + ((S.opposite.state u).offset a _).im =
    W.height _ _ + ((S.state u).offset a _).im
  rw [offset_opposite, (S.state u).offset_of_ne h h', Complex.conj_im, Complex.ofReal_im, neg_zero,
    (S.state u).offset_of_ne h h', Complex.ofReal_im]
  rfl

/-- The hypotheses hold for both. -/
theorem isFine_opposite {η σ γ d : ℝ} (h : S.IsFine η σ γ d) : S.opposite.IsFine η σ γ d where
  windows := h.windows
  isSmall u := by
    refine ⟨⟨fun a τ => ?_, fun a τ => ?_⟩, fun a j s₀ t₀ hm τ hτ l => ?_⟩
    · show ‖(S.opposite.state u).offset a τ‖ < γ / 2
      rw [offset_opposite, Complex.norm_conj]
      exact (h.isSmall u).norm_lt a τ
    · show ‖(S.opposite.state u).offset a τ‖ < σ / 2
      rw [offset_opposite, Complex.norm_conj]
      exact (h.isSmall u).norm_lt_height a τ
    · show |deriv (fun v => ((S.opposite.state u).offset a v).re) τ| * _ < σ / 2
      simp only [offset_opposite, Complex.conj_re]
      exact (h.isSmall u).deriv_lt a j s₀ t₀ hm τ hτ l
  ramp_lt := h.ramp_lt
  fixed_far := h.fixed_far
  branches_far := h.branches_far

end Lasagna.CableBraid.Exchange.Sweep

end
