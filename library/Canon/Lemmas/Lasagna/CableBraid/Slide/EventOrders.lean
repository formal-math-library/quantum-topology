/-
The orders of the branches at the events of a sweep and of the opposite sweep.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Opposite

/-!
# The branches at the events of two opposite sweeps

At a triple point of a sweep the third parallel is above both parallels of the pair, in the sweep
and in the opposite sweep, or below both in the two, while the pair is in the two orders.  At a
tangency the two branches are in the two orders.

## Main results

* `Lasagna.CableBraid.Exchange.Sweep.IsFine.exists_tripleTime_orders`: triple points.
* `Lasagna.CableBraid.Exchange.Sweep.IsFine.exists_tangencyTime_orders`: tangencies.
-/

open scoped ContDiff ComplexConjugate
open Diagram

noncomputable section

namespace Lasagna.CableBraid.Exchange.Sweep

variable {m : ℕ} {W : Winding m} {n : ℕ} {X : Exchange W n} (S : X.Sweep)

/-- The height of a parallel over a parameter of its component. -/
theorem height_sign_mul (u : ℝ) (a : Fin n) (x : ℝ) :
    (S.winding u).height a ((S.state u).parallels.sign a * x) =
      W.height (X.comp a) x + ((S.state u).offset a x).im := by
  show W.height _ ((S.state u).parallels.sign a * ((S.state u).parallels.sign a * x)) +
    ((S.state u).offset a ((S.state u).parallels.sign a *
      ((S.state u).parallels.sign a * x))).im = _
  rw [Parallels.sign_mul_sign_mul]
  rfl

/-- The height of a parallel of the opposite sweep over a parameter of its component. -/
theorem height_opposite_sign_mul (u : ℝ) (a : Fin n) (x : ℝ) :
    (S.opposite.winding u).height a ((S.state u).parallels.sign a * x) =
      W.height (X.comp a) x - ((S.state u).offset a x).im := by
  refine (S.opposite.height_sign_mul u a x).trans ?_
  rw [offset_opposite, Complex.conj_im, ← sub_eq_add_neg]
  rfl

variable {S} {η σ γ d : ℝ}

/-- In a window the offsets do not change the order of the heights. -/
theorem IsFine.height_sign_mul_order (h : S.IsFine η σ γ d) {u : ℝ} {a b : Fin n} {x y : ℝ}
    (hn : W.NearMeet η (X.comp a) (X.comp b) x y) :
    let z := fun (O : ℝ → Winding n) c w => (O u).height c ((S.state u).parallels.sign c * w)
    (z S.winding a x < z S.winding b y ∧ z S.opposite.winding a x < z S.opposite.winding b y) ∨
      (z S.winding b y < z S.winding a x ∧ z S.opposite.winding b y < z S.opposite.winding a x) := by
  intro z
  obtain ⟨s₀, t₀, hm, hs, ht, -⟩ := hn
  have hi : ∀ c w, |((S.state u).offset c w).im| < σ / 2 := fun c w =>
    (Complex.abs_im_le_norm _).trans_lt ((h.isSmall u).norm_lt_height c w)
  have h1 := abs_lt.1 (hi a x)
  have h2 := abs_lt.1 (hi b y)
  simp only [z, height_sign_mul, height_opposite_sign_mul]
  rcases h.windows.height (X.comp a) (X.comp b) s₀ t₀ hm x y hs.le ht.le with h4 | h4
  · exact Or.inr ⟨by linarith [h4.1], by linarith [h4.1]⟩
  · exact Or.inl ⟨by linarith [h4.1], by linarith [h4.1]⟩

/-- The two sweeps order the pair oppositely where the turn is zero. -/
theorem height_pair_order {u τ : ℝ} (h0 : S.profile.turn u τ = 0) :
    let z := fun (O : ℝ → Winding n) c => (O u).height c ((S.state u).parallels.sign c * τ)
    (z S.winding X.fst < z S.winding X.snd ∧
        z S.opposite.winding X.snd < z S.opposite.winding X.fst) ∨
      (z S.winding X.snd < z S.winding X.fst ∧
        z S.opposite.winding X.fst < z S.opposite.winding X.snd) := by
  intro z
  have hd : z S.winding X.fst - z S.winding X.snd = 2 * X.liftSign * S.width :=
    height_fst_sub_snd h0
  have hd' : z S.opposite.winding X.fst - z S.opposite.winding X.snd =
      -(z S.winding X.fst - z S.winding X.snd) := by
    simp only [z, height_sign_mul, height_opposite_sign_mul, X.comp_snd]
    ring
  have hne : z S.winding X.fst ≠ z S.winding X.snd := fun e => by
    rw [e, sub_self, eq_comm] at hd
    exact mul_ne_zero (mul_ne_zero two_ne_zero X.liftSign_ne_zero) S.width_pos.ne' hd
  rcases hne.lt_or_gt with h1 | h1
  · exact Or.inl ⟨h1, by linarith⟩
  · exact Or.inr ⟨h1, by linarith⟩

/-- **The three branches at a passage.**  They can be listed upwards in the sweep so that in the
opposite sweep the first is below the last and the second is not between them. -/
theorem IsFine.exists_tripleTime_orders (h : S.IsFine η σ γ d) {u : ℝ} {k : Fin n} {υ : ℝ}
    (hk : S.IsPassage η u k υ) :
    ∃ i j l s t r, IsTripleTime (fun u a x => vertProj ((S.winding u).curve a x)) u i j l s t r ∧
      (S.winding u).height i s < (S.winding u).height j t ∧
      (S.winding u).height j t < (S.winding u).height l r ∧
      (S.opposite.winding u).height i s < (S.opposite.winding u).height l r ∧
      ((S.opposite.winding u).height l r < (S.opposite.winding u).height j t ∨
        (S.opposite.winding u).height j t < (S.opposite.winding u).height i s) := by
  have h3 := isTripleTime h hk
  have hp := height_pair_order (S := S) (S.profile.turn_ends_eq_zero hk.1).2
  have hn2 : W.NearMeet η (X.comp X.snd) (X.comp k) (S.profile.movingEnd u) υ := by
    rw [X.comp_snd]
    exact hk.2.2
  rcases h.height_sign_mul_order hk.2.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases h.height_sign_mul_order (u := u) hn2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases hp with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · exact ⟨_, _, _, _, _, _, h3, c1, b1, a2, Or.inr c2⟩
  · exact ⟨_, _, _, _, _, _, h3.swap₁₂, c1, a1, b2, Or.inr c2⟩
  · exact (lt_asymm c2 (a2.trans b2)).elim
  · exact (lt_asymm c1 (a1.trans b1)).elim
  · exact (lt_asymm c1 (b1.trans a1)).elim
  · exact (lt_asymm c2 (b2.trans a2)).elim
  · exact ⟨_, _, _, _, _, _, h3.swap₂₃.swap₁₂, a1, c1, b2, Or.inl c2⟩
  · exact ⟨_, _, _, _, _, _, h3.swap₁₂.swap₂₃.swap₁₂, b1, c1, a2, Or.inl c2⟩

/-- **The two branches at a tangency.**  The two sweeps order them oppositely. -/
theorem IsFine.exists_tangencyTime_orders (h : S.IsFine η σ γ d) {u : ℝ}
    (hu : |S.profile.level u| = 1) :
    ∃ i j s t, IsTangencyTime (fun u a x => vertProj ((S.winding u).curve a x)) u i j s t ∧
      ((S.winding u).height i s < (S.winding u).height j t ∧
          (S.opposite.winding u).height j t < (S.opposite.winding u).height i s ∨
        (S.winding u).height j t < (S.winding u).height i s ∧
          (S.opposite.winding u).height i s < (S.opposite.winding u).height j t) :=
  ⟨_, _, _, _, isTangencyTime h hu, height_pair_order (S.profile.turn_ends_eq_zero hu.le).2⟩

end Lasagna.CableBraid.Exchange.Sweep

end
