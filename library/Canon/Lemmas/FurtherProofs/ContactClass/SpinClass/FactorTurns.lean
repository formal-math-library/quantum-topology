/-
The turns of the quotient of the transition factors of two fields.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.GraphTurns
import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookTurns

/-!
# The turns of a quotient of transition factors

Lifts of a field to spinors over the two sides of a surface differ on it by a transition factor.
Let two fields have lifts over both sides.  Along two curves, one for each side, which agree where
the lifts of the two fields do not, the quotient of their transition factors turns half as often as
the normal coordinates of the velocities tell.

## Main results

* `FurtherProofs.ContactClass.winds_zero_of_sq`: loops known by their squares.
* `FurtherProofs.ContactClass.winds_transition_zero`: the quotient of transition factors.
-/

open Set Function Filter PoleDegree EulerVect FloerAnalysis.SpinClass
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- A loop turns zero times if its square is a quotient of such loops. -/
theorem winds_zero_of_sq {f f' g g' r : ℝ → ℂ} {m : ℤ} (hf : Winds f 0) (hf' : Winds f' 0)
    (hg : Winds g m) (hg' : Winds g' m) (hr : Continuous r) (hr0 : ∀ t, r t ≠ 0)
    (hp : Periodic r (2 * π)) (h : ∀ t, g' t * f t = r t * r t * (g t * f' t)) : Winds r 0 := by
  obtain ⟨k, hk⟩ := exists_winds hr hr0 hp
  have h1 := (hk.mul hk).mul (hg.mul hf')
  rw [← funext h] at h1
  have h2 := h1.unique (hg'.mul hf)
  obtain rfl : k = 0 := by omega
  exact hk

/-- The transition factor of the field with the lifts `t`, `t'` by that of the field with the lifts
`s`, `s'`. -/
def transition {M : Type*} (s s' t t' : M → ℂ × ℂ) (q : M) : ℂ :=
  spinorFactor (t q) (t' q) / spinorFactor (s q) (s' q)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- **The quotient of the transition factors turns zero times.** -/
theorem winds_transition_zero {n m : M → ℝ × ℂ} {s s' t t' : M → ℂ × ℂ} {c c' : ℝ → M} {k : ℤ}
    (hs : Winds (fun x => normal (s (c x)) (frameVel E c x)) 0)
    (hs' : Winds (fun x => normal (s' (c' x)) (frameVel E c' x)) 0)
    (ht : Winds (fun x => normal (t (c x)) (frameVel E c x)) k)
    (ht' : Winds (fun x => normal (t' (c' x)) (frameVel E c' x)) k)
    (hn : ∀ x, n (c' x) ≠ 0 ∧ (IsSpinor (n (c' x)) (s (c' x)) ∧ s (c' x) ≠ 0) ∧
      IsSpinor (n (c' x)) (s' (c' x)) ∧ s' (c' x) ≠ 0)
    (hm : ∀ x, m (c' x) ≠ 0 ∧ (IsSpinor (m (c' x)) (t (c' x)) ∧ t (c' x) ≠ 0) ∧
      IsSpinor (m (c' x)) (t' (c' x)) ∧ t' (c' x) ≠ 0)
    (hr : Continuous fun x => transition s s' t t' (c' x)) (hp : Periodic c' (2 * π))
    (h : ∀ x, c' =ᶠ[𝓝 x] c ∨ t (c x) = s (c x) ∧ t' (c' x) = s' (c' x) ∧
      transition s s' t t' (c' x) = 1) :
    Winds (fun x => transition s s' t t' (c' x)) 0 := by
  refine winds_zero_of_sq hs hs' ht ht' hr (fun x => div_ne_zero
    (spinorFactor_ne_zero (hm x).1 (hm x).2.1.1 (hm x).2.1.2 (hm x).2.2.1 (hm x).2.2.2)
    (spinorFactor_ne_zero (hn x).1 (hn x).2.1.1 (hn x).2.1.2 (hn x).2.2.1 (hn x).2.2.2))
    (fun x => by simp only [hp x]) fun x => ?_
  rcases h x with h | ⟨h1, h2, h3⟩
  · have e : c x = c' x := h.self_of_nhds.symm
    obtain ⟨hn0, ⟨hs1, hs2⟩, hs3, hs4⟩ := hn x
    obtain ⟨hm0, ⟨ht1, ht2⟩, ht3, -⟩ := hm x
    have h0 := spinorFactor_ne_zero hn0 hs1 hs2 hs3 hs4
    rw [frameVel_congr h, e]
    have e1 : normal (s' (c' x)) (frameVel E c x) =
        spinorFactor (s (c' x)) (s' (c' x)) ^ 2 * normal (s (c' x)) (frameVel E c x) := by
      rw [← normal_mul, ← eq_spinorFactor hn0 hs1 hs2 hs3]
    have e2 : normal (t' (c' x)) (frameVel E c x) =
        spinorFactor (t (c' x)) (t' (c' x)) ^ 2 * normal (t (c' x)) (frameVel E c x) := by
      rw [← normal_mul, ← eq_spinorFactor hm0 ht1 ht2 ht3]
    rw [e1, e2, transition]
    field_simp
  · rw [h1, h2, h3]
    ring

end FurtherProofs.ContactClass
