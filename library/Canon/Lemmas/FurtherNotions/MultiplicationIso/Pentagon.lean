/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.StrongFamily

/-!
# The pentagon law up to phases

For a product of frames with a natural family of associators that satisfies the pentagon law up to
phases, the phases satisfy the cocycle law on five factors and do not depend on the frames of the
four points.

## Main results

* `FurtherNotions.MultiplicationIso.pentagon_cocycle`: the law on five factors.
* `FurtherNotions.MultiplicationIso.pentagon_act`: independence of the frames.
-/

open KTheory

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : A → A → A} {r : A → unitary (H →L[ℂ] H) → A}
  {T : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) →* unitary (H →L[ℂ] H)}
  {W : A → A → A → unitary (H →L[ℂ] H)} {d : A → A → A → A → UnitAddCircle}

/-- The family of associators `W` of a product of frames is natural for changes of frame. -/
def IsNatural (r : A → unitary (H →L[ℂ] H) → A)
    (T : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) →* unitary (H →L[ℂ] H))
    (W : A → A → A → unitary (H →L[ℂ] H)) : Prop :=
  ∀ p q s u v w, T (T (u, v), w) * W (r p u) (r q v) (r s w) = W p q s * T (u, T (v, w))

/-- The pentagon law of the associators `W` up to the phases `d`. -/
def IsPentagon (m : A → A → A)
    (T : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) →* unitary (H →L[ℂ] H))
    (W : A → A → A → unitary (H →L[ℂ] H)) (d : A → A → A → A → UnitAddCircle) : Prop :=
  ∀ p q s t, T (W p q s, 1) * W p (m q s) t * T (1, W q s t) =
    phase (d p q s t) * (W (m p q) s t * W p q (m s t))

variable (hr : ∀ p, r p 1 = p)
  (hm : ∀ p q u v, m (r p u) (r q v) = r (m p q) (T (u, v)))
  (hmW : ∀ p q s, r (m (m p q) s) (W p q s) = m p (m q s)) (hW : IsNatural r T W)
  (hp : ∀ a b, T (phase a, phase b) = phase (a + b)) (hd : IsPentagon m T W d)

include hr hmW hW hp hd in
/-- **The phases of the pentagon law satisfy the law on five factors.** -/
theorem pentagon_cocycle [Nontrivial H] (p q s t x : A) :
    d p q s t + d p q (m s t) x + d (m p q) s t x =
      d q s t x + d p (m q s) t x + d p q s (m t x) := by
  have hl : ∀ u v, T (u * v, 1) = T (u, 1) * T (v, 1) := fun u v => by
    rw [← map_mul, Prod.mk_mul_mk, one_mul]
  have hr' : ∀ u v, T (1, u * v) = T (1, u) * T (1, v) := fun u v => by
    rw [← map_mul, Prod.mk_mul_mk, one_mul]
  have h11 : T (1, 1) = 1 := by rw [← Prod.one_eq_mk, map_one]
  have hpl : ∀ θ, T (phase θ, 1) = phase θ := fun θ => by
    rw [← phase_zero, hp, add_zero]
  have hpr : ∀ θ, T (1, phase θ) = phase θ := fun θ => by
    rw [← phase_zero, hp, zero_add]
  have e₁ := congrArg (fun u => T (u, 1)) (hd p q s t)
  simp only [hl, hpl] at e₁
  have e₂ := hd p q (m s t) x
  have e₃ := hW p q (m (m s t) x) 1 1 (W s t x)
  rw [hr, hr, h11, hmW] at e₃
  have e₄ := hd (m p q) s t x
  have e₅ := hW p (m (m q s) t) x 1 (W q s t) 1
  rw [hr, hr, hmW] at e₅
  have e₆ := congrArg (fun u => T (1, u)) (hd q s t x)
  simp only [hr', hpr] at e₆
  have e₇ := hd p (m q s) t x
  have e₈ := hW (m (m p q) s) t x (W p q s) 1 1
  rw [hr, hr, h11, hmW] at e₈
  have e₉ := hd p q s (m t x)
  generalize T (T (W p q s, 1), 1) = A₁ at *
  generalize T (W p (m q s) t, 1) = A₂ at *
  generalize T (T (1, W q s t), 1) = A₃ at *
  generalize W p (m q (m s t)) x = A₄ at *
  generalize T (1, W q (m s t) x) = A₅ at *
  generalize T (1, T (1, W s t x)) = A₆ at *
  generalize T (W (m p q) s t, 1) = B₁ at *
  generalize T (W p q (m s t), 1) = B₂ at *
  generalize W (m p q) (m s t) x = C₁ at *
  generalize W p q (m (m s t) x) = C₂ at *
  generalize T (1, W s t x) = D₁ at *
  generalize W p q (m s (m t x)) = E₀ at *
  generalize W (m (m p q) s) t x = F₁ at *
  generalize W (m p q) s (m t x) = F₂ at *
  generalize W p (m (m q s) t) x = G₁ at *
  generalize T (1, T (W q s t, 1)) = G₂ at *
  generalize T (1, W (m q s) t x) = I₁ at *
  generalize T (1, W q s (m t x)) = I₂ at *
  generalize W (m p (m q s)) t x = J₁ at *
  generalize W p (m q s) (m t x) = J₂ at *
  generalize T (W p q s, 1) = K₁ at *
  have way₁ : A₁ * A₂ * A₃ * A₄ * A₅ * A₆ =
      phase (d p q s t + d p q (m s t) x + d (m p q) s t x) * (F₁ * F₂ * E₀) := by
    calc A₁ * A₂ * A₃ * A₄ * A₅ * A₆ = phase (d p q s t) * (B₁ * (B₂ * A₄ * A₅) * A₆) := by
          rw [e₁]; simp only [mul_assoc]
      _ = phase (d p q s t) * (phase (d p q (m s t) x) * (B₁ * C₁ * (C₂ * A₆))) := by
          rw [e₂, mul_phase_mul]; simp only [mul_assoc]
      _ = phase (d p q s t) * (phase (d p q (m s t) x) * (B₁ * C₁ * D₁ * E₀)) := by
          rw [← e₃]; simp only [mul_assoc]
      _ = _ := by rw [e₄, phase_add, phase_add]; simp only [mul_assoc]
  have way₂ : A₁ * A₂ * A₃ * A₄ * A₅ * A₆ =
      phase (d q s t x + d p (m q s) t x + d p q s (m t x)) * (F₁ * F₂ * E₀) := by
    calc A₁ * A₂ * A₃ * A₄ * A₅ * A₆ = A₁ * A₂ * (A₃ * A₄) * A₅ * A₆ := by simp only [mul_assoc]
      _ = A₁ * A₂ * G₁ * (G₂ * A₅ * A₆) := by rw [e₅]; simp only [mul_assoc]
      _ = phase (d q s t x) * (A₁ * (A₂ * G₁ * I₁) * I₂) := by
          rw [e₆, mul_phase_mul]; simp only [mul_assoc]
      _ = phase (d q s t x) * (phase (d p (m q s) t x) * (A₁ * J₁ * J₂ * I₂)) := by
          rw [e₇, mul_phase_mul A₁]; simp only [mul_assoc]
      _ = phase (d q s t x) * (phase (d p (m q s) t x) * (F₁ * (K₁ * J₂ * I₂))) := by
          rw [e₈]; simp only [mul_assoc]
      _ = _ := by rw [e₉, mul_phase_mul F₁, phase_add, phase_add]; simp only [mul_assoc]
  exact phase_mul_inj (way₁.symm.trans way₂)

include hm hW hd in
/-- **The phases of the pentagon law do not depend on the frames.** -/
theorem pentagon_act [Nontrivial H] (p q s t : A) (u v w z : unitary (H →L[ℂ] H)) :
    d (r p u) (r q v) (r s w) (r t z) = d p q s t := by
  have hW' : ∀ p q s u v w,
      W (r p u) (r q v) (r s w) = star (T (T (u, v), w)) * (W p q s * T (u, T (v, w))) :=
    fun p q s u v w => by
      rw [← hW, ← mul_assoc, Unitary.star_mul_self, one_mul]
  have hT : ∀ u v u' v', T (u * u', v * v') = T (u, v) * T (u', v') := fun u v u' v' => by
    rw [← map_mul, Prod.mk_mul_mk]
  have hTs : ∀ u v, T (star u, star v) = star (T (u, v)) := fun u v => by
    rw [Unitary.star_eq_inv, Unitary.star_eq_inv, Unitary.star_eq_inv, ← map_inv, Prod.inv_mk]
  have h := hd (r p u) (r q v) (r s w) (r t z)
  rw [hm, hm, hm, hW', hW', hW', hW', hW'] at h
  have e₁ : T (star (T (T (u, v), w)) * (W p q s * T (u, T (v, w))), 1) =
      star (T (T (T (u, v), w), z)) * (T (W p q s, 1) * T (T (u, T (v, w)), z)) := by
    rw [← hTs (T (T (u, v), w)) z, ← hT, ← hT, one_mul, Unitary.star_mul_self]
  have e₂ : T (1, star (T (T (v, w), z)) * (W q s t * T (v, T (w, z)))) =
      star (T (u, T (T (v, w), z))) * (T (1, W q s t) * T (u, T (v, T (w, z)))) := by
    rw [← hTs u (T (T (v, w), z)), ← hT, ← hT, one_mul, Unitary.star_mul_self]
  rw [e₁, e₂] at h
  have hc : ∀ a b : unitary (H →L[ℂ] H), a * (star a * b) = b := fun a b => by
    rw [← mul_assoc, Unitary.mul_star_self, one_mul]
  simp only [mul_assoc, hc] at h
  rw [← mul_phase_mul] at h
  have h' := mul_left_cancel h
  simp only [← mul_assoc] at h'
  exact (phase_mul_inj ((hd p q s t).symm.trans ((mul_right_cancel h').trans
    (mul_assoc _ _ _)))).symm

end FurtherNotions.MultiplicationIso
