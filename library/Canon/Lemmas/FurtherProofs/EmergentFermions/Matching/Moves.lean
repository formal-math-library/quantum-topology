import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Moves
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Comparison

/-!
# Coboundaries compare the data of cocycles on one group

If two cocycles on a group differ by a coboundary in one layer, their data are comparable.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {K : Type} [Group K] {c : CentralInvolution K} {z : Supersimplex K} {i : K → ZMod 2}
  {x x' : AssociatorCochain c} {L L' : K → K → K → K → ℂˣ}

/-- A change of the phases by a coboundary. -/
theorem areComparable_rephase (h : IsDatum z i x L) {F : K → K → K → K → ℂˣ}
    (hF : ∀ e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g, F (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
      (c.shift e₂ (a₂ * g)) (c.shift e₃ (a₃ * g)) = F a₀ a₁ a₂ a₃)
    (h' : IsDatum (rephase F z) i x' L') :
    AreComparable x L x' L' 0 0 fun k l m => F⁻¹ (k * (l * m)) (l * m) m 1 := by
  refine areComparable_of_isDatum h h' (r := 0) (q := 0) (S := F⁻¹) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => ?_) (fun _ _ _ => ?_) (fun _ _ _ _ => ?_) (fun a₀ a₁ a₂ a₃ a₄ => ?_)
    (fun e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g => ?_)
  · simp
  · simp [datumTwist, rephase]
  · simp [datumCharge, rephase]
  · have h1 : homomorphismSign 0 0 (datumTwist (rephase F z)) (datumCharge z (stepBit i))
        (datumCharge (rephase F z) (stepBit i)) a₀ a₁ a₂ a₃ a₄ = 0 := by simp [homomorphismSign]
    have h2 : lift 0 = 0 := rfl
    rw [h1, h2, mul_zero, mul_zero, root_zero, one_mul]
    change z.phase a₀ a₁ a₂ a₃ a₄ * _ * root (datumRoot z (stepBit i) a₀ a₁ a₂ a₃ a₄) * _ = _
    refine Additive.ofMul.injective ?_
    simp only [Pi.inv_apply, ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · have h2 : lift 0 = 0 := rfl
    simp [sourceRoot, targetRoot, pairRoot, h2, hF, root_zero]

theorem phase_mul_root_eq {p : ℂˣ} {E M' n₁ n₂ n₃ Y M n₄ n₅ : ZMod 8}
    (h : E + (M' + (n₁ + n₂ + n₃)) = Y + (M + (n₄ + n₅))) :
    p * root E * root M' * (root n₁ * root n₂ * root n₃) =
      root Y * (p * root M * (root n₄ * root n₅)) := by
  have h1 := congrArg root h
  simp only [root_add] at h1
  rw [mul_assoc p, mul_assoc p, mul_assoc (root E), h1, mul_assoc p, mul_left_comm]

/-- A change of the fermion layer by a coboundary. -/
theorem areComparable_gauge (h : IsDatum z i x L) {k : K → K → K → ZMod 2}
    (hk : ∀ e₀ e₁ e₂ a₀ a₁ a₂ g, k (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
      (c.shift e₂ (a₂ * g)) = k a₀ a₁ a₂)
    (h' : IsDatum (gauge k 0 z) i x' L') :
    AreComparable x L x' L' 0 (fun a b => k (a * b) b 1) fun a b d => root (2 * (2 * lift
      (gaugeCell k (stepBit i) (twist z.parity) z.majorana z.fermion (a * (b * d)) (b * d) d
        1))) := by
  refine areComparable_of_isDatum h h' (r := 0) (q := k) (S := fun a b d e => root (2 * (2 * lift
    (gaugeCell k (stepBit i) (twist z.parity) z.majorana z.fermion a b d e))))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => ?_) (fun _ _ _ => ?_) (fun a₀ a₁ a₂ a₃ => ?_)
    (fun a₀ a₁ a₂ a₃ a₄ => ?_)
    (fun e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g => ?_)
  · simp [hk]
  · simp [datumTwist, gauge, change]
  · have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [datumCharge, closedFermion, gauge, change, coboundaryTwo]
    linear_combination -(k a₁ a₂ a₃ + k a₀ a₁ a₃) * h2
  · refine (congrArg (fun e => z.phase a₀ a₁ a₂ a₃ a₄ * root (_ + e) * _ * _)
      (by simp : (0 - 0 + 0 - 0 + 0 : ZMod 8) = 0)).trans ?_
    rw [add_zero]
    exact phase_mul_root_eq (gaugeCell_coboundary k (twist_closed z.parity) h.majorana_apply
      z.coboundary_fermion ![a₀, a₁, a₂, a₃, a₄, a₄, a₄])
  · have h1 := gaugeCell_shift (ι := K × ZMod 2) (fun a b d => k a.1 b.1 d.1)
      (i := fun a b => stepBit i a.1 b.1) (i' := fun a b => stepBit i a.1 b.1 + (a.2 + b.2))
      (f := Prod.snd)
      (fun a b d e => twist_closed z.parity a.1 b.1 d.1 e.1)
      (fun a b d => h.majorana_apply a.1 b.1 d.1) (fun _ _ => rfl)
      (fun a b d e f => z.coboundary_fermion a.1 b.1 d.1 e.1 f.1)
      ![(a₀, e₀), (a₁, e₁), (a₂, e₂), (a₃, e₃), (a₃, e₃), (a₃, e₃), (a₃, e₃)]
    rw [← root_add, ← root_add]
    simp only [gaugeCell, hk, h.stepBit_shift, h.twist_shift, h.majorana_shift, h.fermion_shift]
    exact congrArg root h1

/-- A change of the twist by a coboundary. -/
theorem areComparable_retwist (h : IsDatum z i x L) {r : K → K → ZMod 2}
    (hr : ∀ e₀ e₁ a₀ a₁ g, r (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g)) = r a₀ a₁)
    (h' : IsDatum (retwist r z) i x' L') :
    AreComparable x L x' L' (fun k => r k 1) (fun k l => r (k * l) l * stepBit i l 1)
      fun k l m => root (retwistCell r (stepBit i) (twist z.parity) z.majorana z.fermion
        (k * (l * m)) (l * m) m 1) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have ht : twist (retwist r z).parity =
      fun a b d => twist z.parity a b d + (r b d + r a d + r a b) := by
    funext a b d
    simp only [retwist, change, twist]
    ring
  have hb : datumTwist (retwist r z) = fun a b d =>
      twist z.parity a b d + (r b d + r a d + r a b) + z.majorana a b d := by
    funext a b d
    rw [datumTwist, ht]
    rfl
  have hA : datumCharge (retwist r z) (stepBit i) = closedFermion (stepBit i)
      (fun a b d => twist z.parity a b d + (r b d + r a d + r a b)) z.majorana
        (fun a b d e => z.fermion a b d e + r a b * z.majorana b d e) := by
    rw [datumCharge, ht]
    rfl
  refine areComparable_of_isDatum h h' (r := r) (q := fun a b d => r a b * stepBit i b d)
    (S := fun a b d e => root (retwistCell r (stepBit i) (twist z.parity) z.majorana z.fermion
      a b d e)) hr (fun _ _ _ _ _ _ _ => ?_) (fun a₀ a₁ a₂ => ?_) (fun a₀ a₁ a₂ a₃ => ?_)
    (fun a₀ a₁ a₂ a₃ a₄ => ?_) (fun e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g => ?_)
  · rw [hr, h.stepBit_shift, mul_add]
  · rw [hb, datumTwist]
    linear_combination -(r a₁ a₂ + r a₀ a₁) * h2
  · have h1 := h.majorana_apply a₁ a₂ a₃
    rw [hA, datumCharge, closedFermion, closedFermion]
    linear_combination -r a₀ a₁ * h1 - (r a₀ a₁ * stepBit i a₂ a₃ + r a₀ a₁ * stepBit i a₁ a₃ +
      r a₁ a₂ * stepBit i a₂ a₃) * h2
  · rw [hb, hA, datumRoot, ht]
    exact phase_mul_root_eq (retwistCell_coboundary r (twist_closed z.parity) h.majorana_apply
      z.coboundary_fermion ![a₀, a₁, a₂, a₃, a₄, a₄, a₄])
  · have h1 := retwistCell_shift (ι := K × ZMod 2) (fun a b => r a.1 b.1)
      (i := fun a b => stepBit i a.1 b.1) (i' := fun a b => stepBit i a.1 b.1 + (a.2 + b.2))
      (f := Prod.snd)
      (fun a b d e => twist_closed z.parity a.1 b.1 d.1 e.1)
      (fun a b d => h.majorana_apply a.1 b.1 d.1) (fun _ _ => rfl)
      (fun a b d e f => z.coboundary_fermion a.1 b.1 d.1 e.1 f.1)
      ![(a₀, e₀), (a₁, e₁), (a₂, e₂), (a₃, e₃), (a₃, e₃), (a₃, e₃), (a₃, e₃)]
    rw [← root_add, ← root_add, hb, hA]
    simp only [retwistCell, hr, h.stepBit_shift, h.twist_shift, h.majorana_shift, h.fermion_shift]
    exact congrArg root h1

/-- The steps of a sum of bits. -/
theorem stepBit_add {s : K → K → ZMod 2}
    (hs : ∀ e₀ e₁ a₀ a₁ g, s (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g)) = s a₀ a₁) :
    stepBit (fun k => i k + s k 1) = fun a b => stepBit i a b + s a b := by
  funext a b
  have h1 := hs 0 0 (a * b⁻¹) 1 b
  rw [c.shift_zero, c.shift_zero, inv_mul_cancel_right, one_mul] at h1
  rw [stepBit, h1, stepBit]

/-- A change of the Majorana layer by a coboundary. -/
theorem areComparable_majorana (h : IsDatum z i x L) {s : K → K → ZMod 2}
    (hs : ∀ e₀ e₁ a₀ a₁ g, s (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g)) = s a₀ a₁)
    (h' : IsDatum (stack z (boundary z.parity s) rfl) (fun k => i k + s k 1) x' L') :
    AreComparable x L x' L' (fun k => s k 1)
      (fun k l => s (k * l) l * stepBit i l 1 + s (k * l) 1 * z.majorana (k * l) l 1)
      fun k l m => root (majoranaCell s (stepBit i) (twist z.parity) z.majorana z.fermion
        (k * (l * m)) (l * m) m 1) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hs' (e₀ e₁ e₂ a₀ a₁ a₂ g) : twist s (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
      (c.shift e₂ (a₂ * g)) = twist s a₀ a₁ a₂ := by simp only [twist, hs]
  have hi := stepBit_add (i := i) hs
  refine areComparable_of_isDatum h h' (r := s)
    (q := fun a b d => s a b * stepBit i b d + s a d * z.majorana a b d)
    (S := fun a b d e => root (majoranaCell s (stepBit i) (twist z.parity) z.majorana z.fermion
      a b d e)) hs (fun _ _ _ _ _ _ _ => ?_) (fun a₀ a₁ a₂ => ?_) (fun a₀ a₁ a₂ a₃ => ?_)
    (fun a₀ a₁ a₂ a₃ a₄ => ?_) (fun e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g => ?_)
  · rw [hs, hs, h.stepBit_shift, h.majorana_shift]
    ring
  · change twist z.parity a₀ a₁ a₂ + z.majorana a₀ a₁ a₂ + s a₀ a₂ =
      twist z.parity a₀ a₁ a₂ + (z.majorana a₀ a₁ a₂ + (s a₁ a₂ + s a₀ a₂ + s a₀ a₁)) +
        (s a₁ a₂ + s a₀ a₁)
    linear_combination -(s a₁ a₂ + s a₀ a₁) * h2
  · rw [hi]
    change _ = z.fermion a₀ a₁ a₂ a₃ + (twist z.parity a₀ a₁ a₂ + twist s a₀ a₁ a₂) * s a₂ a₃ +
      cupOne (twist s) z.majorana a₀ a₁ a₂ a₃ + (twist z.parity a₀ a₁ a₂ +
        (z.majorana a₀ a₁ a₂ + twist s a₀ a₁ a₂)) * (stepBit i a₂ a₃ + s a₂ a₃) + _
    simp only [datumCharge, closedFermion, cupOne, h.majorana_apply]
    unfold twist
    linear_combination -(s a₂ a₃ * (z.parity a₁ a₂ + z.parity a₀ a₂ + z.parity a₀ a₁ + s a₁ a₂ +
      s a₀ a₂ + s a₀ a₁ + stepBit i a₁ a₂ + stepBit i a₀ a₂ + stepBit i a₀ a₁) +
      s a₀ a₃ * (stepBit i a₁ a₂ + stepBit i a₀ a₁ + stepBit i a₁ a₃) +
      s a₁ a₃ * (stepBit i a₂ a₃ + stepBit i a₁ a₃ + stepBit i a₁ a₂) +
      s a₀ a₁ * (stepBit i a₂ a₃ + stepBit i a₁ a₃) + s a₁ a₂ * stepBit i a₂ a₃) * h2
  · rw [hi]
    have h1 (p : ℂˣ) (T E : ZMod 8) : p * root (-T) * root E = p * root (E - T) := by
      rw [mul_assoc, ← root_add, neg_add_eq_sub]
    exact (congrArg (· * _ * _) (h1 _ _ _)).trans (phase_mul_root_eq (majoranaCell_coboundary s
      (twist_closed z.parity) h.majorana_apply z.coboundary_fermion ![a₀, a₁, a₂, a₃, a₄, a₄, a₄]))
  · have h1 := majoranaCell_shift (ι := K × ZMod 2) (fun a b => s a.1 b.1)
      (i := fun a b => stepBit i a.1 b.1) (i' := fun a b => stepBit i a.1 b.1 + (a.2 + b.2))
      (f := Prod.snd)
      (fun a b d e => twist_closed z.parity a.1 b.1 d.1 e.1)
      (fun a b d => h.majorana_apply a.1 b.1 d.1) (fun _ _ => rfl)
      (fun a b d e f => z.coboundary_fermion a.1 b.1 d.1 e.1 f.1)
      ![(a₀, e₀), (a₁, e₁), (a₂, e₂), (a₃, e₃), (a₃, e₃), (a₃, e₃), (a₃, e₃)]
    rw [← root_add, ← root_add, hi]
    simp only [majoranaCell, cupOne, hs, hs', h.stepBit_shift, h.twist_shift, h.majorana_shift,
      h.fermion_shift]
    exact congrArg root h1

end FurtherProofs.EmergentFermions
