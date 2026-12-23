/-
Lifting one arc of a normal form over the arc with the next number.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Intersection
import Canon.Lemmas.LinkPoly.Mutation.Parallel.LiftShape

/-!
# Lifting an arc over its neighbour

In a normal form let the arc to `q₁` rise, let the arc to `q₂` fall and have the next number.
Switching their crossings one after the other, in the order of the passages of the second arc
counted from its exit, leads to the normal form with the two numbers exchanged.  Each smoothing on
the way is shaped for the exchanged numbers.  If all of them have one value `y` on an outside, the
two values there differ by a power of the step given by `y`, the exponent being the number of
meetings of the two arcs.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.liftOver`: the over strands of the states on the way.
* `LinkPoly.Mutation.liftStep`: the change of the value at one crossing.

## Main statements

* `LinkPoly.Mutation.MarkedCode.isShaped_smoothAt_liftOver`: the smoothings are shaped.
* `LinkPoly.Mutation.MarkedCode.value_normalCode_lift`: the values before and after.
* `LinkPoly.Mutation.MarkedCode.exists_meets_of_meetNumber_ne_zero`: arcs with a meeting number
  have a crossing.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

/-- The change of the value when a positive crossing, whose smoothing has the value `y`, is
switched back; at a negative crossing it is the inverse change. -/
def liftStep {R : Type*} [CommRing R] (a : Rˣ) (z y : R) : Equiv.Perm R where
  toFun x := coeffSwitch a 1 * x + coeffSmooth a z 1 * y
  invFun x := coeffSwitch a (-1) * x + coeffSmooth a z (-1) * y
  left_inv x := by
    have h : coeffSwitch a (-1) * coeffSwitch a 1 = (1 : R) := coeffSwitch_neg_mul a 1
    have h' : coeffSwitch a (-1) * coeffSmooth a z 1 + coeffSmooth a z (-1) = 0 := by
      simp only [coeffSwitch, coeffSmooth]
      norm_num
      linear_combination ((a : R) * z) * a.mul_inv
    linear_combination x * h + y * h'
  right_inv x := by
    have h : coeffSwitch a 1 * coeffSwitch a (-1) = (1 : R) := by
      rw [mul_comm]; exact coeffSwitch_neg_mul a 1
    have h' : coeffSwitch a 1 * coeffSmooth a z (-1) + coeffSmooth a z 1 = 0 := by
      simp only [coeffSwitch, coeffSmooth]
      norm_num
      linear_combination (-((a⁻¹ : Rˣ) : R) * z) * a.mul_inv
    linear_combination x * h + y * h'

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- The step of a crossing of either sign. -/
theorem liftStep_zpow_apply {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (y x : R) :
    (liftStep a z y ^ ε) x = coeffSwitch a ε * x + coeffSmooth a z ε * y := by
  rcases hε with rfl | rfl
  · rw [zpow_one]; rfl
  · rw [zpow_neg_one]; rfl

/-- The steps are linear in the two values together. -/
theorem liftStep_zpow_mul (c y x : R) (n : ℤ) :
    (liftStep a z (c * y) ^ n) (c * x) = c * (liftStep a z y ^ n) x := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
    congr 1
    show coeffSwitch a 1 * (c * x) + coeffSmooth a z 1 * (c * y) =
      c * (coeffSwitch a 1 * x + coeffSmooth a z 1 * y)
    ring
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
    congr 1
    show coeffSwitch a (-1) * (c * x) + coeffSmooth a z (-1) * (c * y) =
      c * (coeffSwitch a (-1) * x + coeffSmooth a z (-1) * y)
    ring

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

open Classical in
/-- The over strands when the crossings of the arcs to `q₁` and `q₂` with fewer than `n` passages
left on the second arc are lifted. -/
noncomputable def liftOver (κ : ZMod N → ℕ) (φ : ZMod N → Bool) (f : T.code.Dart → ℕ)
    (q₁ q₂ : ZMod N) (n : ℕ) (c : T.code.Crossing) : Bool :=
  if T.Meets q₁ q₂ c ∧ T.passageTo q₂ c < n then
    T.keyOver (κ ∘ Equiv.swap q₁ q₂) (T.blockStart φ) (T.place φ) f c
  else T.keyOver κ (T.blockStart φ) (T.place φ) f c

variable {T} {κ : ZMod N → ℕ} {φ : ZMod N → Bool} {f : T.code.Dart → ℕ} {q₁ q₂ : ZMod N}

/-- Where a closed strand crosses, the numbers do not matter. -/
theorem keyOver_congr_of_free {κ' : ZMod N → ℕ} {s : ZMod N → ZMod 4} {g : T.code.Dart → ℕ}
    {c : T.code.Crossing} (hc : T.OnSide true c) (h : ¬ (T.OnArc (c, 0) ∧ T.OnArc (c, 1))) :
    T.keyOver κ s g f c = T.keyOver κ' s g f c := by
  have hk : ∀ (i : ZMod 4) (κ : ZMod N → ℕ), T.innerKey κ s g f (c, i) =
      if T.OnArc (c, i) then stackKey 1 (κ (T.exitPoint (c, i)))
        ((1 : ZMod 4) - s (T.exitPoint (c, i))).val (g (c, i))
      else stackKey 2 0 0 (f (c, i)) := fun i κ => by
    by_cases ha : T.OnArc (c, i)
    · rw [if_pos ha, innerKey_onSide (d := (c, i)) hc ha]
    · rw [if_neg ha, innerKey_free (by rw [T.region_of_onSide (d := (c, i)) hc]; simp) ha]
  unfold keyOver
  rw [decide_eq_decide, hk, hk, hk, hk]
  by_cases h0 : T.OnArc (c, 0) <;> by_cases h1 : T.OnArc (c, 1)
  · exact absurd ⟨h0, h1⟩ h
  all_goals simp only [if_pos, if_neg, h0, h1, not_false_iff, stackKey_lt_iff]
  all_goals omega

/-- Exchanging two neighbouring numbers. -/
theorem comp_swap_apply (hnb : ∀ Q, T.dir Q = false → Q ≠ q₁ → Q ≠ q₂ → κ Q < κ q₁ ∨ κ q₂ < κ Q)
    {Q : ZMod N} (hQ : T.dir Q = false) :
    (Q = q₁ ∧ (κ ∘ Equiv.swap q₁ q₂) Q = κ q₂) ∨ (Q = q₂ ∧ (κ ∘ Equiv.swap q₁ q₂) Q = κ q₁) ∨
      (Q ≠ q₁ ∧ Q ≠ q₂ ∧ (κ ∘ Equiv.swap q₁ q₂) Q = κ Q ∧ (κ Q < κ q₁ ∨ κ q₂ < κ Q)) := by
  by_cases h1 : Q = q₁
  · exact Or.inl ⟨h1, by rw [h1, Function.comp_apply, Equiv.swap_apply_left]⟩
  by_cases h2 : Q = q₂
  · exact Or.inr (Or.inl ⟨h2, by rw [h2, Function.comp_apply, Equiv.swap_apply_right]⟩)
  · exact Or.inr (Or.inr ⟨h1, h2,
      by rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2], hnb Q hQ h1 h2⟩)

variable (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q')
  (hf : IsStacking T.code f) (h₁ : T.dir q₁ = false) (h₂ : T.dir q₂ = false) (hlt : κ q₁ < κ q₂)
  (hnb : ∀ Q, T.dir Q = false → Q ≠ q₁ → Q ≠ q₂ → κ Q < κ q₁ ∨ κ q₂ < κ Q)

include hκ h₁ h₂ hlt hnb in
/-- Away from the crossings of the two arcs the exchange changes no over strand. -/
theorem keyOver_comp_swap {c : T.code.Crossing} (hc : T.OnSide true c)
    (hM : ¬ T.Meets q₁ q₂ c) :
    T.keyOver (κ ∘ Equiv.swap q₁ q₂) (T.blockStart φ) (T.place φ) f c =
      T.keyOver κ (T.blockStart φ) (T.place φ) f c := by
  by_cases h : T.OnArc (c, 0) ∧ T.OnArc (c, 1)
  · rw [keyOver_eq_decide (injOn_comp_swap h₁ h₂ hκ) hc h.1 h.2,
      keyOver_eq_decide hκ hc h.1 h.2, decide_eq_decide]
    have d1 := (exitPoint_spec (T.region_of_onSide (d := (c, 1)) hc) h.2).1
    have d0 := (exitPoint_spec (T.region_of_onSide (d := (c, 0)) hc) h.1).1
    have hM' : ∀ u v, T.exitPoint (c, 0) = u → T.exitPoint (c, 1) = v →
        (u = q₁ ∧ v = q₂ ∨ u = q₂ ∧ v = q₁) → False := fun u v eu ev e =>
      hM ⟨hc, h.1, h.2, e.imp (fun e => ⟨eu.trans e.1, ev.trans e.2⟩)
        fun e => ⟨eu.trans e.1, ev.trans e.2⟩⟩
    rcases comp_swap_apply hnb d1 with ⟨e1, k1⟩ | ⟨e1, k1⟩ | ⟨-, -, k1, b1⟩ <;>
      rcases comp_swap_apply hnb d0 with ⟨e0, k0⟩ | ⟨e0, k0⟩ | ⟨-, -, k0, b0⟩ <;>
      rw [k1, k0]
    · have := congrArg κ e1; have := congrArg κ e0; omega
    · exact (hM' _ _ e0 e1 (Or.inr ⟨rfl, rfl⟩)).elim
    · have := congrArg κ e1; omega
    · exact (hM' _ _ e0 e1 (Or.inl ⟨rfl, rfl⟩)).elim
    · have := congrArg κ e1; have := congrArg κ e0; omega
    · have := congrArg κ e1; omega
    · have := congrArg κ e0; omega
    · have := congrArg κ e0; omega
  · exact keyOver_congr_of_free hc h

/-- Lifting does not depend on the over strands. -/
theorem liftOver_setOver (o : T.code.Crossing → Bool) (n : ℕ) (c : T.code.Crossing) :
    (T.setOver true o).liftOver κ φ f q₁ q₂ n c = T.liftOver κ φ f q₁ q₂ n c := by
  have hb : (T.setOver true o).blockStart φ = T.blockStart φ := rfl
  have hp : (T.setOver true o).place φ = T.place φ := by
    funext d
    simp only [place, depth, toExit_setOver, exitPoint_setOver]
    rfl
  have ht : (T.setOver true o).passageTo q₂ c = T.passageTo q₂ c := by
    simp only [passageTo, toExit_setOver, exitPoint_setOver]
    rfl
  have hk : ∀ κ : ZMod N → ℕ,
      (T.setOver true o).keyOver κ ((T.setOver true o).blockStart φ) ((T.setOver true o).place φ)
        f c = T.keyOver κ (T.blockStart φ) (T.place φ) f c := fun κ => by
    rw [hb, hp]
    exact decide_eq_decide.2 (by rw [innerKey_setOver, innerKey_setOver])
  have hM : (T.setOver true o).Meets q₁ q₂ c ↔ T.Meets q₁ q₂ c :=
    and_congr Iff.rfl (and_congr (T.onArc_setOver true o _) (and_congr (T.onArc_setOver true o _)
      (by rw [exitPoint_setOver])))
  unfold liftOver
  classical
  exact if_congr (and_congr hM (iff_of_eq (congrArg (· < n) ht)))
    (hk (κ ∘ Equiv.swap q₁ q₂)) (hk κ)

include hκ hf h₁ h₂ hlt hnb in
/-- **The smoothings on the way are shaped** for the exchanged numbers. -/
theorem isShaped_smoothAt_liftOver (hφ₁ : φ q₁ = false) (hφ₂ : φ q₂ = true) {c : T.code.Crossing}
    (hM : T.Meets q₁ q₂ c) :
    ∃ (s : ZMod N → ZMod 4)
      (g f' : ((T.setOver true (T.liftOver κ φ f q₁ q₂ (T.passageTo q₂ c))).smoothAt c
        hM.1.1).code.Dart → ℕ),
      ((T.setOver true (T.liftOver κ φ f q₁ q₂ (T.passageTo q₂ c))).smoothAt c hM.1.1).IsShaped
        (κ ∘ Equiv.swap q₁ q₂) s g f' ∧
      (∀ x ∈ ((T.setOver true (T.liftOver κ φ f q₁ q₂ (T.passageTo q₂ c))).smoothAt c
        hM.1.1).freeDarts, f' x = f (PD.skip c x.1, x.2)) := by
  have hne : q₁ ≠ q₂ := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  let o := T.liftOver κ φ f q₁ q₂ (T.passageTo q₂ c)
  let W := T.setOver true o
  have hW : W.Meets q₁ q₂ c := hM
  let C := W.smoothAt c hM.1.1
  obtain ⟨f', hf', hfree⟩ := hW.exists_isStacking_smoothAt hne (isStacking_setOver hf true o)
  refine ⟨W.liftBlock C φ q₁ q₂, fun x => W.liftPlace φ q₁ q₂ c (PD.skip c x.1, x.2), f',
    ⟨fun Q Q' hQ hQ' => injOn_comp_swap h₁ h₂ hκ Q Q' ((W.dir_smoothAt c hM.1.1 Q).symm.trans hQ)
      ((W.dir_smoothAt c hM.1.1 Q').symm.trans hQ'), hf',
    fun x _ => liftPlace_opp (T := W) φ q₁ q₂ c (PD.skip c x.1, x.2),
    fun x x' hs hs' ha ha' hq e => ?_, fun Q => ?_,
    fun Q hQ hs => hW.not_isMarked_edge_liftBlock hne hQ hs,
    fun x hs ha => hW.shape_liftPlace hne hφ₁ hφ₂ hs ha, fun x hs => ?_⟩, hfree⟩
  · obtain ⟨-, hr, har, hE⟩ := hW.smoothAt_dart hne hs ha
    obtain ⟨-, hr', har', hE'⟩ := hW.smoothAt_dart hne hs' ha'
    rw [hE, hE'] at hq
    obtain ⟨e₁, e₂⟩ :=
      hW.liftPlace_inj hne hφ₁ hφ₂ hr har (PD.skip_ne c x.1) hr' har' (PD.skip_ne c x'.1) hq e
    refine (eq_or_eq_opp_of_toExit hr har hr' har' e₁ e₂).imp
      (fun e' => W.code.resolveDart_injective c (W.code.orientedState W.ori c) e')
      fun e' => W.code.resolveDart_injective c (W.code.orientedState W.ori c)
        (e'.trans rfl : _ = W.code.resolveDart c _ (C.code.opp x))
  · unfold liftBlock blockStart
    split_ifs <;> decide
  · have hs' : T.OnSide true (PD.skip c x) := (W.onSide_smoothAt_iff hM.1.1 true x).1 hs
    rw [hW.keyOver_liftPlace (f := f) (fun Q Q' u v => hκ Q Q' u v) h₁ h₂ hlt hnb hφ₁ hφ₂
      hfree hs]
    refine ((show C.code.oddOver x = W.code.oddOver (PD.skip c x) from rfl).trans
      (oddOver_setOver T hs')).trans ?_
    have ht : W.passageTo q₂ c = T.passageTo q₂ c := by
      simp only [W, passageTo, toExit_setOver, exitPoint_setOver]
      rfl
    refine (liftOver_setOver o _ _).symm.trans ?_
    rw [← ht]
    rfl

/-- The signs of the meetings do not depend on the over strands. -/
theorem meetSign_setOver (q q' : ZMod N) (o : T.code.Crossing → Bool) (c : T.code.Crossing) :
    (T.setOver true o).meetSign q q' c = T.meetSign q q' c := by
  by_cases hc : T.OnSide true c
  swap
  · rw [meetSign, meetSign, if_neg hc, if_neg (show ¬ (T.setOver true o).OnSide true c from hc)]
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 →
      (if (T.setOver true o).code.isOver (c, i) = true then
        (T.setOver true o).code.sign (T.setOver true o).ori c
      else -(T.setOver true o).code.sign (T.setOver true o).ori c) =
      if T.code.isOver (c, i) = true then T.code.sign T.ori c else -T.code.sign T.ori c := by
    intro i hi
    rw [PD.sign_eq_ite (T.setOver true o).code _ c 0, PD.sign_eq_ite T.code T.ori c 0,
      show (T.setOver true o).ori.out = T.ori.out from rfl, zero_add]
    have hr : (T.setOver true o).code.isOver (c, 1) = !(T.setOver true o).code.isOver (c, 0) :=
      (T.setOver true o).code.isOver_rot c 0
    have hr' : T.code.isOver (c, 1) = !T.code.isOver (c, 0) := T.code.isOver_rot c 0
    rcases hi with rfl | rfl
    all_goals
      rw [hr, hr']
      generalize (T.setOver true o).code.isOver (c, 0) = v
      generalize T.code.isOver (c, 0) = v'
      generalize (T.ori.out (c, 0) == T.ori.out (c, 1)) = e
      cases v <;> cases v' <;> cases e <;> rfl
  simp only [meetSign]
  exact if_congr Iff.rfl (if_congr (by simp only [onArc_setOver])
    (if_congr (by simp only [exitPoint_setOver]) (hi 0 (Or.inl rfl))
      (if_congr (by simp only [exitPoint_setOver]) (hi 1 (Or.inr rfl)) rfl)) rfl) rfl

/-- Where the two arcs do not meet there is no sign. -/
theorem meetSign_eq_zero {q q' : ZMod N} {c : T.code.Crossing} (hc : ¬ T.Meets q q' c) :
    T.meetSign q q' c = 0 := by
  unfold meetSign
  by_cases a1 : T.OnSide true c
  swap
  · rw [if_neg a1]
  by_cases a2 : T.OnArc (c, 0) ∧ T.OnArc (c, 1)
  swap
  · rw [if_pos a1, if_neg a2]
  rw [if_pos a1, if_pos a2, if_neg fun e => hc ⟨a1, a2.1, a2.2, Or.inl e⟩,
    if_neg fun e => hc ⟨a1, a2.1, a2.2, Or.inr ⟨e.2, e.1⟩⟩]

/-- Arcs with a meeting number have a meeting, hence a smoothing on the way. -/
theorem exists_meets_of_meetNumber_ne_zero {q q' : ZMod N} (h : T.meetNumber q q' ≠ 0) :
    ∃ c, T.Meets q q' c := by
  by_contra hex
  exact h (Finset.sum_eq_zero fun c _ => meetSign_eq_zero fun hc => hex ⟨c, hc⟩)

include hκ h₁ h₂ hlt hnb in
/-- **The values before and after a lift.**  If all smoothings on the way have the value `y` on
`U`, the value of the normal form is that of the lifted one changed by as many steps as the arcs
meet. -/
theorem value_normalCode_lift (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (U : MarkedCode N) (y : R)
    (hy : ∀ c (hc : T.Meets q₁ q₂ c),
      value a z δ ((T.setOver true (T.liftOver κ φ f q₁ q₂ (T.passageTo q₂ c))).smoothAt c hc.1.1)
        U = y) :
    value a z δ (T.normalCode κ φ f) U = (liftStep a z y ^ T.meetNumber q₁ q₂)
      (value a z δ (T.normalCode (κ ∘ Equiv.swap q₁ q₂) φ f) U) := by
  classical
  have hne : q₁ ≠ q₂ := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  let o := T.liftOver κ φ f q₁ q₂
  let v'' := value a z δ (T.normalCode (κ ∘ Equiv.swap q₁ q₂) φ f) U
  let S : ℕ → ℤ := fun n => ∑ c ∈ Finset.univ.filter fun c =>
    T.Meets q₁ q₂ c ∧ n ≤ T.passageTo q₂ c, T.meetSign q₁ q₂ c
  have hpass : ∀ c, T.passageTo q₂ c ≤ T.depth := fun c => by
    unfold passageTo; split_ifs <;> exact Finset.le_sup (Finset.mem_univ _)
  have hzero : ∀ c, ¬ T.Meets q₁ q₂ c → T.meetSign q₁ q₂ c = 0 := fun c => meetSign_eq_zero
  suffices hrec : ∀ k n, n + k = T.depth + 1 →
      value a z δ (T.setOver true (o n)) U = (liftStep a z y ^ S n) v'' by
    have h0 := hrec (T.depth + 1) 0 (zero_add _)
    have e0 : T.normalCode κ φ f = T.setOver true (o 0) := by
      refine T.withOver_congr (funext fun d => ?_) _ _ _ _
      unfold overOf
      split_ifs with hd
      · rw [show o 0 d.1 = T.keyOver κ (T.blockStart φ) (T.place φ) f d.1 from
          if_neg fun hh => Nat.not_lt_zero _ hh.2]
      · rfl
    have eS : S 0 = T.meetNumber q₁ q₂ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => hzero c fun hh => hc ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hh, Nat.zero_le _⟩
    rw [e0, h0, eS]
  intro k
  induction k with
  | zero =>
    intro n hn
    have eS : S n = 0 := Finset.sum_eq_zero fun c hc => by
      obtain ⟨-, -, hle⟩ := Finset.mem_filter.1 hc
      have := hpass c
      omega
    have e : T.setOver true (o n) = T.normalCode (κ ∘ Equiv.swap q₁ q₂) φ f := by
      refine T.withOver_congr (funext fun d => ?_) _ _ _ _
      unfold overOf
      split_ifs with hd
      · congr 1
        simp only [o, liftOver]
        split_ifs with hh
        · rfl
        · refine (keyOver_comp_swap hκ h₁ h₂ hlt hnb hd fun hM => hh ⟨hM, ?_⟩).symm
          have := hpass d.1
          omega
      · rfl
    rw [eS, e, zpow_zero]
    rfl
  | succ k ih =>
    intro n hn
    have hnext := ih (n + 1) (by omega)
    by_cases hex : ∃ c, T.Meets q₁ q₂ c ∧ T.passageTo q₂ c = n
    · obtain ⟨c, hc, hct⟩ := hex
      have huniq : ∀ x, T.Meets q₁ q₂ x → T.passageTo q₂ x = n → x = c := by
        intro x hx hxt
        obtain ⟨i, hi⟩ : ∃ i, T.exitPoint (c, i) = q₂ := by
          rcases hc.2.2.2 with ⟨-, u⟩ | ⟨u, -⟩
          exacts [⟨1, u⟩, ⟨0, u⟩]
        obtain ⟨j, hj⟩ : ∃ j, T.exitPoint (x, j) = q₂ := by
          rcases hx.2.2.2 with ⟨-, u⟩ | ⟨u, -⟩
          exacts [⟨1, u⟩, ⟨0, u⟩]
        obtain ⟨ai, -, ti, -⟩ := hc.dart hne i
        obtain ⟨aj, -, tj, -⟩ := hx.dart hne j
        rcases eq_or_eq_opp_of_toExit (T.region_of_onSide (d := (c, i)) hc.1) ai
          (T.region_of_onSide (d := (x, j)) hx.1) aj (hi.trans hj.symm)
          (by rw [ti, tj, hi, hj, hct, hxt]) with e | e <;> exact congrArg Prod.fst e
      have hS : S n = T.meetSign q₁ q₂ c + S (n + 1) := by
        have e : (Finset.univ.filter fun x => T.Meets q₁ q₂ x ∧ n ≤ T.passageTo q₂ x) =
            insert c (Finset.univ.filter fun x => T.Meets q₁ q₂ x ∧ n + 1 ≤ T.passageTo q₂ x) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨h, hl⟩ => ?_, ?_⟩
          · rcases hl.lt_or_eq with hl' | hl'
            · exact Or.inr ⟨h, hl'⟩
            · exact Or.inl (huniq x h hl'.symm)
          · rintro (rfl | ⟨h, hl⟩)
            exacts [⟨hc, hct.ge⟩, ⟨h, by omega⟩]
        show Finset.sum _ _ = _
        rw [e, Finset.sum_insert (by simp only [Finset.mem_filter]; omega)]
      have hon : o n c = T.keyOver κ (T.blockStart φ) (T.place φ) f c :=
        if_neg fun hh => by omega
      have hval : o n c = decide (κ (T.exitPoint (c, 1)) < κ (T.exitPoint (c, 0))) ∧
          Function.update (o n) c (!o n c) = o (n + 1) := by
        have hcmp : o n c = decide (κ (T.exitPoint (c, 1)) < κ (T.exitPoint (c, 0))) ∧
            o (n + 1) c = !o n c := by
          rw [hon, show o (n + 1) c = T.keyOver (κ ∘ Equiv.swap q₁ q₂) (T.blockStart φ) (T.place φ)
            f c from if_pos ⟨hc, by omega⟩, keyOver_eq_decide hκ hc.1 hc.2.1 hc.2.2.1,
            keyOver_eq_decide (injOn_comp_swap h₁ h₂ hκ) hc.1 hc.2.1 hc.2.2.1]
          rcases hc.2.2.2 with ⟨u, v⟩ | ⟨u, v⟩ <;>
            simp [u, v, hlt.ne, hlt.ne', hlt, hlt.not_gt]
        refine ⟨hcmp.1, funext fun x => ?_⟩
        by_cases hx : x = c
        · rw [hx, Function.update_self, hcmp.2]
        · rw [Function.update_of_ne hx]
          simp only [o, liftOver]
          refine if_congr (and_congr_right fun h => ?_) rfl rfl
          have : T.passageTo q₂ x ≠ n := fun e => hx (huniq x h e)
          omega
      have hsign : (T.setOver true (o n)).code.sign (T.setOver true (o n)).ori c =
          T.meetSign q₁ q₂ c := by
        rw [← meetSign_setOver q₁ q₂ (o n) c]
        have hov : (T.setOver true (o n)).code.isOver (c, 1) =
            decide (κ (T.exitPoint (c, 1)) < κ (T.exitPoint (c, 0))) :=
          (oddOver_setOver T hc.1).trans hval.1
        have hov0 : (T.setOver true (o n)).code.isOver (c, 0) =
            !(T.setOver true (o n)).code.isOver (c, 1) := by
          rw [show (T.setOver true (o n)).code.isOver (c, 1) =
            !(T.setOver true (o n)).code.isOver (c, 0) from
              (T.setOver true (o n)).code.isOver_rot c 0, Bool.not_not]
        unfold meetSign
        rw [if_pos (show (T.setOver true (o n)).OnSide true c from hc.1),
          if_pos (show (T.setOver true (o n)).OnArc (c, 0) ∧ (T.setOver true (o n)).OnArc (c, 1)
            from ⟨hc.2.1, hc.2.2.1⟩), exitPoint_setOver]
        rcases hc.2.2.2 with ⟨u, v⟩ | ⟨u, v⟩
        · rw [u, v] at hov
          rw [if_pos ⟨u, v⟩, hov0, hov, decide_eq_false hlt.not_gt]
          rfl
        · rw [u, v] at hov
          rw [if_neg (fun hh => hne (hh.1.symm.trans u)), if_pos ⟨v, u⟩, hov, decide_eq_true hlt]
          rfl
      have hε : T.meetSign q₁ q₂ c = 1 ∨ T.meetSign q₁ q₂ c = -1 := by
        rw [← hsign]
        exact PD.sign_eq_one_or (T.setOver true (o n)).code _ c
      rw [value_setOver_update_left hδ U (o n) hc.1, hval.2, hsign, hnext, hS, zpow_add,
        Equiv.Perm.mul_apply, liftStep_zpow_apply hε]
      have := hy c hc
      rw [hct] at this
      rw [this]
    · have hS : S n = S (n + 1) := by
        refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun h => ?_
        have : T.passageTo q₂ x ≠ n := fun e => hex ⟨x, h, e⟩
        omega
      have e : T.setOver true (o n) = T.setOver true (o (n + 1)) := by
        refine T.withOver_congr (funext fun d => ?_) _ _ _ _
        unfold overOf
        split_ifs with hd
        · congr 1
          simp only [o, liftOver]
          refine if_congr (and_congr_right fun h => ?_) rfl rfl
          have : T.passageTo q₂ d.1 ≠ n := fun e => hex ⟨d.1, h, e⟩
          omega
        · rfl
      rw [e, hnext, hS]

end MarkedCode

end Mutation

end LinkPoly
