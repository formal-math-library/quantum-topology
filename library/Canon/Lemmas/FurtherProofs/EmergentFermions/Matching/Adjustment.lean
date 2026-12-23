import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Composition
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Normal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Pullback

/-!
# Changes of a cocycle with given twists

The Majorana layer and the trivialisation of the twist of a cocycle change by coboundaries. We find
a change with given bits, whose data compare with those of the cocycle by given twists.

## Main definitions

* `FurtherProofs.EmergentFermions.IsNormalComparison`: normalised cochains of a comparison.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {K : Type} [Group K] {c : CentralInvolution K} {T : FiniteSupergroup.{0}}
  {p : K → T.carrier}

section Lift

variable {A : Type} {n : ℕ} {f : (Fin n → K) → A} {q : T.carrier → K}
  (hf : ∀ (e : Fin n → ZMod 2) v g, f (fun a => c.shift (e a) (v a * g)) = f v)
include hf

theorem IsIsoModulo.apply_move (hq : IsIsoModulo (superInvolution T) c q) (e : Fin n → ZMod 2)
    (g : T.carrier) (v : Fin n → T.carrier) :
    f (fun a => q (move T (e a) g (v a))) = f fun a => q (v a) := by
  have h (a) : ∃ e', q (move T (e a) g (v a)) = c.shift e' (q (v a) * q g) := by
    rw [move_eq]
    exact (hq.congruent_iff.2 (.shift (e a) (v a * g))).trans (hq.map_mul (v a) g)
  choose e' he using h
  exact (congrArg f (funext he)).trans (hf e' _ _)

theorem apply_inverse (hq : ∀ k, c.Congruent (q (p k)) k) (v : Fin n → K) :
    f (fun a => q (p (v a))) = f v := by
  choose e he using fun a => hq (v a)
  refine (congrArg f (funext fun a => ?_)).trans (hf e v 1)
  rw [he, mul_one]

end Lift

/-- The twists, charges and scalars of a comparison are trivial where an argument is. -/
structure IsNormalComparison (t : K → ZMod 2) (a : K → K → ZMod 2) (S : K → K → K → ℂˣ) :
    Prop where
  twist : t 1 = 0
  charge (k : K) : a 1 k = 0 ∧ a k 1 = 0
  scalar (k l : K) : S 1 k l = 1 ∧ S k 1 l = 1 ∧ S k l 1 = 1

theorem IsNormalComparison.trans {t t' : K → ZMod 2} {a a' : K → K → ZMod 2}
    {S S' : K → K → K → ℂˣ} (h : IsNormalComparison t a S) (h' : IsNormalComparison t' a' S') :
    IsNormalComparison (t + t') (a + a') fun k l m =>
      S k l m * S' k l m * root (compositeRoot (t k) (t l) (t (k * l)) (t' k) (t' l) (t' (k * l))
        (a k l) (a (k * l) m) (a l m) (a k (l * m)) (a' k l) (a' (k * l) m) (a' l m)
        (a' k (l * m))) where
  twist := by simp [h.twist, h'.twist]
  charge k := by simp [h.charge, h'.charge]
  scalar k l := by
    have h0 : lift 0 = 0 := rfl
    simp [h.twist, h'.twist, h.charge, h'.charge, h.scalar, h'.scalar, compositeRoot, pairCell, h0,
      root_zero]

namespace GroupCocycle

variable {γ : T.carrier → T.carrier → ZMod 2} (y : GroupCocycle T γ)
  (hp : IsIsoModulo c (superInvolution T) p) {i i' : K → ZMod 2} {x : AssociatorCochain c}
  {L : K → K → K → K → ℂˣ} (h : IsDatum (pullback p y.val) i x L)
include hp h

/-- A change of the Majorana layer that gives the data other bits. -/
theorem exists_datum_bits (hi' : ∀ e k, i' (c.shift e k) = i' k + e) (hi₁ : i' 1 = 0) :
    ∃ y' : GroupCocycle T γ, y'.cls = y.cls ∧ ∃ x' L', IsDatum (pullback p y'.val) i' x' L' ∧
      ∃ t a S, AreComparable x L x' L' t a S ∧ IsNormalComparison t a S := by
  have hn := y.isNormalised.pullback p
  obtain ⟨q, hq, -, hqp⟩ := hp.exists_inverse
  let s (a b : K) : ZMod 2 := i (a * b⁻¹) + i' (a * b⁻¹)
  have hs (e₀ e₁ a₀ a₁ g) : s (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g)) = s a₀ a₁ := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [s, IsDatum.shift_mul_inv_shift, h.bit_shift, hi']
    linear_combination (e₀ + e₁) * h2
  have hs₁ (a : K) : s a a = 0 := by
    have h1 := h.stepBit_self hn a
    rw [stepBit] at h1
    change i (a * a⁻¹) + i' (a * a⁻¹) = 0
    rw [h1, mul_inv_cancel, hi₁, add_zero]
  have hs' (e₀ e₁ g a₀ a₁) : s (q (move T e₀ g a₀)) (q (move T e₁ g a₁)) = s (q a₀) (q a₁) :=
    hq.apply_move (f := fun v : Fin 2 → K => s (v 0) (v 1)) (fun e v g => hs _ _ _ _ _)
      ![e₀, e₁] g ![a₀, a₁]
  have hp' : (fun a b => s (q (p a)) (q (p b))) = s := funext fun a => funext fun b =>
    apply_inverse (f := fun v : Fin 2 → K => s (v 0) (v 1)) (fun e v g => hs _ _ _ _ _) hqp ![a, b]
  let y' : GroupCocycle T γ :=
    { val := stack y.val (boundary y.val.parity fun a b => s (q a) (q b)) rfl
      parity_eq := y.parity_eq
      pullback_shift := (y.isInvariant.stack (.boundary y.isInvariant.parity hs') rfl).pullback_act
      isNormalised := y.isNormalised.stack
        (.boundary y.isNormalised.parity fun a => hs₁ (q a)) rfl }
  have hz : pullback p y'.val =
      stack (pullback p y.val) (boundary (pullback p y.val).parity s) rfl :=
    congrArg (fun s => stack (pullback p y.val) (boundary (pullback p y.val).parity s) rfl) hp'
  have hb : (fun k => i k + s k 1) = i' := funext fun k => by
    simp only [s, inv_one, mul_one]
    exact CharTwo.add_cancel_left _ _
  have hm : (pullback p y'.val).majorana = twist (stepBit i') := by
    rw [hz, ← hb, stepBit_add hs]
    refine (congrArg (fun n a b c => n a b c + twist s a b c) h.majorana).trans
      (funext fun a => funext fun b => funext fun c => ?_)
    simp only [twist]
    ring
  obtain ⟨x', L', h'⟩ := (y'.isInvariant.isShiftInvariant hp).exists_isDatum hi' hm
  refine ⟨y', y.isInvariant.cls_stack_boundary (s := fun a b => s (q a) (q b)) hs', x', L', h', _,
    _, _, areComparable_majorana h hs (by rwa [hb, ← hz]), hs₁ 1, fun k => ?_, fun k l => ?_⟩
  · simp [hs₁, h.stepBit_self hn, hn.majorana]
  · have h1 := majoranaCell_self hs₁ (h.stepBit_self hn) (twist_self hn.parity) hn.majorana
      hn.fermion
    simp [h1, root_zero]

/-- A change of the trivialisation of the twist by given twists. -/
theorem exists_datum_retwist {t : K → ZMod 2} (ht : ∀ e k, t (c.shift e k) = t k) (ht₁ : t 1 = 0) :
    ∃ (γ' : T.carrier → T.carrier → ZMod 2) (y' : GroupCocycle T γ'), y'.cls = y.cls ∧
      ∃ x' L', IsDatum (pullback p y'.val) i x' L' ∧
        ∃ a S, AreComparable x L x' L' t a S ∧ IsNormalComparison t a S := by
  have hn := y.isNormalised.pullback p
  obtain ⟨q, hq, -, hqp⟩ := hp.exists_inverse
  let r (a b : K) : ZMod 2 := t (a * b⁻¹)
  have hr (e₀ e₁ a₀ a₁ g) : r (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g)) = r a₀ a₁ := by
    simp only [r, IsDatum.shift_mul_inv_shift, ht]
  have hr₁ (a : K) : r a a = 0 := by
    simp only [r, mul_inv_cancel, ht₁]
  let γ' (a b : T.carrier) : ZMod 2 := y.val.parity a b + r (q a) (q b)
  have hγ' (e₀ e₁ g a₀ a₁) : γ' (move T e₀ g a₀) (move T e₁ g a₁) = γ' a₀ a₁ + (e₀ + e₁) := by
    have h1 := hq.apply_move (f := fun v : Fin 2 → K => r (v 0) (v 1)) (fun e v g => hr _ _ _ _ _)
      ![e₀, e₁] g ![a₀, a₁]
    simp only [γ', y.isInvariant.parity]
    exact (congrArg (y.val.parity a₀ a₁ + (e₀ + e₁) + ·) h1).trans (add_right_comm _ _ _)
  let y' : GroupCocycle T γ' :=
    { val := withParity γ' y.val
      parity_eq := parity_withParity _ _
      pullback_shift := (y.isInvariant.withParity hγ').pullback_act
      isNormalised := y.isNormalised.retwist fun a => by
        simp only [γ', hr₁, add_zero]
        exact CharTwo.add_self_eq_zero _ }
  have hz : pullback p y'.val = retwist r (pullback p y.val) :=
    congrArg (retwist · (pullback p y.val)) (funext fun a => funext fun b =>
      (CharTwo.add_cancel_left _ _).trans (apply_inverse (f := fun v : Fin 2 → K => r (v 0) (v 1))
        (fun e v g => hr _ _ _ _ _) hqp ![a, b]))
  obtain ⟨x', L', h'⟩ := (y'.isInvariant.isShiftInvariant hp).exists_isDatum h.bit_shift h.majorana
  refine ⟨γ', y', y.isInvariant.cls_withParity hγ', x', L', h', ?_⟩
  rw [hz] at h'
  have h2 := areComparable_retwist h hr h'
  have h3 : (fun k => r k 1) = t := funext fun k => by simp only [r, inv_one, mul_one]
  rw [h3] at h2
  refine ⟨_, _, h2, ht₁, fun k => ?_, fun k l => ?_⟩
  · simp [hr₁, h.stepBit_self hn]
  · have h1 := retwistCell_self hr₁ (h.stepBit_self hn) (twist_self hn.parity) hn.majorana
      hn.fermion
    simp [h1, root_zero]

/-- **A change of a cocycle with given bits and twists.** -/
theorem exists_datum (hi' : ∀ e k, i' (c.shift e k) = i' k + e) (hi₁ : i' 1 = 0) {t : K → ZMod 2}
    (ht : ∀ e k, t (c.shift e k) = t k) (ht₁ : t 1 = 0) :
    ∃ (γ' : T.carrier → T.carrier → ZMod 2) (y' : GroupCocycle T γ'), y'.cls = y.cls ∧
      ∃ x' L', IsDatum (pullback p y'.val) i' x' L' ∧
        ∃ a S, AreComparable x L x' L' t a S ∧ IsNormalComparison t a S := by
  obtain ⟨y₁, e₁, x₁, L₁, h₁, t₁, a₁, S₁, c₁, n₁⟩ := y.exists_datum_bits hp h hi' hi₁
  obtain ⟨r, hr, -⟩ := id c₁
  obtain ⟨γ', y₂, e₂, x₂, L₂, h₂, a₂, S₂, c₂, n₂⟩ := y₁.exists_datum_retwist hp h₁ (t := t₁ + t)
    (fun e k => congrArg₂ (· + ·) (by rw [← hr, r.twist_shift]) (ht e k))
    (by rw [Pi.add_apply, n₁.twist, ht₁, add_zero])
  have h3 : t₁ + (t₁ + t) = t := funext fun k => CharTwo.add_cancel_left _ _
  have h4 := c₁.trans c₂
  have h5 := n₁.trans n₂
  rw [h3] at h4 h5
  exact ⟨γ', y₂, e₂.trans e₁, x₂, L₂, h₂, _, _, h4, h5⟩

end GroupCocycle

end FurtherProofs.EmergentFermions
