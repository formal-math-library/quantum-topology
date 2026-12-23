/-
Actions by currents in the proofs and Drinfeld's relations.
-/
import Canon.Lemmas.QuantumAffine.Node
import Canon.Published2.QuantumLoop.Currents

/-!
# Actions of the quantum loop algebra in the proofs and Drinfeld's relations

The proofs index the Cartan modes `φ⁺` and `φ⁻` by natural numbers and ask of an action by currents
only those relations of the quantum loop algebra that they need. Officially the currents are indexed
by all integers, with zeros in the place of the modes that do not exist, and satisfy all relations.

## Main statements

* `Published2.Links.QuantumLoop.exchangeRelations_iff`: the exchange relations.
* `Published2.Links.QuantumLoop.fullAt_iff`: the commutator at one node.
* `Published2.Links.QuantumLoop.currentRelations_iff`: the actions that satisfy all relations.
* `Published2.Links.QuantumLoop.exists_loopAction`: every representation by currents is an action.
-/

open Module QuantumAffine

namespace Published2.Links.QuantumLoop

open Published2.QuantumLoop

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The two Cartan currents at each node with the given modes. The coefficients that have no mode
are zero. -/
def cartanCurrent (φ : CartanIndex I → End K V) (s : ℤˣ) (j : I) (k : ℤ) : End K V :=
  if s = 1 then if 0 ≤ k then φ (.inl (j, k.toNat)) else 0
  else if k ≤ 0 then φ (.inr (j, (-k).toNat)) else 0

section Exchange

variable (φ : CartanIndex I → End K V) (j : I)

theorem cartanCurrent_one_natCast (n : ℕ) : cartanCurrent φ 1 j n = φ (.inl (j, n)) := by
  rw [cartanCurrent, if_pos rfl, if_pos n.cast_nonneg, Int.toNat_natCast]

theorem cartanCurrent_one_of_neg {k : ℤ} (hk : k < 0) : cartanCurrent φ 1 j k = 0 := by
  rw [cartanCurrent, if_pos rfl, if_neg hk.not_ge]

theorem cartanCurrent_neg_one_neg (n : ℕ) : cartanCurrent φ (-1) j (-n) = φ (.inr (j, n)) := by
  rw [cartanCurrent, if_neg (by decide), if_pos (neg_nonpos.2 n.cast_nonneg), neg_neg,
    Int.toNat_natCast]

theorem cartanCurrent_neg_one_of_pos {k : ℤ} (hk : 0 < k) : cartanCurrent φ (-1) j k = 0 := by
  rw [cartanCurrent, if_neg (by decide), if_neg hk.not_ge]

theorem cartanCurrent_one_zero : cartanCurrent φ 1 j 0 = φ (.inl (j, 0)) :=
  cartanCurrent_one_natCast φ j 0

theorem cartanCurrent_neg_one_zero : cartanCurrent φ (-1) j 0 = φ (.inr (j, 0)) :=
  cartanCurrent_neg_one_neg φ j 0

/-- The modes of the difference of the two Cartan currents. -/
theorem cartanDifference_eq (k : ℤ) :
    cartanDifference φ j k = cartanCurrent φ 1 j k - cartanCurrent φ (-1) j k := rfl

/-- The exchange relations of the proofs are the official ones of both Cartan currents, except that
they leave out the one relation of the zero mode of `φ⁻`. -/
theorem exchangeRelations_iff (t : I → K) (x : ℤ → End K V) :
    (ExchangeRelations φ t x ∧
      ∀ j n, x n * φ (.inr (j, 0)) = t j • (φ (.inr (j, 0)) * x n)) ↔
        ∀ s j, ExchangeRelation (t j) (cartanCurrent φ s j) x := by
  constructor
  · rintro ⟨h, h'⟩ s j k l
    rcases Int.units_eq_one_or s with rfl | rfl
    · rcases lt_trichotomy k (-1) with hk | rfl | hk
      · simp [cartanCurrent_one_of_neg φ j (show k + 1 < 0 by omega),
          cartanCurrent_one_of_neg φ j (show k < 0 by omega)]
      · have := h.zero j l
        rw [neg_add_cancel, cartanCurrent_one_zero, cartanCurrent_one_of_neg φ j neg_one_lt_zero,
          zero_mul, mul_zero, smul_zero, sub_zero, this, sub_self]
      · lift k to ℕ using by omega
        rw [← Nat.cast_succ, cartanCurrent_one_natCast, cartanCurrent_one_natCast]
        exact sub_eq_sub_iff_sub_eq_sub.1 (h.plus j k l)
    · rcases lt_trichotomy k 0 with hk | rfl | hk
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n + 1 : ℕ) := ⟨(-k - 1).toNat, by omega⟩
        rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℕ) by omega, cartanCurrent_neg_one_neg,
          cartanCurrent_neg_one_neg]
        exact h.minus j n l
      · rw [cartanCurrent_neg_one_zero, cartanCurrent_neg_one_of_pos φ j (by decide), zero_mul,
          mul_zero, smul_zero, sub_zero, h', sub_self]
      · simp [cartanCurrent_neg_one_of_pos φ j (show 0 < k + 1 by omega),
          cartanCurrent_neg_one_of_pos φ j hk]
  · intro h
    refine ⟨⟨fun j n => ?_, fun j m n => ?_, fun j m n => ?_⟩, fun j n => ?_⟩
    · have := h 1 j (-1) n
      rw [neg_add_cancel, cartanCurrent_one_zero, cartanCurrent_one_of_neg φ j neg_one_lt_zero,
        zero_mul, mul_zero, smul_zero, sub_zero] at this
      exact sub_eq_zero.1 this
    · have := h 1 j m n
      rw [← Nat.cast_succ, cartanCurrent_one_natCast, cartanCurrent_one_natCast] at this
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · have := h (-1) j (-(m + 1 : ℕ)) n
      rwa [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℕ) by omega, cartanCurrent_neg_one_neg,
        cartanCurrent_neg_one_neg] at this
    · have := h (-1) j 0 (n - 1)
      rw [cartanCurrent_neg_one_zero, cartanCurrent_neg_one_of_pos φ j (by decide), zero_mul,
        mul_zero, smul_zero, sub_zero, sub_add_cancel] at this
      exact (sub_eq_zero.1 this.symm).symm

/-- If the zero modes of `φ⁺` and `φ⁻` at each node are inverse to each other, then the exchange
relations of the proofs are the official ones. -/
theorem exchangeRelations_iff_of_inverse (h : ∀ j, φ (.inl (j, 0)) * φ (.inr (j, 0)) = 1)
    (h' : ∀ j, φ (.inr (j, 0)) * φ (.inl (j, 0)) = 1) (t : I → K) (x : ℤ → End K V) :
    ExchangeRelations φ t x ↔ ∀ s j, ExchangeRelation (t j) (cartanCurrent φ s j) x := by
  rw [← exchangeRelations_iff, iff_self_and]
  intro hx j n
  calc x n * φ (.inr (j, 0)) = φ (.inr (j, 0)) * (φ (.inl (j, 0)) * x n) * φ (.inr (j, 0)) := by
        rw [← mul_assoc, h', one_mul]
    _ = t j • (φ (.inr (j, 0)) * x n) := by
        rw [hx.zero, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, h, mul_one]

end Exchange

section Action

variable {d : I → ℕ} {q : Kˣ}

/-- The raising and the lowering currents of an action by currents. -/
def rootCurrent {C : I → I → ℤ} (A : LoopAction C d q V) (s : ℤˣ) : I → ℤ → End K V :=
  if s = 1 then A.xPlus else A.xMinus

/-- The commutator of the proofs at a node `i` is the official one, for `q_i` different from its
inverse. -/
theorem fullAt_iff {C : I → I → ℤ} (A : LoopAction C d q V) {i : I}
    (hq : ((q ^ d i : Kˣ) : K) ≠ ((q ^ d i)⁻¹ : Kˣ)) :
    A.FullAt i ↔ CommutatorRelation (q ^ d i) (fun s => cartanCurrent A.cartan s i)
      fun s => rootCurrent A s i := by
  refine forall_congr' fun k => forall_congr' fun l => ?_
  rw [eq_inv_smul_iff₀ (sub_ne_zero.2 hq), Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  rfl

variable (C : QuantumGroup.CartanDatum I)

/-- **Actions by currents.** An action by currents of the proofs is a representation of the quantum
loop algebra by the official relations exactly if it satisfies the relations that the proofs leave
out: the commutator at every node, the exchange relations between the raising currents and between
the lowering currents, and the Drinfeld–Serre relations. -/
theorem currentRelations_iff (A : LoopAction C.cartan C.d q V)
    (hq : ∀ i, ((q ^ C.d i : Kˣ) : K) ≠ ((q ^ C.d i)⁻¹ : Kˣ)) :
    CurrentRelations C q (cartanCurrent A.cartan) (rootCurrent A) ↔ (∀ i, A.FullAt i) ∧
      (∀ (s : ℤˣ) i j, ExchangeRelation (((q ^ C.d i) ^ ((s : ℤ) * C.cartan i j) : Kˣ) : K)
        (rootCurrent A s i) (rootCurrent A s j)) ∧
      ∀ s i j, i ≠ j → ∀ (k : Fin (C.serreExp i j) → ℤ) l,
        serreSum (q ^ C.d i) (rootCurrent A s i) (rootCurrent A s j) k l = 0 := by
  constructor
  · intro h
    exact ⟨fun i => (fullAt_iff A (hq i)).2 (h.commutator i), h.x_x,
      fun s i j hij k l => h.serre s hij k l⟩
  · rintro ⟨h, h', h''⟩
    have h₀ : ∀ j, A.cartan (.inr (j, 0)) * A.cartan (.inl (j, 0)) = 1 := fun j =>
      (A.cartan_comm _ _).eq.trans (A.cartan_zero_mul j)
    exact
      { psi_eq_zero {s k} i hk := by
          rcases Int.units_eq_one_or s with rfl | rfl
          · exact cartanCurrent_one_of_neg _ i (by simpa using hk)
          · exact cartanCurrent_neg_one_of_pos _ i (by simpa using hk)
        psi_zero_mul s i := by
          rcases Int.units_eq_one_or s with rfl | rfl
          · rw [cartanCurrent_one_zero, cartanCurrent_neg_one_zero, A.cartan_zero_mul]
          · rw [neg_neg, cartanCurrent_one_zero, cartanCurrent_neg_one_zero, h₀]
        psi_comm s t i j k l := by
          unfold cartanCurrent
          split_ifs <;>
            first | exact A.cartan_comm _ _ | exact Commute.zero_left _ | exact Commute.zero_right _
        psi_x ε s i j := by
          rw [← zpow_natCast, ← zpow_mul]
          rcases Int.units_eq_one_or s with rfl | rfl
          · rw [Units.val_one, one_mul]
            exact (exchangeRelations_iff_of_inverse _ A.cartan_zero_mul h₀ _ _).1
              (A.raising_exchange j) ε i
          · rw [Units.val_neg, Units.val_one, neg_one_mul, mul_neg]
            exact (exchangeRelations_iff_of_inverse _ A.cartan_zero_mul h₀ _ _).1
              (A.lowering_exchange j) ε i
        x_x := h'
        commutator i := (fullAt_iff A (hq i)).1 (h i)
        commute_of_ne {i j} hij k l := A.commutator_ne i j k l hij
        serre s i j hij k l := h'' s i j hij k l }

/-- Every representation of the quantum loop algebra by the official relations is an action by
currents of the proofs. -/
theorem exists_loopAction (hq : ∀ i, ((q ^ C.d i : Kˣ) : K) ≠ ((q ^ C.d i)⁻¹ : Kˣ))
    {ψ x : ℤˣ → I → ℤ → End K V} (h : CurrentRelations C q ψ x) :
    ∃ A : LoopAction C.cartan C.d q V, cartanCurrent A.cartan = ψ ∧ rootCurrent A = x := by
  let φ : CartanIndex I → End K V := Sum.elim (fun p => ψ 1 p.1 p.2) fun p => ψ (-1) p.1 (-p.2)
  have hφ : cartanCurrent φ = ψ := by
    funext s j k
    rcases Int.units_eq_one_or s with rfl | rfl
    · rcases lt_or_ge k 0 with hk | hk
      · rw [cartanCurrent_one_of_neg φ j hk, h.psi_eq_zero j (by simpa using hk)]
      · lift k to ℕ using hk
        exact cartanCurrent_one_natCast φ j k
    · rcases lt_or_ge 0 k with hk | hk
      · rw [cartanCurrent_neg_one_of_pos φ j hk, h.psi_eq_zero j (by simpa using hk)]
      · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hk
        exact cartanCurrent_neg_one_neg φ j k
  have h₀ : ∀ j, φ (.inl (j, 0)) * φ (.inr (j, 0)) = 1 := h.psi_zero_mul 1
  have h₁ : ∀ j, φ (.inr (j, 0)) * φ (.inl (j, 0)) = 1 := h.psi_zero_mul (-1)
  let A : LoopAction C.cartan C.d q V :=
    { xPlus := x 1
      xMinus := x (-1)
      cartan := φ
      cartan_comm := by
        rintro (⟨i, k⟩ | ⟨i, k⟩) (⟨j, l⟩ | ⟨j, l⟩) <;> exact h.psi_comm _ _ _ _ _ _
      cartan_zero_mul := h₀
      lowering_exchange i := (exchangeRelations_iff_of_inverse φ h₀ h₁ _ _).2 fun s j => by
        have := h.psi_x s (-1) j i
        rwa [← zpow_natCast, ← zpow_mul, Units.val_neg, Units.val_one, neg_one_mul, mul_neg,
          ← hφ] at this
      raising_exchange i := (exchangeRelations_iff_of_inverse φ h₀ h₁ _ _).2 fun s j => by
        have := h.psi_x s 1 j i
        rwa [← zpow_natCast, ← zpow_mul, Units.val_one, one_mul, ← hφ] at this
      commutator_ne i j k l hij := h.commute_of_ne hij k l
      commutator i := Or.inr fun k l => by
        have := h.commutator i k l
        rw [eq_inv_smul_iff₀ (sub_ne_zero.2 (hq i)), Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, ← hφ] at this
        exact this }
  refine ⟨A, hφ, funext fun s => ?_⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> rfl

end Action

end Published2.Links.QuantumLoop
