/-
Membranes on the levels of a ladder.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Sphere
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Pictures

/-!
# Membranes on the levels of a ladder

A rung between two uprights is the boundary of a brick, and a membrane labelled `1` at this brick
moves one pigment of a level from one of the uprights to the other. Where it fits, and with which
weight, depends on the colours of the two uprights on the levels above, at and below the membrane,
and on the parity of the height on their left.

* `FoamCat.Sl2.AllWebs.isNext_raise_iff`, `FoamCat.Sl2.AllWebs.weight_eq_expValue`: both are seen on
  the six bricks around that of the membrane.
* `FoamCat.Sl2.AllWebs.value_membrane_step`: **the value of a membrane between two uprights.**
-/

open PresentedBicategory GlFoam.Brick
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] (x : Fin 2 → K) {a b b' d : Pair} {i : ℤ} {ε : ℤˣ}

/-- Which pigments change their height is seen on the heights round the brick. -/
theorem isNext_raise_iff (hab : IsNext a b) (hbd : IsNext b d) {S : Finset (Fin 2)} {c : Fin 2 → ℤ}
    {G : Bool → Fin 6 → ℤ} {g : Bool → ℤ}
    (hG : ∀ p k, ring (a p) (b p) (d p) i k = G (finTwoEquiv p) k + c p)
    (hg : ∀ p, b p i + (if p ∈ S then (ε : ℤ) else 0) = g (finTwoEquiv p) + c p) :
    IsNext a (raise b i ε S) ∧ IsNext (raise b i ε S) d ↔ RingFits G g := by
  have key : RingFits G g ↔ ∀ k p, Follows (raise b i ε S p i - ring (a p) (b p) (d p) i k)
      (∑ q, raise b i ε S q i - ∑ q, ring (a q) (b q) (d q) i k) := by
    refine forall_congr' fun k => ?_
    rw [← finTwoEquiv.forall_congr_right]
    refine forall_congr' fun p => ?_
    have h : ∀ p, raise b i ε S p i - ring (a p) (b p) (d p) i k =
        g (finTwoEquiv p) - G (finTwoEquiv p) k := fun p => by
      rw [raise, hG]
      simp only [and_true, hg]
      ring
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_two, h, h, h]
    rfl
  have neg : ∀ {u v u' v' : ℤ}, Follows (u - v) (u' - v') → Follows (v - u) (v' - u') :=
    fun {u v u' v'} h => by
      rw [← neg_sub u v, ← neg_sub u' v', Follows, Int.sign_neg, neg_eq_zero, neg_inj]
      exact h
  have off : ∀ {j : ℤ}, j ≠ i → ∀ p, raise b i ε S p j = b p j := fun hj p => by
    rw [raise, if_neg fun h => hj h.2, add_zero]
  have hl : i - 1 ≠ i := by omega
  have hr : i + 1 ≠ i := by omega
  rw [key]
  constructor
  · rintro ⟨⟨-, h₁⟩, h₂, h₃⟩ k p
    have h₄ := h₂ p i
    have h₅ := neg (h₂ p (i + 1))
    have h₆ := (h₃ p (i - 1)).2
    simp only [add_sub_cancel_right, sub_add_cancel, off hl, off hr] at h₄ h₅ h₆
    fin_cases k
    exacts [neg (h₁ p i).1, neg (h₁ p i).2, h₅, (h₃ p i).1, h₆, h₄]
  · intro h
    refine ⟨⟨hab.1, fun p j => ?_⟩, fun p j => ?_, fun p j => ⟨?_, ?_⟩⟩
    · by_cases hj : j = i
      · subst hj
        exact ⟨neg (h 0 p), neg (h 1 p)⟩
      · simpa only [off hj] using hab.2 p j
    · by_cases hj : j = i
      · subst hj
        simp only [off hl]
        exact h 5 p
      · by_cases hj' : j - 1 = i
        · obtain rfl : j = i + 1 := by omega
          simp only [add_sub_cancel_right, off hr]
          exact neg (h 2 p)
        · simpa only [off hj, off hj'] using hbd.1 p j
    · by_cases hj : j = i
      · subst hj
        exact h 3 p
      · simpa only [off hj] using (hbd.2 p j).1
    · by_cases hj : j + 1 = i
      · obtain rfl : j = i - 1 := by omega
        simp only [sub_add_cancel]
        exact h 4 p
      · simpa only [off hj] using (hbd.2 p j).2

/-- The weight of a membrane is seen on the heights round its brick. -/
theorem weight_eq_expValue {c : Fin 2 → ℤ} {G : Bool → Fin 6 → ℤ} {g g' : Bool → ℤ}
    (hG : ∀ p k, ring (a p) (b p) (d p) i k = G (finTwoEquiv p) k + c p)
    (hg : ∀ p, b p i = g (finTwoEquiv p) + c p) (hg' : ∀ p, b' p i = g' (finTwoEquiv p) + c p) :
    weight x a b b' d i = expValue (x 0 - x 1) (ringExp (c 1 % 2) G g g') := by
  have h₀ : ring (a 0) (b 0) (d 0) i = fun k => G false k + c 0 := funext (hG 0)
  have h₁ : ring (a 1) (b 1) (d 1) i = fun k => c 1 % 2 + G true k + 2 * (c 1 / 2) :=
    funext fun k => (hG 1 k).trans (by rw [show finTwoEquiv 1 = true from rfl]; omega)
  have e : ∀ {z w : ℤ}, z = w + c 1 → z = c 1 % 2 + w + 2 * (c 1 / 2) := by omega
  have h₂ : ∀ u v : ℤ, u + c 0 - (c 1 % 2 + v + 2 * (c 1 / 2)) =
      u - (c 1 % 2 + v) + (c 0 - 2 * (c 1 / 2)) := fun u v => by ring
  simp only [weight, expValue, ringExp, h₀, h₁, show b 0 i = g false + c 0 from hg 0,
    show b' 0 i = g' false + c 0 from hg' 0, e (show b 1 i = g true + c 1 from hg 1),
    e (show b' 1 i = g' true + c 1 from hg' 1), ringTurn_add, ringEuler_add, h₂]

/-! ### Membranes between two uprights -/

variable {m : ℕ} {U M D R : Colouring m} {t : Step m} {n : Fin (m - 1)}

/-- The heights of a colouring between and on the right of two uprights. -/
theorem pairOf_node (R : Colouring m) (n : Fin (m - 1)) (p : Fin 2) :
    pairOf R p ((n : ℕ) + 1) =
        ((pairAt n R).pigment (finTwoEquiv p)).1.toNat + pairOf R p (n : ℕ) ∧
      pairOf R p ((n : ℕ) + 1 + 1) = ((pairAt n R).pigment (finTwoEquiv p)).1.toNat +
        ((pairAt n R).pigment (finTwoEquiv p)).2.toNat + pairOf R p (n : ℕ) := by
  have h₁ := pairOf_succ R p (Step.left (1, n))
  have h₂ := pairOf_succ R p (Step.right (1, n))
  rw [pigment_pairAt]
  simp only [Step.left, Step.right, Nat.cast_add, Nat.cast_one] at h₁ h₂ ⊢
  constructor <;> omega

/-- The heights round the brick between two uprights. -/
theorem ring_pairOf (hU : ∀ p, pairOf U p (n : ℕ) = pairOf D p (n : ℕ))
    (hM : ∀ p, pairOf M p (n : ℕ) = pairOf D p (n : ℕ)) (p : Fin 2) (k : Fin 6) :
    ring (pairOf U p) (pairOf M p) (pairOf D p) ((n : ℕ) + 1) k =
      PairState.ring ((pairAt n U).pigment (finTwoEquiv p)) ((pairAt n M).pigment (finTwoEquiv p))
        ((pairAt n D).pigment (finTwoEquiv p)) k + pairOf D p (n : ℕ) := by
  have h := fun R => pairOf_node R n p
  fin_cases k <;> simp [ring, PairState.ring, h, hU, hM]

/-- The weight of a membrane between two uprights. -/
theorem weight_pairOf {M' : Colouring m} (hU : ∀ p, pairOf U p (n : ℕ) = pairOf D p (n : ℕ))
    (hM : ∀ p, pairOf M p (n : ℕ) = pairOf D p (n : ℕ))
    (hM' : ∀ p, pairOf M' p (n : ℕ) = pairOf D p (n : ℕ)) :
    weight x (pairOf U) (pairOf M) (pairOf M') (pairOf D) ((n : ℕ) + 1) = expValue (x 0 - x 1)
      (PairState.stepExp (pairOf D 1 (n : ℕ) % 2) (pairAt n U) (pairAt n M) (pairAt n M')
        (pairAt n D)) :=
  weight_eq_expValue x (c := fun p => pairOf D p (n : ℕ))
    (G := fun p => PairState.ring ((pairAt n U).pigment p) ((pairAt n M).pigment p)
      ((pairAt n D).pigment p)) (ring_pairOf hU hM)
    (g := fun p => ((pairAt n M).pigment p).1.toNat)
    (fun p => (pairOf_node M n p).1.trans (congrArg _ (hM p)))
    (g' := fun p => ((pairAt n M').pigment p).1.toNat)
    (fun p => (pairOf_node M' n p).1.trans (congrArg _ (hM' p)))

/-- A pigment that moves between two uprights keeps its height elsewhere. -/
theorem pairOf_move_of_ne {q : Bool} (h : Colouring.CanMove t q M) (p : Fin 2) {i : ℤ}
    (hi : i ≠ (t.2 : ℕ) + 1) : pairOf (Colouring.move t q M) p i = pairOf M p i := by
  rw [pairOf_move h, raise, if_neg fun h => hi h.2, add_zero]

/-- **The value of a membrane between two uprights** of a ladder. -/
theorem value_membrane_step (r' r : Row) (hUM : IsNext (pairOf U) (pairOf M))
    (hMD : IsNext (pairOf M) (pairOf D)) (hU : ∀ p, pairOf U p (t.2 : ℕ) = pairOf D p (t.2 : ℕ))
    (hM : ∀ p, pairOf M p (t.2 : ℕ) = pairOf D p (t.2 : ℕ))
    (hfit : ∀ q, PairState.Fits t.1 q (pairAt t.2 U) (pairAt t.2 M) (pairAt t.2 D) →
      Colouring.CanMove t q M) :
    value x (.membrane r' r ((t.2 : ℕ) + 1) t.1) [pairOf U, pairOf M, pairOf D] =
      ∑ q : Bool, if PairState.Fits t.1 q (pairAt t.2 U) (pairAt t.2 M) (pairAt t.2 D) then
        single [pairOf U, pairOf (Colouring.move t q M), pairOf D]
          (expValue (x 0 - x 1) (PairState.stepExp (pairOf D 1 (t.2 : ℕ) % 2) (pairAt t.2 U)
            (pairAt t.2 M) ((pairAt t.2 M).put q t.dir) (pairAt t.2 D))) else 0 := by
  classical
  rw [value_membrane x _ _ _ (Int.units_natAbs t.1), ← finTwoEquiv.sum_comp]
  refine Finset.sum_congr rfl fun q _ => if_ctx_congr ?_ (fun h => ?_) fun _ => rfl
  · refine isNext_raise_iff hUM hMD (ring_pairOf hU hM) fun p => ?_
    rw [(pairOf_node M t.2 p).1, hM]
    simp only [Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
    ring
  · have hq := hfit _ h
    have e := pairOf_move hq
    rw [Equiv.symm_apply_apply] at e
    rw [← e, weight_pairOf x hU hM fun p =>
      (pairOf_move_of_ne hq p (by omega)).trans (hM p), pairAt_move]

end FoamCat.Sl2.AllWebs
