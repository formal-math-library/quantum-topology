/-
The two membranes of the exchange of two rungs among all webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.LadderMembranes
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Gauge
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.ExchangeFar
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.ExchangeNear

/-!
# The exchange of two rungs among all webs

Two rungs labelled `1` between different pairs of uprights are exchanged by two membranes. The first
one removes the lower rung, which leaves one row with both rungs, and the second one puts the upper
rung below this row. On coloured levels the first membrane moves one pigment back, and the second
one moves the other pigment. The product of their weights is the factor of the exchange among
ladders, up to factors that belong to the coloured rungs.

* `FoamCat.Sl2.AllWebs.value_moveBack`, `FoamCat.Sl2.AllWebs.value_moveForth`: the values of the two
  membranes.
* `FoamCat.Sl2.AllWebs.stepFactor`: the factor of a coloured rung.
* `FoamCat.Sl2.AllWebs.weight_exchange`: **the product of the weights.**
-/

open PresentedBicategory GlFoam.Brick
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] (x : Fin 2 → K) {m : ℕ} {a b : Step m} {p q : Bool}
  {L M N R : Colouring m}

/-- Two levels that follow each other and have the same heights are equal. -/
theorem eq_of_isNext {b d : Pair} (h : IsNext b d) (hs : ∀ i, ∑ p, b p i = ∑ p, d p i) : b = d :=
  rowStep_zero ⟨by simpa using hs, h⟩

open Classical in
/-- The first membrane of an exchange moves the pigment of the lower rung back. -/
theorem value_moveBack (r' r : Row) (hq : Colouring.CanMove b q R) :
    value x (.membrane r' r ((b.2 : ℕ) + 1) b.reverse.1)
        [pairOf L, pairOf (Colouring.move b q R), pairOf R] =
      if IsNext (pairOf L) (pairOf R) then single [pairOf L, pairOf R, pairOf R]
        (weight x (pairOf L) (pairOf (Colouring.move b q R)) (pairOf R) (pairOf R)
          ((b.2 : ℕ) + 1)) else 0 := by
  have hR := pairOf_move (Colouring.canMove_reverse_move (a := b) (p := q) (R := R))
  rw [Colouring.move_reverse_move hq] at hR
  change pairOf R = raise _ ((b.2 : ℕ) + 1) _ _ at hR
  have hRR := (rowStep_zero_self (isColouring_pairOf R)).2
  rw [value_membrane x _ _ _ (Int.units_natAbs _), Finset.sum_eq_single (finTwoEquiv.symm q)
    (fun q' _ hq' => if_neg fun h => ?_) (by simp), ← hR]
  · exact if_congr (and_iff_left hRR) rfl rfl
  · have e := congrFun (congrFun ((eq_of_isNext h.2 fun i => by
      rw [hR, sum_raise, sum_raise, Finset.card_singleton, Finset.card_singleton]).trans hR) q')
        ((b.2 : ℕ) + 1)
    simp [raise, hq'] at e

open Classical in
/-- The second membrane of an exchange moves the pigment of the upper rung, if it can. -/
theorem value_moveForth (r' r : Row) (hab : a.2 ≠ b.2) (hq : Colouring.CanMove b q R)
    (hp : Colouring.CanMove a p (Colouring.move b q R)) {ν : Labels m}
    (hR : (Rung.single a).act (some (Colouring.labels R)) = some ν)
    (hL : L = Colouring.move a p (Colouring.move b q R)) :
    value x (.membrane r' r ((a.2 : ℕ) + 1) a.1) [pairOf L, pairOf R, pairOf R] =
      if Colouring.CanMove a p R then single [pairOf L, pairOf (Colouring.move a p R), pairOf R]
        (weight x (pairOf L) (pairOf R) (pairOf (Colouring.move a p R)) (pairOf R)
          ((a.2 : ℕ) + 1)) else 0 := by
  have key : ∀ q', IsNext (pairOf L) (raise (pairOf R) ((a.2 : ℕ) + 1) a.1 {q'}) ∧
      IsNext (raise (pairOf R) ((a.2 : ℕ) + 1) a.1 {q'}) (pairOf R) ↔
        q' = finTwoEquiv.symm p ∧ Colouring.CanMove a p R := fun q' => by
    constructor
    · rintro ⟨h₁, h₂⟩
      have hM : ∀ x, pairOf (Colouring.move b q R) x ((a.2 : ℕ) + 1) =
          pairOf R x ((a.2 : ℕ) + 1) := fun x =>
        pairOf_move_of_ne hq x (by have := Fin.val_ne_of_ne hab; omega)
      have h₃ := (h₁.2 q' ((a.2 : ℕ) + 1)).1
      rw [hL, pairOf_move hp, sum_raise, sum_raise, Finset.sum_congr rfl fun x _ => hM x, raise,
        raise, hM] at h₃
      obtain rfl : q' = finTwoEquiv.symm p := by
        by_contra hne
        simp [Follows, hne] at h₃
      obtain ⟨N, -, hN⟩ := (rowStep_rungRow_iff hR).1 ⟨fun i => by
        rw [sum_raise, rungRow_apply, Finset.card_singleton, mul_comm]
        rfl, h₂⟩
      have := canMove_of_pairOf_eq (Finset.mem_singleton_self _) hN.symm
      exact ⟨rfl, by rwa [Equiv.apply_symm_apply] at this⟩
    · rintro ⟨rfl, h⟩
      have hi := Colouring.indepMove_of_canMove hab hq hp h
      rw [← pairOf_move h]
      refine ⟨(rowStep_rungRow (r := .single b) ⟨q, ?_, ?_⟩).2,
        (rowStep_rungRow (r := .single a) ⟨p, h, rfl⟩).2⟩
      · exact (Colouring.canMove_move_iff hab.symm hi.symm).2 hq
      · rw [hL, Colouring.move_comm hab hi]
  rw [value_membrane x _ _ _ (Int.units_natAbs _)]
  simp only [key]
  by_cases h : Colouring.CanMove a p R
  · rw [if_pos h, Finset.sum_eq_single (finTwoEquiv.symm p)
      (fun q' _ hq' => if_neg fun h => hq' h.1) (by simp), if_pos ⟨rfl, h⟩, pairOf_move h]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun q' _ => if_neg fun h' => h h'.2

/-- The colouring above an exchange can follow the one below it. -/
theorem isNext_exchange (hab : a.2 ≠ b.2) (hq : Colouring.CanMove b q R)
    (hp : Colouring.CanMove a p (Colouring.move b q R)) (h : Colouring.CanMove a p R) :
    IsNext (pairOf (Colouring.move a p (Colouring.move b q R))) (pairOf R) := by
  have hM := (rowStep_rungRow (r := .single b) ⟨q, hq, rfl⟩).2
  have hN := (rowStep_rungRow (r := .single a) ⟨p, h, rfl⟩).2
  have hi := Colouring.indepMove_of_canMove hab hq hp h
  have hq' := (Colouring.canMove_move_iff hab.symm hi.symm).2 hq
  have key : ∀ j : ℤ, (∀ x, pairOf (Colouring.move a p (Colouring.move b q R)) x j =
      pairOf (Colouring.move b q R) x j) ∨
        ∀ x, pairOf (Colouring.move a p (Colouring.move b q R)) x j =
          pairOf (Colouring.move a p R) x j := fun j => by
    by_cases hj : j = (a.2 : ℕ) + 1
    · refine .inr fun x => ?_
      rw [Colouring.move_comm hab hi]
      exact pairOf_move_of_ne hq' x (by have := Fin.val_ne_of_ne hab; omega)
    · exact .inl fun x => pairOf_move_of_ne hp x hj
  refine ⟨isColouring_pairOf _, fun x i => ⟨?_, ?_⟩⟩
  · rcases key i with h | h <;> simp only [h]
    exacts [(hM.2 x i).1, (hN.2 x i).1]
  · rcases key (i + 1) with h | h <;> simp only [h]
    exacts [(hM.2 x i).2, (hN.2 x i).2]

/-! ### Weights -/

/-- The factor of a coloured rung labelled `1` above the colouring `R`. -/
def stepFactor (δ : K) (a : Step m) (R : Colouring m) : K :=
  expValue δ (PairState.gaugeExp (pairOf R 1 (a.2 : ℕ) % 2) a.dir (pairAt a.2 R))

/-- The weights of the two membranes of the exchange of distant rungs. -/
theorem weight_exchange_far (hab : a.2 ≠ b.2) (hn : ¬ a.Near b) (hq : Colouring.CanMove b q R)
    (h : Colouring.CanMove a p R) :
    weight x (pairOf (Colouring.move a p (Colouring.move b q R))) (pairOf (Colouring.move b q R))
        (pairOf R) (pairOf R) ((b.2 : ℕ) + 1) = 1 ∧
      weight x (pairOf (Colouring.move a p (Colouring.move b q R))) (pairOf R)
        (pairOf (Colouring.move a p R)) (pairOf R) ((a.2 : ℕ) + 1) = 1 ∧
      stepFactor (x 0 - x 1) b (Colouring.move a p R) = stepFactor (x 0 - x 1) b R ∧
      stepFactor (x 0 - x 1) a (Colouring.move b q R) = stepFactor (x 0 - x 1) a R := by
  have hn' : ¬ b.Near a := fun h => hn h.symm
  have hab' := Fin.val_ne_of_ne hab
  have h₁ : (a.2 : ℕ) + 1 ≠ b.2 := fun h => hn (Or.inr h.symm)
  have h₂ : (b.2 : ℕ) + 1 ≠ a.2 := fun h => hn (Or.inl h.symm)
  have hp : Colouring.CanMove a p (Colouring.move b q R) :=
    (Colouring.canMove_move_iff hab (.inr hn)).2 h
  have eM : ∀ x (i : ℤ), i ≠ (b.2 : ℕ) + 1 → pairOf (Colouring.move b q R) x i = pairOf R x i :=
    fun x i hi => pairOf_move_of_ne hq x hi
  have eN : ∀ x (i : ℤ), i ≠ (a.2 : ℕ) + 1 → pairOf (Colouring.move a p R) x i = pairOf R x i :=
    fun x i hi => pairOf_move_of_ne h x hi
  have eL : ∀ x (i : ℤ), i ≠ (a.2 : ℕ) + 1 → i ≠ (b.2 : ℕ) + 1 →
      pairOf (Colouring.move a p (Colouring.move b q R)) x i = pairOf R x i :=
    fun x i hi hi' => (pairOf_move_of_ne hp x hi).trans (eM x i hi')
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_fin_two (pairOf R 1 (b.2 : ℕ))
    rw [weight_pairOf x (fun x => eL x _ (by omega) (by omega)) (fun x => eM x _ (by omega))
      fun _ => rfl, pairAt_move_of_far hab.symm hn', pairAt_move, hc]
    exact ((PairState.stepExp_up c b.dir q q _ (canMove_iff.1 hq)).2.expValue_eq _).trans
      (expValue_zero _)
  · obtain ⟨c, hc⟩ := exists_fin_two (pairOf R 1 (a.2 : ℕ))
    rw [weight_pairOf x (fun x => eL x _ (by omega) (by omega)) (fun _ => rfl) fun x =>
      eN x _ (by omega), pairAt_move, pairAt_move_of_far hab hn, pairAt_move, hc]
    exact ((PairState.stepExp_down c a.dir p p _ (canMove_iff.1 h)).2.expValue_eq _).trans
      (expValue_zero _)
  · rw [stepFactor, pairAt_move_of_far hab.symm hn', eN _ _ (by omega), stepFactor]
  · rw [stepFactor, pairAt_move_of_far hab hn, eM _ _ (by omega), stepFactor]

section Near

variable {n : ℕ} {k : Bool} {U D M' : Colouring m} {t : Step m}

/-- The heights round three uprights. -/
theorem pairOf_triple (hn : n + 2 < m) (R : Colouring m) (x : Fin 2) (i : Fin 4) :
    pairOf R x ((n : ℤ) + (i : ℕ)) =
      TripleState.height ((tripleAt hn R).pigment (finTwoEquiv x)) i + pairOf R x n := by
  have h₀ := pairOf_succ R x ⟨n, by omega⟩
  have h₁ := pairOf_succ R x ⟨n + 1, by omega⟩
  have h₂ := pairOf_succ R x ⟨n + 2, hn⟩
  push_cast at h₀ h₁ h₂
  rw [show (n : ℤ) + 1 + 1 = n + 2 by ring] at h₁
  rw [show (n : ℤ) + 2 + 1 = n + 3 by ring] at h₂
  rw [pigment_tripleAt]
  fin_cases i
  · simp [TripleState.height]
  · simpa [TripleState.height, add_comm] using h₀
  · simp only [TripleState.height, Fin.reduceFinMk, Matrix.cons_val]
    push_cast
    linarith
  · simp only [TripleState.height, Fin.reduceFinMk, Matrix.cons_val]
    push_cast
    linarith

/-- The weight of a membrane between two of three uprights. -/
theorem weight_triple (hn : n + 2 < m) (hk : (t.2 : ℕ) = n + k.toNat)
    (hU : ∀ p, pairOf U p n = pairOf D p n) (hM : ∀ p, pairOf M p n = pairOf D p n)
    (hM' : ∀ p, pairOf M' p n = pairOf D p n) :
    weight x (pairOf U) (pairOf M) (pairOf M') (pairOf D) ((t.2 : ℕ) + 1) = expValue (x 0 - x 1)
      (TripleState.stepExp k (pairOf D 1 n % 2) (tripleAt hn U) (tripleAt hn M) (tripleAt hn M')
        (tripleAt hn D)) := by
  have h : ∀ {S : Colouring m}, (∀ p, pairOf S p n = pairOf D p n) → ∀ p (i : Fin 4) {z : ℤ},
      z = n + (i : ℕ) → pairOf S p z =
        TripleState.height ((tripleAt hn S).pigment (finTwoEquiv p)) i + pairOf D p n :=
    fun {S} hS p i z hz => by rw [hz, pairOf_triple hn, hS]
  have hc : ((t.2 : ℕ) : ℤ) + 1 = n + (TripleState.column k : ℕ) := by
    rw [hk]
    cases k <;> simp [TripleState.column, add_assoc]
  refine weight_eq_expValue x (c := fun p => pairOf D p n)
    (G := fun p => TripleState.ring k ((tripleAt hn U).pigment p) ((tripleAt hn M).pigment p)
      ((tripleAt hn D).pigment p)) (fun p j => ?_)
    (g := fun p => TripleState.height ((tripleAt hn M).pigment p) (TripleState.column k))
    (fun p => h hM p _ hc)
    (g' := fun p => TripleState.height ((tripleAt hn M').pigment p) (TripleState.column k))
    (fun p => h hM' p _ hc)
  have hr : (n : ℤ) + (TripleState.column k : ℕ) + 1 = n + (TripleState.column k + 1 : Fin 4) := by
    cases k <;> simp [TripleState.column] <;> ring
  have hl : (n : ℤ) + (TripleState.column k : ℕ) - 1 = n + (TripleState.column k - 1 : Fin 4) := by
    cases k <;> simp [TripleState.column]
    ring
  rw [hc]
  fin_cases j
  exacts [h hU p _ rfl, h hU p _ hr, h hM p _ hr, h (fun _ => rfl) p _ rfl,
    h (fun _ => rfl) p _ hl, h hM p _ hl]

/-- The factor of a rung between two of three uprights. -/
theorem stepFactor_triple (δ : K) (hn : n + 2 < m) (hk : (t.2 : ℕ) = n + k.toNat)
    (R : Colouring m) : stepFactor δ t R = expValue δ (PairState.gaugeExp
      ((pairOf R 1 n + TripleState.offset k (tripleAt hn R)) % 2) t.dir
        ((tripleAt hn R).pairState k)) := by
  rw [stepFactor, pairState_tripleAt hn hk, hk]
  cases k
  · simp [TripleState.offset]
  · have := pairOf_triple hn R 1 1
    simp only [Fin.val_one, Nat.cast_one] at this
    simp only [Bool.toNat_true, Nat.cast_add, Nat.cast_one, this]
    rw [add_comm]
    simp [TripleState.height, TripleState.offset, TripleState.pigment, finTwoEquiv]

/-- The weights of the two membranes of the exchange of neighbouring rungs. -/
theorem weight_exchange_near (hx : x 0 ≠ x 1) (hab : a.Near b) (hq : Colouring.CanMove b q R)
    (hp : Colouring.CanMove a p (Colouring.move b q R)) (h : Colouring.CanMove a p R) :
    weight x (pairOf (Colouring.move a p (Colouring.move b q R))) (pairOf (Colouring.move b q R))
        (pairOf R) (pairOf R) ((b.2 : ℕ) + 1) *
      weight x (pairOf (Colouring.move a p (Colouring.move b q R))) (pairOf R)
        (pairOf (Colouring.move a p R)) (pairOf R) ((a.2 : ℕ) + 1) *
      (stepFactor (x 0 - x 1) b (Colouring.move a p R) * stepFactor (x 0 - x 1) a R) =
    stepFactor (x 0 - x 1) a (Colouring.move b q R) * stepFactor (x 0 - x 1) b R *
      if a.target = b.source then expValue (x 0 - x 1) (acrossExp a.dir q) else 1 := by
  obtain ⟨n, k, hk, hk'⟩ : ∃ n, ∃ k : Bool, (a.2 : ℕ) = n + k.toNat ∧
      (b.2 : ℕ) = n + (!k).toNat := by
    rcases hab with h | h
    exacts [⟨b.2, true, by simpa using h, by simp⟩, ⟨a.2, false, by simp, by simpa using h⟩]
  have hn : n + 2 < m := by
    have := a.2.2
    have := b.2.2
    cases k <;> simp at hk hk' <;> omega
  have eM : ∀ x, pairOf (Colouring.move b q R) x n = pairOf R x n := fun x =>
    pairOf_move_of_ne hq x (by omega)
  have eN : ∀ x, pairOf (Colouring.move a p R) x n = pairOf R x n := fun x =>
    pairOf_move_of_ne h x (by omega)
  have eL : ∀ x, pairOf (Colouring.move a p (Colouring.move b q R)) x n = pairOf R x n := fun x =>
    (pairOf_move_of_ne hp x (by omega)).trans (eM x)
  have m₁ := (canMove_iff_tripleAt hn hk').1 hq
  have m₂ := (canMove_iff_tripleAt hn hk).1 hp
  have m₃ := (canMove_iff_tripleAt hn hk).1 h
  rw [tripleAt_move hn hk'] at m₂
  obtain ⟨c, hc⟩ := exists_fin_two (pairOf R 1 n)
  have hc' : ∀ z, (pairOf R 1 n + z) % 2 = (((c : ℕ) : ℤ) + z) % 2 := fun z => by omega
  have E := (TripleState.stepExp_exchange c k a.dir b.dir p q (tripleAt hn R) m₁ m₂
    m₃).expValue_eq (x 0 - x 1)
  simp only [expValue_add (sub_ne_zero.2 hx)] at E
  rw [weight_triple x hn hk' eL eM fun _ => rfl, weight_triple x hn hk eL (fun _ => rfl) eN,
    stepFactor_triple _ hn hk', stepFactor_triple _ hn hk, stepFactor_triple _ hn hk,
    stepFactor_triple _ hn hk', eM, eN, tripleAt_move hn hk, tripleAt_move hn hk',
    tripleAt_move hn hk, hc]
  simp only [hc', E, target_eq_source_iff hk hk']
  congr 1
  split_ifs
  exacts [rfl, expValue_zero _]

end Near

/-- **The weights of the two membranes of an exchange.** -/
theorem weight_exchange (hx : x 0 ≠ x 1) (hab : a.2 ≠ b.2) (hq : Colouring.CanMove b q R)
    (hp : Colouring.CanMove a p (Colouring.move b q R)) (h : Colouring.CanMove a p R) :
    weight x (pairOf (Colouring.move a p (Colouring.move b q R))) (pairOf (Colouring.move b q R))
        (pairOf R) (pairOf R) ((b.2 : ℕ) + 1) *
      weight x (pairOf (Colouring.move a p (Colouring.move b q R))) (pairOf R)
        (pairOf (Colouring.move a p R)) (pairOf R) ((a.2 : ℕ) + 1) *
      (stepFactor (x 0 - x 1) b (Colouring.move a p R) * stepFactor (x 0 - x 1) a R) =
    stepFactor (x 0 - x 1) a (Colouring.move b q R) * stepFactor (x 0 - x 1) b R *
      if a.target = b.source then expValue (x 0 - x 1) (acrossExp a.dir q) else 1 := by
  by_cases hn : a.Near b
  · exact weight_exchange_near x hx hn hq hp h
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := weight_exchange_far x hab hn hq h
    rw [h₁, h₂, h₃, h₄, if_neg (Step.uprights_ne hab hn).2.2.1]
    ring

end FoamCat.Sl2.AllWebs
