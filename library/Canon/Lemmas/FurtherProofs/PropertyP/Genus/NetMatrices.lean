/-
Signs of solutions on spaces which are closed up in two ways, from matrices for the necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LocalSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetSigns
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Bool

/-!
# Products of matrices for spaces with a common part

Two spaces have a common part which is bounded by necks of genus two.  The solutions in a neck of
the kind `t` are counted by the powers of a matrix `M t` over the critical points, and each solution
leads from one critical point to the next one.  Then the numbers of both spaces are those of a
family of signs with one word of every length.

## Main results

* `FurtherProofs.PropertyP.NetSigns.exists_netSigns`
* `FurtherProofs.PropertyP.NetSigns.exists_perm`: the ends of all necks are exchanged.
-/

open Finset Function

namespace FurtherProofs.PropertyP

/-- The product of the entries `μ` on `n` steps outwards from an end with the critical point `q`. -/
def outProduct (μ : ZMod 4 → ℤ) (b : Bool) (q : ZMod 4) (n : ℕ) : ℤ :=
  ∏ r ∈ range n, μ (bif b then q - 1 - r else q + r)

section

variable {μ : ZMod 4 → ℤ} {b : Bool} {q : ZMod 4}

@[simp] theorem outProduct_zero : outProduct μ b q 0 = 1 := rfl

theorem outProduct_add (m n : ℕ) : outProduct μ b q (m + n) =
    outProduct μ b q m * outProduct μ b (q + m * bif b then -1 else 1) n := by
  rw [outProduct, prod_range_add]
  refine congrArg _ (prod_congr rfl fun r _ => congrArg μ ?_)
  cases b
  · simp only [cond_false, mul_one, Nat.cast_add, add_assoc]
  · simp only [cond_true, Nat.cast_add]
    ring

theorem outProduct_true (n : ℕ) : outProduct μ true q n = outProduct μ false (q - n) n := by
  rw [outProduct, outProduct, ← prod_range_reflect]
  refine prod_congr rfl fun r hr => congrArg μ ?_
  have h1 := mem_range.1 hr
  simp only [cond_true, cond_false]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  ring

end

section Matrix

variable {P : Type*} [Fintype P] [DecidableEq P] {pt : ZMod 4 → P} {M : Matrix P P ℤ}

/-- The powers of a matrix which leads from each point to the next one. -/
theorem pow_apply_point (hpt : Injective pt)
    (hM : ∀ p q, M p q ≠ 0 → ∃ z, p = pt z ∧ q = pt (z + 1)) (z z' : ZMod 4) (n : ℕ) :
    (M ^ n) (pt z) (pt z') =
      if z + n = z' then outProduct (fun z => M (pt z) (pt (z + 1))) false z n else 0 := by
  induction n generalizing z with
  | zero => simp [Matrix.one_apply, hpt.eq_iff]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (pt (z + 1)), ih, mul_ite, mul_zero,
      Nat.cast_succ, add_comm (n : ZMod 4), ← add_assoc]
    · refine if_congr Iff.rfl ?_ rfl
      rw [add_comm n, outProduct_add]
      simp [outProduct]
    · intro q _ hq
      have h1 : M (pt z) q = 0 := by
        by_contra h
        obtain ⟨w, hw, rfl⟩ := hM _ _ h
        exact hq (hpt hw ▸ rfl)
      rw [h1, zero_mul]
    · simp

/-- An entry of a positive power is zero unless both critical points occur. -/
theorem pow_succ_apply_ne_zero (hM : ∀ p q, M p q ≠ 0 → ∃ z, p = pt z ∧ q = pt (z + 1)) {p q : P}
    {n : ℕ} (h : (M ^ (n + 1)) p q ≠ 0) : (∃ z, p = pt z) ∧ ∃ z, q = pt z := by
  constructor
  · rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z, hz, -⟩ := hM _ _ (left_ne_zero_of_mul hr)
    exact ⟨z, hz⟩
  · rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z, -, hz⟩ := hM _ _ (right_ne_zero_of_mul hr)
    exact ⟨_, hz⟩

end Matrix

section Words

variable {C P : Type*} {start stop : C → P}

variable (start stop) in
/-- The letters of the word `w` lead outwards from the point `p` of an end to the point `q`. -/
def IsWayOut (b : Bool) (p : P) (w : List C) (q : P) : Prop :=
  bif b then IsWalk start stop q w.reverse p else IsWalk start stop p w q

/-- Words outwards, one after the other. -/
theorem IsWayOut.append {b : Bool} {p q r : P} {x y : List C} (h : IsWayOut start stop b p x q)
    (h' : IsWayOut start stop b q y r) : IsWayOut start stop b p (x ++ y) r := by
  cases b
  · exact IsWalk.append h h'
  · simp only [IsWayOut, cond_true, List.reverse_append] at h h' ⊢
    exact h'.append h

variable {pt : ZMod 4 → P} {M : Matrix P P ℤ} {K : C → Prop}

/-- If the product of the entries is not zero, then there is a word with these critical points. -/
theorem exists_isWayOut (hM : ∀ p q, M p q ≠ 0 → ∃ c, K c ∧ start c = p ∧ stop c = q) {b : Bool}
    {z : ZMod 4} {n : ℕ} (h : outProduct (fun z => M (pt z) (pt (z + 1))) b z n ≠ 0) :
    ∃ w, (∀ c ∈ w, K c) ∧ IsWayOut start stop b (pt z) w (pt (z + n * bif b then -1 else 1)) := by
  have h1 : ∀ z, outProduct (fun z => M (pt z) (pt (z + 1))) false z n ≠ 0 →
      ∃ w, (∀ c ∈ w, K c) ∧ IsWalk start stop (pt z) w (pt (z + n)) := by
    clear h
    induction n with
    | zero => exact fun z _ => ⟨[], by simp, by simp [IsWalk]⟩
    | succ n ih =>
      intro z h
      rw [add_comm n, outProduct_add] at h
      obtain ⟨c, hc, h1, h2⟩ := hM (pt z) (pt (z + 1)) (by
        simpa [outProduct] using left_ne_zero_of_mul h)
      obtain ⟨w, hw, h3⟩ := ih (z + 1) (by simpa using right_ne_zero_of_mul h)
      refine ⟨c :: w, List.forall_mem_cons.2 ⟨hc, hw⟩, h1, ?_⟩
      rwa [h2, Nat.cast_succ, add_comm (n : ZMod 4), ← add_assoc]
  cases b
  · obtain ⟨w, hw, h2⟩ := h1 z h
    exact ⟨w, hw, by simpa [IsWayOut] using h2⟩
  · rw [outProduct_true] at h
    obtain ⟨w, hw, h2⟩ := h1 _ h
    refine ⟨w.reverse, by simpa using hw, ?_⟩
    simpa [IsWayOut, ← sub_eq_add_neg] using h2

end Words

namespace NetSigns

variable {I J Θ P C A B : Type} {π : I × Bool → J} {l' : B → J × Bool → P}

variable (π l') in
/-- The points `q` at the ends of all words fit together, if the ends are joined to each other or by
the solution `b`. -/
def Closes : Option B → (I × Bool → P) → Prop
  | none, q => ∀ i, q (i, false) = q (i, true)
  | some b, q => ∀ j, extend (fun k => (π k, k.2)) q (l' b) (j, false) =
      extend (fun k => (π k, k.2)) q (l' b) (j, true)

/-- The sum over all words of given lengths without letters. -/
theorem sum_wordsAt_unit [Fintype I] [DecidableEq I] (m : I → ℕ) (f : (I → ℕ) → ℤ) :
    ∑ w ∈ wordsAt Unit m, f (fun i => (w i).length) = f m := by
  rw [sum_congr rfl fun w hw => congrArg f (funext (mem_wordsAt.1 hw)), sum_const]
  simp [wordsAt, wordsOf]

variable [Fintype I] [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] [Fintype A] [Fintype B]

open scoped Classical in
/-- **The signs of two spaces with a common part, from matrices.**  The solution `a` on the common
part has the critical points `l a` at its ends, and `η b a` is its sign, if the ends are joined by
the solution `b` or to each other.  Words at the ends may exchange what follows them. -/
theorem exists_netSigns (hπ : Injective fun k => (π k, k.2)) (hπs : Surjective π) {θ : J → Θ}
    (hθ : ∀ i, θ (π (i, false)) = θ (π (i, true))) {pt : ZMod 4 → P} (hpt : Injective pt)
    {kind : C → Θ} {start stop : C → P} {M : Θ → Matrix P P ℤ}
    (hM : ∀ t p q, M t p q ≠ 0 → ∃ c, kind c = t ∧ start c = p ∧ stop c = q)
    (hC : ∀ c, ∃ z, start c = pt z ∧ stop c = pt (z + 1)) {l : A → I × Bool → P}
    {η : Option B → A → ℤˣ} (h : ∀ ⦃a a' : A⦄ ⦃b b' : Option B⦄ ⦃x x' y y' : I × Bool → List C⦄
      ⦃p q q' : I × Bool → P⦄, (∀ k, ∀ c ∈ x k ++ x' k ++ (y k ++ y' k), kind c = θ (π k)) →
      (∀ k, IsWayOut start stop k.2 (l a k) (x k) (p k)) →
      (∀ k, IsWayOut start stop k.2 (l a' k) (x' k) (p k)) →
      (∀ k, IsWayOut start stop k.2 (p k) (y k) (q k)) →
      (∀ k, IsWayOut start stop k.2 (p k) (y' k) (q' k)) → Closes π l' b q → Closes π l' b' q' →
      η b a * η b' a' = η b' a * η b a') :
    ∃ (A' B' : Type) (_ : Fintype A') (_ : Fintype B') (S : NetSigns I A' B' Unit),
      (∀ m : I × Bool → ℕ, S.number (m + 1) = ∑ a, ∑ b, (η (some b) a : ℤ) *
        ∏ j, (M (θ j) ^ ∑ k with π k = j, (m k + 1))
          (extend (fun k => (π k, k.2)) (l a) (l' b) (j, false))
          (extend (fun k => (π k, k.2)) (l a) (l' b) (j, true))) ∧
      ∀ m : I → ℕ, S.loopNumber (m + 1) = ∑ a, (η none a : ℤ) *
        ∏ i, (M (θ (π (i, false))) ^ (m i + 1)) (l a (i, false)) (l a (i, true)) := by
  have hM' : ∀ t p q, M t p q ≠ 0 → ∃ z, p = pt z ∧ q = pt (z + 1) := fun t p q h1 => by
    obtain ⟨c, -, rfl, rfl⟩ := hM t p q h1
    exact hC c
  let e : I × Bool → J × Bool := fun k => (π k, k.2)
  let A' := {a : A // ∀ k, ∃ z, l a k = pt z}
  let B' := {b : B // ∀ k, (∀ i, e i ≠ k) → ∃ z, l' b k = pt z}
  choose s hs using fun a : A' => a.2
  have h1 : ∀ (b : B') k, ∃ z, (∀ i, e i ≠ k) → l' b.1 k = pt z := fun b k => by
    by_cases h1 : ∀ i, e i ≠ k
    · exact (b.2 k h1).imp fun z hz _ => hz
    · exact ⟨0, fun h2 => (h1 h2).elim⟩
  choose s' hs' using h1
  let μ : Θ → ZMod 4 → ℤ := fun t z => M t (pt z) (pt (z + 1))
  let W : (I × Bool → ZMod 4) → (I × Bool → ℕ) → ℤ := fun q n =>
    ∏ k, outProduct (μ (θ (π k))) k.2 (q k) (n k)
  have hW : ∀ {q : I × Bool → ZMod 4} {m n : I × Bool → ℕ},
      W q (fun k => m k + n k) = W q m * W (fun k => q k + m k * endStep k) n := fun {q m n} => by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun k _ => outProduct_add _ _
  have hstop : ∀ (q : I × Bool → ZMod 4) (x y : I × Bool → List Unit),
      endStop q (joinWords x y) = endStop (endStop q x) y := fun q x y => funext fun k => by
    simp only [endStop, joinWords, List.length_append, Nat.cast_add]
    ring
  have hext : ∀ (b : B') (q : I × Bool → ZMod 4) k,
      extend e (fun k => pt (q k)) (l' b.1) k = pt (extend e q (s' b) k) := fun b q k => by
    by_cases h1 : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := h1
      rw [hπ.extend_apply, hπ.extend_apply]
    · rw [extend_apply' _ _ _ h1, extend_apply' _ _ _ h1]
      exact hs' b k (not_exists.1 h1)
  have hcl : ∀ {b : Option B'} {q : I × Bool → ZMod 4}, Closes π s' b q →
      Closes π l' (b.map Subtype.val) fun k => pt (q k) := fun {b q} h1 => by
    cases b
    · exact fun i => congrArg pt (h1 i)
    · exact fun j => (hext _ _ _).trans ((congrArg pt (h1 j)).trans (hext _ _ _).symm)
  have hway : ∀ {q : I × Bool → ZMod 4} {n : I × Bool → ℕ}, W q n ≠ 0 →
      ∃ w : I × Bool → List C, (∀ k, ∀ c ∈ w k, kind c = θ (π k)) ∧
        ∀ k, IsWayOut start stop k.2 (pt (q k)) (w k) (pt (q k + n k * endStep k)) :=
    fun {q n} h1 => by
      choose w hw hw' using fun k => exists_isWayOut (M := M (θ (π k)))
        (K := fun c => kind c = θ (π k)) (hM _) (prod_ne_zero_iff.1 h1 k (mem_univ k))
      exact ⟨w, hw, hw'⟩
  let F : Prop → ℤ → ℤ := fun p x => if p then x else 0
  have hF : ∀ {p p' : Prop} {x x' : ℤ}, (p ↔ p') → (p' → x = x') → F p x = F p' x' :=
    fun {p p' x x'} h1 h2 => by
      obtain rfl := propext h1
      exact ite_congr rfl h2 fun _ => rfl
  have hFmul : ∀ {p : Prop} {c x : ℤ}, F p (c * x) = c * F p x := fun {p c x} => by
    simp only [F, mul_ite, mul_zero]
  have hF0 : ∀ {p x}, F p x ≠ 0 ↔ p ∧ x ≠ 0 := fun {p x} => ite_ne_right_iff
  let S : NetSigns I A' B' Unit :=
    { start := s
      sign := fun a x b => F (Closes π s' b (endStop (s a) x))
        ((η (b.map Subtype.val) a : ℤ) * W (s a) (fun k => (x k).length))
      loop := fun a x => F (∀ i, s a (i, false) + (x i).length = s a (i, true)) ((η none a : ℤ) *
        ∏ i, outProduct (μ (θ (π (i, false)))) false (s a (i, false)) (x i).length)
      sign_none := fun a x => by
        have h1 : ∀ i, endStop (s a) x (i, false) = endStop (s a) x (i, true) ↔
            s a (i, false) + ((x (i, false)) ++ (x (i, true)).reverse).length = s a (i, true) :=
          fun i => by
            simp only [endStop, endStep, cond_false, cond_true, List.length_append,
              List.length_reverse, Nat.cast_add, mul_one, mul_neg]
            rw [← sub_eq_add_neg, eq_sub_iff_add_eq, add_assoc]
        refine hF (forall_congr' h1) fun h2 => ?_
        refine congrArg _ ((Fintype.prod_prod_type _).trans (prod_congr rfl fun i _ => ?_))
        rw [Fintype.prod_bool, mul_comm, List.length_append, outProduct_add, List.length_reverse,
          ← hθ, outProduct_true]
        refine congrArg _ (congrArg (fun q => outProduct _ _ q _) ?_)
        rw [← h2, List.length_append, List.length_reverse, Nat.cast_add, cond_false, mul_one]
        ring
      stop_eq := fun {a x} h1 => (hF0.1 h1).1
      ne_zero := fun {a x y b} h1 h2 => by
        have h3 := right_ne_zero_of_mul (hF0.1 h1).2
        simp only [joinWords, List.length_append, hW] at h3
        exact hF0.2 ⟨h2, mul_ne_zero (Units.ne_zero _) (left_ne_zero_of_mul h3)⟩
      sign_mul_sign := fun {a a' x x' y y' b b'} h1 => by
        have h2 : ∀ (a : A') (x y : I × Bool → List Unit) b,
            F (Closes π s' b (endStop (s a) (joinWords x y)))
              ((η (b.map Subtype.val) a : ℤ) * W (s a) fun k => (joinWords x y k).length) =
            (η (b.map Subtype.val) a : ℤ) * (W (s a) (fun k => (x k).length) *
              F (Closes π s' b (endStop (endStop (s a) x) y))
                (W (endStop (s a) x) fun k => (y k).length)) := fun a x y b => by
          simp only [hstop, joinWords, List.length_append, hW, F, mul_ite, mul_zero]
          rfl
        rw [h2, h2, h2, h2, ← h1]
        by_cases h3 : W (s a) (fun k => (x k).length) ≠ 0 ∧ W (s a') (fun k => (x' k).length) ≠ 0 ∧
          F (Closes π s' b (endStop (endStop (s a) x) y))
            (W (endStop (s a) x) fun k => (y k).length) ≠ 0 ∧
          F (Closes π s' b' (endStop (endStop (s a) x) y'))
            (W (endStop (s a) x) fun k => (y' k).length) ≠ 0
        · obtain ⟨h4, h5, h6, h7⟩ := h3
          rw [hF0] at h6 h7
          obtain ⟨x₁, h8, h9⟩ := hway h4
          obtain ⟨x₂, h10, h11⟩ := hway h5
          obtain ⟨y₁, h12, h13⟩ := hway h6.2
          obtain ⟨y₂, h14, h15⟩ := hway h7.2
          have h16 := congrFun h1
          simp only [endStop] at h16
          have h17 := h (a := a) (a' := a') (fun k c hc => by
            simp only [List.mem_append] at hc
            rcases hc with (hc | hc) | hc | hc
            exacts [h8 k c hc, h10 k c hc, h12 k c hc, h14 k c hc])
            (fun k => (hs a k).symm ▸ h9 k) (fun k => (hs a' k).symm ▸ h16 k ▸ h11 k)
            h13 h15 (hcl h6.1) (hcl h7.1)
          have h18 := congrArg (fun u : ℤˣ => (u : ℤ)) h17
          simp only [Units.val_mul] at h18
          linear_combination (W (s a) (fun k => (x k).length) * W (s a') (fun k => (x' k).length) *
            F (Closes π s' b (endStop (endStop (s a) x) y))
              (W (endStop (s a) x) fun k => (y k).length) *
            F (Closes π s' b' (endStop (endStop (s a) x) y'))
              (W (endStop (s a) x) fun k => (y' k).length)) * h18
        · have h4 : ∀ {u v w z : ℤ}, ¬(u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ z ≠ 0) → u * v * w * z = 0 :=
            fun {u v w z} h5 => by
              by_contra h6
              simp only [mul_eq_zero, not_or] at h6
              exact h5 ⟨h6.1.1.1, h6.1.1.2, h6.1.2, h6.2⟩
          have h5 := h4 h3
          linear_combination ((η (b.map Subtype.val) a : ℤ) * η (b'.map Subtype.val) a' -
            η (b'.map Subtype.val) a * η (b.map Subtype.val) a') * h5 }
  have hprod : ∀ {K : Type} [Fintype K] {p : K → Prop} [DecidablePred p] {f : K → ℤ},
      ∏ k, (if p k then f k else 0) = F (∀ k, p k) (∏ k, f k) := fun {K _ p _ f} => by
    simp only [prod_ite_zero, mem_univ, forall_const, F]
    congr
  refine ⟨A', B', inferInstance, inferInstance, S, fun m => ?_, fun m => ?_⟩
  · let N : J × Bool → ℕ := extend e (m + 1) 0
    have hN : ∀ j, ∑ k with π k = j, (m k + 1) = N (j, false) + N (j, true) := fun j => by
      have h1 : ∑ k, (if π k = j then m k + 1 else 0) =
          ∑ k : J × Bool, if k.1 = j then N k else 0 :=
        Fintype.sum_of_injective e hπ _ _ (fun k hk => by
          simp [N, extend_apply' _ _ _ hk]) fun k => by simp [N, hπ.extend_apply, e]
      rw [sum_filter, h1, Fintype.sum_prod_type]
      simp [sum_add_distrib, add_comm]
    have hN1 : ∀ j, ∃ n, ∑ k with π k = j, (m k + 1) = n + 1 := fun j => by
      obtain ⟨k, rfl⟩ := hπs j
      exact Nat.exists_eq_add_one.2 (sum_pos (fun _ _ => Nat.succ_pos _) ⟨k, by simp⟩)
    let G : A → B → ℤ := fun a b => (η (some b) a : ℤ) *
      ∏ j, (M (θ j) ^ ∑ k with π k = j, (m k + 1))
        (extend e (l a) (l' b) (j, false)) (extend e (l a) (l' b) (j, true))
    have hG : ∀ {a b}, G a b ≠ 0 → ∀ k, ∃ z, extend e (l a) (l' b) k = pt z := fun {a b} h1 k => by
      have h2 := prod_ne_zero_iff.1 (right_ne_zero_of_mul h1) k.1 (mem_univ _)
      obtain ⟨n, hn⟩ := hN1 k.1
      rw [hn] at h2
      obtain ⟨h3, h4⟩ := pow_succ_apply_ne_zero (hM' _) h2
      obtain ⟨j, _ | _⟩ := k
      exacts [h3, h4]
    have h2 : S.number (m + 1) = ∑ a : A', ∑ b : B', G a b := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      let L := extend e (s a) (s' b)
      have h3 : ∀ k, extend e (l a) (l' b) k = pt (L k) := fun k => by
        rw [show l a = fun k => pt (s a k) from funext (hs a), hext]
      have h4 : ∀ k, extend e (fun k => s a k + ((m + 1) k : ℕ) * endStep k) (s' b) k =
          L k + N k * bif k.2 then -1 else 1 := fun k => by
        by_cases h5 : ∃ i, e i = k
        · obtain ⟨i, rfl⟩ := h5
          simp [L, N, hπ.extend_apply, endStep, e]
        · simp [L, N, extend_apply' _ _ _ h5]
      have h5 : W (s a) (m + 1) = ∏ k : J × Bool, outProduct (μ (θ k.1)) k.2 (L k) (N k) :=
        Fintype.prod_of_injective e hπ _ _ (fun k hk => by simp [N, extend_apply' _ _ _ hk])
          fun k => by simp [N, L, hπ.extend_apply, e]
      refine (sum_wordsAt_unit (m + 1) fun n => F (Closes π s' (some b) fun k =>
        s a k + n k * endStep k) ((η (some b) a : ℤ) * W (s a) n)).trans ?_
      simp only [G, hN, h3, pow_apply_point hpt (hM' _), hprod, ← hFmul]
      refine hF (forall_congr' fun j => ?_) fun h6 => congrArg _ ?_
      · refine (Eq.congr (h4 _) (h4 _)).trans ?_
        simp only [cond_false, cond_true, Nat.cast_add]
        exact ⟨fun h6 => by linear_combination h6, fun h6 => by linear_combination h6⟩
      · rw [h5, Fintype.prod_prod_type]
        refine prod_congr rfl fun j _ => ?_
        rw [Fintype.prod_bool, mul_comm, outProduct_add, outProduct_true, ← h6 j]
        refine congrArg _ (congrArg (fun q => outProduct _ _ q _) ?_)
        simp only [cond_false, Nat.cast_add]
        ring
    rw [h2]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ (fun a => ∑ b, G a b)
      (fun a ha => sum_eq_zero fun b _ => ?_) fun a =>
        Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun b hb => ?_) fun b => rfl
    · by_contra h3
      exact ha ⟨⟨a, fun k => by simpa [hπ.extend_apply, e] using hG h3 (e k)⟩, rfl⟩
    · by_contra h3
      refine hb ⟨⟨b, fun k hk => ?_⟩, rfl⟩
      have h4 := hG h3 k
      rwa [extend_apply' _ _ _ (not_exists.2 hk)] at h4
  · refine Eq.trans ?_ (Fintype.sum_of_injective Subtype.val Subtype.val_injective
      (fun a : A' => _) _ (fun a ha => ?_) fun a => rfl)
    · refine sum_congr rfl fun a _ => ?_
      refine (sum_wordsAt_unit (m + 1) fun n => F (∀ i, s a (i, false) + n i = s a (i, true))
        ((η none a : ℤ) *
          ∏ i, outProduct (μ (θ (π (i, false)))) false (s a (i, false)) (n i))).trans ?_
      simp only [hs, pow_apply_point hpt (hM' _), hprod, ← hFmul]
      rfl
    · by_contra h3
      refine ha ⟨⟨a, fun ⟨i, b⟩ => ?_⟩, rfl⟩
      obtain ⟨h4, h5⟩ := pow_succ_apply_ne_zero (hM' _)
        (prod_ne_zero_iff.1 (right_ne_zero_of_mul h3) i (mem_univ i))
      cases b
      exacts [h4, h5]

omit [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

variable [DecidableEq I] [Fintype C]

/-- The values at the other ends. -/
private def flip {I X : Type*} (x : I × Bool → X) (k : I × Bool) : X := x (k.1, !k.2)

/-- **The two ends of all necks** may be exchanged. -/
theorem exists_perm (S : NetSigns I A B C) (s : Equiv.Perm Bool) : ∃ S' : NetSigns I A B C,
    (∀ m, S'.number m = S.number fun k => m (k.1, s k.2)) ∧
      ∀ m, S'.loopNumber m = S.loopNumber m := by
  have hs : s = 1 ∨ s = Equiv.boolNot := by
    rcases h : s false with _ | _
    · have h1 : s true = true := by
        by_contra h1
        exact Bool.false_ne_true (s.injective (h.trans (Bool.eq_false_of_not_eq_true h1).symm))
      exact .inl (Equiv.ext (Bool.rec h h1))
    · have h1 : s true = false := by
        by_contra h1
        exact Bool.false_ne_true (s.injective (h.trans (Bool.eq_true_of_not_eq_false h1).symm))
      exact .inr (Equiv.ext (Bool.rec h h1))
  rcases hs with rfl | rfl
  · exact ⟨S, fun m => rfl, fun m => rfl⟩
  have hu : ∀ x : I × Bool → List C, flip (flip x) = x := fun x => funext fun k => by simp [flip]
  have h1 : ∀ a (x : I × Bool → List C), endStop (fun k => -flip (S.start a) k) x =
      fun k => -flip (endStop (S.start a) (flip x)) k := fun a x => funext fun ⟨i, b⟩ => by
    cases b <;> simp [endStop, endStep, flip] <;> ring
  let S' : NetSigns I A B C :=
    { start := fun a k => -flip (S.start a) k
      sign := fun a x b => S.sign a (flip x) b
      loop := fun a x => S.loop a fun i => (x i).reverse
      sign_none := fun a x => by
        rw [S.sign_none]
        simp [flip]
      stop_eq := fun {a x} h i => by
        rw [h1]
        exact congrArg Neg.neg (S.stop_eq h i).symm
      ne_zero := fun {a x y b} h h' => S.ne_zero (y := flip y) h fun i => by
        rw [h1] at h'
        exact (neg_injective (h' i)).symm
      sign_mul_sign := fun {a a' x x' y y' b b'} h => by
        rw [h1, h1] at h
        refine S.sign_mul_sign (x := flip x) (y := flip y) (x' := flip x') (y' := flip y') ?_
        have h2 := congrArg flip h
        exact funext fun k => by simpa [flip] using congrFun h2 k }
  refine ⟨S', fun m => ?_, fun m => ?_⟩
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    refine sum_nbij' flip flip (fun w hw => ?_) (fun w hw => ?_) (fun w _ => hu w) (fun w _ => hu w)
      fun w _ => rfl
    · rw [mem_wordsAt] at hw ⊢
      exact fun k => hw _
    · rw [mem_wordsAt] at hw ⊢
      exact fun k => (hw _).trans (by simp)
  · refine sum_congr rfl fun a _ => ?_
    refine sum_nbij' (fun w i => (w i).reverse) (fun w i => (w i).reverse) (fun w hw => ?_)
      (fun w hw => ?_) (fun w _ => by simp) (fun w _ => by simp) fun w _ => rfl
    all_goals
      rw [mem_wordsAt] at hw ⊢
      simpa using hw

end NetSigns

end FurtherProofs.PropertyP
