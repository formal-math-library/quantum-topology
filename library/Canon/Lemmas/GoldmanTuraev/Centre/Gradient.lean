/-
The cyclic gradient of a series of cyclic words, and the necklace bracket as a derivation.
-/
import Canon.Lemmas.GoldmanTuraev.CyclicWords

/-!
# The cyclic gradient

For a series `j` of cyclic words the cyclic gradient is the tuple `uᵢ` with
`N j = ∑ i, xᵢ uᵢ`, where `N` adds up the rotations of a word.  The bracket of a word with `j`
is minus the class of the value of the tangential derivation of this tuple on the word, and this
derivation kills `∑ i, xᵢ`.

## Main results

* `GoldmanTuraev.necklaceBracket_single_left`: the bracket with a word as such a value.
* `GoldmanTuraev.sum_commutator_cyclicGradient`: `∑ i, [xᵢ, uᵢ] = 0`.
-/

open Finset

noncomputable section

namespace KV

variable {K : Type*} [Field K] {X : Type*} [DecidableEq X]

/-- The product of the letters of a word, before or after a series. -/
theorem Ass.coeff_prod_gen_mul (p : List X) (f : Ass K X) (w : List X) :
    Ass.coeff w ((p.map (Ass.gen (K := K))).prod * f) =
      if w.take p.length = p then Ass.coeff (w.drop p.length) f else 0 := by
  induction p generalizing w with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, Ass.coeff_gen_mul, ih]
    cases w with
    | nil => simp
    | cons b w =>
      simp only [List.head?_cons, Option.some.injEq, List.tail_cons, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons, List.cons.injEq]
      by_cases h : b = a
      · simp only [h, true_and, if_true]
        rfl
      · simp [h]

/-- The product of the letters of a word after a series. -/
theorem Ass.coeff_mul_prod_gen (f : Ass K X) (s w : List X) :
    Ass.coeff w (f * (s.map (Ass.gen (K := K))).prod) =
      if s.length ≤ w.length ∧ w.drop (w.length - s.length) = s
      then Ass.coeff (w.take (w.length - s.length)) f else 0 := by
  induction s using List.reverseRecOn generalizing w with
  | nil => simp
  | append_singleton s a ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc,
      Ass.coeff_mul_gen, ih]
    rcases List.eq_nil_or_concat w with rfl | ⟨l, b, rfl⟩
    · simp
    · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.some.injEq, List.dropLast_concat, List.length_append,
        List.length_singleton, Nat.succ_le_succ_iff, Nat.add_sub_add_right]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      by_cases h : b = a <;> by_cases hs : s.length ≤ l.length ∧ l.drop (l.length - s.length) = s
      · subst h; simp [hs]
      · subst h
        rw [if_pos rfl, if_neg hs, if_neg fun h => hs ⟨h.1, List.append_cancel_right h.2⟩]
      · rw [if_neg h, if_neg fun h' => h (by simpa using (List.append_inj' h'.2 rfl).2)]
      · rw [if_neg h, if_neg fun h' => h (by simpa using (List.append_inj' h'.2 rfl).2)]

/-- A coefficient of the class of `p f s`, for words `p` and `s`, on a long enough cyclic word
over finitely many letters. -/
theorem Ass.cyclicClass_prod_mul_prod [Fintype X] (p s : List X) (f : Ass K X) (c : Cycle X)
    {e : ℕ} (he : c.length = p.length + s.length + e) :
    Ass.cyclicClass ((p.map Ass.gen).prod * f * (s.map Ass.gen).prod) c =
      ∑ B : Fin e → X,
        if (↑(p ++ List.ofFn B ++ s) : Cycle X) = c then Ass.coeff (List.ofFn B) f else 0 := by
  rw [Ass.cyclicClass_apply]
  have hco : ∀ w ∈ c.lists.toFinset,
      Ass.coeff w ((p.map Ass.gen).prod * f * (s.map Ass.gen).prod) =
        ∑ B : Fin e → X, if p ++ List.ofFn B ++ s = w then Ass.coeff (List.ofFn B) f else 0 := by
    intro w hw
    have hl : w.length = c.length := by
      rw [← Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw), Cycle.length_coe]
    rw [Ass.coeff_mul_prod_gen, Ass.coeff_prod_gen_mul]
    by_cases hex : ∃ B : Fin e → X, p ++ List.ofFn B ++ s = w
    · obtain ⟨B, hB⟩ := hex
      rw [sum_eq_single B (fun B' _ hB' => if_neg fun h => hB' (List.ofFn_injective
        (List.append_cancel_left (List.append_cancel_right (h.trans hB.symm)))))
        (fun h => absurd (mem_univ B) h), if_pos hB]
      subst hB
      rw [List.length_append, Nat.add_sub_cancel, List.drop_left' (by simp),
        List.take_left' (by simp), if_pos ⟨by omega, rfl⟩]
      simp [List.take_left', List.drop_left']
    · rw [sum_eq_zero fun B _ => if_neg fun h => hex ⟨B, h⟩]
      split_ifs with h1 h2
      · refine absurd ⟨fun i => (w.drop p.length).get ⟨i, ?_⟩, ?_⟩ hex
        · simp only [List.length_drop, hl]
          omega
        · have hofn : List.ofFn (fun i : Fin e =>
              (w.drop p.length).get ⟨i, by simp only [List.length_drop, hl]; omega⟩) =
              (w.take (w.length - s.length)).drop p.length := by
            apply List.ext_getElem
            · simp only [List.length_ofFn, List.length_drop, List.length_take, hl]
              omega
            · intro i _ _
              simp [List.getElem_drop, List.getElem_take]
          rw [hofn]
          conv_rhs => rw [← List.take_append_drop (w.length - s.length) w, h1.2,
            ← List.take_append_drop p.length (w.take (w.length - s.length)), h2]
      all_goals rfl
  rw [sum_congr rfl hco, sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_ite_eq]
  simp only [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq]

/-- The class of `p f s`, for words `p` and `s`, has no term shorter than the two words. -/
theorem Ass.cyclicClass_prod_mul_prod_eq_zero (p s : List X) (f : Ass K X) (c : Cycle X)
    (h : c.length < p.length + s.length) :
    Ass.cyclicClass ((p.map Ass.gen).prod * f * (s.map Ass.gen).prod) c = 0 := by
  rw [Ass.cyclicClass_apply]
  refine sum_eq_zero fun w hw => ?_
  have hl : w.length = c.length := by
    rw [← Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw), Cycle.length_coe]
  rw [Ass.coeff_mul_prod_gen, Ass.coeff_prod_gen_mul]
  split_ifs with h1 h2
  · have := congrArg List.length h2
    simp only [List.length_take] at this
    have := h1.1
    omega
  all_goals rfl

/-- The number of rotations of a word, by fewer steps than its length, that fix it. -/
def rotationCount (v : List X) : ℕ :=
  #{k ∈ range v.length | v.rotate k = v}

/-- A non-empty word is fixed by the rotation by zero steps. -/
theorem rotationCount_pos {v : List X} (hv : v ≠ []) : 0 < rotationCount v :=
  card_pos.2 ⟨0, mem_filter.2 ⟨mem_range.2 (List.length_pos_iff.2 hv), List.rotate_zero v⟩⟩

/-- The rotations of a word are fixed by as many rotations as the word. -/
theorem rotationCount_rotate (v : List X) (i : ℕ) :
    rotationCount (v.rotate i) = rotationCount v := by
  have h : ∀ k, (v.rotate i).rotate k = v.rotate i ↔ v.rotate k = v := fun k => by
    rw [List.rotate_rotate, add_comm, ← List.rotate_rotate, List.rotate_eq_rotate]
  simp only [rotationCount, List.length_rotate, h]

/-- As many rotations of `v` give a rotation of `v` as fix `v`. -/
theorem card_rotate_eq {v w : List X} (h : (↑w : Cycle X) = ↑v) :
    #{k ∈ range v.length | v.rotate k = w} = rotationCount v := by
  obtain ⟨i, rfl⟩ := (Cycle.coe_eq_coe.1 h).symm
  rw [rotationCount, card_filter, card_filter,
    ← sum_range_add_of_periodic (fun k => if v.rotate k = v.rotate i then (1 : ℕ) else 0)
      v.length i fun k => by simp only [List.rotate_add_length_right]]
  exact sum_congr rfl fun k _ => by simp only [← List.rotate_rotate, List.rotate_eq_rotate]

/-- A sum over the rotations of a word, grouped by their values. -/
theorem sum_range_rotate {M : Type*} [AddCommMonoid M] (v : List X) (F : List X → M) :
    ∑ k ∈ range v.length, F (v.rotate k) =
      ∑ w ∈ (↑v : Cycle X).lists.toFinset, rotationCount v • F w := by
  rw [← sum_fiberwise_of_maps_to (t := (↑v : Cycle X).lists.toFinset) (g := fun k => v.rotate k)
    fun k _ => Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (coe_rotate v k))]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_congr rfl (fun k hk => show F (v.rotate k) = F w by rw [(mem_filter.1 hk).2]),
    sum_const, card_rotate_eq (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw))]

/-- The coefficient of a cyclic word in a class, times the symmetry of the word. -/
theorem Ass.rotationCount_mul_cyclicClass (a : Ass K X) (v : List X) :
    (rotationCount v : K) * Ass.cyclicClass a ↑v =
      ∑ k ∈ range v.length, Ass.coeff (v.rotate k) a := by
  rw [sum_range_rotate v fun w => Ass.coeff w a, Ass.cyclicClass_apply, mul_sum]
  simp only [nsmul_eq_mul]

end KV

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- The cyclic gradient of a series of cyclic words: in the component `i` the coefficient of a
word `B` is that of the cyclic word `xᵢ B` times the number of rotations fixing `xᵢ B`. -/
def cyclicGradient (j : CyclicSeries K (Fin n)) (i : Fin n) : Ass K (Fin n) :=
  (Ass.exists_coeff_eq fun B : List (Fin n) =>
    (rotationCount (i :: B) : K) * j ↑(i :: B)).choose

/-- The coefficients of the cyclic gradient. -/
theorem coeff_cyclicGradient (j : CyclicSeries K (Fin n)) (i : Fin n) (B : List (Fin n)) :
    Ass.coeff B (cyclicGradient j i) = (rotationCount (i :: B) : K) * j ↑(i :: B) :=
  (Ass.exists_coeff_eq fun B : List (Fin n) =>
    (rotationCount (i :: B) : K) * j ↑(i :: B)).choose_spec B

/-- The derivation of the cyclic gradient kills the sum of the letters. -/
theorem sum_commutator_cyclicGradient (j : CyclicSeries K (Fin n)) :
    ∑ i, (Ass.gen i * cyclicGradient j i - cyclicGradient j i * Ass.gen i) = 0 := by
  refine Ass.ext fun w => ?_
  rw [map_sum, map_zero]
  simp only [map_sub, Ass.coeff_gen_mul, Ass.coeff_mul_gen, sum_sub_distrib, sub_eq_zero]
  rcases List.eq_nil_or_concat w with rfl | ⟨l, b, rfl⟩
  · simp
  rw [List.concat_eq_append]
  obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil b l)
  have hrot : (↑(b :: l) : Cycle (Fin n)) = ↑(a :: t) ∧
      rotationCount (b :: l) = rotationCount (a :: t) := by
    have h : (l ++ [b]).rotate l.length = b :: l := List.rotate_append_length_eq _ _
    rw [← h, ← hat]
    exact ⟨coe_rotate _ _, rotationCount_rotate _ _⟩
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq,
    List.dropLast_concat, sum_ite_eq, mem_univ, if_true, coeff_cyclicGradient, hrot.1, hrot.2]
  simp only [hat, List.head?_cons, Option.some.injEq, sum_ite_eq, mem_univ, if_true,
    List.tail_cons]

/-- The class of the value of a derivation on a word: one term for each letter. -/
theorem cyclicClass_tupleDer_word (u : Fin n → Ass K (Fin n)) (z : List (Fin n)) :
    Ass.cyclicClass (tupleDer u (z.map Ass.gen).prod) =
      ((List.range z.length).map fun a => match z.rotate a with
        | x :: A => Ass.cyclicClass ((Ass.gen x * u x - u x * Ass.gen x) * (A.map Ass.gen).prod)
        | [] => 0).sum := by
  suffices h : ∀ q : List (Fin n),
      Ass.cyclicClass (tupleDer u (z.map Ass.gen).prod * (q.map Ass.gen).prod) =
      ((List.range z.length).map fun a => match (z ++ q).rotate a with
        | x :: A => Ass.cyclicClass ((Ass.gen x * u x - u x * Ass.gen x) * (A.map Ass.gen).prod)
        | [] => 0).sum by
    simpa using h []
  induction z with
  | nil => simp [tupleDer_one]
  | cons x z ih =>
    intro q
    rw [List.map_cons, List.prod_cons, tupleDer_mul, tupleDer_gen, add_mul, map_add, mul_assoc,
      Ass.cyclicClass_mul_comm (Ass.gen x), List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.sum_cons, List.map_map, add_comm]
    congr 1
    · simp [mul_assoc]
    · rw [mul_assoc, show (q.map (Ass.gen (K := K))).prod * Ass.gen x =
        ((q ++ [x]).map Ass.gen).prod by simp, ih]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      simp [List.rotate_cons_succ, List.append_assoc]

/-- The bracket of a word with a series of cyclic words is the class of the value of the
derivation of its cyclic gradient on the word. -/
theorem necklaceBracket_single_left (z : List (Fin n)) (j : CyclicSeries K (Fin n)) :
    necklaceBracket (Pi.single (↑z) 1) j =
      Ass.cyclicClass (tupleDer (cyclicGradient j) (z.map Ass.gen).prod) := by
  ext c
  set d := c.length + 1 - z.length with hd
  let G : ℕ → List (Fin n) → K := fun a W => match z.rotate a, W with
    | x :: A, y :: B =>
      if x = y then
        (if (↑(A ++ x :: B) : Cycle (Fin n)) = c then 1 else 0) -
          (if (↑(x :: (A ++ B)) : Cycle (Fin n)) = c then (1 : K) else 0)
      else 0
    | _, _ => 0
  have hL : necklaceBracket (Pi.single (↑z) 1) j c =
      if z.length ≤ c.length + 1 then
        ∑ a ∈ range z.length, ∑ W : Fin d → Fin n,
          (rotationCount (List.ofFn W) : K) * j ↑(List.ofFn W) * G a (List.ofFn W) else 0 := by
    have hb : ∀ v ∈ cyclicWords n d, wordBracket (K := K) (cycleWord (↑z)) (cycleWord v) c =
        ∑ a ∈ range z.length, ∑ w ∈ v.lists.toFinset, (rotationCount (cycleWord v)) • G a w := by
      intro v hv
      obtain ⟨i, hi⟩ := exists_cycleWord_eq_rotate z
      rw [hi, ← (cycleWord v).rotate_zero, wordBracket_rotate, wordBracket,
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, List.rotate_zero]
      refine sum_congr rfl fun a _ => ?_
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
        show v.lists.toFinset = (↑(cycleWord v) : Cycle (Fin n)).lists.toFinset by
          rw [coe_cycleWord], ← sum_range_rotate]
      rfl
    unfold necklaceBracket extendBracket
    split_ifs with h
    · rw [sum_eq_single z.length, sum_eq_single (↑z : Cycle (Fin n))]
      · simp only [Pi.single_eq_same, one_mul]
        rw [sum_congr rfl fun v hv => by rw [hb v hv, mul_sum], sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_fiberwise_of_maps_to (t := cyclicWords n d)
          (g := fun W : Fin d → Fin n => (↑(List.ofFn W) : Cycle (Fin n)))
          fun W _ => mem_cyclicWords.2 (by simp)]
        refine sum_congr rfl fun v hv => ?_
        rw [mul_sum]
        refine sum_bij' (fun w hw i => w[i.val]'(by
            have := Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)
            rw [← Cycle.length_coe w, this, mem_cyclicWords.1 hv]
            exact i.isLt)) (fun W _ => List.ofFn W) ?_ ?_ ?_ ?_ ?_
        · intro w hw
          simp only [mem_filter, mem_univ, true_and]
          have := Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)
          conv_rhs => rw [← this]
          congr 1
          apply List.ext_getElem
          · rw [List.length_ofFn, ← Cycle.length_coe w, this, mem_cyclicWords.1 hv]
          · simp
        · intro W hW
          exact Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (mem_filter.1 hW).2)
        · intro w hw
          have := Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)
          apply List.ext_getElem
          · rw [List.length_ofFn, ← Cycle.length_coe w, this, mem_cyclicWords.1 hv]
          · simp
        · intro W _
          simp
        · intro w hw
          have hw' := Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)
          have hofn : List.ofFn (fun i : Fin d => w[i.val]'(by
              rw [← Cycle.length_coe w, hw', mem_cyclicWords.1 hv]; exact i.isLt)) = w := by
            apply List.ext_getElem
            · rw [List.length_ofFn, ← Cycle.length_coe w, hw', mem_cyclicWords.1 hv]
            · simp
          have hc : rotationCount w = rotationCount (cycleWord v) := by
            obtain ⟨i, hi⟩ := exists_cycleWord_eq_rotate w
            rw [hw'] at hi
            rw [hi, rotationCount_rotate]
          simp only [hofn, hw', hc, nsmul_eq_mul]
          ring
      · intro u _ hu
        simp [hu]
      · intro hu
        exact absurd (mem_cyclicWords.2 (Cycle.length_coe z)) hu
      · intro p _ hp
        refine sum_eq_zero fun u hu => ?_
        have : u ≠ ↑z := fun e => hp (by rw [← mem_cyclicWords.1 hu, e, Cycle.length_coe])
        simp [this]
      · intro h'
        exact absurd (mem_range.2 (by omega)) h'
    · refine sum_eq_zero fun p hp => sum_eq_zero fun u hu => ?_
      rw [mem_range] at hp
      have : u ≠ ↑z := fun e => h (by
        have := mem_cyclicWords.1 hu
        rw [e, Cycle.length_coe] at this
        omega)
      simp [this]
  rw [hL, cyclicClass_tupleDer_word, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_apply]
  have hterm : ∀ a ∈ range z.length,
      (if z.length ≤ c.length + 1 then ∑ W : Fin d → Fin n,
          (rotationCount (List.ofFn W) : K) * j ↑(List.ofFn W) * G a (List.ofFn W) else 0) =
      ((match z.rotate a with
        | x :: A => Ass.cyclicClass ((Ass.gen x * cyclicGradient j x -
            cyclicGradient j x * Ass.gen x) * (A.map Ass.gen).prod)
        | [] => (0 : CyclicSeries K (Fin n))) c) := by
    intro a ha
    rcases hz : z.rotate a with _ | ⟨x, A⟩
    · simp [G, hz]
    have hA : A.length + 1 = z.length := by
      rw [← List.length_rotate z a, hz, List.length_cons]
    dsimp only
    have e1 : cyclicGradient j x * Ass.gen x * (A.map Ass.gen).prod =
        (([] : List (Fin n)).map Ass.gen).prod * cyclicGradient j x *
          ((x :: A).map Ass.gen).prod := by simp [mul_assoc]
    have e2 : Ass.gen x * cyclicGradient j x * (A.map Ass.gen).prod =
        (([x] : List (Fin n)).map Ass.gen).prod * cyclicGradient j x *
          (A.map Ass.gen).prod := by simp
    rw [sub_mul, map_sub, Pi.sub_apply, e1, e2]
    by_cases h' : z.length ≤ c.length
    swap
    · rw [Ass.cyclicClass_prod_mul_prod_eq_zero _ _ _ _ (by simp; omega),
        Ass.cyclicClass_prod_mul_prod_eq_zero _ _ _ _ (by simp; omega), sub_zero]
      split_ifs with h
      swap
      · rfl
      refine sum_eq_zero fun W _ => ?_
      have hd0 : d = 1 ∨ d = 0 := by omega
      have : G a (List.ofFn W) = 0 := by
        rcases hW : List.ofFn W with _ | ⟨y, B⟩
        · simp [G, hz]
        · have hB : B = [] := by
            have := congrArg List.length hW
            simp only [List.length_ofFn, List.length_cons] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hB
          have hc : (↑(A ++ [x]) : Cycle (Fin n)) = ↑(x :: A) := by
            rw [← coe_rotate (x :: A) 1, List.rotate_cons_succ, List.rotate_zero]
          simp [G, hz, hc]
      rw [this, mul_zero]
    obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨c.length - z.length, by omega⟩
    rw [if_pos (by omega), Ass.cyclicClass_prod_mul_prod _ _ _ _ (e := e) (by simp; omega),
      Ass.cyclicClass_prod_mul_prod _ _ _ _ (e := e) (by simp; omega), ← sum_sub_distrib]
    rw [← Equiv.sum_comp ((finCongr he).symm.arrowCongr (Equiv.refl (Fin n))),
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (e + 1) => Fin n), Fintype.sum_prod_type,
      sum_eq_single x]
    · refine sum_congr rfl fun B _ => ?_
      have hofn : List.ofFn (((finCongr he).symm.arrowCongr (Equiv.refl (Fin n)))
          (Fin.consEquiv (fun _ : Fin (e + 1) => Fin n) (x, B))) = x :: List.ofFn B := by
        rw [← List.ofFn_cons]
        exact (List.ofFn_congr he _)
      have e1 : (↑(x :: (A ++ List.ofFn B)) : Cycle (Fin n)) = ↑(List.ofFn B ++ x :: A) := by
        rw [← List.cons_append, ← List.rotate_append_length_eq (x :: A), coe_rotate]
      have e2 : (↑(A ++ x :: List.ofFn B) : Cycle (Fin n)) = ↑(x :: List.ofFn B ++ A) := by
        rw [← List.rotate_append_length_eq A, coe_rotate]
      rw [hofn]
      simp only [G, hz, if_true, e1, e2, coeff_cyclicGradient, List.cons_append, List.nil_append]
      split_ifs <;> ring
    · intro y _ hy
      refine sum_eq_zero fun B _ => ?_
      have hofn : List.ofFn (((finCongr he).symm.arrowCongr (Equiv.refl (Fin n)))
          (Fin.consEquiv (fun _ : Fin (e + 1) => Fin n) (y, B))) = y :: List.ofFn B := by
        rw [← List.ofFn_cons]
        exact (List.ofFn_congr he _)
      rw [hofn]
      simp [G, hz, Ne.symm hy]
    · simp
  split_ifs with h
  · refine sum_congr rfl fun a ha => ?_
    have := hterm a ha
    rwa [if_pos h] at this
  · symm
    refine sum_eq_zero fun a ha => ?_
    have := hterm a ha
    rw [if_neg h] at this
    exact this.symm

end GoldmanTuraev

end
