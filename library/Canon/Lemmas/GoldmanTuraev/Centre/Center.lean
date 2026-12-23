/-
The centre of the necklace bracket.
-/
import Canon.Lemmas.GoldmanTuraev.Centre.Inner
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# The centre of the necklace bracket

A series of cyclic words has zero bracket with every series exactly when it is a combination
`|∑ i, hᵢ(xᵢ) - h₀(x₁ + ⋯ + xₙ)|` of power series in the letters and in their sum.

## Main results

* `GoldmanTuraev.exists_eq_of_forall_necklaceBracket_eq_zero`: a central series has this form.
* `GoldmanTuraev.necklaceBracket_sum_evalSeries_eq_zero`: these series are central.
-/

open Finset

noncomputable section

namespace KV

variable {K : Type*} [Field K] {X : Type*} [DecidableEq X]

/-- A coefficient of the value of a power series at a letter. -/
theorem Ass.coeff_evalSeries_gen (h : PowerSeries K) (x : X) (w : List X) :
    Ass.coeff w (Ass.evalSeries h (Ass.gen x : Ass K X)) =
      if w = List.replicate w.length x then PowerSeries.coeff w.length h else 0 := by
  rw [Ass.coeff_evalSeries, sum_eq_single w.length]
  · rw [Ass.coeff_gen_pow, mul_ite, mul_one, mul_zero]
  · intro k _ hk
    rw [Ass.coeff_gen_pow, if_neg, mul_zero]
    intro e
    exact hk (by rw [e, List.length_replicate])
  · intro h'
    exact absurd (mem_range.2 (Nat.lt_succ_self _)) h'

/-- A word of one letter is fixed by all its rotations. -/
theorem rotationCount_replicate (L : ℕ) (x : X) : rotationCount (List.replicate L x) = L := by
  simp [rotationCount, List.rotate_replicate]

variable [Fintype X]

/-- The coefficients of a power of the sum of the letters. -/
theorem Ass.coeff_sum_gen_pow (k : ℕ) (w : List X) :
    Ass.coeff w ((∑ x, Ass.gen x : Ass K X) ^ k) = if w.length = k then 1 else 0 := by
  induction k generalizing w with
  | zero => rw [pow_zero, Ass.coeff_one]; simp only [List.length_eq_zero_iff]
  | succ k ih =>
    rw [pow_succ', sum_mul, map_sum]
    simp only [Ass.coeff_gen_mul, ih]
    rcases w with _ | ⟨a, w⟩
    · simp
    · simp only [List.head?_cons, Option.some.injEq, sum_ite_eq, mem_univ, if_true, List.tail_cons,
        List.length_cons, Nat.add_right_cancel_iff]
      rfl

/-- A coefficient of the value of a power series at the sum of the letters. -/
theorem Ass.coeff_evalSeries_sum_gen (h : PowerSeries K) (w : List X) :
    Ass.coeff w (Ass.evalSeries h (∑ x, Ass.gen x : Ass K X)) =
      PowerSeries.coeff w.length h := by
  rw [Ass.coeff_evalSeries, sum_eq_single w.length]
  · rw [Ass.coeff_sum_gen_pow, if_pos rfl, mul_one]
  · intro k _ hk
    rw [Ass.coeff_sum_gen_pow, if_neg hk.symm, mul_zero]
  · intro h'
    exact absurd (mem_range.2 (Nat.lt_succ_self _)) h'

/-- A series that commutes with the sum of the letters has equal coefficients on the words of
one length. -/
theorem Ass.coeff_eq_of_commute_sum_gen {a : Ass K X} (h : Commute (∑ x, Ass.gen x) a)
    {v w : List X} (hl : v.length = w.length) : Ass.coeff v a = Ass.coeff w a := by
  have key : ∀ (u : List X) (y z : X),
      Ass.coeff (y :: u) a = Ass.coeff (u ++ [z]) a := by
    intro u y z
    have e := congrArg (Ass.coeff (y :: (u ++ [z]))) h.eq
    rw [sum_mul, mul_sum, map_sum, map_sum] at e
    simp only [Ass.coeff_gen_mul, Ass.coeff_mul_gen] at e
    simp only [← List.cons_append, List.getLast?_concat, List.dropLast_concat] at e
    simp only [List.cons_append, List.head?_cons, List.tail_cons, Option.some.injEq,
      sum_ite_eq, mem_univ, if_true] at e
    exact e.symm
  induction v generalizing w with
  | nil => rw [List.length_eq_zero_iff.1 hl.symm]
  | cons y v ih =>
    -- move the first letters to the back
    suffices ∀ (r : List X) (v' w' : List X), v'.length = w'.length →
        Ass.coeff (v' ++ r) a = Ass.coeff (w' ++ r) a by
      simpa using this [] (y :: v) w hl
    intro r v'
    induction v' generalizing r with
    | nil => intro w' hl'; rw [List.length_eq_zero_iff.1 hl'.symm]
    | cons y' v' ih' =>
      intro w' hl'
      obtain ⟨z', w', rfl⟩ := List.exists_cons_of_length_pos (l := w')
        (by rw [← hl']; simp)
      rw [List.cons_append, List.cons_append, key _ y' y', key _ z' y', List.append_assoc,
        List.append_assoc]
      exact ih' _ _ (by simpa using hl')

end KV

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- The bracket is the sum of the brackets with the cyclic words of its first argument. -/
theorem necklaceBracket_eq_sum (a j : CyclicSeries K (Fin n)) (c : Cycle (Fin n)) :
    necklaceBracket a j c = ∑ p ∈ range (c.length + 2), ∑ u ∈ cyclicWords n p,
      a u * necklaceBracket (Pi.single u 1) j c := by
  conv_lhs => rw [necklaceBracket, extendBracket]
  refine sum_congr rfl fun p hp => sum_congr rfl fun u hu => ?_
  symm
  rw [necklaceBracket, extendBracket, sum_eq_single p, sum_eq_single u]
  · simp [mul_sum, mul_assoc]
  · intro u' _ hu'
    simp [hu']
  · intro h
    exact absurd hu h
  · intro p' _ hp'
    refine sum_eq_zero fun u' hu' => ?_
    have : u' ≠ u := fun e => hp' (by rw [← mem_cyclicWords.1 hu', e, mem_cyclicWords.1 hu])
    simp [this]
  · intro h
    exact absurd hp h

/-- The tangential derivation of a tuple that differs from one series by series commuting with
the letters is inner, so it kills every cyclic class. -/
theorem cyclicClass_tupleDer_eq_zero_of_commute {u : Fin n → Ass K (Fin n)} {w : Ass K (Fin n)}
    (h : ∀ i, Commute (Ass.gen i) (u i - w)) (f : Ass K (Fin n)) :
    Ass.cyclicClass (tupleDer u f) = 0 := by
  have e : LinearMap.mulRight K w - LinearMap.mulLeft K w = tupleDer u := by
    refine tupleDer_unique u _ (fun f g => ?_) fun k => ?_
    · simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        mul_sub, sub_mul, mul_assoc]
      abel
    · have hk := (h k).eq
      rw [mul_sub, sub_mul] at hk
      simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
      linear_combination (norm := abel) -hk
  rw [← e, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_sub,
    Ass.cyclicClass_mul_comm, sub_self]

/-- A coefficient of the class `|∑ i, hᵢ(xᵢ) - h₀(x₁ + ⋯ + xₙ)|`, times the symmetry of the
word. -/
theorem rotationCount_mul_cyclicClass_sum_evalSeries (h : Fin n → PowerSeries K)
    (h₀ : PowerSeries K) (v : List (Fin n)) :
    (rotationCount v : K) * Ass.cyclicClass
        ((∑ i, Ass.evalSeries (h i) (Ass.gen i)) - Ass.evalSeries h₀ (∑ i, Ass.gen i)) ↑v =
      v.length * ((∑ i, if v = List.replicate v.length i
        then PowerSeries.coeff v.length (h i) else 0) - PowerSeries.coeff v.length h₀) := by
  rw [Ass.rotationCount_mul_cyclicClass, sum_eq_card_nsmul (b := (∑ i,
    if v = List.replicate v.length i then PowerSeries.coeff v.length (h i) else 0) -
      PowerSeries.coeff v.length h₀), card_range, nsmul_eq_mul]
  intro k _
  rw [map_sub, map_sum, Ass.coeff_evalSeries_sum_gen, List.length_rotate]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Ass.coeff_evalSeries_gen, List.length_rotate]
  congr 1
  simp only [List.eq_replicate_iff, List.length_rotate, List.mem_rotate]

/-- **Series in the letters and in their sum are central** for the necklace bracket. -/
theorem necklaceBracket_sum_evalSeries_eq_zero (h : Fin n → PowerSeries K) (h₀ : PowerSeries K)
    (a : CyclicSeries K (Fin n)) :
    necklaceBracket a (Ass.cyclicClass
      ((∑ i, Ass.evalSeries (h i) (Ass.gen i)) - Ass.evalSeries h₀ (∑ i, Ass.gen i))) = 0 := by
  ext c
  rw [necklaceBracket_eq_sum, Pi.zero_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun u _ => ?_
  obtain ⟨w, hw⟩ := Ass.exists_coeff_eq fun B : List (Fin n) =>
    -(((B.length + 1 : ℕ) : K) * PowerSeries.coeff (B.length + 1) h₀)
  rw [← coe_cycleWord u, necklaceBracket_single_left, cyclicClass_tupleDer_eq_zero_of_commute
    (w := w)]
  · simp
  refine fun i => Ass.commute_gen_of_coeff_eq_zero fun B hB => ?_
  rw [map_sub, coeff_cyclicGradient, rotationCount_mul_cyclicClass_sum_evalSeries, hw,
    List.length_cons, sum_eq_zero fun k _ => ?_]
  · ring
  · rw [if_neg]
    intro e
    simp only [List.replicate_succ, List.cons.injEq] at e
    exact hB (by rw [e.1]; exact e.2)

/-- **The centre of the necklace bracket**: a series of cyclic words that has zero bracket with
every series is `|∑ i, hᵢ(xᵢ) - h₀(x₁ + ⋯ + xₙ)|` for power series `hᵢ`, `h₀`. -/
theorem exists_eq_of_forall_necklaceBracket_eq_zero [CharZero K] (j : CyclicSeries K (Fin n))
    (hj : ∀ a, necklaceBracket a j = 0) :
    ∃ (h : Fin n → PowerSeries K) (h₀ : PowerSeries K), j = Ass.cyclicClass
      ((∑ i, Ass.evalSeries (h i) (Ass.gen i)) - Ass.evalSeries h₀ (∑ i, Ass.gen i)) := by
  obtain ⟨w, hw⟩ := exists_eq_add_commute_of_cyclicClass_tupleDer_eq_zero (cyclicGradient j)
    fun i k p q _ => by
      have e := necklaceBracket_single_left (List.replicate p i ++ List.replicate q k) j
      rw [hj] at e
      exact e.symm
  have hS : Commute (∑ i, Ass.gen i) w := by
    rw [Commute, SemiconjBy, ← sub_eq_zero]
    have e := sum_commutator_cyclicGradient j
    rw [sum_mul, mul_sum, ← sum_sub_distrib, ← e]
    refine sum_congr rfl fun i _ => ?_
    have hi := (hw i).eq
    rw [mul_sub, sub_mul] at hi
    linear_combination (norm := abel) -hi
  let c₀ : ℕ → K := fun L => match L with
    | 0 => -j ↑([] : List (Fin n))
    | 1 => 0
    | L + 2 => if hn : n = 0 then 0 else
        -Ass.coeff (List.replicate (L + 1) (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)) w / (L + 2 : ℕ)
  let c : Fin n → ℕ → K := fun i L => match L with
    | 0 => 0
    | L + 1 => j ↑(List.replicate (L + 1) i) + c₀ (L + 1)
  refine ⟨fun i => PowerSeries.mk (c i), PowerSeries.mk c₀, funext fun z => ?_⟩
  induction z using Quotient.inductionOn with | h v => ?_
  change j (↑v : Cycle (Fin n)) = Ass.cyclicClass _ (↑v : Cycle (Fin n))
  rcases eq_or_ne v [] with rfl | hv
  · rw [Ass.cyclicClass_apply, sum_eq_single ([] : List (Fin n))]
    · simp [map_sum, Ass.coeff_evalSeries_gen, Ass.coeff_evalSeries_sum_gen, c, c₀]
    · intro b hb hne
      exact absurd (List.length_eq_zero_iff.1 (by
        rw [← Cycle.length_coe b, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hb)]
        simp)) hne
    · intro h
      exact absurd (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl)) h
  have hr : (rotationCount v : K) ≠ 0 := Nat.cast_ne_zero.2 (rotationCount_pos hv).ne'
  refine mul_left_cancel₀ hr ?_
  rw [rotationCount_mul_cyclicClass_sum_evalSeries]
  simp only [PowerSeries.coeff_mk]
  obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.2 hv).ne'
  by_cases hp : ∃ i, v = List.replicate v.length i
  · obtain ⟨i, hi⟩ := hp
    rw [hi, List.length_replicate, rotationCount_replicate, sum_eq_single i, if_pos rfl]
    · simp only [hL, c]
      ring
    · intro k _ hk
      rw [if_neg]
      rw [hL, List.replicate_succ, List.replicate_succ]
      exact fun e => hk (List.cons.inj e).1.symm
    · simp
  · push Not at hp
    rw [sum_eq_zero fun i _ => if_neg (hp i)]
    obtain ⟨x, B, rfl⟩ := List.exists_cons_of_ne_nil hv
    -- a rotation of the word is a letter followed by a word in another letter
    have hB : B ≠ List.replicate B.length x := fun e => hp x (by
      rw [List.length_cons, List.replicate_succ, ← e])
    have e : Ass.coeff B (cyclicGradient j x) = Ass.coeff B w := by
      by_contra hne
      refine hne (sub_eq_zero.1 ?_)
      rw [← map_sub]
      refine Ass.coeff_eq_zero_of_gen_mul_eq (hw x).eq ?_
      by_contra hall
      push Not at hall
      exact hB (List.eq_replicate_iff.2 ⟨rfl, hall⟩)
    rw [coeff_cyclicGradient] at e
    rw [e]
    simp only [List.length_cons] at hL
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := by
      rcases L with _ | L'
      · exact absurd (List.length_eq_zero_iff.1 (Nat.succ_injective hL)) fun h0 => hB (by simp [h0])
      · exact ⟨L', rfl⟩
    have hn : n ≠ 0 := fun h0 => by subst h0; exact x.elim0
    simp only [c₀, List.length_cons, Nat.succ_injective hL, dif_neg hn]
    rw [Ass.coeff_eq_of_commute_sum_gen hS (w := List.replicate (L' + 1)
      (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)) (by simpa using Nat.succ_injective hL)]
    have : ((L' + 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    ring

end GoldmanTuraev

end
