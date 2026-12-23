/-
Tangential derivations that kill cyclic words are inner.
-/
import Canon.Lemmas.GoldmanTuraev.Centre.Gradient

/-!
# Tangential derivations that kill every cyclic class

If the class of `u(x^p y^q)` vanishes for all letters and exponents then the components `uᵢ` of
the tuple differ from one series by series in their own letters: on these words the hypothesis
reads `|d (y^q x^p)| = |d (x^p y^q)|` for a difference `d` of two components, and for exponents
above the length of a word `v` only `v` itself contributes to the two sides.

## Main results

* `KV.exists_eq_add_commute_of_cyclicClass_tupleDer_eq_zero`.
-/

open Finset

noncomputable section

namespace KV

section Words

variable {X : Type*} {x y : X} {v : List X} {p q k : ℕ}

/-- The word `v y^q x^p` at an index. -/
theorem getElem_append_two_runs (hk : k < v.length + q + p) :
    (v ++ (List.replicate q y ++ List.replicate p x))[k]'(by simp; omega) =
      if h : k < v.length then v[k] else if k < v.length + q then y else x := by
  rw [List.getElem_append]
  split_ifs with h h2
  · rfl
  · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- The only rotation of `v y^q x^p` ending in `y^q x^p` is the word itself. -/
theorem eq_zero_of_drop_rotate (hxy : x ≠ y) (hp : 0 < p) (hq : v.length < q)
    (hk : k < v.length + q + p)
    (h : ((v ++ (List.replicate q y ++ List.replicate p x)).rotate k).drop v.length =
      List.replicate q y ++ List.replicate p x) : k = 0 := by
  set W := v ++ (List.replicate q y ++ List.replicate p x) with hW
  have hL : W.length = v.length + q + p := by simp [hW]; omega
  have key : ∀ (j : ℕ) (hj : j < q + p),
      W[(v.length + j + k) % W.length]'(Nat.mod_lt _ (by omega)) = if j < q then y else x := by
    intro j hj
    have h1 : ((W.rotate k).drop v.length)[j]'(by simp [hL]; omega) =
        (List.replicate q y ++ List.replicate p x)[j]'(by simp; omega) := by simp [h]
    rw [List.getElem_drop, List.getElem_rotate] at h1
    rw [h1, List.getElem_append]
    simp
  have val : ∀ (j : ℕ) (hj : j < W.length), v.length ≤ j →
      W[j] = if j < v.length + q then y else x := fun j hj hv => by
    rw [getElem_append_two_runs (by omega), dif_neg (by omega)]
  by_contra hk0
  rcases lt_or_ge k (q + 1) with h1 | h1
  · have e := key (q - k) (by omega)
    rw [if_pos (by omega)] at e
    simp only [show v.length + (q - k) + k = v.length + q by omega,
      Nat.mod_eq_of_lt (show v.length + q < W.length by omega)] at e
    rw [val _ (by omega) (by omega), if_neg (by omega)] at e
    exact hxy e
  rcases lt_or_ge (v.length + k) W.length with h2 | h2
  · have e := key 0 (by omega)
    rw [if_pos (by omega)] at e
    simp only [Nat.add_zero, Nat.mod_eq_of_lt h2] at e
    rw [val _ h2 (by omega), if_neg (by omega)] at e
    exact hxy e
  · have e := key q (by omega)
    rw [if_neg (lt_irrefl q)] at e
    have hmod : (v.length + q + k) % W.length = v.length + q + k - W.length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hmod] at e
    rw [val _ (by omega) (by omega), if_pos (by omega)] at e
    exact hxy e.symm

/-- A rotation of `v y^q x^p` ending in `x^p y^q` shows that `v` is a run of `x` followed by one
of `y`. -/
theorem exists_eq_replicate_of_drop_rotate (hxy : x ≠ y) (hp : v.length < p) (hq : v.length < q)
    (hk : k < v.length + q + p)
    (h : ((v ++ (List.replicate q y ++ List.replicate p x)).rotate k).drop v.length =
      List.replicate p x ++ List.replicate q y) :
    ∃ t ≤ v.length, v = List.replicate t x ++ List.replicate (v.length - t) y := by
  set W := v ++ (List.replicate q y ++ List.replicate p x) with hW
  have hL : W.length = v.length + q + p := by simp [hW]; omega
  set s := (v.length + k) % W.length with hs
  have hsL : s < W.length := Nat.mod_lt _ (by omega)
  have key : ∀ (j : ℕ) (hj : j < q + p),
      W[(s + j) % W.length]'(Nat.mod_lt _ (by omega)) = if j < p then x else y := by
    intro j hj
    have h1 : ((W.rotate k).drop v.length)[j]'(by simp [hL]; omega) =
        (List.replicate p x ++ List.replicate q y)[j]'(by simp; omega) := by simp [h]
    rw [List.getElem_drop, List.getElem_rotate] at h1
    simp only [hs, Nat.mod_add_mod, show v.length + k + j = v.length + j + k by omega]
    rw [h1, List.getElem_append]
    simp
  have val : ∀ (j : ℕ) (hj : j < W.length), v.length ≤ j →
      W[j] = if j < v.length + q then y else x := fun j hj hv => by
    rw [getElem_append_two_runs (by omega), dif_neg (by omega)]
  rcases lt_or_ge s v.length with h1 | h1
  · have e := key (v.length - s) (by omega)
    rw [if_pos (by omega)] at e
    simp only [show s + (v.length - s) = v.length by omega,
      Nat.mod_eq_of_lt (show v.length < W.length by omega)] at e
    rw [val _ (by omega) le_rfl, if_pos (by omega)] at e
    exact absurd e hxy.symm
  rcases lt_or_ge s (v.length + q) with h2 | h2
  · have e := key 0 (by omega)
    rw [if_pos (by omega)] at e
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hsL] at e
    rw [val _ hsL h1, if_pos h2] at e
    exact absurd e hxy.symm
  -- the run of `x` wraps round to the first `t` letters of `v`
  have ht1 : W.length ≤ s + p := by omega
  have ht2 : s + p - W.length ≤ v.length := by
    by_contra hc
    have e := key (W.length + v.length - s) (by omega)
    rw [if_pos (by omega)] at e
    have hmod : (s + (W.length + v.length - s)) % W.length = v.length := by
      rw [show s + (W.length + v.length - s) = v.length + W.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hmod] at e
    rw [val _ (by omega) le_rfl, if_pos (by omega)] at e
    exact hxy e.symm
  refine ⟨_, ht2, List.ext_getElem (by simp; omega) fun i hi _ => ?_⟩
  have e := key (W.length - s + i) (by omega)
  have hmod : (s + (W.length - s + i)) % W.length = i := by
    rw [show s + (W.length - s + i) = i + W.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp only [hmod] at e
  rw [getElem_append_two_runs (by omega), dif_pos hi] at e
  rw [e, List.getElem_append]
  simp only [List.length_replicate, List.getElem_replicate]
  split_ifs <;> first | rfl | omega

end Words

variable {K : Type*} [Field K] {X : Type*} [DecidableEq X]

/-- The coefficient of the class of `d (y^q x^p)` at `v y^q x^p`. -/
theorem Ass.cyclicClass_mul_runs_self {x y : X} (hxy : x ≠ y) (d : Ass K X) (v : List X) {p q : ℕ}
    (hp : 0 < p) (hq : v.length < q) :
    Ass.cyclicClass (d * ((List.replicate q y ++ List.replicate p x).map Ass.gen).prod)
      ↑(v ++ (List.replicate q y ++ List.replicate p x)) = Ass.coeff v d := by
  rw [Ass.cyclicClass_apply, sum_eq_single (v ++ (List.replicate q y ++ List.replicate p x))]
  · rw [Ass.coeff_mul_prod_gen,
      show (v ++ (List.replicate q y ++ List.replicate p x)).length -
        (List.replicate q y ++ List.replicate p x).length = v.length by simp,
      List.take_left' rfl, List.drop_left' rfl, if_pos ⟨by simp, rfl⟩]
  · intro w hw hne
    obtain ⟨k, rfl⟩ := (Cycle.coe_eq_coe.1
      (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw))).symm
    rw [Ass.coeff_mul_prod_gen, if_neg]
    rintro ⟨-, h⟩
    rw [List.length_rotate, show (v ++ (List.replicate q y ++ List.replicate p x)).length -
      (List.replicate q y ++ List.replicate p x).length = v.length by simp] at h
    rw [← List.rotate_mod] at h hne
    refine hne ?_
    have hlt : k % (v ++ (List.replicate q y ++ List.replicate p x)).length < v.length + q + p :=
      lt_of_lt_of_eq (Nat.mod_lt _ (by simp; omega)) (by simp; omega)
    rw [eq_zero_of_drop_rotate hxy hp hq hlt h, List.rotate_zero]
  · intro h
    exact absurd (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl)) h

/-- The class of `d (x^p y^q)` has no term at `v y^q x^p` when `v` is not `x^t y^r`. -/
theorem Ass.cyclicClass_mul_runs_swap {x y : X} (hxy : x ≠ y) (d : Ass K X) (v : List X) {p q : ℕ}
    (hp : v.length < p) (hq : v.length < q)
    (hv : ∀ t ≤ v.length, v ≠ List.replicate t x ++ List.replicate (v.length - t) y) :
    Ass.cyclicClass (d * ((List.replicate p x ++ List.replicate q y).map Ass.gen).prod)
      ↑(v ++ (List.replicate q y ++ List.replicate p x)) = 0 := by
  rw [Ass.cyclicClass_apply]
  refine sum_eq_zero fun w hw => ?_
  obtain ⟨k, rfl⟩ := (Cycle.coe_eq_coe.1
    (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw))).symm
  rw [Ass.coeff_mul_prod_gen, if_neg]
  rintro ⟨-, h⟩
  rw [List.length_rotate, show (v ++ (List.replicate q y ++ List.replicate p x)).length -
    (List.replicate p x ++ List.replicate q y).length = v.length by simp; omega,
    ← List.rotate_mod] at h
  have hlt : k % (v ++ (List.replicate q y ++ List.replicate p x)).length < v.length + q + p :=
    lt_of_lt_of_eq (Nat.mod_lt _ (by simp; omega)) (by simp; omega)
  obtain ⟨t, ht, he⟩ := exists_eq_replicate_of_drop_rotate hxy hp hq hlt h
  exact hv t ht he

/-- If `|d (y^q x^p)| = |d (x^p y^q)|` for all exponents then every word in `d` is a power of
`x` or a power of `y`. -/
theorem Ass.coeff_eq_zero_of_forall_cyclicClass_runs {x y : X} (hxy : x ≠ y) {d : Ass K X}
    (h : ∀ p q : ℕ,
      Ass.cyclicClass (d * ((List.replicate q y ++ List.replicate p x).map Ass.gen).prod) =
        Ass.cyclicClass (d * ((List.replicate p x ++ List.replicate q y).map Ass.gen).prod))
    {v : List X} (hx : v ≠ List.replicate v.length x) (hy : v ≠ List.replicate v.length y) :
    Ass.coeff v d = 0 := by
  set m := v.length with hm
  by_cases hv : ∀ t ≤ m, v ≠ List.replicate t x ++ List.replicate (m - t) y
  · have e := congrFun (h (m + 1) (m + 1))
      ↑(v ++ (List.replicate (m + 1) y ++ List.replicate (m + 1) x))
    rwa [Ass.cyclicClass_mul_runs_self hxy d v (Nat.succ_pos _) (Nat.lt_succ_self _),
      Ass.cyclicClass_mul_runs_swap hxy d v (Nat.lt_succ_self _) (Nat.lt_succ_self _) hv] at e
  · push Not at hv
    obtain ⟨t, ht, hv⟩ := hv
    have ht0 : t ≠ 0 := fun h0 => hy (by rw [hv, h0]; simp)
    have htm : t ≠ m := fun h0 => hx (by rw [hv, h0]; simp)
    have hv' : ∀ s ≤ m, v ≠ List.replicate s y ++ List.replicate (m - s) x := by
      intro s hs hvs
      have h0 : v[0]'(by omega) = x := by
        simp only [hv, List.getElem_append, List.length_replicate, List.getElem_replicate]
        rw [dif_pos (by omega)]
      have hl : v[m - 1]'(by omega) = y := by
        simp only [hv, List.getElem_append, List.length_replicate, List.getElem_replicate]
        rw [dif_neg (by omega)]
      simp only [hvs, List.getElem_append, List.length_replicate, List.getElem_replicate]
        at h0 hl
      split_ifs at h0 hl <;> first | exact hxy h0.symm | exact hxy hl | omega
    have e := congrFun (h (m + 1) (m + 1))
      ↑(v ++ (List.replicate (m + 1) x ++ List.replicate (m + 1) y))
    rw [Ass.cyclicClass_mul_runs_self hxy.symm d v (Nat.succ_pos _) (Nat.lt_succ_self _),
      Ass.cyclicClass_mul_runs_swap hxy.symm d v (Nat.lt_succ_self _) (Nat.lt_succ_self _) hv']
      at e
    exact e.symm

variable {n : ℕ}

/-- The value of a tangential derivation on a power of a letter. -/
theorem tupleDer_gen_pow (u : Fin n → Ass K (Fin n)) (i : Fin n) (p : ℕ) :
    tupleDer u (Ass.gen i ^ p) = Ass.gen i ^ p * u i - u i * Ass.gen i ^ p := by
  induction p with
  | zero => simp [tupleDer_one]
  | succ p ih =>
    rw [pow_succ, tupleDer_mul, ih, tupleDer_gen]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

/-- A series all whose words are powers of `x` commutes with `x`. -/
theorem Ass.commute_gen_of_coeff_eq_zero {x : X} {f : Ass K X}
    (h : ∀ v : List X, v ≠ List.replicate v.length x → Ass.coeff v f = 0) :
    Commute (Ass.gen x) f := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_gen_mul, Ass.coeff_mul_gen]
  by_cases hw : w = List.replicate w.length x
  · rw [hw]
    generalize w.length = m
    rcases m with _ | m
    · simp
    · have e : (List.replicate (m + 1) x).dropLast = List.replicate m x := by
        rw [List.replicate_succ', List.dropLast_concat]
      rw [e, List.getLast?_replicate, List.replicate_succ]
      simp
  · have h1 : w.head? = some x → Ass.coeff w.tail f = 0 := fun hh => h _ fun ht => hw (by
      obtain ⟨l, rfl⟩ : ∃ l, w = x :: l := List.head?_eq_some_iff.1 hh
      rw [List.tail_cons] at ht
      rw [List.length_cons, List.replicate_succ, ← ht])
    have h2 : w.getLast? = some x → Ass.coeff w.dropLast f = 0 := fun hh => h _ fun ht => hw (by
      rcases List.eq_nil_or_concat w with rfl | ⟨l, z, rfl⟩
      · simp at hh
      · simp only [List.concat_eq_append, List.dropLast_concat] at ht ⊢
        simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
          Option.some_or, Option.some.injEq] at hh
        rw [hh, List.length_append, List.length_singleton, List.replicate_succ', ← ht])
    split_ifs with a b b
    · rw [h1 a, h2 b]
    · exact h1 a
    · exact (h2 b).symm
    · rfl

/-- **A tangential derivation that kills every cyclic class is inner**: the components of the
tuple differ from one series by series in their letters.  The hypothesis is only needed on the
classes of the words `x^p y^q`. -/
theorem exists_eq_add_commute_of_cyclicClass_tupleDer_eq_zero (u : Fin n → Ass K (Fin n))
    (h : ∀ (i k : Fin n) (p q : ℕ), i ≠ k →
      Ass.cyclicClass (tupleDer u
        ((List.replicate p i ++ List.replicate q k).map Ass.gen).prod) = 0) :
    ∃ w : Ass K (Fin n), ∀ i, Commute (Ass.gen i) (u i - w) := by
  classical
  have key : ∀ (i k : Fin n), i ≠ k → ∀ v : List (Fin n), v ≠ List.replicate v.length i →
      v ≠ List.replicate v.length k → Ass.coeff v (u i) = Ass.coeff v (u k) := by
    intro i k hik v hi hk
    rw [← sub_eq_zero, ← map_sub]
    refine Ass.coeff_eq_zero_of_forall_cyclicClass_runs hik (fun p q => ?_) hi hk
    have e := h i k p q hik
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
      tupleDer_mul, tupleDer_gen_pow, mul_sub, sub_mul, map_add, map_sub] at e ⊢
    set P := (Ass.gen i : Ass K (Fin n)) ^ p
    set Q := (Ass.gen k : Ass K (Fin n)) ^ q
    have c1 : Ass.cyclicClass (P * (Q * u k)) = Ass.cyclicClass (u k * (P * Q)) := by
      rw [← mul_assoc, Ass.cyclicClass_mul_comm]
    have c2 : Ass.cyclicClass (P * (u k * Q)) = Ass.cyclicClass (u k * (Q * P)) := by
      rw [Ass.cyclicClass_mul_comm, mul_assoc]
    have c3 : Ass.cyclicClass (P * u i * Q) = Ass.cyclicClass (u i * (Q * P)) := by
      rw [mul_assoc, Ass.cyclicClass_mul_comm, mul_assoc]
    rw [c1, c2, c3, mul_assoc] at e
    rw [← sub_eq_zero, ← e]
    abel
  rcases subsingleton_or_nontrivial (Fin n) with hsub | hnt
  · rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => isEmptyElim i⟩
    · exact ⟨u i₀, fun i => by rw [Subsingleton.elim i i₀, sub_self]; exact Commute.zero_right _⟩
  obtain ⟨w, hw⟩ := Ass.exists_coeff_eq fun v : List (Fin n) =>
    Ass.coeff v (u (if hv : v = [] then (exists_pair_ne (Fin n)).choose
      else (exists_ne (v.head hv)).choose))
  refine ⟨w, fun i => Ass.commute_gen_of_coeff_eq_zero fun v hv => ?_⟩
  have hv0 : v ≠ [] := fun h0 => hv (by simp [h0])
  rw [map_sub, hw, dif_neg hv0, sub_eq_zero]
  set k := (exists_ne (v.head hv0)).choose
  have hk : k ≠ v.head hv0 := (exists_ne (v.head hv0)).choose_spec
  rcases eq_or_ne i k with e | hne
  · rw [e]
  · refine key i k hne v hv fun hvk => hk ?_
    rw [List.eq_replicate_iff.1 hvk |>.2 _ (List.head_mem hv0)]

end KV

end
