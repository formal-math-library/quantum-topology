import Canon.Lemmas.Links2.Proofs.Montesinos.DrawnCode

/-!
# Tangle words that draw one code

A word of slices from no ends to four ends draws a code with four ends
(`Canon.UnorientedWord.DrawsTangle`).  Words that draw the same code draw the same picture, so they
are the same tangle for the proofs (`Canon.UnorientedWord.Same`).

The colours that a word allows at its ends and at the corners of its crossings are those that solve
a list of equations between these places.  So they are known for all sets of colours when they are
known for two colours.

## Main results

* `Published2.Links.TangleWord.exists_count_threads`: the threadings of a word solve equations.
* `Published2.Links.TangleWord.same_of_drawsTangle`: words that draw one code are the same tangle.
-/

open Canon Canon.UnorientedWord UnorientedVirtualTangleDiagram

namespace Published2.Links.TangleWord

/-- The places of a word that carry colours: its ends at the bottom, the corners of its crossings
and its ends at the top. -/
abbrev WordPlace : Type := ℕ ⊕ (ℕ × Fin 4) ⊕ ℕ

section Colour

variable {K : Type*}

/-- The colour of a place of a word, `d` beyond the ends of the lists. -/
def colour (d : K) (S : List K) (C : List (Fin 4 → K)) (M : List K) : WordPlace → K :=
  Sum.elim (S.getD · d) (Sum.elim (fun x => C.getD x.1 (fun _ => d) x.2) (M.getD · d))

theorem colour_map {K' : Type*} (χ : K → K') (d : K) (S : List K) (C : List (Fin 4 → K))
    (M : List K) (x : WordPlace) :
    colour (χ d) (S.map χ) (C.map (χ ∘ ·)) (M.map χ) x = χ (colour d S C M x) := by
  rcases x with i | ⟨i, q⟩ | i
  · simp [colour, List.getD_eq_getElem?_getD]
  · simp only [colour, List.getD_eq_getElem?_getD, List.getElem?_map, Sum.elim_inr, Sum.elim_inl]
    cases C[i]? <;> rfl
  · simp [colour, List.getD_eq_getElem?_getD]

end Colour

/-- The places at the two sides of each equation have equal colours. -/
def Solves {P K : Type*} (v : P → K) (E : List (P × P)) : Prop := ∀ e ∈ E, v e.1 = v e.2

/-- One unknown colour can be eliminated from equations between places. -/
theorem exists_eliminate {P : Type*} (E : List (Option P × Option P)) :
    ∃ (g : ℕ) (E' : List (P × P)), ∀ (K : Type) [Fintype K] (v : P → K) [Decidable (Solves v E')]
      [∀ a, Decidable (Solves (fun o : Option P => o.elim a v) E)],
      (∑ a : K, if Solves (fun o : Option P => o.elim a v) E then 1 else 0) =
        if Solves v E' then Fintype.card K ^ g else 0 := by
  classical
  by_cases h : ∃ x, (none, some x) ∈ E ∨ (some x, none) ∈ E
  · obtain ⟨x, hx⟩ := h
    obtain ⟨E', hE'⟩ : ∃ E' : List (P × P), ∀ (K : Type) (v : P → K) (a : K),
        Solves (fun o : Option P => o.elim a v) E ↔ a = v x ∧ Solves v E' := by
      refine ⟨E.map fun e => (e.1.getD x, e.2.getD x), fun K v a => ?_⟩
      have hv : ∀ o : Option P, o.elim (v x) v = v (o.getD x) := by rintro (_ | y) <;> rfl
      constructor
      · intro H
        obtain rfl : a = v x := hx.elim (fun hx => H _ hx) fun hx => (H _ hx).symm
        refine ⟨rfl, List.forall_mem_map.2 fun e he => ?_⟩
        exact (hv _).symm.trans ((H e he).trans (hv _))
      · rintro ⟨rfl, H⟩ e he
        exact (hv _).trans ((H _ (List.mem_map.2 ⟨e, he, rfl⟩)).trans (hv _).symm)
    refine ⟨0, E', fun K _ v _ _ => ?_⟩
    simp only [hE', pow_zero]
    by_cases H : Solves v E' <;> simp [H]
  · push Not at h
    obtain ⟨E', hE'⟩ : ∃ E' : List (P × P), ∀ (K : Type) (v : P → K) (a : K),
        Solves (fun o : Option P => o.elim a v) E ↔ Solves v E' := by
      refine ⟨E.filterMap fun e => e.1.bind fun x => e.2.map fun y => (x, y), fun K v a => ?_⟩
      constructor
      · intro H e he
        obtain ⟨⟨_ | x, _ | y⟩, hxy, h'⟩ := List.mem_filterMap.1 he <;> simp at h'
        subst h'
        exact H _ hxy
      · rintro H ⟨_ | x, _ | y⟩ he
        · rfl
        · exact absurd he (h y).1
        · exact absurd he (h x).2
        · exact H (x, y) (List.mem_filterMap.2 ⟨_, he, rfl⟩)
    refine ⟨1, E', fun K _ v _ _ => ?_⟩
    simp only [hE']
    split_ifs <;> simp

/-- An equation between two places, and other equations after a change of places. -/
theorem solves_map {P P' K : Type*} (v : P → K) (σ : P' → P) (E : List (P' × P')) :
    Solves v (E.map fun e => (σ e.1, σ e.2)) ↔ Solves (v ∘ σ) E :=
  List.forall_mem_map

theorem solves_cons {P K : Type*} (v : P → K) (e : P × P) (E : List (P × P)) :
    Solves v (e :: E) ↔ v e.1 = v e.2 ∧ Solves v E :=
  List.forall_mem_cons

theorem exists_split {K : Type*} {S : List K} {l m r : ℕ} (h : S.length = l + (m + r)) :
    ∃ P B Q, S = P ++ (B ++ Q) ∧ P.length = l ∧ B.length = m :=
  ⟨S.take l, (S.drop l).take m, (S.drop l).drop m, by simp, by simp; omega, by simp; omega⟩

theorem getD_split {K : Type*} (d : K) (P B Q : List K) (j : ℕ) :
    (P ++ (B ++ Q)).getD j d = if j < P.length then P.getD j d else
      if j < P.length + B.length then B.getD (j - P.length) d else
        Q.getD (j - P.length - B.length) d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h₁ h₂
  · rw [List.getElem?_append_left h₁]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]

open UnorientedSlicedTangle in
/-- **The threadings of a word solve equations between its places**, each with the same
multiplicity, for all sets of colours. -/
theorem exists_count_threads : ∀ {w : List UnorientedSlice} {k n : ℕ}, IsPath k w n →
    ∃ (f : ℕ) (E : List (WordPlace × WordPlace)), ∀ (K : Type) [Fintype K] [DecidableEq K] (d : K)
      (S : List K) (C : List (Fin 4 → K)) (M : List K) [Decidable (Solves (colour d S C M) E)],
      S.length = k → C.length = (flags w).length → M.length = n →
        (threads w C S).count M = if Solves (colour d S C M) E then Fintype.card K ^ f else 0
  | [], k, n, h => by
    obtain rfl : k = n := h
    refine ⟨0, (List.range k).map fun j => (.inl j, .inr (.inr j)),
      fun K _ _ d S C M _ hS hC hM => ?_⟩
    obtain rfl : C = [] := by simpa [flags] using hC
    have key : Solves (colour d S [] M) ((List.range k).map fun j => (.inl j, .inr (.inr j))) ↔
        M = S := by
      refine List.forall_mem_map.trans ⟨fun H => ?_, fun H _ _ => by rw [H]; rfl⟩
      refine List.ext_getElem (hM.trans hS.symm) fun i h₁ h₂ => ?_
      have := H i (List.mem_range.2 (hS ▸ h₂))
      simpa [colour, List.getD_eq_getElem?_getD, h₁, h₂] using this.symm
    simp only [threads, Multiset.count_singleton, key, pow_zero]
  | ⟨l, .crossing o, r⟩ :: w, k, n, h => by
    obtain ⟨f, E, hE⟩ := exists_count_threads h.2
    let σ : WordPlace → WordPlace := Sum.elim
      (fun j => if j = l then .inr (.inl (0, 2)) else if j = l + 1 then .inr (.inl (0, 1)) else
        .inl j)
      (Sum.elim (fun x => .inr (.inl (x.1 + 1, x.2))) fun j => .inr (.inr j))
    classical
    refine ⟨f, (.inl l, .inr (.inl (0, 3))) :: (.inl (l + 1), .inr (.inl (0, 0))) ::
      E.map fun e => (σ e.1, σ e.2), fun K _ _ d S C M _ hS hC hM => ?_⟩
    obtain ⟨c, C, rfl⟩ := List.exists_cons_of_length_eq_add_one hC
    obtain ⟨P, B, Q, rfl, rfl, hB⟩ := exists_split (hS.trans h.1.symm)
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hB
    have hσ : colour d (P ++ ([c 2, c 1] ++ Q)) C M =
        colour d (P ++ ([a, b] ++ Q)) (c :: C) M ∘ σ := by
      funext x
      rcases x with j | x | j
      · simp only [σ, Function.comp_apply, Sum.elim_inl]
        split_ifs with h₁ h₂
        · simp [colour, h₁]
        · simp [colour, h₂]
        · simp only [colour, Sum.elim_inl, getD_split, List.length_cons, List.length_nil]
          by_cases h₃ : j < P.length
          · rw [if_pos h₃, if_pos h₃]
          · rw [if_neg h₃, if_neg h₃, if_neg (by omega), if_neg (by omega)]
      · rfl
      · rfl
    have hlen : (P ++ ([a, b] ++ Q)).length = P.length + (2 + r) := hS.trans h.1.symm
    have ht : ((P ++ ([a, b] ++ Q)).drop P.length).take 2 = [a, b] := by simp
    have hd : (P ++ ([a, b] ++ Q)).drop (P.length + 2) = Q := by simp [← List.drop_drop]
    have hp : (P ++ ([a, b] ++ Q)).take P.length = P := by simp
    have ha : colour d (P ++ ([a, b] ++ Q)) (c :: C) M (.inl P.length) = a := by
      simp [colour]
    have hb : colour d (P ++ ([a, b] ++ Q)) (c :: C) M (.inl (P.length + 1)) = b := by
      simp [colour]
    simp only [threads, hlen, ht, hd, hp, true_and, solves_cons, solves_map, ← hσ, ha, hb]
    have h3 : colour d (P ++ ([a, b] ++ Q)) (c :: C) M (.inr (.inl (0, 3))) = c 3 := rfl
    have h0 : colour d (P ++ ([a, b] ++ Q)) (c :: C) M (.inr (.inl (0, 0))) = c 0 := rfl
    rw [h3, h0]
    by_cases H : a = c 3 ∧ b = c 0
    · rw [if_pos (by rw [H.1, H.2]), hE K d _ C M ((congrArg List.length (by rfl)).trans
        ((by simp at hlen ⊢; omega) : _ = P.length + (2 + r))) (by simpa [flags] using hC) hM]
      simp [H]
    · rw [if_neg fun e => H (by simpa using e), if_neg fun e => H ⟨e.1, e.2.1⟩, Multiset.count_zero]
  | ⟨l, .cup, r⟩ :: w, k, n, h => by
    obtain ⟨f, E, hE⟩ := exists_count_threads h.2
    let τ : WordPlace → Option WordPlace := Sum.elim
      (fun j => if j < l then some (.inl j) else if j < l + 2 then none else some (.inl (j - 2)))
      fun x => some (.inr x)
    obtain ⟨g, E', hE'⟩ := exists_eliminate (E.map fun e => (τ e.1, τ e.2))
    classical
    refine ⟨f + g, E', fun K _ _ d S C M _ hS hC hM => ?_⟩
    obtain ⟨P, B, Q, rfl, rfl, hB⟩ := exists_split (hS.trans h.1.symm)
    obtain rfl := List.length_eq_zero_iff.1 hB
    have hlen : (P ++ ([] ++ Q)).length = P.length + (0 + r) := hS.trans h.1.symm
    have hd : (P ++ ([] ++ Q)).drop P.length = Q := by simp
    have hp : (P ++ ([] ++ Q)).take P.length = P := by simp
    have hτ : ∀ a, colour d (P ++ ([a, a] ++ Q)) C M =
        (fun o : Option WordPlace => o.elim a (colour d (P ++ ([] ++ Q)) C M)) ∘ τ := by
      intro a
      funext x
      rcases x with j | x
      · simp only [τ, Function.comp_apply, Sum.elim_inl]
        split_ifs with h₁ h₂ <;>
          simp only [colour, Sum.elim_inl, getD_split, List.length_cons, List.length_nil,
            Option.elim_some, Option.elim_none]
        · rw [if_pos h₁, if_pos h₁]
        · rw [if_neg h₁, if_pos h₂]
          obtain h | h : j - P.length = 0 ∨ j - P.length = 1 := by omega
          · rw [h]; rfl
          · rw [h]; rfl
        · rw [if_neg h₁, if_neg h₂, if_neg (by omega), if_neg (by omega)]
          exact congrArg (Q.getD · d) (by omega)
      · rfl
    simp only [threads, hlen, hd, hp, if_true, Multiset.count_bind]
    show ∑ a : K, _ = _
    have ha : ∀ a : K, (P ++ ([a, a] ++ Q)).length = P.length + (2 + r) := fun a => by
      simp at hlen ⊢
      omega
    simp only [fun a => hE K d (P ++ ([a, a] ++ Q)) C M (ha a) (by simpa [flags] using hC) hM]
    have := hE' K (colour d (P ++ ([] ++ Q)) C M)
    simp only [hτ, ← solves_map]
    rw [pow_add, ← mul_ite_zero, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  | ⟨l, .cap, r⟩ :: w, k, n, h => by
    obtain ⟨f, E, hE⟩ := exists_count_threads h.2
    let σ : WordPlace → WordPlace := Sum.elim (fun j => if j < l then .inl j else .inl (j + 2)) .inr
    classical
    refine ⟨f, (.inl l, .inl (l + 1)) :: E.map fun e => (σ e.1, σ e.2),
      fun K _ _ d S C M _ hS hC hM => ?_⟩
    obtain ⟨P, B, Q, rfl, rfl, hB⟩ := exists_split (hS.trans h.1.symm)
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hB
    have hσ : colour d (P ++ Q) C M = colour d (P ++ ([a, b] ++ Q)) C M ∘ σ := by
      funext x
      rcases x with j | x
      · have hPQ : P ++ Q = P ++ ([] ++ Q) := rfl
        simp only [σ, Function.comp_apply, Sum.elim_inl]
        split_ifs with h₁ <;>
          simp only [colour, Sum.elim_inl, hPQ, getD_split, List.length_cons, List.length_nil]
        · rw [if_pos h₁, if_pos h₁]
        · rw [if_neg h₁, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact congrArg (Q.getD · d) (by omega)
      · rfl
    have hlen : (P ++ ([a, b] ++ Q)).length = P.length + (2 + r) := hS.trans h.1.symm
    have ht : ((P ++ ([a, b] ++ Q)).drop P.length).take 2 = [a, b] := by simp
    have hd : (P ++ ([a, b] ++ Q)).drop (P.length + 2) = Q := by simp [← List.drop_drop]
    have hp : (P ++ ([a, b] ++ Q)).take P.length = P := by simp
    have ha : colour d (P ++ ([a, b] ++ Q)) C M (.inl P.length) = a := by simp [colour]
    have hb : colour d (P ++ ([a, b] ++ Q)) C M (.inl (P.length + 1)) = b := by simp [colour]
    simp only [threads, hlen, ht, hd, hp, true_and, solves_cons, solves_map, ← hσ, ha, hb]
    by_cases H : a = b
    · rw [if_pos ⟨a, by rw [H]⟩, hE K d (P ++ Q) C M
        ((by simp at hlen ⊢; omega) : _ = P.length + (0 + r)) (by simpa [flags] using hC) hM]
      simp [H]
    · rw [if_neg fun ⟨c, e⟩ => H (by simp at e; exact e.1.trans e.2.symm), if_neg fun e => H e.1,
        Multiset.count_zero]

/-- Equations hold when they hold for all maps of the colours to two colours. -/
theorem solves_iff_forall {P K : Type*} (v : P → K) (E : List (P × P)) :
    Solves v E ↔ ∀ χ : K → ZMod 2, Solves (χ ∘ v) E := by
  classical
  refine ⟨fun H χ e he => congrArg χ (H e he), fun H e he => ?_⟩
  have := H (fun a => if a = v e.1 then 1 else 0) e he
  by_contra hne
  simp [Ne.symm hne] at this

open UnorientedSlicedTangle in
/-- Words with equal threadings by two colours have equal threadings by all colours. -/
theorem threads_eq_of_zmod {A B : List UnorientedSlice} {n : ℕ} (hA : IsPath 0 A n)
    (hB : IsPath 0 B n) {J : List (ℕ × Fin 4)} (hJ : J.length = (flags B).length)
    (h : ∀ (F : ℕ → Fin 4 → ZMod 2) (M : List (ZMod 2)), M.length = n →
      (threads A ((List.range (flags A).length).map F) []).count M =
        (threads B (J.map fun x q => F x.1 (q + x.2)) []).count M)
    (K : Type) [Fintype K] [DecidableEq K] (F : ℕ → Fin 4 → K) :
    threads A ((List.range (flags A).length).map F) [] =
      threads B (J.map fun x q => F x.1 (q + x.2)) [] := by
  classical
  obtain ⟨f, E, hE⟩ := exists_count_threads hA
  obtain ⟨g, E', hE'⟩ := exists_count_threads hB
  refine Multiset.ext' fun M => ?_
  by_cases hM : M.length = n
  · have hχ : ∀ χ : K → ZMod 2,
        (if Solves (χ ∘ colour (F 0 0) [] ((List.range (flags A).length).map F) M) E then
          2 ^ f else 0) =
        if Solves (χ ∘ colour (F 0 0) [] (J.map fun x q => F x.1 (q + x.2)) M) E' then
          2 ^ g else 0 := by
      intro χ
      have hc : ∀ C : List (Fin 4 → K), χ ∘ colour (F 0 0) [] C M =
          colour (χ (F 0 0)) [] (C.map (χ ∘ ·)) (M.map χ) :=
        fun C => funext fun x => (colour_map χ (F 0 0) [] C M x).symm
      have := h (fun i q => χ (F i q)) (M.map χ) (by simp [hM])
      rw [hE _ (χ (F 0 0)) [] _ _ rfl (by simp) (by simp [hM]),
        hE' _ (χ (F 0 0)) [] _ _ rfl (by simp [hJ]) (by simp [hM])] at this
      simpa only [hc, List.map_map, Function.comp_def, ZMod.card] using this
    obtain rfl : f = g := by
      have h₀ : ∀ (v : WordPlace → K) E, Solves ((fun _ => (0 : ZMod 2)) ∘ v) E :=
        fun _ _ _ _ => rfl
      have := hχ fun _ => 0
      rw [if_pos (h₀ _ _), if_pos (h₀ _ _)] at this
      exact Nat.pow_right_injective le_rfl this
    rw [hE K (F 0 0) [] _ M rfl (by simp) hM, hE' K (F 0 0) [] _ M rfl (by simp [hJ]) hM]
    refine if_congr ?_ rfl rfl
    rw [solves_iff_forall, solves_iff_forall (E := E')]
    refine forall_congr' fun χ => ?_
    have h₂ : (2 : ℕ) ^ f ≠ 0 := by positivity
    have := hχ χ
    split_ifs at this with h₃ h₄ h₄
    · exact iff_of_true h₃ h₄
    · exact absurd this h₂
    · exact absurd this.symm h₂
    · exact iff_of_false h₃ h₄
  · rw [Multiset.count_eq_zero.2 fun h => hM (length_of_mem_threads hA h rfl),
      Multiset.count_eq_zero.2 fun h => hM (length_of_mem_threads hB h rfl)]

/-- Two lists that name every crossing once with a slot: the crossings of the second one are those
of the first one in another order, turned. -/
theorem exists_turns {N : ℕ} {J J' : List (Fin N × Fin 4)}
    (hJ : (J.map Prod.fst).Perm (List.finRange N))
    (hJ' : (J'.map Prod.fst).Perm (List.finRange N)) :
    ∃ J₀ : List (ℕ × Fin 4), (J₀.map Prod.fst).Perm (List.range N) ∧
      J'.map (fun x => decide (x.2 = 0 ∨ x.2 = 2)) = J₀.map (fun x =>
        xor ((J.map fun x => decide (x.2 = 0 ∨ x.2 = 2)).getD x.1 false)
          (decide (x.2 = 1 ∨ x.2 = 3))) ∧
      ∀ {K : Type} (F : ℕ → Fin 4 → K), ∃ F' : Fin N → Fin 4 → K,
        J.map (fun x q => F' x.1 (q + x.2)) = (List.range N).map F ∧
        J'.map (fun x q => F' x.1 (q + x.2)) = J₀.map fun x q => F x.1 (q + x.2) := by
  obtain ⟨m, j, rfl⟩ : ∃ (m : ℕ) (j : Fin m → Fin N × Fin 4), J = List.ofFn j :=
    ⟨_, J.get, (List.ofFn_get J).symm⟩
  obtain ⟨m', j', rfl⟩ : ∃ (m : ℕ) (j : Fin m → Fin N × Fin 4), J' = List.ofFn j :=
    ⟨_, J'.get, (List.ofFn_get J').symm⟩
  obtain rfl : m = N := by simpa using hJ.length_eq
  obtain rfl : m' = m := by simpa using hJ'.length_eq
  have bij : ∀ {j : Fin m' → Fin m' × Fin 4},
      ((List.ofFn j).map Prod.fst).Perm (List.finRange m') → Function.Bijective (Prod.fst ∘ j) :=
    fun {j} h => by
      refine Finite.injective_iff_bijective.1 (List.nodup_ofFn.1 ?_)
      rw [← List.map_ofFn]
      exact h.nodup_iff.2 (List.nodup_finRange _)
  let g := Equiv.ofBijective _ (bij hJ)
  let e := (Equiv.ofBijective _ (bij hJ')).trans g.symm
  have hr : ∀ {K : Type} (F : ℕ → K), (List.range m').map F = List.ofFn fun i : Fin m' => F i :=
    fun F => by rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]; rfl
  refine ⟨List.ofFn fun i => ((e i : ℕ), (j' i).2 - (j (e i)).2), ?_, ?_, fun {K} F =>
    ⟨fun c q => F (g.symm c) (q - (j (g.symm c)).2), ?_, ?_⟩⟩
  · have he : ((List.finRange m').map e).Perm (List.finRange m') :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective)
        (List.nodup_finRange _)).2 fun c => by simpa using ⟨e.symm c, e.apply_symm_apply c⟩
    have := he.map Fin.val
    rw [List.map_map, List.map_coe_finRange_eq_range] at this
    rw [List.map_ofFn, List.ofFn_eq_map]
    exact this
  · simp only [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt,
      dite_true, Fin.eta, Option.getD_some]
    exact (by decide : ∀ a b : Fin 4, decide (a = 0 ∨ a = 2) =
      xor (decide (b = 0 ∨ b = 2)) (decide (a - b = 1 ∨ a - b = 3))) _ _
  · rw [hr, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => funext fun q => ?_)
    have hi : g.symm (j i).1 = i := g.symm_apply_apply i
    simp only [Function.comp_apply, hi, add_sub_cancel_right]
  · simp only [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => funext fun q => ?_)
    exact congrArg (F _) (add_sub_assoc q _ _)

/-- **Words that draw the same code draw the same picture.** -/
theorem samePicture_of_drawsTangle {T : UnorientedVirtualTangleDiagram 4}
    {A B : List UnorientedSlice} (hA : DrawsTangle T A) (hB : DrawsTangle T B) :
    SamePicture A B := by
  obtain ⟨pA, J, hJ, fA, cA⟩ := hA
  obtain ⟨pB, J', hJ', fB, cB⟩ := hB
  obtain ⟨J₀, h₁, h₂, h₃⟩ := exists_turns hJ hJ'
  have hl : (flags A).length = T.numCrossings := by
    rw [fA, List.length_map]
    simpa using hJ.length_eq
  have hl' : J₀.length = (flags B).length := by rw [fB, h₂, List.length_map]
  refine ⟨J₀, hl ▸ h₁, fB.trans (fA ▸ h₂), fun K _ _ F =>
    threads_eq_of_zmod pA pB hl' (fun F M hM => ?_) K F⟩
  obtain ⟨F', e₁, e₂⟩ := h₃ F
  match M, hM with
  | [a, b, c, d], _ =>
    rw [hl, ← e₁, ← e₂]
    exact (cA F' ![d, c, b, a]).symm.trans (cB F' ![d, c, b, a])

/-- **Words that draw the same code are the same tangle** for the proofs. -/
theorem same_of_drawsTangle {T : UnorientedVirtualTangleDiagram 4}
    {A B : List UnorientedSlice} (hA : DrawsTangle T A) (hB : DrawsTangle T B) : Same 4 A B :=
  .rel _ _ ⟨hA.1, hB.1, .inr (samePicture_of_drawsTangle hA hB)⟩

end Published2.Links.TangleWord
