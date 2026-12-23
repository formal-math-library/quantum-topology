import Canon.Lemmas.GroupTheory.WordLanguages
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Words in the infinite dihedral group that are fellow travellers on the left only

Six letters stand for the two reflections and the identity of `DihedralGroup 0`, as in
`DihedralWords.pos_prod_iterate_six`. The language studied here consists of the words along the
two cycles `0 → 1 → 0` and `2 → 4 → 3 → 5 → 2` that begin with one of the four letters for a
reflection and end with `1` or `2`. The element at the position `p` is then reached at full
speed when `p` is positive and even or negative and odd, and at half speed otherwise. A
reflection on the left changes both the sign and the parity of a position and so keeps the
speed, while a reflection on the right changes the parity alone.

## Main results

* `Language.isRegular_setOf_getLast?`: the words that are empty or end with a letter of a given
  kind form a regular language.
* `DihedralWords.pos_take_of_mem_parity`: the positions of the prefixes of a word of the
  language.
* `DihedralWords.isRegular_parity`, `DihedralWords.exists_mem_parity_prod_eq`,
  `DihedralWords.abs_pos_take_sub_le_parity`, `DihedralWords.exists_lt_abs_pos_take_sub_parity`:
  the language is regular, represents every element and has the fellow traveller property on
  the left, but not on the right.
-/

namespace Language

variable {α : Type*} [Fintype α]

/-- The words that are empty or end with a letter satisfying `P` form a regular language. -/
theorem isRegular_setOf_getLast? (P : α → Prop) :
    Language.IsRegular ({w : List α | ∀ a ∈ w.getLast?, P a} : Set (List α)) := by
  refine Language.isRegular_iff.2 ⟨Option α, inferInstance,
    ⟨fun _ a => some a, none, {s | ∀ a ∈ s, P a}⟩, Set.ext fun w => ?_⟩
  have key : (DFA.mk (fun _ a => some a) none {s : Option α | ∀ a ∈ s, P a}).eval w =
      w.getLast? := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a => simp
  change (DFA.mk (fun _ a => some a) none {s : Option α | ∀ a ∈ s, P a}).eval w ∈
    {s : Option α | ∀ a ∈ s, P a} ↔ _
  rw [key]
  exact Iff.rfl

end Language

namespace DihedralWords

open DihedralGroup

variable {π : Fin 6 → DihedralGroup 0} {L : Language (Fin 6)}

/-- The language is regular. -/
theorem isRegular_parity
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      (∀ x ∈ w.head?, x ≠ 4 ∧ x ≠ 5) ∧ ∀ x ∈ w.getLast?, x = 1 ∨ x = 2}) : L.IsRegular := by
  have h := ((Language.isRegular_setOf_isChain
    (fun x y : Fin 6 => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) (fun _ => True)).inf
    (Language.isRegular_setOf_head? (fun x : Fin 6 => x ≠ 4 ∧ x ≠ 5))).inf
    (Language.isRegular_setOf_getLast? (fun x : Fin 6 => x = 1 ∨ x = 2))
  convert h using 1
  rw [hL]
  ext w
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨⟨h1, fun _ _ => trivial⟩, h2⟩, h3⟩,
    fun ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The letter after `n` steps along the cycles depends only on `n` modulo `4`. -/
theorem iterate_six_mod (c : Fin 6) (n : ℕ) :
    (![(1 : Fin 6), 0, 4, 5, 3, 2] : Fin 6 → Fin 6)^[n] c =
      (![(1 : Fin 6), 0, 4, 5, 3, 2] : Fin 6 → Fin 6)^[n % 4] c :=
  (Function.IsPeriodicPt.iterate_mod_apply (n := 4)
    (by unfold Function.IsPeriodicPt Function.IsFixedPt; revert c; decide) n).symm

/-- The last letter of the iterates. -/
theorem getLast?_iterate_succ {α : Type*} (f : α → α) (c : α) (n : ℕ) :
    (List.iterate f c (n + 1)).getLast? = some (f^[n] c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.iterate, List.getLast?_cons, ih, Function.iterate_succ_apply]
    rfl

/-- Which iterates lie in the language, by the length. -/
theorem last_mem_iff (c : Fin 6) (n : ℕ) (hc : c ≠ 4 ∧ c ≠ 5) :
    ((![(1 : Fin 6), 0, 4, 5, 3, 2] : Fin 6 → Fin 6)^[n] c = 1 ∨
      (![(1 : Fin 6), 0, 4, 5, 3, 2] : Fin 6 → Fin 6)^[n] c = 2) ↔
      (c = 0 ∧ (n + 1) % 2 = 0) ∨ (c = 1 ∧ (n + 1) % 2 = 1) ∨ (c = 2 ∧ (n + 1) % 4 = 1) ∨
        (c = 3 ∧ (n + 1) % 4 = 3) := by
  rw [iterate_six_mod]
  obtain ⟨r, hr, hrn⟩ : ∃ r, r < 4 ∧ n % 4 = r := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  have h2 : (n + 1) % 2 = (r + 1) % 2 := by omega
  have h4 : (n + 1) % 4 = (r + 1) % 4 := by omega
  rw [hrn, h2, h4]
  revert hc
  interval_cases r <;> revert c <;> decide

/-- The positions of the prefixes of a word of the language: full speed up for an even length,
full speed down for an odd length, half speed up for a length `1` modulo `4`, half speed down
for a length `3` modulo `4`. -/
theorem pos_take_of_mem_parity (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1])
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      (∀ x ∈ w.head?, x ≠ 4 ∧ x ≠ 5) ∧ ∀ x ∈ w.getLast?, x = 1 ∨ x = 2}) {w : List (Fin 6)}
    (hw : w ∈ L) :
    (w.length % 2 = 0 ∧ ∀ t : ℕ, pos (((w.take t).map π).prod) = (min t w.length : ℕ)) ∨
    (w.length % 2 = 1 ∧ ∀ t : ℕ, pos (((w.take t).map π).prod) = -((min t w.length : ℕ) : ℤ)) ∨
    (w.length % 4 = 1 ∧
      ∀ t : ℕ, pos (((w.take t).map π).prod) = ((min t w.length + 1) / 2 : ℕ)) ∨
    (w.length % 4 = 3 ∧
      ∀ t : ℕ, pos (((w.take t).map π).prod) = -(((min t w.length + 1) / 2 : ℕ) : ℤ)) := by
  subst hπ hL
  obtain ⟨hchain, hhead, hlast⟩ := hw
  cases w with
  | nil => exact Or.inl ⟨rfl, fun t => by simp [pos_one]⟩
  | cons c w =>
    rw [List.eq_iterate_of_isChain_cons _ c w hchain] at hlast ⊢
    rw [getLast?_iterate_succ] at hlast
    simp only [List.length_iterate]
    rcases (last_mem_iff c _ (hhead c rfl)).1 (hlast _ rfl) with
      ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
    · exact Or.inl ⟨hn, fun t => by rw [List.take_iterate]; exact (pos_prod_iterate_six _).1⟩
    · exact Or.inr (Or.inl ⟨hn, fun t => by
        rw [List.take_iterate]; exact (pos_prod_iterate_six _).2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hn, fun t => by
        rw [List.take_iterate]; exact (pos_prod_iterate_six _).2.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hn, fun t => by
        rw [List.take_iterate]; exact (pos_prod_iterate_six _).2.2.2.1⟩))

/-- Every element is represented by a word of the language. -/
theorem exists_mem_parity_prod_eq (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1])
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      (∀ x ∈ w.head?, x ≠ 4 ∧ x ≠ 5) ∧ ∀ x ∈ w.getLast?, x = 1 ∨ x = 2})
    (x : DihedralGroup 0) : ∃ w ∈ L, (w.map π).prod = x := by
  subst hπ hL
  have hmem : ∀ (c : Fin 6) (n : ℕ),
      ((c = 0 ∧ (n + 1) % 2 = 0) ∨ (c = 1 ∧ (n + 1) % 2 = 1) ∨ (c = 2 ∧ (n + 1) % 4 = 1) ∨
        (c = 3 ∧ (n + 1) % 4 = 3)) →
      List.iterate ![(1 : Fin 6), 0, 4, 5, 3, 2] c (n + 1) ∈
        {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
          (∀ x ∈ w.head?, x ≠ 4 ∧ x ≠ 5) ∧ ∀ x ∈ w.getLast?, x = 1 ∨ x = 2} := by
    intro c n hcn
    have hc : c ≠ 4 ∧ c ≠ 5 := by
      rcases hcn with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    refine ⟨List.isChain_iterate_apply _ c _, ?_, ?_⟩
    · intro y hy
      have : y = c := by simpa [List.iterate] using hy.symm
      rwa [this]
    · intro y hy
      rw [getLast?_iterate_succ] at hy
      rw [← Option.some.inj hy]
      exact (last_mem_iff c n hc).2 hcn
  rcases Int.emod_two_eq_zero_or_one (pos x) with hp | hp <;>
    rcases lt_trichotomy (pos x) 0 with h | h | h
  · refine ⟨_, hmem 3 (2 * (-pos x).toNat - 2) (by omega), pos_injective ?_⟩
    rw [(pos_prod_iterate_six _).2.2.2.1]
    omega
  · exact ⟨[], ⟨List.isChain_nil, by simp, by simp⟩, pos_injective (by simpa [pos_one] using h.symm)⟩
  · refine ⟨_, hmem 0 ((pos x).toNat - 1) (by omega), pos_injective ?_⟩
    rw [(pos_prod_iterate_six _).1]
    omega
  · refine ⟨_, hmem 1 ((-pos x).toNat - 1) (by omega), pos_injective ?_⟩
    rw [(pos_prod_iterate_six _).2.1]
    omega
  · omega
  · refine ⟨_, hmem 2 (2 * (pos x).toNat - 2) (by omega), pos_injective ?_⟩
    rw [(pos_prod_iterate_six _).2.2.1]
    omega

/-- The language has the fellow traveller property on the left: when the element of `v` is a
letter, or the identity, times the element of `w`, the reflected prefixes of `w` stay within two
steps of those of `v`. -/
theorem abs_pos_take_sub_le_parity (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1])
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      (∀ x ∈ w.head?, x ≠ 4 ∧ x ≠ 5) ∧ ∀ x ∈ w.getLast?, x = 1 ∨ x = 2})
    {w v : List (Fin 6)} (hw : w ∈ L) (hv : v ∈ L)
    {g : DihedralGroup 0} (hg : g ∈ insert (1 : DihedralGroup 0) (Set.range π))
    (h : g * (w.map π).prod = (v.map π).prod) (t : ℕ) :
    |pos (((v.take t).map π).prod) - pos (g * ((w.take t).map π).prod)| ≤ 2 := by
  have hg' : g = 1 ∨ g = sr 0 ∨ g = sr 1 := by
    rcases hg with rfl | ⟨c, rfl⟩
    · exact Or.inl rfl
    · exact six_eq_one_or hπ c
  have h' := congrArg pos h
  rw [abs_le]
  rcases hg' with rfl | rfl | rfl <;>
    simp only [one_mul, pos_sr_zero_mul, pos_sr_one_mul] at h' ⊢ <;>
    rcases pos_take_of_mem_parity hπ hL hw with ⟨hn, hw'⟩ | ⟨hn, hw'⟩ | ⟨hn, hw'⟩ | ⟨hn, hw'⟩ <;>
      rcases pos_take_of_mem_parity hπ hL hv with ⟨hm, hv'⟩ | ⟨hm, hv'⟩ | ⟨hm, hv'⟩ | ⟨hm, hv'⟩ <;>
      · have h1 := hw' w.length
        have h2 := hv' v.length
        rw [List.take_length] at h1 h2
        rw [h1, h2] at h'
        rw [hw' t, hv' t]
        omega

/-- The language does not have the fellow traveller property on the right: for every `k` two of
its words end one step apart and have prefixes of one length more than `k` steps apart. -/
theorem exists_lt_abs_pos_take_sub_parity (hπ : π = ![sr 0, sr 1, sr 0, sr 1, 1, 1])
    (hL : L = {w : List (Fin 6) | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
      (∀ x ∈ w.head?, x ≠ 4 ∧ x ≠ 5) ∧ ∀ x ∈ w.getLast?, x = 1 ∨ x = 2}) (k : ℕ) :
    ∃ w ∈ L, ∃ v ∈ L, ∃ t : ℕ, (w.map π).prod * π 0 = (v.map π).prod ∧
      (k : ℤ) < |pos (((v.take t).map π).prod) - pos (((w.take t).map π).prod)| := by
  obtain ⟨w, hw, hwx⟩ := exists_mem_parity_prod_eq hπ hL (r (show ZMod 0 from (k + 1 : ℤ)))
  obtain ⟨v, hv, hvx⟩ := exists_mem_parity_prod_eq hπ hL (r (show ZMod 0 from (k + 1 : ℤ)) * π 0)
  refine ⟨w, hw, v, hv, w.length, by rw [hwx, hvx], ?_⟩
  have hposw : pos ((w.map π).prod) = 2 * (k + 1) := by rw [hwx]; rfl
  have hposv : pos ((v.map π).prod) = 2 * (k + 1) + 1 := by
    have hi : ∀ i : ℤ, pos (r (show ZMod 0 from i) * sr 0) = 2 * i + 1 := fun i => by
      rw [r_mul_sr]
      show 1 - 2 * (0 - i) = 2 * i + 1
      ring
    rw [hvx, show π 0 = sr 0 from by rw [hπ]; rfl, hi]
  rw [List.take_length, hposw, lt_abs]
  rcases pos_take_of_mem_parity hπ hL hw with ⟨hn, hw'⟩ | ⟨hn, hw'⟩ | ⟨hn, hw'⟩ | ⟨hn, hw'⟩ <;>
    rcases pos_take_of_mem_parity hπ hL hv with ⟨hm, hv'⟩ | ⟨hm, hv'⟩ | ⟨hm, hv'⟩ | ⟨hm, hv'⟩ <;>
    · have h1 := hw' w.length
      have h2 := hv' v.length
      rw [List.take_length, hposw] at h1
      rw [List.take_length, hposv] at h2
      rw [hv' w.length]
      omega

end DihedralWords
