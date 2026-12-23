import Canon.Lemmas.Graph.Transfer.NetworkWord
import Canon.Lemmas.JonesDichotomy.CodeNetworkProgram

/-!
# The word of the counting network is written in polynomial time

For every table of cell words, the word of a list of code operators on a row of sites
(`Graph.Transfer.netWord`) is written in polynomial time from the number of bits in unary and
the list of operators. Its letters stay on the row, and their classes are classes of the
table.

* `Graph.Transfer.fst_lt_of_mem_netWord`: the sites of the letters of the word.
* `Graph.Transfer.snd_lt_of_mem_netWord`: the classes of the letters of the word.
* `Graph.Transfer.polyTime_netWord`: the word is written in polynomial time.
-/

namespace Graph.Transfer

open Complexity JonesDichotomy

/-! ## The sites and the classes of the letters -/

/-- The letters of a word moved along the row are the letters of the word, moved. -/
theorem mem_place {s : ℕ} {w : List RawLetter} {l : RawLetter} :
    l ∈ place s w ↔ ∃ l' ∈ w, (l'.1, l'.2.1 + s, l'.2.2) = l :=
  List.mem_map

/-- The letters of the word of a code operator are letters of the table, moved along the
row. -/
theorem exists_mem_of_mem_opWord {T : Fin 9 → List RawLetter} {B : ℕ} {op : CodeOp}
    {l : RawLetter} (hl : l ∈ opWord T B op) :
    (op.1.val < 6 ∧ l ∈ place (2 * op.2.1) (T op.1.castSucc)) ∨
      (6 ≤ op.1.val ∧ ((∃ j, min op.2.1 op.2.2 < j ∧ j < max op.2.1 op.2.2 ∧
        l ∈ place (2 * j) (T 8)) ∨ l ∈ place (2 * min op.2.1 op.2.2) (T op.1.castSucc))) := by
  unfold opWord at hl
  split_ifs at hl with h
  · exact Or.inl ⟨h, hl⟩
  · refine Or.inr ⟨by omega, ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_reverse, List.mem_filter,
      List.mem_range, decide_eq_true_eq] at hl
    rcases hl with (⟨j, ⟨-, hj⟩, hl⟩ | hl) | ⟨j, ⟨-, hj⟩, hl⟩
    · exact Or.inl ⟨j, hj.1, hj.2, hl⟩
    · exact Or.inr hl
    · exact Or.inl ⟨j, hj.1, hj.2, hl⟩

/-- The letters of the word of a code operator on a row of `B` bits lie before the last tooth,
when the letters of the cell words of one bit lie at the sites `0`, `1` and those of the other
cell words before the last tooth of the cell. -/
theorem fst_lt_of_mem_opWord {T : Fin 9 → List RawLetter}
    (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
    {B : ℕ} {op : CodeOp}
    (hop : op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2)) :
    ∀ l ∈ opWord T B op, l.2.1 < 2 * B := by
  intro l hl
  rcases exists_mem_of_mem_opWord hl with ⟨h, hl⟩ | ⟨h, ⟨j, hj₁, hj₂, hl⟩ | hl⟩
  · obtain ⟨l', hl', rfl⟩ := mem_place.1 hl
    have := hT₁ _ (by simpa using h) l' hl'
    dsimp only
    omega
  · obtain ⟨l', hl', rfl⟩ := mem_place.1 hl
    have := hT₂ _ l' hl'
    have := hop.2 h
    dsimp only
    omega
  · obtain ⟨l', hl', rfl⟩ := mem_place.1 hl
    have := hT₂ _ l' hl'
    have := hop.2 h
    dsimp only
    omega

/-- The classes of the letters of the word of a code operator are classes of the table. -/
theorem snd_lt_of_mem_opWord {T : Fin 9 → List RawLetter} {r : ℕ}
    (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) {B : ℕ} {op : CodeOp} :
    ∀ l ∈ opWord T B op, l.2.2 < r := by
  intro l hl
  rcases exists_mem_of_mem_opWord hl with ⟨-, hl⟩ | ⟨-, ⟨j, -, -, hl⟩ | hl⟩ <;>
  · obtain ⟨l', hl', rfl⟩ := mem_place.1 hl
    exact hT _ l' hl'

/-- The letters of the word of a list of code operators on a row of `B` bits lie before the
last tooth. -/
theorem fst_lt_of_mem_netWord {T : Fin 9 → List RawLetter}
    (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
    {B : ℕ} {ops : List CodeOp}
    (hops : ∀ op ∈ ops, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2)) :
    ∀ l ∈ netWord T B ops, l.2.1 < 2 * B := by
  intro l hl
  obtain ⟨op, hop, hl⟩ := List.mem_flatMap.1 hl
  exact fst_lt_of_mem_opWord hT₁ hT₂ (hops op hop) l hl

/-- The classes of the letters of the word of a list of code operators are classes of the
table. -/
theorem snd_lt_of_mem_netWord {T : Fin 9 → List RawLetter} {r : ℕ}
    (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) {B : ℕ} {ops : List CodeOp} :
    ∀ l ∈ netWord T B ops, l.2.2 < r := by
  intro l hl
  obtain ⟨op, -, hl⟩ := List.mem_flatMap.1 hl
  exact snd_lt_of_mem_opWord hT l hl

/-! ## The program -/

section PolyTime

variable {γ : Type} [PCode γ]

/-- A word moved along the row is written in polynomial time. -/
theorem polyTime_place {s : γ → ℕ} {w : γ → List RawLetter} (hs : PolyTime s)
    (hw : PolyTime w) : PolyTime fun c => place (s c) (w c) :=
  PolyTime.map (g := fun c (l : RawLetter) => (l.1, l.2.1 + s c, l.2.2)) (by fun_prop) hw

/-- The word of a code operator is written in polynomial time, the number of bits being given
in unary. -/
theorem polyTime_opWord (T : Fin 9 → List RawLetter) {B : γ → ℕ} {op : γ → CodeOp}
    (hB : PolyTime fun c => List.replicate (B c) ()) (hop : PolyTime op) :
    PolyTime fun c => opWord T (B c) (op c) := by
  unfold opWord
  have ha : PolyTime fun c => (op c).2.1 := by fun_prop
  have hb : PolyTime fun c => (op c).2.2 := by fun_prop
  have hk : PolyTime fun c => (op c).1 := by fun_prop
  have hlo : PolyTime fun c => min (op c).2.1 (op c).2.2 :=
    (PolyTime.ite (p := fun c => (op c).2.1 ≤ (op c).2.2) (by fun_prop) ha hb).congr fun c => by
      simp only [min_def]
  have hhi : PolyTime fun c => max (op c).2.1 (op c).2.2 :=
    (PolyTime.ite (p := fun c => (op c).2.1 ≤ (op c).2.2) (by fun_prop) hb ha).congr fun c => by
      simp only [max_def]
  have hcell : PolyTime fun c => T (op c).1.castSucc :=
    (PolyTime.of_fin fun k : Fin 8 => T k.castSucc).comp hk
  have hmid : PolyTime fun c => (List.range (B c)).filter fun j =>
      decide (min (op c).2.1 (op c).2.2 < j ∧ j < max (op c).2.1 (op c).2.2) := by
    refine PolyTime.filter (p := fun c j =>
      decide (min (op c).2.1 (op c).2.2 < j ∧ j < max (op c).2.1 (op c).2.2)) ?_
      (PolyTime.listRange hB)
    have h : PolyTime fun p : γ × ℕ => decide (min (op p.1).2.1 (op p.1).2.2 < p.2) &&
        decide (p.2 < max (op p.1).2.1 (op p.1).2.2) :=
      PolyTime.band (PolyTime.natLT (hlo.comp PolyTime.fst') PolyTime.snd')
        (PolyTime.natLT PolyTime.snd' (hhi.comp PolyTime.fst'))
    exact h.congr fun p => (Bool.decide_and _ _).symm
  have hswap : PolyTime fun p : γ × ℕ => place (2 * p.2) (T 8) :=
    polyTime_place (by fun_prop) (polyTime_const _)
  have hlt : PolyTime fun c => decide (((op c).1 : ℕ) < 6) :=
    (PolyTime.of_fin fun k : Fin 8 => decide ((k : ℕ) < 6)).comp hk
  exact PolyTime.ite hlt (polyTime_place (by fun_prop) hcell)
    (((PolyTime.flatMap (g := fun _ j => place (2 * j) (T 8)) hswap hmid.reverse).append
      (polyTime_place (by fun_prop) hcell)).append
      (PolyTime.flatMap (g := fun _ j => place (2 * j) (T 8)) hswap hmid))

/-- The word of a list of code operators is written in polynomial time, the number of bits
being given in unary. -/
theorem polyTime_netWord (T : Fin 9 → List RawLetter) {B : γ → ℕ} {ops : γ → List CodeOp}
    (hB : PolyTime fun c => List.replicate (B c) ()) (hops : PolyTime ops) :
    PolyTime fun c => netWord T (B c) (ops c) :=
  PolyTime.flatMap (g := fun c op => opWord T (B c) op)
    (polyTime_opWord T (hB.comp PolyTime.fst') PolyTime.snd') hops

end PolyTime

end Graph.Transfer
