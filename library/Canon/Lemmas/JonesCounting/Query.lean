import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.JonesApproximation.ReductionScaled

/-!
# The query word of a family of circuits, in polynomial time

For a family of circuits `c x`, written in polynomial time on registers of `Q x` qubits with
`Q x` given in unary, and block words computed in polynomial time from an accuracy in unary,
the braid word `P⁻¹ L P` of the circuit `c x` with the block words of accuracy `M x` is
computed in polynomial time, with its letters in unary. Its letters are those of a braid word on
`2 (2 Q x)` strands, whose strands come back to their positions when those of the word `L` do.

* `JonesCounting.polyTime_unarySteps`: the steps of the circuits with positions in unary.
* `JonesCounting.polyTime_unaryWord_queryWordNat`: the query word in polynomial time.
* `JonesCounting.exists_natWord_eq_queryWordNat`: the query word as a braid word with trivial
  permutation.
* `JonesCounting.two_mul_add_one_mul_le`: the accuracy `e + T + 6` is enough.
-/

namespace JonesCounting

open Complexity JonesApproximation

section PolyTime

variable {γ : Type} [PCode γ]

/-- The steps of circuits written in polynomial time, with positions bounded by a number
computed in unary, are computed in polynomial time with their positions in unary. -/
theorem polyTime_unarySteps {K : ℕ} {c : γ → List (Fin K × ℕ)} {Q : γ → ℕ} (hc : PolyTime c)
    (hQ : PolyTime fun x => List.replicate (Q x) ()) (hle : ∀ x, ∀ s ∈ c x, s.2 ≤ Q x) :
    PolyTime fun x => unarySteps (c x) := by
  have h₁ : PolyTime fun p : γ × Fin K × ℕ => List.replicate (min p.2.2 (Q p.1)) () :=
    PolyTime.unaryMin (by fun_prop) (hQ.comp PolyTime.fst')
  have h₂ : PolyTime fun p : γ × Fin K × ℕ =>
      (p.2.1, List.replicate (min p.2.2 (Q p.1)) ()) :=
    (PolyTime.fst'.comp PolyTime.snd').prodMk h₁
  have h₃ : PolyTime fun x => (c x).map fun s => (s.1, List.replicate (min s.2 (Q x)) ()) :=
    PolyTime.map (g := fun x (s : Fin K × ℕ) => (s.1, List.replicate (min s.2 (Q x)) ())) h₂ hc
  refine h₃.congr fun x => ?_
  unfold unarySteps
  refine List.map_congr_left fun s hs => ?_
  rw [min_eq_left (hle x s hs)]

/-- **The query word is computed in polynomial time.** Let the circuits `c x` be written in
polynomial time with positions at most `Q x`, a number computed in unary, and let the block
words `comp i m` and `lw m` be computed in polynomial time from `m` in unary. Then the word
`P⁻¹ L P` of the circuit `c x` with the block words of accuracy `M x`, a number computed in
unary, is computed in polynomial time, with its letters in unary. -/
theorem polyTime_unaryWord_queryWordNat {K : ℕ} {d : Fin K → ℕ}
    (comp : ∀ i, ℕ → List (Fin (d i) × Bool))
    (hcomp : ∀ i, PolyTime fun l : List Unit => comp i l.length) {e : ℕ}
    (lw : ℕ → List (Fin e × Bool)) (hlw : PolyTime fun l : List Unit => lw l.length)
    {c : γ → List (Fin K × ℕ)} {Q M : γ → ℕ} (hc : PolyTime c)
    (hQ : PolyTime fun x => List.replicate (Q x) ()) (hle : ∀ x, ∀ s ∈ c x, s.2 ≤ Q x)
    (hM : PolyTime fun x => List.replicate (M x) ()) :
    PolyTime fun x => unaryWord
      (queryWordNat (fun i => natWord (comp i (M x))) (natWord (lw (M x))) (c x)) := by
  have hval : ∀ n : ℕ, PolyTime fun w : List (Fin n × Bool) => unaryWord (natWord w) := by
    intro n
    have h₁ : PolyTime fun i : Fin n => List.replicate (i : ℕ) () := PolyTime.of_fin _
    have h₂ : PolyTime fun p : List (Fin n × Bool) × Fin n × Bool =>
        (List.replicate (p.2.1 : ℕ) (), p.2.2) :=
      (h₁.comp (PolyTime.fst'.comp PolyTime.snd')).prodMk (PolyTime.snd'.comp PolyTime.snd')
    have h₃ : PolyTime fun w : List (Fin n × Bool) =>
        w.map fun a => (List.replicate (a.1 : ℕ) (), a.2) := PolyTime.map h₂ polyTime_id
    exact h₃.congr fun w => by simp [unaryWord, natWord]
  have hb : ∀ i, PolyTime fun x => unaryWord (natWord (comp i (M x))) := fun i =>
    ((hval _).comp ((hcomp i).comp hM)).congr fun x => by rw [List.length_replicate]
  have hl : PolyTime fun x => unaryWord (natWord (lw (M x))) :=
    ((hval _).comp (hlw.comp hM)).congr fun x => by rw [List.length_replicate]
  exact (polyTime_queryWordU (bw := fun x i => unaryWord (natWord (comp i (M x)))) hb hl
    (polyTime_unarySteps hc hQ hle)).congr fun x => queryWordU_unarySteps _ _ _

end PolyTime

/-- **The query word as a braid word.** For block words on the strands of the blocks of the
gates, a block word `lw` on twelve strands whose strands come back to their positions, and a
circuit whose blocks fit into `Q ≥ 3` qubits, the letters of the word `P⁻¹ L P` are those of a
braid word on `2 (2 Q)` strands whose strands come back to their positions. -/
theorem exists_natWord_eq_queryWordNat {ι : Type*} (G : ι → Quantum.Gate) {Q : ℕ} (hQ : 3 ≤ Q)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool))
    (lw : List (Fin (4 * (1 + 2) - 1) × Bool)) (c : List (ι × ℕ))
    (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q)
    (hpure : Braid.platPerm (lw.map fun x => x.1.val) = 1) :
    ∃ W : List (Fin (2 * (2 * Q) - 1) × Bool),
      natWord W = queryWordNat (fun i => natWord (bw i)) (natWord lw) c ∧
        Braid.platPerm (W.map fun x => x.1.val) = 1 := by
  have hval : ∀ {n : ℕ} (w : List (Fin n × Bool)), ∀ b ∈ natWord w, b.1 < n := by
    intro n w b hb
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
    exact e.1.isLt
  have hmap : ∀ {n : ℕ} (w : List (Fin n × Bool)),
      (natWord w).map Prod.fst = w.map fun x => x.1.val := fun w => by
    simp [natWord, Function.comp_def]
  obtain ⟨W, hW⟩ := exists_natWord_eq (n := 2 * (2 * Q) - 1)
    (queryWordNat (fun i => natWord (bw i)) (natWord lw) c)
    (fun b hb => lt_of_mem_queryWordNat hQ (fun i => (G i).1) _ _ _ (fun i => hval _) (hval _)
      (fun s hs => by have := hfit s hs; omega) hb)
  refine ⟨W, hW, ?_⟩
  rw [← hmap, hW]
  exact platPerm_queryWordNat _ (by rw [hmap]; exact hpure) c

/-- The accuracy `2 ^ (-(e + T + 6))` of the block words of a circuit of `T` steps gives an
error of at most `2 ^ (-(e + 2))`. -/
theorem two_mul_add_one_mul_le (e T : ℕ) :
    (2 * (T : ℝ) + 1) * (1 / 2 ^ (e + T + 6)) ≤ 1 / 2 ^ (e + 2) := by
  have h₁ : (2 * (T : ℝ) + 1) ≤ 2 ^ (T + 4) := by
    have h : 2 * T + 1 ≤ 2 ^ (T + 4) := by
      have := Nat.lt_two_pow_self (n := T)
      have e4 : 2 ^ (T + 4) = 16 * 2 ^ T := by ring
      omega
    exact_mod_cast h
  have h₂ : (2 : ℝ) ^ (e + T + 6) = 2 ^ (T + 4) * 2 ^ (e + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h₂, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (e + 2)]

end JonesCounting
