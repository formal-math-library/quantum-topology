/-
The network of a formula is a program: its blocks exist and it is written in polynomial time.
-/
import Canon.Lemmas.JonesDichotomy.CodeOps
import Canon.Lemmas.Complexity.PolyTime.RawCircuit

/-!
# The network of a formula as a program

The network `JonesDichotomy.cnfNet` of a formula in conjunctive normal form is a list of code
operators on numbered blocks.  This file shows the two facts about it that do not involve the
matrices of the operators: every operator acts on blocks that exist, the two blocks of an
equality or a disjunction being different, and the list is written in polynomial time from the
formula.

## Main results

* `JonesDichotomy.clauseRails_eq`: the blocks of the literals of the clause number `k`.
* `JonesDichotomy.lt_of_mem_cnfNet`: the blocks of the operators of the network exist.
* `JonesDichotomy.polyTime_cnfNet`: the network is written in polynomial time.
-/

/-- The pairs of the values of a function on the numbers below `n` with their places. -/
theorem List.zipIdx_map_range {α : Type*} (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).zipIdx = (List.range n).map fun k => (f k, k) := by
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  simp

namespace Complexity

/-- The members of the lists of a list, in one list, are computed in polynomial time. -/
theorem PolyTime.flatten {α γ : Type} [PCode α] [PCode γ] {l : γ → List (List α)}
    (hl : PolyTime l) : PolyTime fun c => (l c).flatten :=
  (PolyTime.flatMap (g := fun (_ : γ) (a : List α) => a) (by fun_prop) hl).congr fun c =>
    (List.flatten_eq_flatMap).symm

end Complexity

namespace JonesDichotomy

open Complexity

/-! ## The rails of the clauses -/

/-- There is one list of rails for each clause. -/
theorem length_clauseRails (V o : ℕ) (Φ : CNF) : (clauseRails V o Φ).length = Φ.length := by
  induction Φ generalizing o with
  | nil => rfl
  | cons c Φ ih => rw [clauseRails, List.length_cons, ih, List.length_cons]

/-- The rails of the clause number `k`: the blocks of its literals, whose occurrences are counted
after those of the clauses before it. -/
theorem getElem_clauseRails (V o : ℕ) (Φ : CNF) (k : ℕ) (hk : k < Φ.length)
    (hk' : k < (clauseRails V o Φ).length) :
    (clauseRails V o Φ)[k] =
      (List.range Φ[k].length).map fun j => V + 2 * (o + (Φ.take k).flatten.length + j) := by
  induction Φ generalizing o k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons c Φ ih =>
    cases k with
    | zero => simp [clauseRails]
    | succ k =>
      have hk₁ : k < Φ.length := by simpa using hk
      simp only [clauseRails, List.getElem_cons_succ, List.take_succ_cons, List.flatten_cons,
        List.length_append]
      rw [ih (o + c.length) k hk₁]
      refine List.map_congr_left fun j _ => ?_
      ring

/-- The lists of rails of the clauses of a formula, by the number of the clause. -/
theorem clauseRails_eq (V : ℕ) (Φ : CNF) :
    clauseRails V 0 Φ = (List.range Φ.length).map fun k =>
      (List.range (Φ.getD k []).length).map fun j => V + 2 * ((Φ.take k).flatten.length + j) := by
  refine List.ext_getElem (by rw [length_clauseRails, List.length_map, List.length_range])
    fun k hk hk' => ?_
  have hk₁ : k < Φ.length := by rwa [length_clauseRails] at hk
  rw [getElem_clauseRails V 0 Φ k hk₁, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ hk₁]
  refine List.map_congr_left fun j _ => ?_
  rw [Nat.zero_add]

/-- The occurrences of the clauses before a clause and its own are among all the occurrences. -/
theorem length_flatten_take_add_le (Φ : CNF) {k : ℕ} (hk : k < Φ.length) :
    (Φ.take k).flatten.length + Φ[k].length ≤ Φ.flatten.length := by
  have h1 : (Φ.take (k + 1)).flatten.length = (Φ.take k).flatten.length + Φ[k].length := by
    rw [List.take_succ_eq_append_getElem hk, List.flatten_append, List.length_append,
      List.flatten_singleton]
  have h2 : Φ.flatten.length =
      (Φ.take (k + 1)).flatten.length + (Φ.drop (k + 1)).flatten.length := by
    conv_lhs => rw [← List.take_append_drop (k + 1) Φ]
    rw [List.flatten_append, List.length_append]
  omega

/-! ## The blocks of the operators -/

/-- The blocks of the operators that make the blocks of the variables. -/
theorem lt_of_mem_rootOps {V B : ℕ} (hV : V ≤ B) :
    ∀ op ∈ rootOps V, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2) := by
  intro op hop
  obtain ⟨v, hv, hop⟩ := List.mem_flatMap.1 hop
  have := List.mem_range.1 hv
  simp only [Fin.isValue, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> simp <;> omega

/-- The blocks of the operators of an occurrence. -/
theorem lt_of_mem_occOps {V o B : ℕ} {l : ℕ × Bool} (hl : l.1 < V) (ho : V + 2 * o + 1 < B) :
    ∀ op ∈ occOps V o l, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2) := by
  obtain ⟨v, b⟩ := l
  have hv : v < V := hl
  cases b <;> simp [occOps] <;> omega

/-- The blocks of the operators that close blocks. -/
theorem lt_of_mem_discardOps {bs : List ℕ} {B : ℕ} (hbs : ∀ b ∈ bs, b < B) :
    ∀ op ∈ discardOps bs, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2) := by
  intro op hop
  obtain ⟨b, hb, hop⟩ := List.mem_flatMap.1 hop
  have := hbs b hb
  simp only [Fin.isValue, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> simp <;> omega

/-- The blocks of the operators of a clause whose hidden block comes after its rails. -/
theorem lt_of_mem_clauseOps {h B : ℕ} {rails : List ℕ} (hh : h < B) (hr : ∀ r ∈ rails, r < h) :
    ∀ op ∈ clauseOps h rails, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2) := by
  intro op hop
  rcases List.mem_append.1 hop with hop | hop
  · rcases List.mem_append.1 hop with hop | hop
    · simp only [Fin.isValue, List.mem_cons, List.not_mem_nil, or_false] at hop
      subst hop
      simp
      omega
    · obtain ⟨r, hr', hop⟩ := List.mem_flatMap.1 hop
      have := hr r hr'
      simp only [Fin.isValue, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl <;> simp <;> omega
  · refine lt_of_mem_discardOps (fun b hb => ?_) op hop
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hh
    · exact (hr b hb).trans hh

/-- The blocks of the operators of the network of a formula exist, and the two blocks of an
equality or a disjunction differ. -/
theorem lt_of_mem_cnfNet {V : ℕ} {Φ : CNF} (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    ∀ op ∈ (cnfNet V Φ).2, op.2.1 < (cnfNet V Φ).1 ∧
      (6 ≤ op.1.val → op.2.2 < (cnfNet V Φ).1 ∧ op.2.1 ≠ op.2.2) := by
  intro op hop
  change op.2.1 < V + 2 * Φ.flatten.length + Φ.length ∧
    (6 ≤ op.1.val → op.2.2 < V + 2 * Φ.flatten.length + Φ.length ∧ op.2.1 ≠ op.2.2)
  have hroot : ∀ b ∈ List.range V, b < V + 2 * Φ.flatten.length + Φ.length := fun b hb => by
    have := List.mem_range.1 hb
    omega
  rcases List.mem_append.1 hop with hop | hop
  · rcases List.mem_append.1 hop with hop | hop
    · rcases List.mem_append.1 hop with hop | hop
      · exact lt_of_mem_rootOps (by omega) op hop
      · -- the occurrences
        obtain ⟨p, hp, hop⟩ := List.mem_flatMap.1 hop
        obtain ⟨ho, hl⟩ := List.mem_zipIdx_iff_getElem?.1 hp |> fun h =>
          List.getElem?_eq_some_iff.1 h
        have hmem : p.1 ∈ Φ.flatten := hl ▸ List.getElem_mem ho
        obtain ⟨c, hc, hlc⟩ := List.mem_flatten.1 hmem
        exact lt_of_mem_occOps (hΦ c hc p.1 hlc) (by omega) op hop
    · exact lt_of_mem_discardOps hroot op hop
  · -- the clauses
    obtain ⟨p, hp, hop⟩ := List.mem_flatMap.1 hop
    obtain ⟨hk, hrails⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
    have hk₁ : p.2 < Φ.length := by rwa [length_clauseRails] at hk
    refine lt_of_mem_clauseOps (by omega) (fun r hr => ?_) op hop
    rw [← hrails, getElem_clauseRails V 0 Φ p.2 hk₁] at hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    have h1 := List.mem_range.1 hj
    have h2 := length_flatten_take_add_le Φ hk₁
    omega

/-! ## The program -/

section PolyTime

variable {γ : Type} [PCode γ]

/-- The operators of an occurrence are written in polynomial time. -/
theorem polyTime_occOps {V o : γ → ℕ} {l : γ → ℕ × Bool} (hV : PolyTime V) (ho : PolyTime o)
    (hl : PolyTime l) : PolyTime fun c => occOps (V c) (o c) (l c) := by
  unfold occOps
  have h₁ : PolyTime fun c => [((0 : Fin 8), V c + 2 * o c, 0), (6, (l c).1, V c + 2 * o c)] := by
    fun_prop
  have h₂ : PolyTime fun c => [((0 : Fin 8), V c + 2 * o c + 1, 0),
      (6, V c + 2 * o c, V c + 2 * o c + 1), (5, V c + 2 * o c, 0),
      (7, V c + 2 * o c + 1, V c + 2 * o c), (3, V c + 2 * o c, 0),
      (0, V c + 2 * o c + 1, 0), (2, V c + 2 * o c + 1, 0)] := by
    fun_prop
  have h₃ : PolyTime fun c => decide ((l c).2 = true) := by
    have h : PolyTime fun c => (l c).2 := by fun_prop
    exact h.congr fun c => by simp
  exact h₁.append (PolyTime.ite h₃ h₂ (polyTime_const []))

/-- The operators of a clause are written in polynomial time. -/
theorem polyTime_clauseOps {h : γ → ℕ} {rails : γ → List ℕ} (hh : PolyTime h)
    (hr : PolyTime rails) : PolyTime fun c => clauseOps (h c) (rails c) := by
  unfold clauseOps discardOps
  have h₁ : PolyTime fun c => [((1 : Fin 8), h c, 0)] := by fun_prop
  have h₂ := PolyTime.flatMap
    (g := fun c (r : ℕ) => [((7 : Fin 8), h c, r), (4, h c, 0), (4, r, 0)]) (by fun_prop) hr
  have h₃ := PolyTime.flatMap
    (g := fun (_ : γ) (b : ℕ) => [((0 : Fin 8), b, 0), (2, b, 0)]) (by fun_prop) (hh.cons hr)
  exact (h₁.append h₂).append h₃

/-- The network of a formula is written in polynomial time from the number of variables in unary
and the formula. -/
theorem polyTime_cnfNet {V : γ → ℕ} {Φ : γ → CNF}
    (hV : PolyTime fun c => List.replicate (V c) ()) (hΦ : PolyTime Φ) :
    (PolyTime fun c => (cnfNet (V c) (Φ c)).2) ∧
      PolyTime fun c => List.replicate (cnfNet (V c) (Φ c)).1 () := by
  have hVn : PolyTime V := PolyTime.of_unary hV
  have hflat : PolyTime fun c => (Φ c).flatten := hΦ.flatten
  have hL : PolyTime fun c => List.replicate (Φ c).flatten.length () := hflat.length
  have hC : PolyTime fun c => List.replicate (Φ c).length () := hΦ.length
  constructor
  · -- the blocks of the variables
    have hroot : PolyTime fun c => rootOps (V c) :=
      PolyTime.flatMap (g := fun (_ : γ) (v : ℕ) => [((0 : Fin 8), v, 0), (3, v, 0)])
        (by fun_prop) (PolyTime.listRange hV)
    -- the occurrences
    have hocc : PolyTime fun c =>
        (Φ c).flatten.zipIdx.flatMap fun p => occOps (V c) p.2 p.1 := by
      have h := PolyTime.flatMap (g := fun c (p : (ℕ × Bool) × ℕ) => occOps (V c) p.2 p.1)
        (polyTime_occOps (hVn.comp PolyTime.fst') (by fun_prop) (by fun_prop))
        (PolyTime.zip hflat (PolyTime.listRange hL))
      exact h.congr fun c => by rw [List.zipIdx_eq_zip_range', ← List.range_eq_range']
    have hdis : PolyTime fun c => discardOps (List.range (V c)) :=
      PolyTime.flatMap (g := fun (_ : γ) (b : ℕ) => [((0 : Fin 8), b, 0), (2, b, 0)])
        (by fun_prop) (PolyTime.listRange hV)
    -- the clauses: the rails of the clause number `k`, with `k` cut off at the number of clauses
    have hmin : PolyTime fun y : γ × ℕ => List.replicate (min y.2 (Φ y.1).length) () :=
      PolyTime.unaryMin (n := fun y : γ × ℕ => y.2) (b := fun y => (Φ y.1).length) (by fun_prop)
        (hC.comp PolyTime.fst')
    have hΦ' : PolyTime fun y : γ × ℕ => Φ y.1 := hΦ.comp PolyTime.fst'
    have hoff : PolyTime fun y : γ × ℕ =>
        ((Φ y.1).take (min y.2 (Φ y.1).length)).flatten.length :=
      PolyTime.natLength (PolyTime.flatten (PolyTime.take hmin hΦ'))
    have hrails : PolyTime fun y : γ × ℕ =>
        (List.range ((Φ y.1).getD (min y.2 (Φ y.1).length) []).length).map fun j =>
          V y.1 + 2 * (((Φ y.1).take (min y.2 (Φ y.1).length)).flatten.length + j) :=
      PolyTime.map (g := fun (y : γ × ℕ) (j : ℕ) =>
          V y.1 + 2 * (((Φ y.1).take (min y.2 (Φ y.1).length)).flatten.length + j))
        (((hVn.comp PolyTime.fst').comp PolyTime.fst').add
          ((polyTime_const 2).mul ((hoff.comp PolyTime.fst').add PolyTime.snd')))
        (PolyTime.listRange
          (PolyTime.length (PolyTime.listGetD hΦ' hmin (polyTime_const []))))
    have hcl : PolyTime fun c => (clauseRails (V c) 0 (Φ c)).zipIdx.flatMap fun p =>
        clauseOps (V c + 2 * (Φ c).flatten.length + p.2) p.1 := by
      have h := PolyTime.flatMap (g := fun c (k : ℕ) =>
          clauseOps (V c + 2 * (Φ c).flatten.length + k)
            ((List.range ((Φ c).getD (min k (Φ c).length) []).length).map fun j =>
              V c + 2 * (((Φ c).take (min k (Φ c).length)).flatten.length + j)))
        (polyTime_clauseOps
          (((hVn.comp PolyTime.fst').add
            ((polyTime_const 2).mul (PolyTime.natLength (hflat.comp PolyTime.fst')))).add
            PolyTime.snd') hrails)
        (PolyTime.listRange hC)
      refine h.congr fun c => ?_
      rw [clauseRails_eq, List.zipIdx_map_range, List.flatMap_map]
      refine List.flatMap_congr fun k hk => ?_
      rw [min_eq_left (List.mem_range.1 hk).le]
    exact ((hroot.append hocc).append hdis).append hcl
  · -- the number of blocks
    refine ((hV.append (hL.append hL)).append hC).congr fun c => ?_
    change _ = List.replicate (V c + 2 * (Φ c).flatten.length + (Φ c).length) ()
    rw [two_mul, List.replicate_add, List.replicate_add, List.replicate_add]

end PolyTime

end JonesDichotomy
