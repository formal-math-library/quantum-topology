import Canon.Lemmas.Complexity.NumberField.Lagrange
import Canon.Lemmas.Graph.Classed.Raw
import Canon.Lemmas.Graph.Transfer.NetworkWordProgram
import Canon.Lemmas.Graph.Transfer.Planar
import Canon.Lemmas.Graph.Transfer.WordGraph
import Canon.Lemmas.JonesCounting.Post

/-!
# The multigraph of the counting network of a formula

For a table of cell words, the word of the network of a formula in conjunctive normal form
(`Graph.Transfer.netWord` of `JonesDichotomy.cnfNet`) is a word of letters on a row of sites,
and its multigraph is a multigraph with classes of edges. This file names both, shows that the
multigraph is a planar instance whose word is written in polynomial time, and computes the
product of the factors of the operators of the network.

* `Graph.Transfer.netLetters`: the word of letters of the network of a formula.
* `Graph.Transfer.netGraph`: its multigraph with classes.
* `Graph.Transfer.netGraph_fst`, `Graph.Transfer.wordEdges_netLetters`: the multigraph is the
  multigraph of the word.
* `Graph.Transfer.cut_notMem_netLetters`: every letter of the word adds an edge.
* `Graph.Transfer.isPlanarInstance_toSym_netGraph`: it is a planar instance.
* `Graph.Transfer.polyTime_code_netGraph`: its word is written in polynomial time.
* `Graph.Transfer.fieldPolyTime_prod_map_fst`: the product of the factors of the kinds of a
  list of code operators is computed in polynomial time.
-/

namespace Graph.Transfer

open Complexity JonesDichotomy Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The word of letters of the network of a formula on `V` variables, for a table `T` of cell
words and `r` classes: the row has the sites `t b t b … t` of the blocks of the network. -/
def netLetters (T : Fin 9 → List RawLetter) (r : ℕ) [NeZero r] (V : ℕ) (Φ : CNF) :
    List (Letter (Fin (2 * (cnfNet V Φ).1 + 1)) (Fin r)) :=
  (netWord T (cnfNet V Φ).1 (cnfNet V Φ).2).map
    (RawLetter.toLetter (2 * (cnfNet V Φ).1 + 1) r)

/-- The multigraph with classes of the network of a formula on `V` variables, for a table `T`
of cell words with classes below `r`: the multigraph of the word of the network. -/
def netGraph (T : Fin 9 → List RawLetter) {r : ℕ} (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) (V : ℕ)
    (Φ : CNF) : Classed r :=
  Classed.ofRaw (rawVertices (netWord T (cnfNet V Φ).1 (cnfNet V Φ).2))
    (rawEdges (netWord T (cnfNet V Φ).1 (cnfNet V Φ).2))
    (lt_of_mem_rawEdges_of_forall (snd_lt_of_mem_netWord hT))

section Graph

variable {T : Fin 9 → List RawLetter} {r : ℕ} [NeZero r]

/-- The multigraph of the network has the vertices of the multigraph of its word. -/
theorem netGraph_fst (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) (V : ℕ) (Φ : CNF) :
    (netGraph T hT V Φ).1 = wordVertices (netLetters T r V Φ) :=
  (wordVertices_map_toLetter _ r _).symm

/-- The word of letters of the network has no letter that makes a new vertex without an
edge. -/
theorem cut_notMem_netLetters (T : Fin 9 → List RawLetter) (r : ℕ) [NeZero r] (V : ℕ) (Φ : CNF)
    (i : Fin (2 * (cnfNet V Φ).1 + 1)) : Letter.cut i ∉ netLetters T r V Φ := by
  intro h
  obtain ⟨l, -, hl⟩ := List.mem_map.1 h
  unfold RawLetter.toLetter at hl
  split_ifs at hl

/-- The letters of the word of the network lie on the row, when the letters of the cell words
of one bit lie at the sites `0`, `1` and those of the other cell words before the last tooth of
the cell. -/
theorem fst_succ_lt_of_mem_netWord_cnfNet (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1)
    (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3) {V : ℕ} {Φ : CNF} (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    ∀ l ∈ netWord T (cnfNet V Φ).1 (cnfNet V Φ).2, l.2.1 + 1 < 2 * (cnfNet V Φ).1 + 1 :=
  fun l hl => Nat.succ_lt_succ (fst_lt_of_mem_netWord hT₁ hT₂ (lt_of_mem_cnfNet hΦ) l hl)

/-- The edges of the multigraph of the network, as triples of the numbers of the ends and the
class, are the edges of the multigraph of its word. -/
theorem wordEdges_netLetters (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1)
    (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3) (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) {V : ℕ} {Φ : CNF}
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    wordEdges (netLetters T r V Φ) =
      (netGraph T hT V Φ).2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2) := by
  rw [netLetters, wordEdges_map_toLetter _ r _ (fst_succ_lt_of_mem_netWord_cnfNet hT₁ hT₂ hΦ)]
  refine (Classed.map_ofRaw_of_eq _ _ _ (fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2))
    (fun e => (e.1, e.2.1, Fin.ofNat r e.2.2)) fun e => ?_).symm
  rw [Fin.ofNat_val_eq_self]

/-- The letter of an edge between two neighbouring sites of the row, or of a new vertex, acts
on neighbouring sites. -/
theorem RawLetter.isNeighbour_toLetter {m : ℕ} [NeZero m] {l : RawLetter}
    (hl : l.2.1 + 1 < m) : (l.toLetter m r).IsNeighbour := by
  unfold RawLetter.toLetter
  split_ifs
  · exact trivial
  · refine Or.inl ?_
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega)]

/-- **The multigraph of the network of a formula is a planar instance.** -/
theorem isPlanarInstance_toSym_netGraph (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1)
    (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3) (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) {V : ℕ} {Φ : CNF}
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) : IsPlanarInstance (netGraph T hT V Φ).toSym := by
  refine isPlanarInstance_toSym_of_wordEdges (netLetters T r V Φ) (fun l hl => ?_)
    (netGraph T hT V Φ) (netGraph_fst hT V Φ) (wordEdges_netLetters hT₁ hT₂ hT hΦ)
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact RawLetter.isNeighbour_toLetter (fst_succ_lt_of_mem_netWord_cnfNet hT₁ hT₂ hΦ l' hl')

end Graph

section PolyTime

variable {γ : Type} [PCode γ]

/-- **The word of the multigraph of the network is written in polynomial time** from the number
of variables in unary and the formula. -/
theorem polyTime_code_netGraph (T : Fin 9 → List RawLetter) {r : ℕ}
    (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) {V : γ → ℕ} {Φ : γ → CNF}
    (hV : PolyTime fun c => List.replicate (V c) ()) (hΦ : PolyTime Φ) :
    PolyTime fun c => (netGraph T hT (V c) (Φ c)).code := by
  have hw : PolyTime fun c =>
      netWord T (cnfNet (V c) (Φ c)).1 (cnfNet (V c) (Φ c)).2 :=
    polyTime_netWord T (polyTime_cnfNet hV hΦ).2 (polyTime_cnfNet hV hΦ).1
  have hnat : PolyTime fun l : List ℕ => natListCode l := by
    have hbit : PolyTime Γ'.bit := PolyTime.of_bool _
    have h : PolyTime fun l : List ℕ => l.flatMap fun n =>
        (if n = 0 then [Γ'.bit false] else (n.bits.map Γ'.bit).reverse) ++ [Γ'.comma] := by
      fun_prop
    exact h
  refine (hnat.comp ((PolyTime.of_unary (polyTime_replicate_rawVertices hw)).cons
    (PolyTime.flatMap (g := fun _ (e : ℕ × ℕ × ℕ) => [e.1, e.2.1, e.2.2]) (by fun_prop)
      (polyTime_rawEdges hw)))).congr fun c => ?_
  exact (Classed.code_ofRaw _ _ _).symm

variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}

/-- **The product of the factors of the operators.** For fixed factors `κ` of the eight kinds of
code operators, the product of the factors of the kinds of a list of code operators written in
polynomial time is computed in polynomial time. -/
theorem fieldPolyTime_prod_map_fst (b : Module.Basis (Fin n) ℚ K) (κ : Fin 8 → K)
    {ops : γ → List CodeOp} (hops : PolyTime ops) :
    FieldPolyTime b fun c => ((ops c).map fun op => κ op.1).prod := by
  have hg : FieldPolyTime b fun p : γ × CodeOp =>
      ∏ k : Fin 8, bif decide (p.2.1 = k) then κ k else 1 :=
    FieldPolyTime.finsetProd Finset.univ fun k _ =>
      FieldPolyTime.cond (t := fun p : γ × CodeOp => decide (p.2.1 = k))
        ((PolyTime.of_fin fun j : Fin 8 => decide (j = k)).comp (by fun_prop))
        (FieldPolyTime.const b (κ k)) (FieldPolyTime.const b 1)
  refine (FieldListPolyTime.map (g := fun (_ : γ) (op : CodeOp) =>
    ∏ k : Fin 8, bif decide (op.1 = k) then κ k else 1) hg hops).prod.congr fun c => ?_
  refine congrArg List.prod (List.map_congr_left fun op _ => ?_)
  rw [Finset.prod_eq_single op.1
    (fun k _ h => by rw [decide_eq_false fun h' => h h'.symm, cond_false])
    (fun h => absurd (Finset.mem_univ op.1) h), decide_eq_true rfl, cond_true]

end PolyTime

end Graph.Transfer
