import Canon.Lemmas.Graph.Transfer.DualRaw
import Canon.Lemmas.Graph.Transfer.NetworkGraph

/-!
# The dual multigraph of the counting network of a formula

The word of the network of a formula (`Graph.Transfer.netWord` of `JonesDichotomy.cnfNet`) on the
row of sites `t b t b … t` has a dual word on the row of the gaps between the sites
(`Graph.Transfer.dualLetter`). This file names the dual word of letters and its multigraph with
classes, every gap starting on a vertex of its own, shows that the multigraph is a planar
instance and that its word is written in polynomial time.

* `Graph.Transfer.netLettersDual`: the dual word of letters of the network of a formula.
* `Graph.Transfer.netGraphDual`: its multigraph with classes.
* `Graph.Transfer.netGraphDual_fst`, `Graph.Transfer.edgesFrom_netLettersDual`: the multigraph
  is the multigraph of the word.
* `Graph.Transfer.isPlanarInstance_toSym_netGraphDual`: it is a planar instance.
* `Graph.Transfer.polyTime_code_netGraphDual`: its word is written in polynomial time.
* `Graph.Transfer.wordValue_netLettersDual_bot`: the value of the dual word in the model of the
  forests, from the action of the word of the network in the model of the connected spanning
  sets.
-/

namespace Graph.Transfer

open Complexity JonesDichotomy Computability

attribute [local instance] Complexity.instPCodeMachineLetter

section Graph

variable {T : Fin 9 → List RawLetter} {r : ℕ}

/-- The network of a formula with a variable has a block, so its row has a gap. -/
theorem neZero_two_mul_fst_cnfNet {V : ℕ} (hV : 0 < V) (Φ : CNF) :
    NeZero (2 * (cnfNet V Φ).1) :=
  ⟨by
    have h : V ≤ (cnfNet V Φ).1 := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    omega⟩

/-- The dual letters of the word of the network lie on the row of the gaps, when the letters of
the cell words lie on the cell as those of the network do and no cell word has a new vertex
over the site `0`. -/
theorem lt_of_mem_map_dualLetter_netWord_cnfNet (hT₀ : ∀ k, ∀ l ∈ T k, l.1 = true → 1 ≤ l.2.1)
    (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
    {V : ℕ} {Φ : CNF} (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    ∀ l ∈ (netWord T (cnfNet V Φ).1 (cnfNet V Φ).2).map dualLetter,
      l.2.1 < 2 * (cnfNet V Φ).1 ∧ (l.1 = false → l.2.1 + 1 < 2 * (cnfNet V Φ).1) := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact dualLetter_lt (fst_lt_of_mem_netWord hT₁ hT₂ (lt_of_mem_cnfNet hΦ) l' hl')
    (one_le_of_mem_netWord hT₀ l' hl')

/-- The dual word of letters of the network of a formula on `V` variables, for a table `T` of
cell words and `r` classes: the row has the gaps between the sites of the network. -/
def netLettersDual (T : Fin 9 → List RawLetter) (r : ℕ) [NeZero r] (V : ℕ) (Φ : CNF)
    [NeZero (2 * (cnfNet V Φ).1)] : List (Letter (Fin (2 * (cnfNet V Φ).1)) (Fin r)) :=
  ((netWord T (cnfNet V Φ).1 (cnfNet V Φ).2).map dualLetter).map
    (RawLetter.toLetter (2 * (cnfNet V Φ).1) r)

/-- The dual multigraph with classes of the network of a formula on `V` variables, for a table
`T` of cell words with classes below `r`: the multigraph of the dual word of the network, every
gap starting on a vertex of its own. -/
def netGraphDual (T : Fin 9 → List RawLetter) (hT₀ : ∀ k, ∀ l ∈ T k, l.1 = true → 1 ≤ l.2.1)
    (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
    (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) {V : ℕ} {Φ : CNF} (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    Classed r :=
  Classed.ofRaw
    (2 * (cnfNet V Φ).1 +
      (((netWord T (cnfNet V Φ).1 (cnfNet V Φ).2).map dualLetter).filter fun l => l.1).length)
    (rawEdgesFrom ((netWord T (cnfNet V Φ).1 (cnfNet V Φ).2).map dualLetter)
      (2 * (cnfNet V Φ).1) id)
    fun _ he => by
      obtain ⟨h1, h2, l, hl, h3⟩ :=
        lt_of_mem_rawEdgesFrom (lt_of_mem_map_dualLetter_netWord_cnfNet hT₀ hT₁ hT₂ hΦ) he
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact ⟨h1, h2, h3 ▸ snd_lt_of_mem_netWord hT l' hl'⟩

variable [NeZero r] (hT₀ : ∀ k, ∀ l ∈ T k, l.1 = true → 1 ≤ l.2.1)
  (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
  (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) {V : ℕ} {Φ : CNF} (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V)
  [NeZero (2 * (cnfNet V Φ).1)]

/-- The dual multigraph of the network has the vertices of the gaps and the new vertices of its
word. -/
theorem netGraphDual_fst :
    (netGraphDual T hT₀ hT₁ hT₂ hT hΦ).1 =
      2 * (cnfNet V Φ).1 + newVertices (netLettersDual T r V Φ) := by
  rw [netLettersDual, newVertices_map_toLetter]
  rfl

/-- The edges of the dual multigraph of the network, as triples of the numbers of the ends and
the class, are the edges that its word adds when every gap starts on the vertex of its own
number. -/
theorem edgesFrom_netLettersDual :
    edgesFrom (netLettersDual T r V Φ) (2 * (cnfNet V Φ).1) (fun i => (i : ℕ)) =
      (netGraphDual T hT₀ hT₁ hT₂ hT hΦ).2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2) := by
  rw [netLettersDual]
  refine (edgesFrom_map_toLetter _ r _
    (lt_of_mem_map_dualLetter_netWord_cnfNet hT₀ hT₁ hT₂ hΦ) _ id).trans ?_
  refine (Classed.map_ofRaw_of_eq _ _ _ (fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2))
    (fun e => (e.1, e.2.1, Fin.ofNat r e.2.2)) fun e => ?_).symm
  rw [Fin.ofNat_val_eq_self]

/-- The letter of a new vertex, or of an edge between a site and the next one in the row, acts
on neighbouring sites. -/
theorem RawLetter.isNeighbour_toLetter_of_imp {m : ℕ} [NeZero m] {l : RawLetter}
    (hl : l.1 = false → l.2.1 + 1 < m) : (l.toLetter m r).IsNeighbour := by
  unfold RawLetter.toLetter
  split_ifs with h
  · exact trivial
  · have h' := hl (by simpa using h)
    refine Or.inl ?_
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt (by omega)]

/-- **The dual multigraph of the network of a formula is a planar instance.** -/
theorem isPlanarInstance_toSym_netGraphDual :
    IsPlanarInstance (netGraphDual T hT₀ hT₁ hT₂ hT hΦ).toSym := by
  refine isPlanarInstance_toSym_of_edgesFrom_val (netLettersDual T r V Φ) (fun l hl => ?_)
    (netGraphDual T hT₀ hT₁ hT₂ hT hΦ) (netGraphDual_fst hT₀ hT₁ hT₂ hT hΦ)
    (edgesFrom_netLettersDual hT₀ hT₁ hT₂ hT hΦ)
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact RawLetter.isNeighbour_toLetter_of_imp
    (lt_of_mem_map_dualLetter_netWord_cnfNet hT₀ hT₁ hT₂ hΦ l' hl').2

include hT₀ hT₁ hT₂ hΦ in
/-- **The value of the dual word of the network.** If the word of the network of a formula, in
the model of the connected spanning sets, sends the partition with one block to `κ` times
itself, then the value of its dual word in the model of the forests, with the two weights of
every class exchanged, on the partition into single gaps is `κ`. -/
theorem wordValue_netLettersDual_bot {K : Type*} [CommSemiring K] (wt : Fin r → K × K) {κ : K}
    (h : wordOp 0 1 wt (netLetters T r V Φ) (Finsupp.single ⊤ 1) = κ • Finsupp.single ⊤ 1) :
    wordValue 1 0 (fun i => (wt i).swap) (netLettersDual T r V Φ) ⊥ = κ :=
  wordValue_map_dualLetter_bot wt _
    (fun l hl => ⟨fst_lt_of_mem_netWord hT₁ hT₂ (lt_of_mem_cnfNet hΦ) l hl,
      one_le_of_mem_netWord hT₀ l hl⟩) h

end Graph

section PolyTime

variable {γ : Type} [PCode γ]

/-- **The word of the dual multigraph of the network is written in polynomial time** from the
number of variables in unary and the formula. -/
theorem polyTime_code_netGraphDual (T : Fin 9 → List RawLetter) {r : ℕ}
    (hT₀ : ∀ k, ∀ l ∈ T k, l.1 = true → 1 ≤ l.2.1)
    (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
    (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) {V : γ → ℕ} {Φ : γ → CNF}
    (hV : PolyTime fun c => List.replicate (V c) ()) (hΦ : PolyTime Φ)
    (h : ∀ c, ∀ cl ∈ Φ c, ∀ l ∈ cl, l.1 < V c) :
    PolyTime fun c => (netGraphDual T hT₀ hT₁ hT₂ hT (h c)).code := by
  have hw : PolyTime fun c =>
      (netWord T (cnfNet (V c) (Φ c)).1 (cnfNet (V c) (Φ c)).2).map dualLetter :=
    PolyTime.map (g := fun _ (l : RawLetter) => dualLetter l)
      (by unfold dualLetter; fun_prop)
      (polyTime_netWord T (polyTime_cnfNet hV hΦ).2 (polyTime_cnfNet hV hΦ).1)
  have hm : PolyTime fun c => List.replicate (2 * (cnfNet (V c) (Φ c)).1) () :=
    ((polyTime_cnfNet hV hΦ).2.append (polyTime_cnfNet hV hΦ).2).congr fun c => by
      rw [List.replicate_append_replicate, two_mul]
  have hn : PolyTime fun c => List.replicate (2 * (cnfNet (V c) (Φ c)).1 +
      (((netWord T (cnfNet (V c) (Φ c)).1 (cnfNet (V c) (Φ c)).2).map dualLetter).filter
        fun l => l.1).length) () :=
    (hm.append (PolyTime.filter (p := fun _ (l : RawLetter) => l.1) (by fun_prop)
      hw).length).congr fun c => by rw [List.replicate_append_replicate]
  have hnat : PolyTime fun l : List ℕ => natListCode l := by
    have hbit : PolyTime Γ'.bit := PolyTime.of_bool _
    have h : PolyTime fun l : List ℕ => l.flatMap fun n =>
        (if n = 0 then [Γ'.bit false] else (n.bits.map Γ'.bit).reverse) ++ [Γ'.comma] := by
      fun_prop
    exact h
  refine (hnat.comp ((PolyTime.of_unary hn).cons
    (PolyTime.flatMap (g := fun _ (e : ℕ × ℕ × ℕ) => [e.1, e.2.1, e.2.2]) (by fun_prop)
      (polyTime_rawEdgesFrom_id hm hw fun c =>
        lt_of_mem_map_dualLetter_netWord_cnfNet hT₀ hT₁ hT₂ (h c))))).congr fun c => ?_
  exact (Classed.code_ofRaw _ _ _).symm

end PolyTime

end Graph.Transfer

