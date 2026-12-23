import Canon.Lemmas.Graph.Transfer.Potts

/-!
# The value of a word of letters on the partition into single sites

When every site of the row `Fin m` starts on its own vertex, a word of letters builds the
multigraph with the `m` vertices of the sites, the new vertices of the word, and the edges
`Graph.Transfer.edgesFrom w m fun s => s`. The value of the word on the partition into single
sites is then a sum over the sets of edges of this multigraph:

* `Graph.Transfer.wordValue_bot_eq_tutteSum`: `c ^ (k - 1)` times the Tutte sum at
  `(c + 1, d + 1)`, `k` the number of components;
* `Graph.Transfer.wordValue_bot_eq_prod_mul_pottsForest`: at `(1, 0)`, the product of the
  weights of absence times the sum over the forests `Graph.Classed.pottsForest 0`.
-/

namespace Graph

namespace Transfer

open Finset

variable {m r : ℕ} [NeZero m]

/-- **The transfer formula from single sites.** Let `w` be a word of letters, with labels in
`Fin r`, over the row `Fin m` of sites, and `G` the multigraph with classes that it builds when
the site `s` starts on the vertex `s`. The value of `w` at `(c, d)` on the partition into
single sites is `c ^ (k - 1)`, `k` the number of components of `G`, times the Tutte sum of `G`
at `(c + 1, d + 1)` with the pairs of weights of the classes. -/
theorem wordValue_bot_eq_tutteSum {R : Type*} [CommRing R] (c d : R) (wt : Fin r → R × R)
    (w : List (Letter (Fin m) (Fin r))) (G : Classed r) (hn : G.1 = m + newVertices w)
    (hG : edgesFrom w m (fun s => (s : ℕ)) =
      G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    wordValue c d wt w ⊥ = c ^ (edgeListComponents G.edges univ - 1) *
      tutteSum (c + 1) (d + 1) G.edges (G.weight wt) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : NeZero G.1 := ⟨by omega⟩
  have hinj : Function.Injective fun s : Fin m => (id (Fin.ofNat G.1 (s : ℕ)) : Fin G.1) := by
    intro s t h
    have h' := congrArg Fin.val h
    simp only [id, Fin.val_ofNat] at h'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext h'
  have h := twoWeightSum_edgesFrom c d wt w m (fun s => (s : ℕ)) (id : Fin G.1 → Fin G.1) 0
    hn.symm (fun s => s.isLt) (fun v _ u => Iff.rfl)
    (by
      have h1 : (univ.image fun s : Fin m => (id (Fin.ofNat G.1 (s : ℕ)) : Fin G.1)).card =
          m := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      rw [image_id, card_univ, Fintype.card_fin, h1]
      omega)
  have hbot : Setoid.ker (fun s : Fin m => (id (Fin.ofNat G.1 (s : ℕ)) : Fin G.1)) = ⊥ :=
    Setoid.ker_eq_bot_iff.2 hinj
  have hmap : ((edgesFrom w m fun s => (s : ℕ)).map fun e =>
      (Fin.ofNat G.1 e.1, Fin.ofNat G.1 e.2.1)) = G.edges := by
    rw [hG, List.map_map, Classed.edges]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, Fin.ofNat_val_eq_self]
  have hw : posWeight wt (edgesFrom w m fun s => (s : ℕ)) = G.weight wt := by
    funext k
    rw [posWeight, Classed.weight, hG, List.getElem?_map, Option.map_map]
    rfl
  rw [hbot, pow_zero, one_mul, hmap, hw] at h
  rw [← h, twoWeightSum_id_eq_tutteSum]

/-- **The transfer formula for the sum over the forests.** Let `w` be a word of letters, with
labels in `Fin r`, over the row `Fin m` of sites, every label with a nonzero weight of absence,
and `G` the multigraph with classes that it builds when the site `s` starts on the vertex `s`.
The value of `w` at `(1, 0)` on the partition into single sites is the product of the weights
of absence of the edges times the sum over the forests of `G` of the quotients of the two
weights of the classes of their edges. -/
theorem wordValue_bot_eq_prod_mul_pottsForest {K : Type*} [Field K] (wt : Fin r → K × K)
    (hwt : ∀ x, (wt x).2 ≠ 0) (w : List (Letter (Fin m) (Fin r))) (G : Classed r)
    (hn : G.1 = m + newVertices w)
    (hG : edgesFrom w m (fun s => (s : ℕ)) =
      G.2.map fun e => ((e.1.1 : ℕ), (e.1.2 : ℕ), e.2)) :
    wordValue 1 0 wt w ⊥ = (∏ i : Fin G.edges.length, G.weight (fun x => (wt x).2) i) *
      G.pottsForest 0 fun x => (wt x).1 / (wt x).2 := by
  have h := Classed.tutteSum_eq_pow_mul_pottsForest (1 + 1) (0 + 1)
    (fun x => (wt x).1 / (wt x).2) G
  simp only [add_sub_cancel_right, one_pow, one_mul, mul_zero] at h
  rw [wordValue_bot_eq_tutteSum 1 0 wt w G hn hG, one_pow, one_mul, weight_eq_mul_div wt hwt G,
    tutteSum_mul, h]

end Transfer

end Graph
