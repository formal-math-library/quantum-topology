import Canon.Lemmas.Graph.Cable.ValueOne

/-!
# Products over the edges of the first cable of a code

The first cable `Graph.Cable.ofCode D` of the code of a diagram with `n` crossings has `2 * n`
arcs, of the class `0`, and at every crossing one corner edge of each of the classes `1`, `2`,
`3`, `4`. So the product over its edges of a function `F` of the classes is
`(F 0 ^ 2 * F 1 * F 2 * F 3 * F 4) ^ n`: the constant between the Potts sums of the two cables
is a power of a constant of the weights.

* `Graph.Cable.two_mul_card_filter_lt`: the darts smaller than their partner under a pairing
  without fixed points are half of all darts.
* `Graph.Cable.card_filter_lt_edgeFin`: the arcs are `2 * n`.
* `Graph.Cable.prod_classFin`: the product over the corner edges.
* `Graph.Cable.prod_map_snd_ofCode`: the product over the list of all edges.
-/

namespace Graph.Cable

open Diagram

variable {R : Type*} [CommRing R]

/-- The darts that are smaller than their partner under a pairing without fixed points are
half of all darts. -/
theorem two_mul_card_filter_lt {N : ℕ} {ε : Fin N → Fin N} (hε : ∀ d, ε (ε d) = d)
    (hε' : ∀ d, ε d ≠ d) : 2 * (Finset.univ.filter fun d => d < ε d).card = N := by
  have hinj : Function.Injective ε := fun x y hxy => by rw [← hε x, hxy, hε]
  have himage : (Finset.univ.filter fun d => d < ε d).image ε =
      (Finset.univ.filter fun d => d < ε d)ᶜ := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, not_lt]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [hε]
      exact he.le
    · intro hd
      exact ⟨ε d, by rw [hε]; exact lt_of_le_of_ne hd (hε' d), hε d⟩
  have hcard := Finset.card_image_of_injective (Finset.univ.filter fun d => d < ε d) hinj
  rw [himage, Finset.card_compl, Fintype.card_fin] at hcard
  have hle : (Finset.univ.filter fun d => d < ε d).card ≤ N := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun d : Fin N => d < ε d)
  omega

/-- The arcs of a code with `n` crossings, each listed at its dart with the smaller number,
are `2 * n`. -/
theorem card_filter_lt_edgeFin (D : PD) :
    (Finset.univ.filter fun d => d < edgeFin D d).card = 2 * D.numCrossings := by
  have h := two_mul_card_filter_lt (ε := edgeFin D)
    (fun d => by simp only [edgeFin, Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply])
    (fun d h => D.edge_ne (D.dartEquiv.symm d) (by
      have := congrArg D.dartEquiv.symm h
      simpa only [edgeFin, Equiv.symm_apply_apply] using this))
  omega

/-- The product of a function of the classes over the corner edges of the first cable of a
code with `n` crossings: every crossing has one corner edge of each of the classes `1`, `2`,
`3`, `4`. -/
theorem prod_classFin (D : PD) (F : Fin 5 → R) :
    ∏ d : Fin (4 * D.numCrossings), F (classFin D d) =
      (F 1 * F 2 * F 3 * F 4) ^ D.numCrossings := by
  rw [← Fintype.prod_equiv D.dartEquiv
    (fun d => F (cornerClass (D.isOver d) (PD.dartNumber d))) (fun i => F (classFin D i))
    (fun d => by simp only [classFin, Equiv.symm_apply_apply, PD.coe_dartEquiv]),
    D.prod_dart_eq_prod_crossing]
  have h : ∀ c : D.Crossing,
      F (cornerClass (D.isOver (c, 0)) (PD.dartNumber (c, 0))) *
        F (cornerClass (D.isOver (c, 1)) (PD.dartNumber (c, 1))) *
        F (cornerClass (D.isOver (c, 2)) (PD.dartNumber (c, 2))) *
        F (cornerClass (D.isOver (c, 3)) (PD.dartNumber (c, 3))) = F 1 * F 2 * F 3 * F 4 := by
    intro c
    rcases cornerClass_crossing D c with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
    · rw [e0, e1, e2, e3]
      ring
    · rw [e0, e1, e2, e3]
      ring
  rw [Finset.prod_congr rfl fun c _ => h c, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The product of a function of the classes over the edges of the first cable of a code with
`n` crossings: `2 * n` arcs of the class `0` and, at every crossing, one corner edge of each of
the classes `1`, `2`, `3`, `4`. -/
theorem prod_map_snd_ofCode (D : PD) (F : Fin 5 → R) :
    ((ofCode D).2.map fun e => F e.2).prod =
      (F 0 ^ 2 * F 1 * F 2 * F 3 * F 4) ^ D.numCrossings := by
  refine (prod_map_graph (edgeFin D) (rotFin D) 0 (classFin D) fun e => F e.2).trans ?_
  change (∏ _d ∈ Finset.univ.filter (fun d => d < edgeFin D d), F 0) *
    ∏ d, F (classFin D d) = _
  rw [Finset.prod_const, card_filter_lt_edgeFin, prod_classFin, pow_mul, ← mul_pow]
  ring

end Graph.Cable
