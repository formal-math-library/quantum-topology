import Canon.Lemmas.Jacobi.ConwayState.Check

/-!
# The state sum of closed diagrams satisfies the IHX relation

For an edge that joins the slots `0` of two trivalent vertices `v` and `w`, the state sum of the
diagram is the sum of the state sums of the two diagrams in which the slot `2` of `v` has
exchanged its partner with the slot `1`, respectively `2`, of `w`. The states are grouped by
their values away from `v` and `w`; in each group the twelve boundary walks differ by
permutations of the six slots of `v` and `w`, and the relation is checked for all permutations of
these slots in place of the rest of the diagram.
-/

namespace Jacobi

namespace ConwayCheck

open Equiv CycleCheck

/-- The transposition of two numbers. -/
def swapCode (p q y : ℕ) : ℕ :=
  if y = p then q else if y = q then p else y

/-- The exchange of two slots corresponds, on numbers, to `swapCode`. -/
theorem code_swap {m : ℕ} (a b x : Fin m × Fin 3) :
    code (swap a b x) = swapCode (code a) (code b) (code x) := by
  unfold swapCode
  by_cases hxa : x = a
  · rw [hxa, swap_apply_left, if_pos rfl]
  · by_cases hxb : x = b
    · rw [hxb, swap_apply_right, if_neg fun h => hxa (hxb ▸ (code_injective h)), if_pos rfl]
    · rw [swap_apply_of_ne_of_ne hxa hxb, if_neg fun h => hxa (code_injective h),
        if_neg fun h => hxb (code_injective h)]

/-- The signed count of the states `t` of `m ≥ 1` vertices for which
`post * flipRot t * pre * R` is one cycle, computed on numbers. -/
theorem sum_mul_flip_mul_eq_sum_range {m : ℕ} [NeZero m] (R : Perm (Fin m × Fin 3))
    (tab : List ℕ) (htab : ∀ x, code (R x) = tab.getD (code x) 0)
    (post pre : Perm (Fin m × Fin 3)) (postC preC : ℕ → ℕ)
    (hpost : ∀ x, code (post x) = postC (code x)) (hpre : ∀ x, code (pre x) = preC (code x)) :
    ∑ t : Fin m → Bool,
        (if ∀ x y, (post * flipRot t * pre * R).SameCycle x y then flipSign t else 0) =
      ∑ c ∈ Finset.range (2 ^ m),
        (if oneCycle (m * 3)
            (fun y => postC (rotCode (fun u => c.testBit u) (preC (tab.getD y 0)))) = true
          then signCode m c else 0) := by
  have hiff : ∀ t : Fin m → Bool, (∀ x y, (post * flipRot t * pre * R).SameCycle x y) ↔
      oneCycle (m * 3) (fun y => postC (rotCode (stateFun t) (preC (tab.getD y 0)))) = true := by
    intro t
    have h := forall_sameCycle_iff_oneCycle (post * flipRot t * pre * R) code code_injective
      (fun y => postC (rotCode (stateFun t) (preC (tab.getD y 0))))
      (fun x => by
        rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hpost, code_flipRot, hpre, htab])
      ((0 : Fin m), (0 : Fin 3)) (by simp [code])
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [sum_bool_fun_eq_sum_range]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_range] at hc
  rw [← stateFun_testBit hc, ← flipSign_testBit]
  exact if_congr (hiff _) rfl rfl

/-- The test of the IHX relation for the permutation of the six slots with table `tab`. -/
def ihxBalance (tab : List ℕ) : Bool :=
  decide (∑ c ∈ Finset.range (2 ^ 2),
      (if oneCycle (2 * 3) (fun y => id (rotCode (fun u => c.testBit u)
        (id (tab.getD y 0)))) = true then signCode 2 c else 0)
    - ∑ c ∈ Finset.range (2 ^ 2),
      (if oneCycle (2 * 3) (fun y => swapCode 2 4 (rotCode (fun u => c.testBit u)
        (swapCode 0 5 (tab.getD y 0)))) = true then signCode 2 c else 0)
    - ∑ c ∈ Finset.range (2 ^ 2),
      (if oneCycle (2 * 3) (fun y => swapCode 2 5 (rotCode (fun u => c.testBit u)
        (swapCode 0 3 (tab.getD y 0)))) = true then signCode 2 c else 0) = 0)

/-- The three terms of the IHX relation at an edge between two vertices have state sums that
cancel, for every table of the four free slots. -/
theorem ihx_check :
    (List.permutations' [0, 2, 3, 5]).all
      (fun p => ihxBalance [4, p.getD 0 0, p.getD 1 0, 1, p.getD 2 0, p.getD 3 0]) = true := by
  decide +kernel

/-- **IHX for permutations of six slots.** Let `R` be a permutation of the slots of two vertices
with the values of a boundary walk when the slots `0` of the two are joined by an edge and both
are in the state `true`. Then the signed count of the states `t` for which `flipRot t * R` is
one cycle is the sum of the two signed counts for the permutations in which the slot `2` of the
first vertex has exchanged its partner with the slot `1`, respectively `2`, of the second. -/
theorem sum_flip_ihx (R : Perm (Fin 2 × Fin 3)) (h0 : R (0, 0) = (1, 1))
    (h1 : R (1, 0) = (0, 1)) :
    ∑ t : Fin 2 → Bool, (if ∀ x y, (flipRot t * R).SameCycle x y then flipSign t else 0) =
      ∑ t : Fin 2 → Bool, (if ∀ x y,
          (swap ((0 : Fin 2), (2 : Fin 3)) (1, 1) * flipRot t * swap ((0 : Fin 2), (0 : Fin 3))
            (1, 2) * R).SameCycle x y then flipSign t else 0) +
        ∑ t : Fin 2 → Bool, (if ∀ x y,
          (swap ((0 : Fin 2), (2 : Fin 3)) (1, 2) * flipRot t * swap ((0 : Fin 2), (0 : Fin 3))
            (1, 0) * R).SameCycle x y then flipSign t else 0) := by
  have hperm : [code (R (0, 1)), code (R (0, 2)), code (R (1, 1)), code (R (1, 2))] ∈
      List.permutations' [0, 2, 3, 5] := by
    rw [List.mem_permutations']
    exact map_perm_of_pinned code code_injective R [((0, 0), (1, 1)), ((1, 0), (0, 1))]
      (by simp [h0, h1]) [(0, 1), (0, 2), (1, 1), (1, 2)] [0, 2, 3, 5] (by decide) (by decide)
      (by decide) (by decide)
  have hbal := of_decide_eq_true (List.all_eq_true.mp ihx_check _ hperm)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hbal
  have htab : ∀ x, code (R x) = [4, code (R (0, 1)), code (R (0, 2)), 1, code (R (1, 1)),
      code (R (1, 2))].getD (code x) 0 := by
    rintro ⟨u, i⟩
    fin_cases u <;> fin_cases i <;> simp [code, h0, h1]
  have e0 := sum_mul_flip_mul_eq_sum_range R _ htab 1 1 id id (fun _ => rfl) (fun _ => rfl)
  have e1 := sum_mul_flip_mul_eq_sum_range R _ htab (swap ((0 : Fin 2), (2 : Fin 3)) (1, 1))
    (swap ((0 : Fin 2), (0 : Fin 3)) (1, 2)) (swapCode 2 4) (swapCode 0 5)
    (fun x => code_swap _ _ x) (fun x => code_swap _ _ x)
  have e2 := sum_mul_flip_mul_eq_sum_range R _ htab (swap ((0 : Fin 2), (2 : Fin 3)) (1, 2))
    (swap ((0 : Fin 2), (0 : Fin 3)) (1, 0)) (swapCode 2 5) (swapCode 0 3)
    (fun x => code_swap _ _ x) (fun x => code_swap _ _ x)
  simp only [one_mul, mul_one] at e0
  rw [e0, e1, e2]
  linarith [hbal]

end ConwayCheck

namespace TangleDiagram

open Equiv ConwayCheck

variable (D : TangleDiagram Unit)

/-- The state sum of the diagram in which the slot `2` of `v` and the slot `j` of `w` have
exchanged their partners is the state sum of the diagram for the conjugate pairing. -/
theorem conwayState_ihxSwap (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    (D.ihxSwap v w j hD hj).conwayState =
      D.stateSumOf (swap (Sum.inl (v, 2)) (Sum.inl (w, j)) * D.graph.pair *
        (swap (Sum.inl (v, 2)) (Sum.inl (w, j)))⁻¹) :=
  rfl

/-- **IHX.** The state sum satisfies the IHX relation. -/
theorem conwayState_ihx (v w : D.V) (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) :
    D.conwayState = (D.ihxSwap v w 1 hD (by decide)).conwayState
      + (D.ihxSwap v w 2 hD (by decide)).conwayState := by
  have hD' : D.graph.pair (Sum.inl (w, 0)) = Sum.inl (v, 0) := by
    rw [← hD, D.graph.pair_pair]
  let vert : Fin 2 ↪ D.V := ⟨![v, w], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hvw
    · exact absurd hab.symm hvw
    · rfl⟩
  have he : ∀ (u : Fin 2) (i : Fin 3),
      D.slotEmb vert (fun _ => 0) (u, i) = Sum.inl (vert u, i) := fun u i => by
    rw [slotEmb_apply, zero_add]
  have hswap : ∀ (j : Fin 3) (s : D.V → Bool) (t : Fin 2 → Bool),
      (∀ x y, (D.ribbonRot (Function.extend vert t s) *
        (swap (Sum.inl (v, 2)) (Sum.inl (w, j)) * D.graph.pair *
          (swap (Sum.inl (v, 2)) (Sum.inl (w, j)))⁻¹)).SameCycle x y) ↔
      ∀ x y, ((swap ((0 : Fin 2), (2 : Fin 3)) (1, j) * flipRot t *
          swap ((0 : Fin 2), (0 : Fin 3)) (1, j + 1)).viaEmbedding (D.slotEmb vert fun _ => 0) *
        (D.ribbonRot (Function.extend vert (fun _ => true) s) * D.graph.pair)).SameCycle x y := by
    intro j s t
    set g := swap (Sum.inl (v, 2) : HalfEdge D.V D.L) (Sum.inl (w, j)) with hg
    set ρ₀ := D.ribbonRot (Function.extend vert (fun _ => true) s) with hρ₀
    have h1 : D.ribbonRot (Function.extend vert t s) * (g * D.graph.pair * g⁻¹) =
        g * (g * D.ribbonRot (Function.extend vert t s) * g * D.graph.pair) * g⁻¹ := by
      have hgg : g * g = 1 := swap_mul_self _ _
      rw [show g * (g * D.ribbonRot (Function.extend vert t s) * g * D.graph.pair) * g⁻¹ =
        (g * g) * D.ribbonRot (Function.extend vert t s) * (g * D.graph.pair * g⁻¹) by
          simp only [mul_assoc], hgg, one_mul]
    have hv2 : ρ₀ (Sum.inl (v, 2)) = Sum.inl (v, 0) := by
      rw [hρ₀, ribbonRot_apply_inl, show v = vert 0 from rfl, vert.injective.extend_apply,
        if_pos rfl, finRotate_apply]
      rfl
    have hwj : ρ₀ (Sum.inl (w, j)) = Sum.inl (w, j + 1) := by
      rw [hρ₀, ribbonRot_apply_inl, show w = vert 1 from rfl, vert.injective.extend_apply,
        if_pos rfl, finRotate_apply]
    have h2 : g * D.ribbonRot (Function.extend vert t s) * g * D.graph.pair =
        (swap ((0 : Fin 2), (2 : Fin 3)) (1, j) * flipRot t *
          swap ((0 : Fin 2), (0 : Fin 3)) (1, j + 1)).viaEmbedding (D.slotEmb vert fun _ => 0) *
        (ρ₀ * D.graph.pair) := by
      rw [D.ribbonRot_extend vert (fun _ => 0) s t, ← hρ₀, Perm.viaEmbedding_mul,
        Perm.viaEmbedding_mul, Perm.viaEmbedding_swap, Perm.viaEmbedding_swap, he, he, he, he]
      change g * (_ * ρ₀) * g * _ = g * _ * swap (Sum.inl (v, 0)) (Sum.inl (w, j + 1)) * _
      have h3 : ρ₀ * g = swap (ρ₀ (Sum.inl (v, 2))) (ρ₀ (Sum.inl (w, j))) * ρ₀ :=
        Equiv.mul_swap_eq_swap_mul ρ₀ _ _
      rw [hv2, hwj] at h3
      simp only [mul_assoc]
      rw [← mul_assoc ρ₀ g, h3, mul_assoc]
    rw [h1, Perm.forall_sameCycle_conj, h2]
  have key := D.sum_stateSumOf_eq_zero_of_local (J := Fin 3) vert (fun _ => 0)
    [((0, 0), (1, 1)), ((1, 0), (0, 1))] ![1, -1, -1]
    ![fun t => flipRot t,
      fun t => swap ((0 : Fin 2), (2 : Fin 3)) (1, 1) * flipRot t *
        swap ((0 : Fin 2), (0 : Fin 3)) (1, 2),
      fun t => swap ((0 : Fin 2), (2 : Fin 3)) (1, 2) * flipRot t *
        swap ((0 : Fin 2), (0 : Fin 3)) (1, 0)]
    ![D.graph.pair,
      swap (Sum.inl (v, 2)) (Sum.inl (w, 1)) * D.graph.pair *
        (swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))⁻¹,
      swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) * D.graph.pair *
        (swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))⁻¹]
    D.graph.pair ?_ ?_ ?_
  · rw [Fin.sum_univ_three] at key
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at key
    rw [conwayState_eq_stateSumOf, conwayState_ihxSwap, conwayState_ihxSwap]
    linarith
  · intro j s t
    fin_cases j
    · change (∀ x y, (D.ribbonRot (Function.extend vert t s) * D.graph.pair).SameCycle x y) ↔
        ∀ x y, ((flipRot t).viaEmbedding (D.slotEmb vert fun _ => 0) *
          (D.ribbonRot (Function.extend vert (fun _ => true) s) * D.graph.pair)).SameCycle x y
      rw [D.ribbonRot_extend vert (fun _ => 0) s t, mul_assoc]
    · exact hswap 1 s t
    · exact hswap 2 s t
  · intro R hR
    have h0 := hR ((0, 0), (1, 1)) (by simp)
    have h1 := hR ((1, 0), (0, 1)) (by simp)
    have hneg : ∀ (P : Prop) [Decidable P] (a : ℤ),
        (if P then -a else 0) = -(if P then a else 0) := by
      intro P _ a
      split_ifs <;> simp
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_mul, neg_mul, hneg, Finset.sum_neg_distrib]
    have := sum_flip_ihx R h0 h1
    linarith
  · intro s hs p hp
    have hsv : s v = true := hs 0
    have hsw : s w = true := hs 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change D.ribbonFace s (Sum.inl (v, 0 + 0)) = Sum.inl (w, 0 + 1)
      exact D.ribbonFace_apply_of_pair s hD hsw
    · change D.ribbonFace s (Sum.inl (w, 0 + 0)) = Sum.inl (v, 0 + 1)
      exact D.ribbonFace_apply_of_pair s hD' hsv

end TangleDiagram

end Jacobi
