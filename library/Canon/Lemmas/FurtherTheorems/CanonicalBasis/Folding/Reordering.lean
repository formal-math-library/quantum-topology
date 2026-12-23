import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.FoldAlgebra

/-!
# Reorderings of fibres

The strands of one fibre can be reordered by products of crossings. They do not act on the
polynomials in the variables of the levels.

* `FurtherTheorems.CanonicalBasis.IsReordering`: the products of crossings.
* `FurtherTheorems.CanonicalBasis.exists_isReordering`: a rotated sequence of fibres can be reordered.
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup KLRAlgebra QuantumGroup.PositivityRoute

section Lists

open Relation

variable {I : Type*} (C : CartanDatum I)

/-- An exchange of different neighbouring letters of one fibre. -/
def Exchange (L L' : List (FoldVertex C)) : Prop :=
  ∃ A x y B, x.vertex = y.vertex ∧ x ≠ y ∧ L = A ++ x :: y :: B ∧ L' = A ++ y :: x :: B

variable {C}

/-- Exchanges in a part of a list. -/
theorem reflTransGen_exchange_append {L L' : List (FoldVertex C)}
    (h : ReflTransGen (Exchange C) L L') (A B : List (FoldVertex C)) :
    ReflTransGen (Exchange C) (A ++ L ++ B) (A ++ L' ++ B) :=
  h.lift (fun L => A ++ L ++ B) fun _ _ ⟨A', x, y, B', hv, hne, h, h'⟩ =>
    ⟨A ++ A', x, y, B' ++ B, hv, hne, by simp [h], by simp [h']⟩

/-- The last letter of a list in one fibre can be moved to the front. -/
theorem reflTransGen_exchange_cons {l : List (FoldVertex C)} {x : FoldVertex C}
    (h : ∀ y ∈ l, x.vertex = y.vertex ∧ x ≠ y) :
    ReflTransGen (Exchange C) (l ++ [x]) (x :: l) := by
  induction l with
  | nil => exact .refl
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := h y List.mem_cons_self
    have h3 := reflTransGen_exchange_append (ih fun z hz => h z (List.mem_cons_of_mem _ hz)) [y] []
    rw [List.append_nil, List.append_nil] at h3
    exact h3.tail ⟨[], y, x, l, h1.symm, h2.symm, rfl, rfl⟩

/-- A rotated list of one fibre can be reordered. -/
theorem reflTransGen_exchange_ofFn {n : ℕ} {f : Fin n → FoldVertex C} (hf : Function.Injective f)
    (hv : ∀ s t, (f s).vertex = (f t).vertex) :
    ReflTransGen (Exchange C) (List.ofFn fun s => f (finRotate n s)) (List.ofFn f) := by
  cases n with
  | zero => exact .refl
  | succ n =>
    have h : ∀ s : Fin n, finRotate (n + 1) s.castSucc = s.succ := fun s => finRotate_of_lt s.2
    rw [List.ofFn_succ', List.ofFn_succ, List.concat_eq_append, finRotate_last]
    simp only [h]
    refine reflTransGen_exchange_cons fun y hy => ?_
    obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hy
    exact ⟨hv _ _, hf.ne (Fin.succ_ne_zero s).symm⟩

/-- A rotated word of fibres can be reordered. -/
theorem reflTransGen_exchange_foldList (w : List I) :
    ReflTransGen (Exchange C) ((foldList C w).map (rotation C)) (foldList C w) := by
  induction w with
  | nil => exact .refl
  | cons i w ih =>
    have h1 : foldList C (i :: w) = fibre C i ++ foldList C w := List.flatMap_cons
    have h2 : ReflTransGen (Exchange C) ((fibre C i).map (rotation C)) (fibre C i) := by
      rw [fibre, List.map_ofFn]
      exact reflTransGen_exchange_ofFn (f := fun s : Fin (C.d i) => (⟨i, s⟩ : FoldVertex C))
        (fun s t h => by simpa using h) fun _ _ => rfl
    have h3 := reflTransGen_exchange_append h2 [] ((foldList C w).map (rotation C))
    have h4 := reflTransGen_exchange_append ih (fibre C i) []
    rw [h1, List.map_append]
    simp only [List.append_nil, List.nil_append] at h3 h4
    exact h3.trans h4

end Lists

variable {I : Type} [LinearOrder I] (C : CartanDatum I) {N : Multiset (FoldVertex C)}

/-- The products of crossings of different strands of one fibre that lead from the sequence `t` to
the sequence `s`. -/
inductive IsReordering :
    Seq N → Seq N → KLRAlgebra (orientedDatum (k := ℝ) (foldQuiver C)) N → Prop
  | idem (s : Seq N) : IsReordering s s (idem _ s)
  | cross_mul {s t : Seq N} {u : KLRAlgebra (orientedDatum (k := ℝ) (foldQuiver C)) N}
      (h : IsReordering s t u) (a : Fin (Multiset.card N - 1))
      (hv : (s (lo a)).vertex = (s (hi a)).vertex) (hne : s (lo a) ≠ s (hi a)) :
      IsReordering (s.swap a) t (cross _ a s * u)

variable {C} {s t : Seq N} {u : KLRAlgebra (orientedDatum (k := ℝ) (foldQuiver C)) N}

/-- A reordering ends at its sequence. -/
theorem IsReordering.idem_mul (h : IsReordering C s t u) : KLRAlgebra.idem _ s * u = u := by
  cases h with
  | idem => exact idem_mul_idem _ _
  | cross_mul _ a => rw [← mul_assoc, idem_mul_cross]

/-- A reordering has degree `0`. -/
theorem IsReordering.mem (h : IsReordering C s t u) :
    u ∈ grading (unfold C).pairing (orientedDatum (k := ℝ) (foldQuiver C)) N 0 := by
  induction h with
  | idem s => exact idem_mem_grading _ _ _ s
  | @cross_mul s _ _ _ a hv hne ih =>
    have h1 := mul_mem_grading _ _ _ (cross_mem_grading (unfold C).pairing
      (orientedDatum (k := ℝ) (foldQuiver C)) N a s) ih
    rwa [pairing_unfold_of_vertex_eq C hv hne, neg_zero, add_zero] at h1

/-- A reordering does not act on the polynomials in the variables of the levels. -/
theorem IsReordering.operatorEntry_eq_one [Fintype I] (h : IsReordering C s t u) :
    operatorEntry (foldQuiver C) s t u = 1 := by
  induction h with
  | idem s => rw [operatorEntry_idem, if_pos ⟨rfl, rfl⟩]
  | @cross_mul s t u _ a hv hne ih =>
    have h0 : Nat.card ((foldQuiver C).Hom (s (lo a)) (s (hi a))) = 0 := by
      rw [card_foldQuiver, arrows, pairing_unfold_of_vertex_eq C hv hne]
      simp
    rw [operatorEntry_mul, Finset.sum_eq_single s, ih, mul_one, operatorEntry_cross,
      if_pos ⟨rfl, rfl⟩, levelCrossing, if_neg hne, h0, pow_zero, one_smul]
    · intro m _ hm
      rw [operatorEntry_cross, if_neg fun h => hm h.2, zero_mul]
    · exact fun h => absurd (Finset.mem_univ s) h

/-- Exchanges of the letters of a sequence are reorderings. -/
theorem IsReordering.exists_of_exchange (h : IsReordering C s t u) {L : List (FoldVertex C)}
    (hL : Exchange C (List.ofFn s) L) :
    ∃ s', List.ofFn (Subtype.val s') = L ∧ ∃ u', IsReordering C s' t u' := by
  obtain ⟨A, x, y, B, hv, hne, h1, rfl⟩ := hL
  have hlen : Multiset.card N = A.length + B.length + 2 := by
    have h2 := congrArg List.length h1
    rw [List.length_ofFn] at h2
    simp at h2
    omega
  have hget : ∀ b : Fin (Multiset.card N), (A ++ x :: y :: B)[(b : ℕ)]? = some (s b) := fun b => by
    rw [← h1, List.getElem?_ofFn, dif_pos b.2]
  let a : Fin (Multiset.card N - 1) := ⟨A.length, by omega⟩
  have hx : s (lo a) = x := Option.some_injective _ ((hget (lo a)).symm.trans (by simp [lo, a]))
  have hy : s (hi a) = y := Option.some_injective _ ((hget (hi a)).symm.trans (by simp [hi, a]))
  refine ⟨s.swap a, List.ext_getElem? fun n => ?_, _, .cross_mul h a (by rw [hx, hy, hv])
    (by rwa [hx, hy])⟩
  by_cases hn : n < Multiset.card N
  · rw [List.getElem?_ofFn, dif_pos hn]
    change some (s (Equiv.swap (lo a) (hi a) ⟨n, hn⟩)) = _
    by_cases h2 : (⟨n, hn⟩ : Fin _) = lo a
    · obtain rfl : n = A.length := congrArg Fin.val h2
      rw [h2, Equiv.swap_apply_left, hy]
      simp
    by_cases h3 : (⟨n, hn⟩ : Fin _) = hi a
    · obtain rfl : n = A.length + 1 := congrArg Fin.val h3
      rw [h3, Equiv.swap_apply_right, hx]
      simp
    rw [Equiv.swap_apply_of_ne_of_ne h2 h3, ← hget]
    have h4 : n ≠ A.length := fun h => h2 (Fin.ext h)
    have h5 : n ≠ A.length + 1 := fun h => h3 (Fin.ext h)
    rcases lt_or_ge n A.length with h6 | h6
    · rw [List.getElem?_append_left h6, List.getElem?_append_left h6]
    · obtain ⟨k, hk⟩ : ∃ k, n - A.length = k + 2 := ⟨n - A.length - 2, by omega⟩
      rw [List.getElem?_append_right h6, List.getElem?_append_right h6, hk]
      rfl
  · rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- **A rotated sequence of fibres can be reordered.** -/
theorem exists_isReordering {w : List I} (hs : List.ofFn s = foldList C w)
    (ht : List.ofFn t = (foldList C w).map (rotation C)) : ∃ u, IsReordering C s t u := by
  have h : ∀ L, Relation.ReflTransGen (Exchange C) ((foldList C w).map (rotation C)) L →
      ∃ s', List.ofFn (Subtype.val s') = L ∧ ∃ u', IsReordering C s' t u' := fun L hL => by
    induction hL with
    | refl => exact ⟨t, ht, _, .idem t⟩
    | tail _ h ih =>
      obtain ⟨s', rfl, u', hu'⟩ := ih
      exact hu'.exists_of_exchange h
  obtain ⟨s', hs', u, hu⟩ := h _ (reflTransGen_exchange_foldList w)
  obtain rfl : s' = s := Subtype.ext (List.ofFn_injective (hs'.trans hs.symm))
  exact ⟨u, hu⟩

end FurtherTheorems.CanonicalBasis
