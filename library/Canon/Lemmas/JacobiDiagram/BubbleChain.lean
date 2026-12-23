import Canon.Lemmas.JacobiDiagram.SoThree

/-!
# Closed chains of bubbles: connected diagrams of every degree that are not zero

The closed chain of `d` bubbles is the trivalent graph with the vertices `0, …, 2 d - 1`, in
which the vertices `2 i` and `2 i + 1` are joined by two edges (a bubble) and the vertex
`2 i + 1` is joined to the vertex `2 i + 2`, the last one to the vertex `0`. For `d = 1` it is
the theta graph. It has degree `d`, it is connected for `d ≥ 1`, and its `so(3)` weight is
positive: every colouring contributes `0` or `1`, and the colouring of each half-edge by its
slot contributes `1`.

Hence the combinations of the first chains with given coefficients are the truncations of a
formal series in the completed algebra of Jacobi diagrams without legs. Over a domain of
characteristic zero the series determines its coefficients, and the series with all
coefficients `1` is not the image of an element of the algebra: the graded `so(3)` weight
system would send such an element to a polynomial with infinitely many coefficients that are
not zero.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

/-- The other end of the edge that starts in the slot `k` of the vertex `v` of the closed chain
of `d` bubbles: the slots `1` and `2` of the vertices `2 i` and `2 i + 1` are joined, and the
slot `0` of the vertex `2 i + 1` is joined to the slot `0` of the next even vertex, cyclically. -/
def bubbleChainMate (d v : ℕ) (k : Fin 3) : ℕ :=
  if 2 * d ≤ v then v
  else if k = 0 then
    if v % 2 = 1 then (if v + 1 = 2 * d then 0 else v + 1) else (if v = 0 then 2 * d - 1 else v - 1)
  else if v % 2 = 0 then v + 1 else v - 1

theorem bubbleChainMate_lt {d v : ℕ} (k : Fin 3) (h : v < 2 * d) :
    bubbleChainMate d v k < 2 * d := by
  unfold bubbleChainMate
  split_ifs <;> omega

theorem bubbleChainMate_mate (d v : ℕ) (k : Fin 3) :
    bubbleChainMate d (bubbleChainMate d v k) k = v := by
  unfold bubbleChainMate
  split_ifs <;> first | omega | contradiction

theorem bubbleChainMate_ne {d v : ℕ} (k : Fin 3) (h : v < 2 * d) : bubbleChainMate d v k ≠ v := by
  unfold bubbleChainMate
  split_ifs <;> omega

theorem inner_mem_bubbleChain_iff (d v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∈ ((Finset.range (2 * d) ×ˢ Finset.univ).image
      fun x : ℕ × Fin 3 => (.inner x.1 x.2 : HalfEdge (.twist 0) Empty)) ↔ v < 2 * d := by
  simp

/-- The closed chain of `d` bubbles, a trivalent graph without legs: the vertices `2 i` and
`2 i + 1` are joined by two edges, in the slots `1` and `2`, and the slot `0` of the vertex
`2 i + 1` is joined to the slot `0` of the vertex `2 i + 2`, the last one to that of the
vertex `0`. -/
def bubbleChain (d : ℕ) : JacobiDiagram (.twist 0) Empty where
  ends := (Finset.range (2 * d) ×ˢ Finset.univ).image fun x : ℕ × Fin 3 => .inner x.1 x.2
  pair
    | .inner v k => .inner (bubbleChainMate d v k) k
    | e => e
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · simp only [bubbleChainMate_mate]
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rw [inner_mem_bubbleChain_iff]
      simp only [HalfEdge.inner.injEq, and_true]
      constructor
      · intro h hv
        exact bubbleChainMate_ne k hv h
      · intro h
        unfold bubbleChainMate
        rw [if_pos (not_lt.1 h)]
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v k k' h := by rw [inner_mem_bubbleChain_iff] at h ⊢; exact h

theorem inner_mem_ends_bubbleChain (d v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∈ (bubbleChain d).ends ↔ v < 2 * d :=
  inner_mem_bubbleChain_iff d v k

theorem bubbleChain_pair_inner (d v : ℕ) (k : Fin 3) :
    (bubbleChain d).pair (.inner v k) = .inner (bubbleChainMate d v k) k :=
  rfl

theorem exists_of_mem_ends_bubbleChain {d : ℕ} {e : HalfEdge (.twist 0) Empty}
    (he : e ∈ (bubbleChain d).ends) : ∃ v k, e = .inner v k ∧ v < 2 * d := by
  obtain ⟨⟨v, k⟩, hvk, rfl⟩ := Finset.mem_image.1 he
  exact ⟨v, k, rfl, Finset.mem_range.1 (Finset.mem_product.1 hvk).1⟩

/-- The closed chain of `d` bubbles has `2 d` trivalent vertices and no leg: its degree is
`d`. -/
theorem degree_bubbleChain (d : ℕ) : (bubbleChain d).degree = d := by
  have h1 : (bubbleChain d).ends.filter (·.isInner) = (bubbleChain d).ends := by
    refine Finset.filter_true_of_mem fun e he => ?_
    obtain ⟨v, k, rfl, -⟩ := exists_of_mem_ends_bubbleChain he
    rfl
  have h2 : (bubbleChain d).ends.filter (!·.isInner) = ∅ := by
    refine Finset.filter_false_of_mem fun e he => ?_
    obtain ⟨v, k, rfl, -⟩ := exists_of_mem_ends_bubbleChain he
    simp [HalfEdge.isInner]
  have h3 : (bubbleChain d).ends.card = 2 * d * 3 := by
    rw [bubbleChain, Finset.card_image_of_injective, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_fin]
    rintro ⟨v, k⟩ ⟨v', k'⟩ h
    obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj h
    rfl
  rw [degree, h1, h2, h3, Finset.card_empty]
  omega

/-- For `d ≥ 1` the closed chain of `d` bubbles is connected: it has a half-edge, and any two
of its half-edges are joined by a path along edges and through vertices. -/
theorem bubbleChain_connected {d : ℕ} (hd : 1 ≤ d) :
    (bubbleChain d).ends.Nonempty ∧ ∀ e ∈ (bubbleChain d).ends, ∀ e' ∈ (bubbleChain d).ends,
      Relation.ReflTransGen (fun a b => b = (bubbleChain d).pair a ∨
        ∃ v k k', a = .inner v k ∧ b = .inner v k') e e' := by
  set r : HalfEdge (.twist 0) Empty → HalfEdge (.twist 0) Empty → Prop :=
    fun a b => b = (bubbleChain d).pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k' with hr
  have hsymm : ∀ a b, r a b → r b a := by
    rintro a b (rfl | ⟨v, k, k', rfl, rfl⟩)
    · exact Or.inl ((bubbleChain d).pair_pair a).symm
    · exact Or.inr ⟨v, k', k, rfl, rfl⟩
  have hback : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (hsymm _ _ hbc) ih
  have hreach : ∀ v, v < 2 * d → ∀ k, Relation.ReflTransGen r (.inner 0 0) (.inner v k) := by
    intro v
    induction v with
    | zero => exact fun _ k => .single (Or.inr ⟨0, 0, k, rfl, rfl⟩)
    | succ v ih =>
      intro hv k
      by_cases hpar : v % 2 = 0
      · refine ((ih (by omega) 1).tail (Or.inl ?_)).tail (Or.inr ⟨v + 1, 1, k, rfl, rfl⟩)
        rw [bubbleChain_pair_inner, bubbleChainMate]
        simp only [HalfEdge.inner.injEq, and_true]
        split_ifs <;> omega
      · refine ((ih (by omega) 0).tail (Or.inl ?_)).tail (Or.inr ⟨v + 1, 0, k, rfl, rfl⟩)
        rw [bubbleChain_pair_inner, bubbleChainMate]
        simp only [HalfEdge.inner.injEq, and_true]
        split_ifs <;> omega
  refine ⟨⟨.inner 0 0, (inner_mem_ends_bubbleChain d 0 0).2 (by omega)⟩, fun e he e' he' => ?_⟩
  obtain ⟨v, k, rfl, hv⟩ := exists_of_mem_ends_bubbleChain he
  obtain ⟨v', k', rfl, hv'⟩ := exists_of_mem_ends_bubbleChain he'
  exact (hback _ _ (hreach v hv k)).trans (hreach v' hv' k')

/-- The contribution of a colouring to the `so(3)` weight of the closed chain of bubbles, bubble
by bubble: the product of the weights of the two vertices of each bubble. -/
theorem prod_vertexFactor_bubbleChain (d : ℕ) (c : HalfEdge (.twist 0) Empty → Fin 3) :
    ∏ e ∈ (bubbleChain d).ends, vertexFactor c e = ∏ i ∈ Finset.range d,
      (vertexWeight (c (.inner (2 * i) 0)) (c (.inner (2 * i) 1)) (c (.inner (2 * i) 2)) *
        vertexWeight (c (.inner (2 * i + 1) 0)) (c (.inner (2 * i + 1) 1))
          (c (.inner (2 * i + 1) 2))) := by
  have hinj : Set.InjOn (fun x : ℕ × Fin 3 => (.inner x.1 x.2 : HalfEdge (.twist 0) Empty))
      ↑(Finset.range (2 * d) ×ˢ (Finset.univ : Finset (Fin 3))) := by
    rintro ⟨v, k⟩ - ⟨v', k'⟩ - h
    obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj h
    rfl
  have hpairs : ∀ (g : ℕ → ℤ) (m : ℕ),
      ∏ v ∈ Finset.range (2 * m), g v = ∏ i ∈ Finset.range m, (g (2 * i) * g (2 * i + 1)) := by
    intro g m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_assoc]
  rw [bubbleChain, Finset.prod_image hinj, Finset.prod_product,
    ← hpairs (fun v => vertexWeight (c (.inner v 0)) (c (.inner v 1)) (c (.inner v 2)))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fin.prod_univ_three]
  exact vertexFactor_mul_mul c v

/-- Two trivalent vertices that share the colours of two slots contribute together `0` or `1`
to the `so(3)` state sum. -/
theorem vertexWeight_mul_nonneg :
    ∀ a a' b c : Fin 3, 0 ≤ vertexWeight a b c * vertexWeight a' b c := by
  decide

/-- The `so(3)` weight of the closed chain of bubbles is positive: every colouring contributes
`0` or `1`, and the colouring of each half-edge by its slot contributes `1`. -/
theorem soThreeWeight_bubbleChain_pos (d : ℕ) : 0 < (bubbleChain d).soThreeWeight := by
  refine Finset.sum_pos' (fun c hc => ?_) ?_
  · obtain ⟨-, hcp⟩ := mem_colourings.1 hc
    rw [prod_vertexFactor_bubbleChain]
    refine Finset.prod_nonneg fun i hi => ?_
    have hi' : ¬ 2 * d ≤ 2 * i := by have := Finset.mem_range.1 hi; omega
    have h1 : c (.inner (2 * i + 1) 1) = c (.inner (2 * i) 1) := by
      rw [← hcp (.inner (2 * i) 1), bubbleChain_pair_inner, bubbleChainMate, if_neg hi',
        if_neg (by decide), if_pos (by omega)]
    have h2 : c (.inner (2 * i + 1) 2) = c (.inner (2 * i) 2) := by
      rw [← hcp (.inner (2 * i) 2), bubbleChain_pair_inner, bubbleChainMate, if_neg hi',
        if_neg (by decide), if_pos (by omega)]
    rw [h1, h2]
    exact vertexWeight_mul_nonneg _ _ _ _
  · refine ⟨fun e => match e with
      | .inner v k => if v < 2 * d then k else 0
      | _ => 0, mem_colourings.2 ⟨fun e he => ?_, fun e => ?_⟩, ?_⟩
    · rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · exact if_neg fun hv => he ((inner_mem_ends_bubbleChain d v k).2 hv)
      · rfl
      · rfl
    · rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · rw [bubbleChain_pair_inner]
        by_cases hv : v < 2 * d
        · simp only [if_pos hv, if_pos (bubbleChainMate_lt k hv)]
        · have hm : bubbleChainMate d v k = v := by
            rw [bubbleChainMate, if_pos (not_lt.1 hv)]
          simp only [hm]
      · rfl
      · rfl
    · rw [prod_vertexFactor_bubbleChain]
      refine Finset.prod_pos fun i hi => ?_
      have hi1 : 2 * i < 2 * d := by have := Finset.mem_range.1 hi; omega
      have hi2 : 2 * i + 1 < 2 * d := by have := Finset.mem_range.1 hi; omega
      simp only [if_pos hi1, if_pos hi2]
      decide

end JacobiDiagram

namespace JacobiAlgebra

open JacobiDiagram Polynomial

variable (R : Type*) [CommRing R]

/-- The combination, with the coefficients `a 0, …, a (n - 1)`, of the classes of the closed
chains of `1, …, n` bubbles in the algebra of Jacobi diagrams without legs. -/
def bubbleChainSum (a : ℕ → R) (n : ℕ) : JacobiAlgebra R Empty :=
  ∑ d ∈ Finset.range n,
    a d • RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R (bubbleChain (d + 1)))

/-- A combination of the first closed chains of bubbles lies in the span of the classes of the
connected diagrams: the diagrams with a half-edge in which any two half-edges are joined by a
path along edges and through vertices. -/
theorem bubbleChainSum_mem_span (a : ℕ → R) (n : ℕ) :
    bubbleChainSum R a n ∈ Submodule.span R
      ((fun D => RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R D)) ''
        {D : JacobiDiagram (.twist 0) Empty | D.ends.Nonempty ∧ ∀ e ∈ D.ends, ∀ e' ∈ D.ends,
          Relation.ReflTransGen
            (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e'}) :=
  Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, bubbleChain_connected (Nat.le_add_left 1 d), rfl⟩)

/-- Two combinations of the first closed chains of bubbles with the same coefficients differ by
diagrams of degree above the shorter one. -/
theorem bubbleChainSum_sub_mem (a : ℕ → R) {m n : ℕ} (h : m ≤ n) :
    bubbleChainSum R a n - bubbleChainSum R a m ∈ degreeIdeal R Empty m := by
  rw [bubbleChainSum, bubbleChainSum, ← Finset.sum_Ico_eq_sub _ h]
  refine Submodule.sum_mem _ fun d hd =>
    Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨_, ?_, rfl⟩)
  change m ≤ (bubbleChain (d + 1)).degree
  rw [degree_bubbleChain]
  exact ((Finset.mem_Ico.1 hd).1).trans (Nat.le_succ d)

/-- The formal sum, with the coefficients `a 0, a 1, …`, of the closed chains of `1, 2, …`
bubbles, an element of the completed algebra of Jacobi diagrams without legs: modulo the
diagrams of degree at least `n` it is the combination of the chains of at most `n` bubbles. -/
def bubbleChainSeries (a : ℕ → R) : VacuumJacobiAlgebra R :=
  ⟨fun n => Ideal.Quotient.mk (degreeIdeal R Empty n) (bubbleChainSum R a n), fun m n h => by
    rw [Ideal.Quotient.factor_mk]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (bubbleChainSum_sub_mem R a h)⟩

theorem bubbleChainSeries_apply (a : ℕ → R) (n : ℕ) :
    (bubbleChainSeries R a).1 n =
      Ideal.Quotient.mk (degreeIdeal R Empty n) (bubbleChainSum R a n) :=
  rfl

/-- The graded `so(3)` weight system on a combination of the first closed chains of bubbles:
the coefficient of the power `d + 1` of the variable is the coefficient of the chain of `d + 1`
bubbles times its `so(3)` weight. -/
theorem coeff_soThreeCharacter_bubbleChainSum (a : ℕ → R) {n d : ℕ} (hd : d < n) :
    (soThreeCharacter R Empty (bubbleChainSum R a n)).coeff (d + 1) =
      a d * ((bubbleChain (d + 1)).soThreeWeight : R) := by
  rw [bubbleChainSum, map_sum, finsetSum_coeff,
    Finset.sum_eq_single_of_mem d (Finset.mem_range.2 hd)]
  · rw [map_smul, coeff_smul, soThreeCharacter_diagram, degree_bubbleChain, coeff_C_mul_X_pow,
      if_pos rfl, smul_eq_mul]
  · intro b _ hb
    rw [map_smul, coeff_smul, soThreeCharacter_diagram, degree_bubbleChain, coeff_C_mul_X_pow,
      if_neg fun h => hb (Nat.succ_injective h).symm, smul_zero]

variable {R}

/-- If an element of the algebra of Jacobi diagrams has the same class as the formal sum of
the closed chains of bubbles modulo the diagrams of degree at least `d + 2`, its graded `so(3)`
weight has the coefficient of the chain of `d + 1` bubbles times the weight of that chain in
degree `d + 1`. -/
theorem coeff_soThreeCharacter_of_mk_eq {a : ℕ → R} {y : JacobiAlgebra R Empty} {d : ℕ}
    (h : Ideal.Quotient.mk (degreeIdeal R Empty (d + 2)) y = (bubbleChainSeries R a).1 (d + 2)) :
    (soThreeCharacter R Empty y).coeff (d + 1) =
      a d * ((bubbleChain (d + 1)).soThreeWeight : R) := by
  have h1 : y - bubbleChainSum R a (d + 2) ∈ degreeIdeal R Empty (d + 2) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 h
  have h3 := degreeIdeal_le_comap_soThreeCharacter R Empty _ h1
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_pow_dvd_iff] at h3
  have h4 := h3 (d + 1) (Nat.lt_succ_self _)
  rw [map_sub, coeff_sub, coeff_soThreeCharacter_bubbleChainSum R a (show d < d + 2 by omega),
    sub_eq_zero] at h4
  exact h4

/-- Over a domain of characteristic zero the formal sum of the closed chains of bubbles
determines its coefficients: the graded `so(3)` weight system reads them off, the weight of
every chain being positive. -/
theorem bubbleChainSeries_injective [CharZero R] [NoZeroDivisors R] :
    Function.Injective (bubbleChainSeries R) := by
  intro a b hab
  funext d
  have h1 := coeff_soThreeCharacter_of_mk_eq (a := a) (y := bubbleChainSum R a (d + 2)) rfl
  have h2 := coeff_soThreeCharacter_of_mk_eq (a := b) (y := bubbleChainSum R a (d + 2))
    (congrArg (fun x : Completion R Empty => x.1 (d + 2)) hab)
  exact mul_right_cancel₀
    (Int.cast_ne_zero.2 (soThreeWeight_bubbleChain_pos (d + 1)).ne') (h1.symm.trans h2)

/-- Over a ring of characteristic zero the formal sum of all the closed chains of bubbles, each
with the coefficient `1`, is not the image of an element of the algebra of Jacobi diagrams:
the graded `so(3)` weight system would send such an element to a polynomial all of whose
coefficients of positive degree are not zero. -/
theorem bubbleChainSeries_one_notMem_range [CharZero R] :
    bubbleChainSeries R 1 ∉ Set.range (toCompletion R Empty) := by
  rintro ⟨y, hy⟩
  set N := (soThreeCharacter R Empty y).natDegree with hN
  have h1 := coeff_soThreeCharacter_of_mk_eq (a := 1) (y := y) (d := N)
    (congrArg (fun x : Completion R Empty => x.1 (N + 2)) hy)
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Pi.one_apply, one_mul] at h1
  exact (soThreeWeight_bubbleChain_pos (N + 1)).ne' (Int.cast_eq_zero.1 h1.symm)

end JacobiAlgebra
