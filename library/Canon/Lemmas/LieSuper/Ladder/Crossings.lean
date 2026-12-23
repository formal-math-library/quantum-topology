import Canon.Lemmas.LieSuper.GlueSign
import Canon.Jacobi.VogelElements

/-!
# The sign of the ladder in the folded row

The half-edges of the ladder with `k` rungs are written in a row: the lower vertices from left to
right, then the upper vertices from right to left, then the top vertex and the three legs. In
this row the rungs are nested, and the sign of the crossings of odd edges depends only on the
degrees of the legs, for degrees that are equal at the two ends of every edge and add up to zero
at every vertex.

## Main definitions

* `Jacobi.Diagram.ladderFold`: the numbering of the vertices of the ladder in the folded row.

## Main results

* `Jacobi.Diagram.crossSign_ladderRow`: the sign of the ladder in the folded row.
-/

namespace Jacobi

namespace Diagram

open Function

section FirstEnds

variable {R : Type*} [CommRing R] {H : Type*} [Fintype H] {E : Type*} [Fintype E]

/-- The sign of a matching of points in a row as a product over the pairs of its edges, the
edges being listed by their first ends. -/
theorem crossSign_eq_prod_firstEnds (r : H → ℕ) (π : H → H) (q : H → ZMod 2) (fst : E → H)
    (hinj : Injective fst) (hout : ∀ x, x ∉ Set.range fst → ¬r x < r (π x)) :
    crossSign R r π q = ∏ e, ∏ f, crossFactor R r π q (fst e) (fst f) := by
  rw [crossSign_eq_prod_crossFactor]
  symm
  refine Fintype.prod_of_injective fst hinj _ _ (fun x hx => ?_) (fun e => ?_)
  · refine Finset.prod_eq_one fun y _ => crossFactor_eq_one q fun hc => hout x hx ?_
    exact lt_trans hc.1 hc.2.1
  · refine Fintype.prod_of_injective fst hinj _ _ (fun y hy => ?_) (fun f => rfl)
    exact crossFactor_eq_one q fun hc => hout y hy (lt_trans hc.2.1 hc.2.2)

/-- The product of the coefficients over the edges of a matching of points in a row, the edges
being listed by their first ends. -/
theorem prod_firstEnds {M : Type*} [CommMonoid M] (r : H → ℕ) (π : H → H) (G : H → M)
    (fst : E → H) (hinj : Injective fst) (hin : ∀ e, r (fst e) < r (π (fst e)))
    (hout : ∀ x, x ∉ Set.range fst → ¬r x < r (π x)) :
    (∏ x, if r x < r (π x) then G x else 1) = ∏ e, G (fst e) := by
  symm
  refine Fintype.prod_of_injective fst hinj _ _ (fun x hx => if_neg (hout x hx)) (fun e => ?_)
  rw [if_pos (hin e)]

end FirstEnds

section Fold

open LadderVertex

/-- The place of a vertex of the ladder with `k` rungs in the folded row: the lower vertices
from left to right, then the upper vertices from right to left, then the top vertex. -/
def ladderPos (k : ℕ) : LadderVertex k → ℕ
  | .apex => 2 * k
  | .upper i => 2 * k - 1 - i
  | .lower i => i

/-- The places of the vertices of the ladder with `k` rungs are below `2 * k + 1`. -/
theorem ladderPos_lt (k : ℕ) (v : LadderVertex k) : ladderPos k v < 2 * k + 1 := by
  rcases v with _ | i | i
  · simp [ladderPos]
  · have := i.is_lt
    simp only [ladderPos]
    omega
  · have := i.is_lt
    simp only [ladderPos]
    omega

/-- Different vertices of the ladder have different places in the folded row. -/
theorem ladderPos_injective (k : ℕ) : Injective (ladderPos k) := by
  rintro (_ | i | i) (_ | j | j) h <;> simp only [ladderPos] at h
  · rfl
  · have := j.is_lt; omega
  · have := j.is_lt; omega
  · have := i.is_lt; omega
  · have := i.is_lt
    have := j.is_lt
    have hij : i = j := Fin.ext (by omega)
    rw [hij]
  · have := i.is_lt; have := j.is_lt; omega
  · have := i.is_lt; omega
  · have := i.is_lt; have := j.is_lt; omega
  · have hij : i = j := Fin.ext h
    rw [hij]

/-- The numbering of the vertices of the ladder with `k` rungs in the folded row. -/
noncomputable def ladderFold (k : ℕ) : LadderVertex k ≃ Fin (2 * k + 1) :=
  Equiv.ofBijective (fun v => ⟨ladderPos k v, ladderPos_lt k v⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun v w h => ladderPos_injective k (Fin.mk.inj_iff.mp h), by
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
        omega⟩)

/-- The folded row of the half-edges of the ladder with `k` rungs: the vertices in the folded
order, each with its three half-edges, then the legs. -/
noncomputable def ladderRow (k : ℕ) : HalfEdge (LadderVertex k) (Fin 3) → ℕ :=
  rank ∘ vertexEquiv (Fin 3) (ladderFold k)

/-- The half-edge `s` of a vertex at the place `p` has the place `3 * p + s` in the folded row
of the half-edges. -/
theorem ladderRow_inl (k : ℕ) (v : LadderVertex k) (s : Fin 3) :
    ladderRow k (Sum.inl (v, s)) = 3 * ladderPos k v + s := rfl

/-- The leg `l` has the place `3 * (2 * k + 1) + l` in the folded row of the half-edges, after
the half-edges of all the vertices. -/
theorem ladderRow_inr (k : ℕ) (l : Fin 3) :
    ladderRow k (Sum.inr l) = 3 * (2 * k + 1) + l := rfl

/-- Different half-edges of the ladder have different places in the folded row. -/
theorem ladderRow_injective (k : ℕ) : Injective (ladderRow k) :=
  (rank_injective _ _).comp (vertexEquiv (Fin 3) (ladderFold k)).injective

end Fold

section Edges

open LadderVertex

/-- The edges of the ladder with `m + 1` rungs: the rungs, the edges of the lower rail leaving
each lower vertex to the right, the edges of the upper rail leaving each upper vertex to the
left, and three more: the edge at the leg `0`, the edge from the last upper vertex to the top
vertex and the edge at the leg `2`. -/
abbrev LadderEdge (m : ℕ) : Type := Fin (m + 1) ⊕ (Fin (m + 1) ⊕ (Fin (m + 1) ⊕ Fin 3))

/-- The first end of an edge of the ladder in the folded row. -/
def ladderFst (m : ℕ) : LadderEdge m → HalfEdge (LadderVertex (m + 1)) (Fin 3)
  | .inl i => Sum.inl (.lower i, 0)
  | .inr (.inl i) => Sum.inl (.lower i, 2)
  | .inr (.inr (.inl j)) => Sum.inl (.upper j, 2)
  | .inr (.inr (.inr 0)) => Sum.inl (.lower 0, 1)
  | .inr (.inr (.inr 1)) => Sum.inl (.upper (Fin.last m), 1)
  | .inr (.inr (.inr 2)) => Sum.inl (.apex, 0)

/-- The place of the first end of an edge of the ladder in the folded row. -/
def ladderLo (m : ℕ) : LadderEdge m → ℕ
  | .inl i => 3 * i
  | .inr (.inl i) => 3 * i + 2
  | .inr (.inr (.inl j)) => 6 * m + 5 - 3 * j
  | .inr (.inr (.inr 0)) => 1
  | .inr (.inr (.inr 1)) => 3 * m + 4
  | .inr (.inr (.inr 2)) => 6 * m + 6

/-- The place of the second end of an edge of the ladder in the folded row. -/
def ladderHi (m : ℕ) : LadderEdge m → ℕ
  | .inl i => 6 * m + 3 - 3 * i
  | .inr (.inl i) => if (i : ℕ) < m then 3 * i + 4 else 6 * m + 10
  | .inr (.inr (.inl j)) => 6 * m + 7 - 3 * j
  | .inr (.inr (.inr 0)) => 6 * m + 9
  | .inr (.inr (.inr 1)) => 6 * m + 8
  | .inr (.inr (.inr 2)) => 6 * m + 11

/-- The pairing of the ladder is the function that defines it. -/
theorem vogelLadder_pair (k : ℕ) (x : HalfEdge (LadderVertex k) (Fin 3)) :
    (vogelLadder k).pair x = vogelLadderFun k x := rfl

/-- Different edges of the ladder have different first ends. -/
theorem ladderFst_injective (m : ℕ) : Injective (ladderFst m) := by
  rintro (i | i | i | i) (j | j | j | j) h
  all_goals first
    | (fin_cases i <;> fin_cases j <;> simp_all [ladderFst])
    | (fin_cases i <;> simp_all [ladderFst])
    | (fin_cases j <;> simp_all [ladderFst])
    | simp_all [ladderFst]

/-- The place of the first end of an edge of the ladder. -/
theorem ladderRow_ladderFst (m : ℕ) (e : LadderEdge m) :
    ladderRow (m + 1) (ladderFst m e) = ladderLo m e := by
  rcases e with i | i | i | i
  · simp [ladderFst, ladderLo, ladderRow_inl, ladderPos]
  · simp [ladderFst, ladderLo, ladderRow_inl, ladderPos]
  · have := i.is_lt
    simp only [ladderFst, ladderLo, ladderRow_inl, ladderPos]
    simp
    omega
  · fin_cases i
    · simp [ladderFst, ladderLo, ladderRow_inl, ladderPos]
    · simp [ladderFst, ladderLo, ladderRow_inl, ladderPos]
      omega
    · simp [ladderFst, ladderLo, ladderRow_inl, ladderPos]
      omega

/-- The place of the second end of an edge of the ladder. -/
theorem ladderRow_pair_ladderFst (m : ℕ) (e : LadderEdge m) :
    ladderRow (m + 1) ((vogelLadder (m + 1)).pair (ladderFst m e)) = ladderHi m e := by
  rw [vogelLadder_pair]
  rcases e with i | i | i | i
  · have := i.is_lt
    simp only [ladderFst, ladderHi, vogelLadderFun, ladderRow_inl, ladderPos]
    simp
    omega
  · have := i.is_lt
    simp only [ladderFst, ladderHi, vogelLadderFun]
    by_cases h : (i : ℕ) < m
    · rw [dif_pos (by omega), if_pos h, ladderRow_inl]
      simp [ladderPos]
      omega
    · rw [dif_neg (by omega), if_neg h, ladderRow_inr]
      simp
      omega
  · have := i.is_lt
    simp only [ladderFst, ladderHi, vogelLadderFun]
    by_cases h : 0 < (i : ℕ)
    · rw [if_pos h, ladderRow_inl]
      simp [ladderPos]
      omega
    · rw [if_neg h, ladderRow_inl]
      simp [ladderPos]
      omega
  · fin_cases i
    · simp [ladderFst, ladderHi, vogelLadderFun, ladderRow_inr]
      omega
    · simp [ladderFst, ladderHi, vogelLadderFun, ladderRow_inl, ladderPos]
      omega
    · simp [ladderFst, ladderHi, vogelLadderFun, ladderRow_inr]
      omega

/-- The first end of an edge of the ladder comes before its second end. -/
theorem ladderLo_lt_ladderHi (m : ℕ) (e : LadderEdge m) : ladderLo m e < ladderHi m e := by
  rcases e with i | i | i | i
  · have := i.is_lt
    simp only [ladderLo, ladderHi]
    omega
  · have := i.is_lt
    simp only [ladderLo, ladderHi]
    split_ifs <;> omega
  · have := i.is_lt
    simp only [ladderLo, ladderHi]
    omega
  · fin_cases i
    · simp [ladderLo, ladderHi]
    · simp only [ladderLo, ladderHi]
      omega
    · simp [ladderLo, ladderHi]

/-- A half-edge of the ladder that is not the first end of an edge in the list comes after the
other end of its edge. -/
theorem not_ladderRow_lt_of_notMem_range (m : ℕ) (x : HalfEdge (LadderVertex (m + 1)) (Fin 3))
    (hx : x ∉ Set.range (ladderFst m)) :
    ¬ladderRow (m + 1) x < ladderRow (m + 1) ((vogelLadder (m + 1)).pair x) := by
  rw [vogelLadder_pair]
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s
    · exact absurd ⟨.inr (.inr (.inr 2)), rfl⟩ hx
    · simp [vogelLadderFun, ladderRow_inl, ladderPos]
    · simp [vogelLadderFun, ladderRow_inl, ladderPos]
      omega
  · have := i.is_lt
    fin_cases s
    · simp [vogelLadderFun, ladderRow_inl, ladderPos]
      omega
    · by_cases h : (i : ℕ) < m
      · change ¬ladderRow (m + 1) (Sum.inl (.upper i, 1)) <
          ladderRow (m + 1) (vogelLadderFun (m + 1) (Sum.inl (.upper i, 1)))
        simp only [vogelLadderFun]
        rw [dif_pos (by omega), ladderRow_inl, ladderRow_inl]
        simp only [ladderPos, Fin.val_one, Fin.val_two]
        omega
      · have hi : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hi
        exact absurd ⟨.inr (.inr (.inr 1)), rfl⟩ hx
    · exact absurd ⟨.inr (.inr (.inl i)), rfl⟩ hx
  · have := i.is_lt
    fin_cases s
    · exact absurd ⟨.inl i, rfl⟩ hx
    · by_cases h : 0 < (i : ℕ)
      · change ¬ladderRow (m + 1) (Sum.inl (.lower i, 1)) <
          ladderRow (m + 1) (vogelLadderFun (m + 1) (Sum.inl (.lower i, 1)))
        simp only [vogelLadderFun]
        rw [if_pos h, ladderRow_inl, ladderRow_inl]
        simp only [ladderPos, Fin.val_one, Fin.val_two]
        omega
      · have hi : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hi
        exact absurd ⟨.inr (.inr (.inr 0)), rfl⟩ hx
    · exact absurd ⟨.inr (.inl i), rfl⟩ hx
  · fin_cases l
    · simp [vogelLadderFun, ladderRow_inl, ladderRow_inr, ladderPos]
    · simp [vogelLadderFun, ladderRow_inl, ladderRow_inr, ladderPos]
      omega
    · simp [vogelLadderFun, ladderRow_inl, ladderRow_inr, ladderPos]
      omega

/-- The pairs of edges of the ladder that cross in the folded row, the first edge starting
first. -/
@[reducible] def ladderCrossing (m : ℕ) : LadderEdge m → LadderEdge m → Prop
  | .inr (.inl i), .inl j => (j : ℕ) = i + 1
  | .inl _, .inr (.inl j) => (j : ℕ) = m
  | .inl i, .inr (.inr (.inl j)) => (j : ℕ) = i + 1
  | .inl i, .inr (.inr (.inr 0)) => (i : ℕ) = 0
  | .inl i, .inr (.inr (.inr 1)) => (i : ℕ) < m
  | .inr (.inr (.inr 0)), .inr (.inl j) => (j : ℕ) = m
  | .inr (.inl i), .inr (.inr (.inr 2)) => (i : ℕ) = m
  | .inr (.inr (.inl j)), .inr (.inr (.inr 2)) => (j : ℕ) = 0
  | .inr (.inr (.inr 0)), .inr (.inr (.inr 2)) => True
  | .inr (.inr (.inr 1)), .inr (.inr (.inr 2)) => True
  | _, _ => False

/-- The crossing pairs of edges of the ladder in the folded row, in terms of the places of their
ends. -/
theorem ladderCrossing_iff (m : ℕ) (e f : LadderEdge m) :
    ladderLo m e < ladderLo m f ∧ ladderLo m f < ladderHi m e ∧ ladderHi m e < ladderHi m f ↔
      ladderCrossing m e f := by
  rcases e with i | i | i | i <;> rcases f with j | j | j | j
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing, iff_false]
    omega
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing]
    split_ifs <;> omega
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing]
    omega
  · have := i.is_lt
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ladderLo, ladderHi, ladderCrossing,
        iff_false] <;> omega
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing]
    split_ifs <;> omega
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing, iff_false]
    split_ifs <;> omega
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing, iff_false]
    split_ifs <;> omega
  · have := i.is_lt
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ladderLo, ladderHi, ladderCrossing,
        iff_false] <;> split_ifs <;> omega
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing, iff_false]
    omega
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing, iff_false]
    split_ifs <;> omega
  · have := i.is_lt
    have := j.is_lt
    simp only [ladderLo, ladderHi, ladderCrossing, iff_false]
    omega
  · have := i.is_lt
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ladderLo, ladderHi, ladderCrossing,
        iff_false] <;> omega
  · have := j.is_lt
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ladderLo, ladderHi, ladderCrossing,
        iff_false] <;> omega
  · have := j.is_lt
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ladderLo, ladderHi, ladderCrossing,
        iff_false] <;> split_ifs <;> omega
  · have := j.is_lt
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ladderLo, ladderHi, ladderCrossing,
        iff_false] <;> omega
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ladderLo, ladderHi, ladderCrossing,
        iff_false, iff_true] <;> omega

/-- Whether two edges of the ladder cross in the folded row can be decided. -/
instance (m : ℕ) (e f : LadderEdge m) : Decidable (ladderCrossing m e f) :=
  decidable_of_iff _ (ladderCrossing_iff m e f)

variable {R : Type*} [CommRing R]

/-- The sign of the ladder in the folded row as a product over the crossing pairs of edges. -/
theorem crossSign_ladderRow_eq_prod (m : ℕ) (q : HalfEdge (LadderVertex (m + 1)) (Fin 3) → ZMod 2) :
    crossSign R (ladderRow (m + 1)) (vogelLadder (m + 1)).pair q =
      ∏ e, ∏ f, if ladderCrossing m e f then ksgn R (q (ladderFst m e)) (q (ladderFst m f))
        else 1 := by
  rw [crossSign_eq_prod_firstEnds _ _ _ (ladderFst m) (ladderFst_injective m)
    (not_ladderRow_lt_of_notMem_range m)]
  refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun f _ => ?_
  have hc : Crossing (ladderRow (m + 1)) (vogelLadder (m + 1)).pair (ladderFst m e)
      (ladderFst m f) ↔ ladderCrossing m e f := by
    rw [← ladderCrossing_iff]
    unfold Crossing
    rw [ladderRow_ladderFst, ladderRow_ladderFst, ladderRow_pair_ladderFst,
      ladderRow_pair_ladderFst]
  unfold crossFactor ksgn
  by_cases h : ladderCrossing m e f
  · simp [hc, h]
  · simp [hc, h]

omit [CommRing R] in
/-- A product over pairs of consecutive indices. -/
theorem prod_prod_ite_val_eq_add_one {M : Type*} [CommMonoid M] (m : ℕ)
    (G : Fin (m + 1) → Fin (m + 1) → M)
    [∀ x y : Fin (m + 1), Decidable ((y : ℕ) = x + 1)] :
    (∏ x : Fin (m + 1), ∏ y : Fin (m + 1), if (y : ℕ) = x + 1 then G x y else 1) =
      ∏ i : Fin m, G i.castSucc i.succ := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ y : Fin (m + 1), if (y : ℕ) = (Fin.last m : ℕ) + 1 then G (Fin.last m) y
      else 1) = 1 := by
    refine Finset.prod_eq_one fun y _ => if_neg ?_
    have := y.is_lt
    simp only [Fin.val_last]
    omega
  rw [hlast, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single i.succ]
  · rw [if_pos (by simp)]
  · intro y _ hy
    refine if_neg fun h => hy (Fin.ext ?_)
    simpa using h
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [CommRing R] in
/-- A product over the indices before the last one. -/
theorem prod_ite_val_lt {M : Type*} [CommMonoid M] (m : ℕ) (G : Fin (m + 1) → M)
    [∀ x : Fin (m + 1), Decidable ((x : ℕ) < m)] :
    (∏ x : Fin (m + 1), if (x : ℕ) < m then G x else 1) = ∏ i : Fin m, G i.castSucc := by
  rw [Fin.prod_univ_castSucc, if_neg (by simp), mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_pos (by simp)]

omit [CommRing R] in
/-- A product with a single factor, at the last index. -/
theorem prod_ite_val_eq_last {M : Type*} [CommMonoid M] (m : ℕ) (G : Fin (m + 1) → M)
    [∀ x : Fin (m + 1), Decidable ((x : ℕ) = m)] :
    (∏ x : Fin (m + 1), if (x : ℕ) = m then G x else 1) = G (Fin.last m) := by
  rw [Finset.prod_eq_single (Fin.last m)]
  · rw [if_pos (by simp)]
  · intro y _ hy
    exact if_neg fun h => hy (Fin.ext (by simpa using h))
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [CommRing R] in
/-- A product with a single factor, at the first index. -/
theorem prod_ite_val_eq_zero {M : Type*} [CommMonoid M] (m : ℕ) (G : Fin (m + 1) → M)
    [∀ x : Fin (m + 1), Decidable ((x : ℕ) = 0)] :
    (∏ x : Fin (m + 1), if (x : ℕ) = 0 then G x else 1) = G 0 := by
  rw [Finset.prod_eq_single (0 : Fin (m + 1))]
  · rw [if_pos (by simp)]
  · intro y _ hy
    exact if_neg fun h => hy (Fin.ext (by simpa using h))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Koszul sign with a sum of degrees in its first place. -/
theorem ksgn_sum_left {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) (c : ZMod 2) :
    ksgn R (∑ i ∈ s, f i) c = ∏ i ∈ s, ksgn R (f i) c := by
  classical
  refine Finset.induction_on s ?_ fun a s ha ih => ?_
  · simp [ksgn]
  · rw [Finset.sum_insert ha, Finset.prod_insert ha, ksgn_add_left, ih]

/-- The Koszul sign of a sum of degrees with itself. -/
theorem ksgn_sum_self {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ksgn R (∑ i ∈ s, f i) (∑ i ∈ s, f i) = ∏ i ∈ s, ksgn R (f i) (f i) := by
  classical
  have h : ∀ x y : ZMod 2, ksgn R (x + y) (x + y) = ksgn R x x * ksgn R y y := by
    intro x y
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp [ksgn, h11]
  refine Finset.induction_on s ?_ fun a s ha ih => ?_
  · simp [ksgn]
  · rw [Finset.sum_insert ha, Finset.prod_insert ha, h, ih]

/-- The sign of the ladder in the folded row as a product of Koszul signs. -/
theorem crossSign_ladderRow_eq (m : ℕ) (q : HalfEdge (LadderVertex (m + 1)) (Fin 3) → ZMod 2) :
    crossSign R (ladderRow (m + 1)) (vogelLadder (m + 1)).pair q =
      (∏ x : Fin (m + 1), ksgn R (q (Sum.inl (lower x, 0))) (q (Sum.inl (lower (Fin.last m), 2)))) *
      (∏ i : Fin m, ksgn R (q (Sum.inl (lower i.castSucc, 0))) (q (Sum.inl (upper i.succ, 2)))) *
      ksgn R (q (Sum.inl (lower 0, 0))) (q (Sum.inl (lower 0, 1))) *
      (∏ i : Fin m, ksgn R (q (Sum.inl (lower i.castSucc, 0)))
        (q (Sum.inl (upper (Fin.last m), 1)))) *
      (∏ i : Fin m, ksgn R (q (Sum.inl (lower i.castSucc, 2))) (q (Sum.inl (lower i.succ, 0)))) *
      ksgn R (q (Sum.inl (lower (Fin.last m), 2))) (q (Sum.inl (apex, 0))) *
      ksgn R (q (Sum.inl (upper 0, 2))) (q (Sum.inl (apex, 0))) *
      ksgn R (q (Sum.inl (lower 0, 1))) (q (Sum.inl (lower (Fin.last m), 2))) *
      ksgn R (q (Sum.inl (lower 0, 1))) (q (Sum.inl (apex, 0))) *
      ksgn R (q (Sum.inl (upper (Fin.last m), 1))) (q (Sum.inl (apex, 0))) := by
  rw [crossSign_ladderRow_eq_prod]
  simp only [Fintype.prod_sum_type, Fin.prod_univ_three, ladderCrossing, ladderFst,
    if_neg not_false, if_pos trivial, Finset.prod_const_one, one_mul, mul_one,
    Finset.prod_mul_distrib, prod_prod_ite_val_eq_add_one, prod_ite_val_lt, prod_ite_val_eq_last,
    prod_ite_val_eq_zero]
  ring

section Pairs

variable (m : ℕ)

/-- The leg `0` of the ladder is joined to the first lower vertex. -/
theorem vogelLadder_pair_leg_zero :
    (vogelLadder (m + 1)).pair (Sum.inr 0) = Sum.inl (lower 0, 1) := by
  rw [vogelLadder_pair]
  simp [vogelLadderFun]

/-- The leg `1` of the ladder is joined to the last lower vertex. -/
theorem vogelLadder_pair_leg_one :
    (vogelLadder (m + 1)).pair (Sum.inr 1) = Sum.inl (lower (Fin.last m), 2) := by
  rw [vogelLadder_pair]
  simp [vogelLadderFun, Fin.last]

/-- The leg `2` of the ladder is joined to the top vertex. -/
theorem vogelLadder_pair_leg_two :
    (vogelLadder (m + 1)).pair (Sum.inr 2) = Sum.inl (apex, 0) := rfl

/-- The top vertex of the ladder is joined to the first upper vertex. -/
theorem vogelLadder_pair_apex_one :
    (vogelLadder (m + 1)).pair (Sum.inl (apex, 1)) = Sum.inl (upper 0, 2) := by
  rw [vogelLadder_pair]
  simp [vogelLadderFun]

/-- The top vertex of the ladder is joined to the last upper vertex. -/
theorem vogelLadder_pair_apex_two :
    (vogelLadder (m + 1)).pair (Sum.inl (apex, 2)) = Sum.inl (upper (Fin.last m), 1) := by
  rw [vogelLadder_pair]
  simp [vogelLadderFun, Fin.last]

/-- The rung at an upper vertex of the ladder ends at the lower vertex with the same number. -/
theorem vogelLadder_pair_upper_zero (i : Fin (m + 1)) :
    (vogelLadder (m + 1)).pair (Sum.inl (upper i, 0)) = Sum.inl (lower i, 0) := rfl

/-- Consecutive lower vertices of the ladder are joined. -/
theorem vogelLadder_pair_lower_castSucc_two (i : Fin m) :
    (vogelLadder (m + 1)).pair (Sum.inl (lower i.castSucc, 2)) = Sum.inl (lower i.succ, 1) := by
  rw [vogelLadder_pair]
  simp [vogelLadderFun, Fin.succ]

/-- Consecutive upper vertices of the ladder are joined. -/
theorem vogelLadder_pair_upper_castSucc_one (i : Fin m) :
    (vogelLadder (m + 1)).pair (Sum.inl (upper i.castSucc, 1)) = Sum.inl (upper i.succ, 2) := by
  rw [vogelLadder_pair]
  simp [vogelLadderFun, Fin.succ]

end Pairs

section Sign

variable {m : ℕ} {q : HalfEdge (LadderVertex (m + 1)) (Fin 3) → ZMod 2}

/-- The degrees of the rungs of a ladder add up to the sum of the degrees of the two edges of
the cycle at the top vertex, for degrees that are equal at the two ends of every edge and add up
to zero at every vertex. -/
theorem sum_degree_rung_eq_apex (hq : ∀ x, q ((vogelLadder (m + 1)).pair x) = q x)
    (hv : ∀ v, q (Sum.inl (v, 0)) + q (Sum.inl (v, 1)) + q (Sum.inl (v, 2)) = 0) :
    ∑ i : Fin (m + 1), q (Sum.inl (lower i, 0)) =
      q (Sum.inl (apex, 1)) + q (Sum.inl (apex, 2)) := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have h3 : ∀ x y z : ZMod 2, x + y + z = 0 → x = y + z := by decide
  have e1 : ∀ i : Fin (m + 1), q (Sum.inl (lower i, 0)) =
      q (Sum.inl (upper i, 1)) + q (Sum.inl (upper i, 2)) := by
    intro i
    rw [← vogelLadder_pair_upper_zero m i, hq]
    exact h3 _ _ _ (hv (upper i))
  simp only [e1]
  rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => q (Sum.inl
    (upper i, 2)))]
  have e2 : ∀ i : Fin m, q (Sum.inl (upper i.castSucc, 1)) = q (Sum.inl (upper i.succ, 2)) := by
    intro i
    rw [← vogelLadder_pair_upper_castSucc_one m i, hq]
  have e3 : q (Sum.inl (upper (Fin.last m), 1)) = q (Sum.inl (apex, 2)) := by
    rw [← vogelLadder_pair_apex_two m, hq]
  have e4 : q (Sum.inl (upper 0, 2)) = q (Sum.inl (apex, 1)) := by
    rw [← vogelLadder_pair_apex_one m, hq]
  simp only [e2]
  rw [e3, e4]
  linear_combination h2 (∑ i : Fin m, q (Sum.inl (upper i.succ, 2)))

/-- The degrees of the rungs of a ladder add up to the sum of the degrees of the legs `0` and
`1`, for degrees that are equal at the two ends of every edge and add up to zero at every
vertex. -/
theorem sum_degree_rung_eq_legs (hq : ∀ x, q ((vogelLadder (m + 1)).pair x) = q x)
    (hv : ∀ v, q (Sum.inl (v, 0)) + q (Sum.inl (v, 1)) + q (Sum.inl (v, 2)) = 0) :
    ∑ i : Fin (m + 1), q (Sum.inl (lower i, 0)) = q (Sum.inr 0) + q (Sum.inr 1) := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have h3 : ∀ x y z : ZMod 2, x + y + z = 0 → x = y + z := by decide
  have e1 : ∀ i : Fin (m + 1), q (Sum.inl (lower i, 0)) =
      q (Sum.inl (lower i, 1)) + q (Sum.inl (lower i, 2)) := fun i => h3 _ _ _ (hv (lower i))
  simp only [e1]
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => q (Sum.inl
    (lower i, 2)))]
  have e2 : ∀ i : Fin m, q (Sum.inl (lower i.castSucc, 2)) = q (Sum.inl (lower i.succ, 1)) := by
    intro i
    rw [← vogelLadder_pair_lower_castSucc_two m i, hq]
  have e3 : q (Sum.inl (lower (Fin.last m), 2)) = q (Sum.inr 1) := by
    rw [← vogelLadder_pair_leg_one m, hq]
  have e4 : q (Sum.inl (lower 0, 1)) = q (Sum.inr 0) := by
    rw [← vogelLadder_pair_leg_zero m, hq]
  simp only [e2]
  rw [e3, e4]
  linear_combination h2 (∑ i : Fin m, q (Sum.inl (lower i.succ, 1)))

/-- The degree of the leg `2` of a ladder is the sum of the degrees of the legs `0` and `1`, for
degrees that are equal at the two ends of every edge and add up to zero at every vertex. -/
theorem degree_leg_two_eq (hq : ∀ x, q ((vogelLadder (m + 1)).pair x) = q x)
    (hv : ∀ v, q (Sum.inl (v, 0)) + q (Sum.inl (v, 1)) + q (Sum.inl (v, 2)) = 0) :
    q (Sum.inr 2) = q (Sum.inr 0) + q (Sum.inr 1) := by
  have h3 : ∀ x y z : ZMod 2, x + y + z = 0 → x = y + z := by decide
  rw [← sum_degree_rung_eq_legs hq hv, sum_degree_rung_eq_apex hq hv, ← hq (Sum.inr 2),
    vogelLadder_pair_leg_two]
  exact h3 _ _ _ (hv apex)

variable {R : Type*} [CommRing R]

/-- A sign identity for one rung of the ladder. -/
theorem ksgn_rung (x y w : ZMod 2) :
    ksgn R y x * ksgn R x (x + w) = ksgn R x (y + w) * ksgn R x x := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h w with rfl | rfl <;>
    simp [ksgn, h11]

/-- A sign identity for the legs and the top vertex of the ladder. -/
theorem ksgn_ladder (a₀ a₁ c₁ c₂ : ZMod 2) :
    ksgn R (c₁ + c₂) a₁ * (ksgn R (c₁ + c₂) (a₀ + c₁ + c₂) * ksgn R (c₁ + c₂) (c₁ + c₂)) *
        ksgn R a₁ (c₁ + c₂) * ksgn R c₁ (c₁ + c₂) * ksgn R a₀ a₁ * ksgn R a₀ (c₁ + c₂) *
        ksgn R c₂ (c₁ + c₂) =
      ksgn R a₀ a₁ * ksgn R (c₁ + c₂) (c₁ + c₂) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a₀ with rfl | rfl <;> rcases h a₁ with rfl | rfl <;> rcases h c₁ with rfl | rfl <;>
    rcases h c₂ with rfl | rfl <;> simp [ksgn, h11]

/-- **The sign of the ladder in the folded row.** For degrees of the half-edges that are equal
at the two ends of every edge and add up to zero at every vertex, the sign of the crossings of
odd edges of the ladder in the folded row is the Koszul sign of the legs `0` and `1` times the
sign of the degree of the leg `2`. -/
theorem crossSign_ladderRow (hq : ∀ x, q ((vogelLadder (m + 1)).pair x) = q x)
    (hv : ∀ v, q (Sum.inl (v, 0)) + q (Sum.inl (v, 1)) + q (Sum.inl (v, 2)) = 0) :
    crossSign R (ladderRow (m + 1)) (vogelLadder (m + 1)).pair q =
      ksgn R (q (Sum.inr 0)) (q (Sum.inr 1)) * ksgn R (q (Sum.inr 2)) (q (Sum.inr 2)) := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have h3 : ∀ x y z : ZMod 2, x + y + z = 0 → x = y + z := by decide
  have h3' : ∀ x y z : ZMod 2, x + y + z = 0 → y = x + z := by decide
  have h3'' : ∀ x y z : ZMod 2, x + y + z = 0 → z = x + y := by decide
  have e_apex : q (Sum.inl (apex, 0)) = q (Sum.inr 2) := by
    rw [← vogelLadder_pair_leg_two m, hq]
  have e_l01 : q (Sum.inl (lower 0, 1)) = q (Sum.inr 0) := by
    rw [← vogelLadder_pair_leg_zero m, hq]
  have e_ll2 : q (Sum.inl (lower (Fin.last m), 2)) = q (Sum.inr 1) := by
    rw [← vogelLadder_pair_leg_one m, hq]
  have e_u02 : q (Sum.inl (upper 0, 2)) = q (Sum.inl (apex, 1)) := by
    rw [← vogelLadder_pair_apex_one m, hq]
  have e_ul1 : q (Sum.inl (upper (Fin.last m), 1)) = q (Sum.inl (apex, 2)) := by
    rw [← vogelLadder_pair_apex_two m, hq]
  have e_low : ∀ i : Fin m, q (Sum.inl (lower i.castSucc, 2)) = q (Sum.inl (lower i.succ, 1)) := by
    intro i
    rw [← vogelLadder_pair_lower_castSucc_two m i, hq]
  have e_up : ∀ i : Fin m, q (Sum.inl (upper i.succ, 2)) = q (Sum.inl (upper i.castSucc, 1)) := by
    intro i
    rw [← vogelLadder_pair_upper_castSucc_one m i, hq]
  have v_up : ∀ i : Fin (m + 1), q (Sum.inl (upper i, 1)) =
      q (Sum.inl (lower i, 0)) + q (Sum.inl (upper i, 2)) := by
    intro i
    have h := h3' _ _ _ (hv (upper i))
    rw [h, ← vogelLadder_pair_upper_zero m i, hq]
  have v_low : ∀ i : Fin (m + 1), q (Sum.inl (lower i, 2)) =
      q (Sum.inl (lower i, 0)) + q (Sum.inl (lower i, 1)) := fun i => h3'' _ _ _ (hv (lower i))
  have v_apex : q (Sum.inr 2) = q (Sum.inl (apex, 1)) + q (Sum.inl (apex, 2)) := by
    rw [← e_apex]
    exact h3 _ _ _ (hv apex)
  have inv : ∀ i : Fin (m + 1), q (Sum.inl (lower i, 1)) + q (Sum.inl (upper i, 2)) =
      q (Sum.inr 0) + q (Sum.inl (apex, 1)) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [e_l01, e_u02]
    | succ i ih =>
      rw [← e_low, e_up, v_low, v_up]
      linear_combination ih + h2 (q (Sum.inl (lower i.castSucc, 0)))
  have hsum := sum_degree_rung_eq_apex hq hv
  -- the two products along the upper rail
  have hU : (∏ i : Fin m, ksgn R (q (Sum.inl (lower i.castSucc, 0))) (q (Sum.inl (upper i.succ, 2)))) *
      (∏ i : Fin m, ksgn R (q (Sum.inl (lower i.castSucc, 0)))
        (q (Sum.inl (upper (Fin.last m), 1)))) =
      ∏ i : Fin (m + 1), ksgn R (q (Sum.inl (lower i, 0)))
        (q (Sum.inl (lower i, 0)) + (q (Sum.inl (upper i, 2)) + q (Sum.inl (apex, 2)))) := by
    rw [Fin.prod_univ_castSucc, ← Finset.prod_mul_distrib]
    have hlast : ksgn R (q (Sum.inl (lower (Fin.last m), 0)))
        (q (Sum.inl (lower (Fin.last m), 0)) + (q (Sum.inl (upper (Fin.last m), 2)) +
          q (Sum.inl (apex, 2)))) = 1 := by
      rw [← add_assoc, ← v_up, e_ul1, h2, ksgn_zero_right]
    rw [hlast, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ksgn_add_right, e_up, e_ul1, v_up, add_assoc]
  -- the two products along the lower rail
  have hL : ksgn R (q (Sum.inl (lower 0, 0))) (q (Sum.inl (lower 0, 1))) *
      (∏ i : Fin m, ksgn R (q (Sum.inl (lower i.castSucc, 2))) (q (Sum.inl (lower i.succ, 0)))) =
      ∏ i : Fin (m + 1), ksgn R (q (Sum.inl (lower i, 1))) (q (Sum.inl (lower i, 0))) := by
    rw [Fin.prod_univ_succ, ksgn_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [e_low]
  have hprod : (∏ i : Fin (m + 1), ksgn R (q (Sum.inl (lower i, 1))) (q (Sum.inl (lower i, 0)))) *
      (∏ i : Fin (m + 1), ksgn R (q (Sum.inl (lower i, 0)))
        (q (Sum.inl (lower i, 0)) + (q (Sum.inl (upper i, 2)) + q (Sum.inl (apex, 2))))) =
      ksgn R (q (Sum.inl (apex, 1)) + q (Sum.inl (apex, 2)))
          (q (Sum.inr 0) + q (Sum.inl (apex, 1)) + q (Sum.inl (apex, 2))) *
        ksgn R (q (Sum.inl (apex, 1)) + q (Sum.inl (apex, 2)))
          (q (Sum.inl (apex, 1)) + q (Sum.inl (apex, 2))) := by
    rw [← Finset.prod_mul_distrib, ← hsum, ksgn_sum_left, ksgn_sum_self, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ksgn_rung, ← add_assoc, inv]
  rw [crossSign_ladderRow_eq]
  calc _ = (∏ x : Fin (m + 1), ksgn R (q (Sum.inl (lower x, 0)))
          (q (Sum.inl (lower (Fin.last m), 2)))) *
        ((∏ i : Fin (m + 1), ksgn R (q (Sum.inl (lower i, 1))) (q (Sum.inl (lower i, 0)))) *
          (∏ i : Fin (m + 1), ksgn R (q (Sum.inl (lower i, 0)))
            (q (Sum.inl (lower i, 0)) + (q (Sum.inl (upper i, 2)) + q (Sum.inl (apex, 2)))))) *
        ksgn R (q (Sum.inl (lower (Fin.last m), 2))) (q (Sum.inl (apex, 0))) *
        ksgn R (q (Sum.inl (upper 0, 2))) (q (Sum.inl (apex, 0))) *
        ksgn R (q (Sum.inl (lower 0, 1))) (q (Sum.inl (lower (Fin.last m), 2))) *
        ksgn R (q (Sum.inl (lower 0, 1))) (q (Sum.inl (apex, 0))) *
        ksgn R (q (Sum.inl (upper (Fin.last m), 1))) (q (Sum.inl (apex, 0))) := by
        rw [← hU, ← hL]
        ring
    _ = _ := by
        rw [hprod, ← ksgn_sum_left, hsum, e_ll2, e_apex, e_u02, e_l01, e_ul1, v_apex]
        exact ksgn_ladder _ _ _ _

end Sign

end Edges

end Diagram

end Jacobi
