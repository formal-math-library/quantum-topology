/-
The potential of the dart wiring of an oriented tangle diagram.
-/
import Canon.Lemmas.KhovanovRozansky.Wiring

/-!
# The potential of the dart wiring

The potentials of the factors of the dart wiring of an oriented tangle diagram, with any crossings
pulled straight, add up to the potential `∑ ± xᵢⁿ⁺¹` of the end points
(`KhovanovRozansky.wiringPiece_dartCodesErased_fst`): at every dart of a crossing the contribution
of the crossing, or of the arc through it, cancels against that of the arc along the edge.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ} {n : ℕ}

/-- At a crossing of an oriented diagram, the values of `T` at the two outgoing darts minus its
values at the two incoming darts is the signed sum of the values of `T` over the four darts. -/
theorem crossing_dart_sum_eq {M : Type*} [AddCommGroup M] {D : TangleB.RawPD a b}
    (o : D.Orientation) (T : D.Dart → M) (c : D.Crossing) :
    T (Sum.inl (c, Raw.outIndex o c + 1)) + T (Sum.inl (c, Raw.outIndex o c))
        - T (Sum.inl (c, Raw.outIndex o c + 3)) - T (Sum.inl (c, Raw.outIndex o c + 2))
      = ∑ k : ZMod 4, if o.out (Sum.inl (c, k)) = true then T (Sum.inl (c, k))
          else -T (Sum.inl (c, k)) := by
  have h4 : ∀ g : ZMod 4 → M, ∑ k, g k = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  have h2 : o.out (Sum.inl (c, 2)) = !o.out (Sum.inl (c, 0)) := o.out_opp (c, 0)
  have h3 : o.out (Sum.inl (c, 3)) = !o.out (Sum.inl (c, 1)) := o.out_opp (c, 1)
  rw [h4]
  unfold Raw.outIndex
  cases h0 : o.out (Sum.inl (c, 0)) <;> cases h1 : o.out (Sum.inl (c, 1)) <;>
    rw [h0] at h2 <;> rw [h1] at h3 <;> simp only [Bool.not_true, Bool.not_false] at h2 h3
  · have e1 : ((2 : ZMod 4) + 1) = 3 := by decide
    have e2 : ((2 : ZMod 4) + 2) = 0 := by decide
    have e3 : ((2 : ZMod 4) + 3) = 1 := by decide
    simp only [h2, h3, if_true, if_false, e1, e2, e3, Bool.false_eq_true]
    abel
  · have e1 : ((1 : ZMod 4) + 1) = 2 := by decide
    have e2 : ((1 : ZMod 4) + 2) = 3 := by decide
    have e3 : ((1 : ZMod 4) + 3) = 0 := by decide
    simp only [h2, h3, if_true, if_false, e1, e2, e3, Bool.false_eq_true]
    abel
  · have e1 : ((3 : ZMod 4) + 1) = 0 := by decide
    have e2 : ((3 : ZMod 4) + 2) = 1 := by decide
    have e3 : ((3 : ZMod 4) + 3) = 2 := by decide
    simp only [h2, h3, if_true, if_false, e1, e2, e3, Bool.false_eq_true]
    abel
  · have e1 : ((0 : ZMod 4) + 1) = 1 := by decide
    have e2 : ((0 : ZMod 4) + 2) = 2 := by decide
    have e3 : ((0 : ZMod 4) + 3) = 3 := by decide
    simp only [h2, h3, if_true, if_false, e1, e2, e3, Bool.false_eq_true]
    abel

/-- The sum of `T (edge d) - T d` over the darts `d` at which an edge starts: each dart
contributes the value of `T` with the sign `-` if the strand is directed away from it and `+`
if it is directed towards it. -/
theorem sum_map_filter_out_sub {M : Type*} [AddCommGroup M] {D : TangleB.RawPD a b}
    (o : D.Orientation) (T : D.Dart → M) :
    ((((Raw.allDarts D).filter fun d => o.out d).map fun d => T (D.edge d) - T d)).sum
      = ∑ d : D.Dart, if o.out d = true then -T d else T d := by
  have hfilter : ((((Raw.allDarts D).filter fun d => o.out d).map fun d => T (D.edge d) - T d)).sum
      = ((Raw.allDarts D).map fun d => if o.out d = true then T (D.edge d) - T d else 0).sum := by
    induction Raw.allDarts D with
    | nil => rfl
    | cons d l ih =>
      by_cases hd : o.out d = true
      · simp [hd, ih]
      · simp [hd, ih]
  have hedge : ∑ d : D.Dart, (if o.out d = true then T (D.edge d) else 0)
      = ∑ d : D.Dart, if o.out d = true then 0 else T d := by
    have hinv : Function.Involutive D.edge := D.edge_edge
    rw [← Equiv.sum_comp (Function.Involutive.toPerm D.edge hinv)
      fun d => if o.out d = true then (0 : M) else T d]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Function.Involutive.coe_toPerm, o.out_edge]
    cases o.out d <;> simp
  have hsplit : ∀ d : D.Dart,
      (if o.out d = true then T (D.edge d) - T d else 0)
        = (if o.out d = true then T (D.edge d) else 0) - (if o.out d = true then T d else 0) := by
    intro d
    split_ifs <;> simp
  rw [hfilter, Raw.sum_map_allDarts]
  simp only [hsplit]
  rw [Finset.sum_sub_distrib, hedge, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- The signed sum over the crossings and the edges of an oriented diagram: the contributions of
the darts at the crossings cancel, and the end point `p` is left with the sign `-` if the strand
starts at `p` and `+` if it ends there. -/
theorem sum_crossings_add_sum_edges {M : Type*} [AddCommGroup M] {D : TangleB.RawPD a b}
    (o : D.Orientation) (T : D.Dart → M) :
    ∑ c : D.Crossing,
        (T (Sum.inl (c, Raw.outIndex o c + 1)) + T (Sum.inl (c, Raw.outIndex o c))
          - T (Sum.inl (c, Raw.outIndex o c + 3)) - T (Sum.inl (c, Raw.outIndex o c + 2)))
      + ((((Raw.allDarts D).filter fun d => o.out d).map fun d => T (D.edge d) - T d)).sum
      = ∑ p : Fin a ⊕ Fin b, if o.out (Sum.inr p) = true then -T (Sum.inr p) else T (Sum.inr p) := by
  rw [sum_map_filter_out_sub o T, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [crossing_dart_sum_eq o T]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  have : ∀ c : D.Crossing,
      (∑ k : ZMod 4, (if o.out (Sum.inl (c, k)) = true then T (Sum.inl (c, k))
          else -T (Sum.inl (c, k))))
        + ∑ k : ZMod 4, (if o.out (Sum.inl (c, k)) = true then -T (Sum.inl (c, k))
          else T (Sum.inl (c, k))) = 0 := by
    intro c
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_eq_zero fun c _ => this c, zero_add]

/-- The potentials of the two arcs through a crossing add up to the potential of the crossing. -/
theorem sum_potential_throughCodes (D : TangleB.RawPD a b) (o : D.Orientation) (c : D.Crossing) :
    ((Raw.throughCodes D o c).map (PieceCode.potential n)).sum =
      (Raw.crossingCode D o c).potential n := by
  simp only [Raw.throughCodes, Raw.crossingCode, PieceCode.potential, crossingPotential,
    List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The potentials of the dart wiring of an oriented diagram, with any crossings pulled straight,
add up to the potential of the end points. -/
theorem wiringPiece_dartCodesErased_fst (D : TangleB.RawPD a b) (o : D.Orientation)
    (cs : List D.Crossing) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    (wiringPiece n (Raw.dartCodesErased D o cs)).1 =
      MvPolynomial.rename (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε) := by
  have key := sum_crossings_add_sum_edges o
    (fun d : D.Dart => (MvPolynomial.X d : MvPolynomial D.Dart ℚ) ^ (n + 1))
  rw [wiringPiece_fst]
  unfold Raw.dartCodesErased
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
  have h0 : ((List.replicate D.loops (PieceCode.circle : PieceCode D.Dart)).map
      (PieceCode.potential n)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [List.eq_of_mem_replicate hp]
    rfl
  have h1 : (((List.finRange D.numCrossings).flatMap fun c =>
      if c ∈ cs then Raw.throughCodes D o c else [Raw.crossingCode D o c]).map
        (PieceCode.potential n)).sum
      = ∑ c : D.Crossing, (Raw.crossingCode D o c).potential n := by
    rw [List.flatMap_def, sum_map_flatten, List.map_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply]
    split_ifs
    · exact sum_potential_throughCodes D o c
    · simp
  have h2 : ((Raw.edgeCodes D o).map (PieceCode.potential n)).sum
      = ((((Raw.allDarts D).filter fun d => o.out d).map fun d =>
          (MvPolynomial.X (D.edge d) : MvPolynomial D.Dart ℚ) ^ (n + 1)
            - MvPolynomial.X d ^ (n + 1))).sum := by
    unfold Raw.edgeCodes
    rw [List.map_map]
    rfl
  rw [h0, add_zero, h1, h2]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · unfold boundaryPotential
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hε p, map_mul, map_pow, MvPolynomial.rename_X]
    split_ifs <;> simp

/-- The potentials of the dart wiring add up to the potential of the end points. -/
theorem wiringPiece_dartCodes_fst (D : TangleB.RawPD a b) (o : D.Orientation)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    (wiringPiece n (Raw.dartCodes D o)).1 =
      MvPolynomial.rename (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε) :=
  wiringPiece_dartCodesErased_fst D o [] ε hε

end KhovanovRozansky
