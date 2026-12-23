/-
The Conway polynomial of a knot diagram is even and has constant term `1`.
-/
import Canon.Alexander.Normalized
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.LinkPoly.ConwayDescent

/-!
# Parity in the state sum of the Conway polynomial

The state sum `LinkPoly.conway` of an oriented diagram runs over the sets `S` of crossings whose
smoothing is one closed curve, ascending from the starting arc.  The walk along the smoothed
curve is a permutation of the darts at which strands arrive, and it differs from the walk along
the diagram itself by one transposition for every crossing of `S`.  When the smoothing is one
closed curve this permutation is a cycle of even length, so that the parity of the number of
crossings of `S` is the same for all such sets.  No planarity is needed.

For a diagram of a knot the empty set is one of them: the Conway polynomial of a knot diagram
has constant term `1` and only even powers of `z`, and the symmetrised Alexander polynomial of
the diagram is unchanged by `t ↦ t⁻¹` and takes the value `1` at `t = 1`.

## Main results

* `LinkPoly.conway.neg_one_pow_card_eq`: two sets of crossings whose smoothings are single closed
  curves have cardinalities of the same parity.
* `LinkPoly.coeff_conway`: the coefficients of the Conway polynomial are the sums `conway.coeff`.
* `LinkPoly.coeff_zero_conway_of_numComponents_eq_one`,
  `LinkPoly.coeff_conway_of_odd`: the Conway polynomial of a knot diagram has constant term `1`
  and no odd powers of `z`.
* `LinkPoly.invert_symmetrizedAlexander_of_numComponents_eq_one`,
  `LinkPoly.eval₂_one_symmetrizedAlexander_of_numComponents_eq_one`,
  `LinkPoly.isConwayNormalized_of_mapDomain_eq`: the symmetrised Alexander polynomial of a knot
  diagram is symmetric and has the value `1` at `1`; a Laurent polynomial in `t` that becomes the
  symmetrised Alexander polynomial in the variable `t ^ (1 / 2)` is Conway-normalised.
-/

namespace LinkPoly

open Diagram PD Equiv Descent

namespace conway

variable {D : PD} (o : D.Orientation)

/-- The walk along the diagram with the crossings of `S` smoothed, as a permutation of the darts
at which strands arrive. -/
def arrivingWalk (S : Finset D.Crossing) : Perm {d : D.Dart // o.out d = false} :=
  (walk o S).subtypePerm fun d => by rw [out_walk]

/-- A step of the walk on the darts at which strands arrive. -/
theorem arrivingWalk_apply (S : Finset D.Crossing) (x : {d : D.Dart // o.out d = false}) :
    (arrivingWalk o S x : D.Dart) = walk o S x := rfl

/-- Smoothing one more crossing changes the walk on the darts at which strands arrive by the
transposition of the two darts at which the strands arrive at this crossing. -/
theorem arrivingWalk_insert {S : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ S)
    (a : {d : D.Dart // o.out d = false}) (ha : a.1.1 = c) :
    arrivingWalk o (insert c S) =
      arrivingWalk o S * swap a ⟨partner o a, (out_partner o a).trans a.2⟩ := by
  refine Equiv.ext fun x => Subtype.ext ?_
  rw [Perm.mul_apply, arrivingWalk_apply, arrivingWalk_apply, walk_apply, walk_apply]
  congr 1
  have hp : (partner o a.1).1 = c := (partner_fst o a).trans ha
  by_cases hx : x.1.1 = c
  · rcases eq_or_eq_partner o (d := a.1) (w := x.1) (hx.trans ha.symm) (x.2.trans a.2.symm)
      with h | h
    · have hxa : x = a := Subtype.ext h
      subst hxa
      rw [swap_apply_left]
      unfold turn
      rw [if_pos (by rw [ha]; exact Finset.mem_insert_self c S), if_neg (by rw [hp]; exact hc)]
    · have hxa : x = ⟨partner o a, (out_partner o a).trans a.2⟩ := Subtype.ext h
      subst hxa
      rw [swap_apply_right]
      unfold turn
      rw [if_pos (by rw [hp]; exact Finset.mem_insert_self c S), if_neg (by rw [ha]; exact hc),
        partner_partner]
  · have h1 : x ≠ a := fun h => hx (h ▸ ha)
    have h2 : x ≠ ⟨partner o a, (out_partner o a).trans a.2⟩ := fun h => hx (h ▸ hp)
    rw [swap_apply_of_ne_of_ne h1 h2]
    unfold turn
    by_cases hS : x.1.1 ∈ S
    · rw [if_pos (Finset.mem_insert_of_mem hS), if_pos hS]
    · rw [if_neg (fun h => by
        rcases Finset.mem_insert.1 h with h | h
        · exact hx h
        · exact hS h), if_neg hS]

/-- The strands arrive at two darts of every crossing: one of them. -/
theorem exists_fst_eq_out_eq_false (c : D.Crossing) : ∃ a : D.Dart, a.1 = c ∧ o.out a = false := by
  by_cases h : o.out (c, 0) = false
  · exact ⟨(c, 0), rfl, h⟩
  · refine ⟨D.opp (c, 0), rfl, ?_⟩
    rw [o.out_opp]
    simpa using h

/-- The sign of the walk along the diagram with the crossings of `S` smoothed, on the darts at
which strands arrive, is `(-1) ^ |S|` times the sign of the walk along the diagram itself. -/
theorem sign_arrivingWalk (S : Finset D.Crossing) :
    Perm.sign (arrivingWalk o S) = (-1) ^ S.card * Perm.sign (arrivingWalk o ∅) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih =>
    obtain ⟨a, ha, hao⟩ := exists_fst_eq_out_eq_false o c
    have hne : (⟨a, hao⟩ : {d : D.Dart // o.out d = false}) ≠
        ⟨partner o a, (out_partner o a).trans hao⟩ := fun h =>
      partner_ne o a (congrArg Subtype.val h).symm
    rw [arrivingWalk_insert o hc ⟨a, hao⟩ ha, Perm.sign_mul, Perm.sign_swap hne, ih,
      Finset.card_insert_of_notMem hc, pow_succ]
    simp only [mul_neg, mul_one, neg_mul]

/-- If the walk along the smoothed diagram runs through all the darts at which strands arrive,
its sign on these darts is `-1`: it is a cycle of even length. -/
theorem sign_arrivingWalk_of_sameCycle {S : Finset D.Crossing} (hn : 0 < D.numCrossings)
    (h : ∀ x y : D.Dart, o.out x = false → o.out y = false → (walk o S).SameCycle x y) :
    Perm.sign (arrivingWalk o S) = -1 := by
  have hs : ∀ x y : {d : D.Dart // o.out d = false}, (arrivingWalk o S).SameCycle x y :=
    fun x y => Perm.sameCycle_subtypePerm.2 (h x y x.2 y.2)
  obtain ⟨a, -, hao⟩ := exists_fst_eq_out_eq_false o ⟨0, hn⟩
  have hmoved : ∀ x : {d : D.Dart // o.out d = false}, arrivingWalk o S x ≠ x := by
    intro x hx
    have h1 := (hs x ⟨a, hao⟩).eq_of_left hx
    have h2 := (hs x ⟨partner o a, (out_partner o a).trans hao⟩).eq_of_left hx
    exact partner_ne o a (congrArg Subtype.val (h2.symm.trans h1))
  have hcyc : (arrivingWalk o S).IsCycle :=
    ⟨⟨a, hao⟩, hmoved _, fun y _ => hs _ y⟩
  have hsupp : (arrivingWalk o S).support = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Perm.mem_support.2 (hmoved x)
  rw [hcyc.sign, hsupp, Finset.card_univ, Fintype.card_subtype, card_filter_out_eq_false,
    Even.neg_one_pow (even_two_mul _)]

/-- The walk along a smoothed diagram that is one closed curve runs through all the darts at
which strands arrive. -/
theorem sameCycle_walk_of_isAscending {S : Finset D.Crossing} {b : D.Dart}
    (hb : o.out b = true) (h : IsAscending D o S b) (x y : D.Dart) (hx : o.out x = false)
    (hy : o.out y = false) : (walk o S).SameCycle x y := by
  obtain ⟨T, hT, -⟩ := (isAscending_iff_asc o S hb).1 h
  have key : ∀ z : D.Dart, o.out z = false → (walk o S).SameCycle (D.edge b) z := by
    intro z hz
    obtain ⟨k, hk⟩ := hT.exists_iterate (walk o S).injective
      (fun a ha => (out_walk o S a).trans ha) hz
    exact ⟨k, by rw [zpow_natCast, ← Perm.iterate_eq_pow]; exact hk⟩
  exact (key x hx).symm.trans (key y hy)

/-- **Parity of the states.**  Two sets of crossings of an oriented diagram whose smoothings are
single closed curves, ascending from some arcs, have cardinalities of the same parity. -/
theorem neg_one_pow_card_eq {S S' : Finset D.Crossing} {b b' : D.Dart} (hb : o.out b = true)
    (hb' : o.out b' = true) (h : IsAscending D o S b) (h' : IsAscending D o S' b') :
    (-1 : ℤˣ) ^ S.card = (-1) ^ S'.card := by
  have hn : 0 < D.numCrossings := Fin.pos b.1
  have h1 := sign_arrivingWalk_of_sameCycle o hn (sameCycle_walk_of_isAscending o hb h)
  have h2 := sign_arrivingWalk_of_sameCycle o hn (sameCycle_walk_of_isAscending o hb' h')
  rw [sign_arrivingWalk] at h1 h2
  exact mul_right_cancel (h1.trans h2.symm)

/-- In a diagram of a knot every set of crossings whose smoothing is a single closed curve,
ascending from some arc, has an even number of elements. -/
theorem even_card_of_isAscending {S : Finset D.Crossing} {b : D.Dart} (hb : o.out b = true)
    (h1 : D.numComponentsB = 1) (h : IsAscending D o S b) : Even S.card := by
  have h0 := isAscending_empty_of_numComponents_eq_one o hb h1
  have h2 := neg_one_pow_card_eq o hb hb h h0
  rw [Finset.card_empty, pow_zero] at h2
  exact (neg_one_pow_eq_one_iff_even (by decide)).1 h2

end conway

/-- The coefficient of `z ^ k` in the Conway polynomial of an oriented diagram is the sum over
the contributing sets of `k` crossings. -/
theorem coeff_conway (D : PD) (o : D.Orientation) (k : ℕ) :
    (conway D o).coeff k = conway.coeff D o k := by
  rw [conway, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Finset.mem_Iic, not_le] at hk
    unfold conway.coeff
    have he : (Finset.univ : Finset D.Crossing).powersetCard k = ∅ := by
      apply Finset.powersetCard_eq_empty.2
      rw [Finset.card_univ]
      exact (Fintype.card_fin D.numCrossings).trans_lt hk
    rw [he]
    rfl

/-- The Conway polynomial of a diagram of a knot has constant term `1`. -/
theorem coeff_zero_conway_of_numComponents_eq_one (D : PD) (o : D.Orientation)
    (h : D.numComponentsB = 1) : (conway D o).coeff 0 = 1 := by
  rcases D.numComponents_eq_one_iff.1 h with ⟨h0, hl⟩ | ⟨-, hl⟩
  · rw [conway.conway_of_numCrossings_eq_zero D o h0, if_pos hl.le, Polynomial.coeff_one_zero]
  · have hn : 0 < D.numCrossings := by
      by_contra hn
      have h0 : D.numCrossings = 0 := by omega
      have := (D.numComponents_eq_zero_iff).2 ⟨h0, hl⟩
      omega
    rw [coeff_conway]
    unfold conway.coeff
    have hc : conway.Contributes D o ∅ := by
      unfold conway.Contributes
      rw [dif_pos hn]
      exact ⟨hl, conway.isAscending_empty_of_numComponents_eq_one o
        (conway.out_start D o hn) h⟩
    rw [Finset.powersetCard_zero, Finset.filter_singleton, if_pos hc, Finset.sum_singleton,
      Finset.prod_empty]

/-- The Conway polynomial of a diagram of a knot has no odd powers of `z`. -/
theorem coeff_conway_of_odd (D : PD) (o : D.Orientation) (h : D.numComponentsB = 1) {k : ℕ}
    (hk : Odd k) : (conway D o).coeff k = 0 := by
  rw [coeff_conway]
  unfold conway.coeff
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  exfalso
  have hn : 0 < D.numCrossings := by
    by_contra hn
    have h0 : Fintype.card D.Crossing = 0 := by
      rw [Fintype.card_fin]
      omega
    have h1 := Finset.card_le_univ S
    rw [h0, hS.1.2] at h1
    obtain ⟨m, rfl⟩ := hk
    omega
  have hc := hS.2
  unfold conway.Contributes at hc
  rw [dif_pos hn] at hc
  have he := conway.even_card_of_isAscending o (conway.out_start D o hn) h hc.2
  rw [hS.1.2] at he
  exact (Nat.not_even_iff_odd.2 hk) he

open LaurentPolynomial

/-- The symmetrised Alexander polynomial of a diagram of a knot is unchanged by `t ↦ t⁻¹`. -/
theorem invert_symmetrizedAlexander_of_numComponents_eq_one (D : PD) (o : D.Orientation)
    (h : D.numComponentsB = 1) :
    invert (symmetrizedAlexander D o) = symmetrizedAlexander D o := by
  unfold symmetrizedAlexander
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [map_zsmul, map_pow, map_sub, invert_T, invert_T, neg_neg, ← neg_sub (T 1) (T (-1)),
      hk.neg_pow]
  · rw [coeff_conway_of_odd D o h hk, zero_smul, map_zero]

/-- The symmetrised Alexander polynomial of a diagram of a knot has the value `1` at `t = 1`. -/
theorem eval₂_one_symmetrizedAlexander_of_numComponents_eq_one (D : PD) (o : D.Orientation)
    (h : D.numComponentsB = 1) :
    eval₂ (RingHom.id ℤ) 1 (symmetrizedAlexander D o) = 1 := by
  have h1 := eval₂_symmetrizedAlexander (K := ℤ) 1 D o
  rw [Int.castRingHom_int] at h1
  rw [h1, inv_one, Units.val_one, sub_self, Polynomial.eval₂_at_zero, RingHom.id_apply,
    coeff_zero_conway_of_numComponents_eq_one D o h]

/-- A Laurent polynomial in `t` that becomes the symmetrised Alexander polynomial of a diagram
of a knot when it is written in the variable `t ^ (1 / 2)` is Conway-normalised: it is unchanged
by `t ↦ t⁻¹` and has the value `1` at `t = 1`. -/
theorem isConwayNormalized_of_mapDomain_eq (D : PD) (o : D.Orientation)
    (h : D.numComponentsB = 1) {χ : ℤ[T;T⁻¹]}
    (hχ : AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) χ = symmetrizedAlexander D o) :
    Alexander.IsConwayNormalized χ := by
  have hinj : Function.Injective fun i : ℤ => 2 * i := fun i j hij => by
    simp only at hij
    omega
  have hcoeff : ∀ i : ℤ, (symmetrizedAlexander D o).coeff (2 * i) = χ.coeff i := by
    intro i
    rw [← hχ, AddMonoidAlgebra.coeff_mapDomain]
    exact Finsupp.mapDomain_apply hinj _ i
  constructor
  · ext i
    rw [invert_apply, ← hcoeff, ← hcoeff, mul_neg, ← invert_apply,
      invert_symmetrizedAlexander_of_numComponents_eq_one D o h]
  · have key : ∀ p : ℤ[T;T⁻¹], eval₂ (RingHom.id ℤ) 1
        (AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) p) = eval₂ (RingHom.id ℤ) 1 p := by
      intro p
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => rw [AddMonoidAlgebra.mapDomain_zero]
      | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hx, hy]
      | single m r =>
        rw [AddMonoidAlgebra.mapDomain_single, single_eq_C_mul_T, single_eq_C_mul_T, map_mul,
          map_mul, eval₂_T, eval₂_T, one_zpow, one_zpow]
    rw [← key, hχ, eval₂_one_symmetrizedAlexander_of_numComponents_eq_one D o h]

end LinkPoly
