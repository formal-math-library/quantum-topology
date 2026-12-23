/-
The pentagon and hexagon maps of a commutation, in the proofs and in the official version.
-/
import Canon.Lemmas.Dowlin.Commute
import Canon.Lemmas.Grid.CommutationSignedMaps
import Canon.Lemmas.Grid.MonomialModel
import Canon.Published3.Grid.CommutationMaps
import Canon.Published3.Grid.ElementaryMoves

/-!
# The pentagon and hexagon maps of a commutation

The official maps `Published3.GridCommutation.pentagonMap` and
`Published3.GridCommutation.hexagonMap` count all empty pentagons and hexagons of a commutation.
The proofs use two wider families of maps:

* `Grid.Diagram.commPent` and `Grid.Diagram.hexOp`, which leave out the pentagons and hexagons that
  contain an `X` of a column of a given set `B`, on the free module on the monomial multiples of the
  grid states;
* `Grid.pentMap` and `Grid.hexMap`, in which every cell of the grid has a weight.

The official maps are the members of these families for empty `B`, and for the weight `U_i` at the
`i`-th `O` and `1` elsewhere.

## Main results

* `Published3.Links.CommutationMaps.commPent_eq`, `Published3.Links.CommutationMaps.commPent_single`
  and `Published3.Links.CommutationMaps.pentagonMap_eq_pentMap`
* `Published3.Links.CommutationMaps.hexOp_eq`, `Published3.Links.CommutationMaps.hexOp_single` and
  `Published3.Links.CommutationMaps.hexagonMap_eq_hexMap`
-/

namespace Published3.Links.CommutationMaps

open Finset _root_.Grid GridCommutation

variable {n : ℕ} {G : Grid.Diagram n} (c : GridCommutation G) {k : Type*} [CommRing k]

/-- The two columns of a commutation are different. -/
theorem left_ne_right : c.left ≠ c.right := fun h => by simpa [h] using c.right_eq

/-- The two points at which the old and the new vertical circle meet lie in different rows. -/
theorem a_ne_b : c.a ≠ c.b := by
  intro h
  have := c.O_right
  rw [h] at this
  simp only [InArc, Fin.lt_def, Fin.le_def] at this
  omega

/-- The same commutation for the diagram in which the `O`s and the `X`s change places. -/
def exchange : GridCommutation (⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩ : Grid.Diagram n) where
  left := c.left
  right := c.right
  right_eq := c.right_eq
  a := c.a
  b := c.b
  O_right := c.X_right
  X_right := c.O_right
  O_left := c.X_left
  X_left := c.O_left

/-- Signs do not matter over a ring in which `2 = 0`. -/
theorem cast_unit (h : (2 : k) = 0) (u : ℤˣ) : ((u : ℤ) : k) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Units.val_one, Int.cast_one]
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_eq_iff_add_eq_zero,
      one_add_one_eq_two, h]

/-! ### Pentagons -/

/-- The sign of a pentagon, as an integer: that of its rectangle if the pentagon lies to the left of
its side on the moved circle, and the opposite one otherwise. -/
theorem sign_pentagon (S : EmptyRectB n → ℤˣ) (r : EmptyRectB n) :
    ((if r.rect.right = c.right then S r else -S r : ℤˣ) : ℤ) =
      -(sideSign c.right r.rect * ((S r : ℤˣ) : ℤ)) := by
  unfold sideSign
  split_ifs <;> simp

/-- The official pentagon map counts an `O` in a pentagon as often as the 2-chain of the proofs. -/
theorem pentChain_O (r : EmptyRectB n) (i : Fin n) :
    pentChain c.right c.left c.a r.rect (i, G.O i) =
      if i = c.left then if InArc c.a r.rect.top (G.O i) then 1 else 0
      else if i = c.right then if InArc r.rect.bottom c.a (G.O i) then 1 else 0
      else r.rect.chain (i, G.O i) := by
  have h := left_ne_right c
  unfold pentChain arcInd
  grind

/-- **The pentagons counted by `Grid.Diagram.commPent`** are the official ones whose 2-chain
contains no `X` of a column of `B`. -/
theorem commPent_single (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n)) (x : State n)
    (m : Fin n → ℕ) :
    G.commPent k S B c.left c.right c.a (Finsupp.single (x, m) 1) =
      ∑ r : EmptyRectB n with
          (r.src = x ∧ c.IsPentagon r) ∧
            ∀ i ∈ B, pentChain c.right c.left c.a r.rect (i, G.X i) = 0,
        Finsupp.single
          (r.tgt, fun i => m (Equiv.swap c.left c.right i) +
            (pentChain c.right c.left c.a r.rect (Equiv.swap c.left c.right i,
              G.O (Equiv.swap c.left c.right i))).toNat)
          (((if r.rect.right = c.right then S r else -S r : ℤˣ) : ℤ) : k) := by
  rw [Grid.Diagram.commPent_single, ← sum_filter, filter_filter]
  refine sum_congr (filter_congr fun r _ => ?_) fun r _ => ?_
  · simp only [IsPentagon, PentCond, or_comm, and_assoc]
  · rw [sign_pentagon]
    rfl

/-- The official pentagon map on a monomial multiple of a grid state. -/
theorem pentagonMap_monomial (T : SignAssignment n) (x : State n) (m : Fin n → ℕ) (t : k) :
    c.pentagonMap k T (monomialEquiv n k (Finsupp.single (x, m) t)) =
      ∑ r : EmptyRectB n with r.src = x ∧ c.IsPentagon r,
        monomialEquiv n k (Finsupp.single
          (r.tgt, fun i => m (Equiv.swap c.left c.right i) +
            (pentChain c.right c.left c.a r.rect (Equiv.swap c.left c.right i,
              G.O (Equiv.swap c.left c.right i))).toNat)
          (t * (((if r.rect.right = c.right then T.sign r else -T.sign r : ℤˣ) : ℤ) : k))) := by
  rw [monomialEquiv_single, pentagonMap, LinearMap.comp_apply, Finsupp.linearCombination_single,
    smul_sum, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, monomialEquiv_single]
  refine (Finsupp.mapRange_single (hf := map_zero _)).trans (congrArg _ ?_)
  change MvPolynomial.rename (Equiv.swap c.left c.right) _ = _
  rw [prod_X_pow_eq_monomial_fun, ← map_intCast (MvPolynomial.C (σ := Fin n) (R := k)),
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, MvPolynomial.rename_monomial]
  refine congrArg (fun e => MvPolynomial.monomial e _) (Finsupp.ext fun i => ?_)
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply, Equiv.symm_swap]
  simp only [← pentChain_O]
  rfl

/-- **The pentagon maps**: for no excluded columns, `Grid.Diagram.commPent` is the official pentagon
map, written on the monomial multiples of the grid states.  The signs are those of a sign
assignment, or any signs if `2 = 0` in `k`. -/
theorem commPent_eq {S : EmptyRectB n → ℤˣ} {T : SignAssignment n} (h : (2 : k) = 0 ∨ T.sign = S)
    (v : (State n × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.commPent k S ∅ c.left c.right c.a v) =
      c.pentagonMap k T (monomialEquiv n k v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | single g t =>
    obtain ⟨x, m⟩ := g
    have ht : (Finsupp.single (x, m) t : (State n × (Fin n → ℕ)) →₀ k) =
        t • Finsupp.single (x, m) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [pentagonMap_monomial, ht, map_smul, commPent_single, smul_sum, map_sum]
    refine sum_congr (filter_congr fun r _ => by simp) fun r _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
    rcases h with h | rfl
    · rw [cast_unit h, cast_unit h]
    · rfl

/-- **The pentagon maps of the opposite direction**: for no excluded columns,
`Grid.Diagram.commPent'` is, with the opposite sign, the official pentagon map of the commutation
that leads back, whose meeting point `a` is the meeting point `b` of the first. -/
theorem commPent'_eq (c' : GridCommutation (Published3.Grid.swapColumns G c.left c.right))
    (hl : c'.left = c.left) (hr : c'.right = c.right) (ha : c'.a = c.b) {S : EmptyRectB n → ℤˣ}
    {T : SignAssignment n} (hS : (2 : k) = 0 ∨ T.sign = S)
    (v : (State n × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.commPent' k S ∅ c.left c.right c.b v) =
      -c'.pentagonMap k T (monomialEquiv n k v) := by
  have h := Grid.Diagram.commPent_of_mul_swap (k := k) (G := G)
    (G' := Published3.Grid.swapColumns G c.left c.right) c.right_eq.symm rfl rfl S ∅ c.b
  rw [Finset.map_empty] at h
  rw [← commPent_eq c' hS, hl, hr, ha, ← map_neg]
  exact congrArg _ (neg_eq_iff_eq_neg.1 (LinearMap.congr_fun h v).symm)

variable (G k) in
/-- The product of the weights of the cells of a 2-chain if the `i`-th `O` has the weight `U_i` and
the other cells have the weight `1`. -/
theorem cellWeight_O (C : Fin n × Fin n → ℤ) :
    cellWeight (fun p => if p.2 = G.O p.1 then (MvPolynomial.X p.1 : MvPolynomial (Fin n) k) else 1)
      C = ∏ i, MvPolynomial.X i ^ (C (i, G.O i)).toNat := by
  rw [cellWeight, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_eq_single (G.O i) fun j hj => by rw [if_neg hj, one_pow], if_pos rfl]

/-- **Pentagon maps with weights**: if the `i`-th `O` has the weight `U_i` and the other cells have
the weight `1`, `Grid.pentMap` is the official pentagon map before the exchange of the two
variables. -/
theorem pentagonMap_eq_pentMap (T : SignAssignment n) (v : State n →₀ MvPolynomial (Fin n) k) :
    c.pentagonMap k T v =
      Finsupp.mapRange (MvPolynomial.rename (Equiv.swap c.left c.right)) (map_zero _)
        (pentMap T (fun p => if p.2 = G.O p.1 then MvPolynomial.X p.1 else 1)
          c.left c.right c.a v) := by
  refine congrArg (Finsupp.mapRange _ _) (congrFun (congrArg _ ?_) v)
  congr 1
  funext x
  rw [← filter_filter, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have h : c.IsPentagon r ↔ PentCond c.right c.a r.rect := by rw [IsPentagon, PentCond, or_comm]
  dsimp only
  by_cases hr : c.IsPentagon r
  · rw [if_pos hr, if_pos (h.1 hr), cellWeight_O, Finsupp.smul_single, zsmul_eq_mul, ← mul_assoc]
    simp only [pentChain_O]
    congr 2
    unfold sideSign
    split_ifs <;> simp
  · rw [if_neg hr, if_neg fun h' => hr (h.2 h'), Finsupp.single_zero, smul_zero]

/-! ### Hexagons -/

/-- The hexagons of the proofs and the official ones have the same rectangles. -/
theorem isHexagon_iff (r : EmptyRectB n) : c.IsHexagon r ↔ HexCond c.right c.a c.b r.rect := by
  have hab := a_ne_b c
  simp only [IsHexagon, HexCond, InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at hab ⊢
  omega

/-- The 2-chain of a hexagon at the `O`s: it contains neither of the two `O`s that are exchanged,
and the others as the rectangle does. -/
theorem hexChain_O (r : EmptyRectB n) (h : c.IsHexagon r) (i : Fin n) :
    hexChain c.left c.right c.a c.b r.rect (i, G.O i) =
      if i = c.left ∨ i = c.right then 0 else r.rect.chain (i, G.O i) := by
  have hO := c.O_right
  have hO' := c.O_left
  have hlr := left_ne_right c
  have hc := c.right_eq
  have hne := r.rect.left_ne_right
  have hlt := c.right.isLt
  unfold IsHexagon at h
  simp only [hexChain, ite_apply, Pi.add_apply, Pi.sub_apply, colShift, arcInd, RectB.chain]
  by_cases hi : i = c.left
  · subst hi
    simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *
    grind
  · by_cases hi' : i = c.right
    · subst hi'
      simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *
      grind
    · simp [hi, hi']

/-- The 2-chain of a hexagon at the `X`s: it contains neither of the two `X`s that are exchanged,
and the others as the rectangle does. -/
theorem hexChain_X (r : EmptyRectB n) (h : c.IsHexagon r) (i : Fin n) :
    hexChain c.left c.right c.a c.b r.rect (i, G.X i) =
      if i = c.left ∨ i = c.right then 0 else r.rect.chain (i, G.X i) :=
  hexChain_O (exchange c) r h i

/-- **The hexagons counted by `Grid.Diagram.hexOp`** are the official ones that contain no `X` of a
column of `B`. -/
theorem hexOp_single (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n)) (x : State n)
    (m : Fin n → ℕ) :
    G.hexOp k S B c.left c.right c.a c.b (Finsupp.single (x, m) 1) =
      ∑ r : EmptyRectB n with (r.src = x ∧ c.IsHexagon r) ∧
          ∀ i ∈ B \ {c.left, c.right}, r.rect.chain (i, G.X i) = 0,
        Finsupp.single
          (r.tgt, fun i => m i + if i = c.left ∨ i = c.right then 0 else
            (r.rect.chain (i, G.O i)).toNat)
          ((S r : ℤ) : k) := by
  have hX : ∀ r, c.IsHexagon r → ∀ i, hexChain c.left c.right c.a c.b r.rect (i, G.X i) =
      if i = c.left ∨ i = c.right then 0 else r.rect.chain (i, G.X i) := hexChain_X c
  rw [Grid.Diagram.hexOp, Grid.Diagram.weightedChainOp_single, ← filter_filter, ← filter_filter]
  conv_rhs => rw [sum_filter, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : c.IsHexagon r
  swap
  · rw [if_neg hr, if_neg fun h => hr ((isHexagon_iff c r).2 h)]
  rw [if_pos hr, if_pos ((isHexagon_iff c r).1 hr), Grid.Diagram.chainTermOn, smul_ite, smul_zero,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  refine if_congr ?_ ?_ rfl
  · simp only [hX r hr, mem_sdiff, mem_insert, mem_singleton, ite_eq_left_iff, and_imp]
  · congr 2
    funext i
    rw [Pi.add_apply, Grid.Diagram.chainExponent, hexChain_O c r hr]
    split_ifs <;> rfl

/-- **The hexagon maps**: for no excluded columns, `Grid.Diagram.hexOp` is the official hexagon map,
written on the monomial multiples of the grid states.  The signs are those of a sign assignment, or
any signs if `2 = 0` in `k`. -/
theorem hexOp_eq {S : EmptyRectB n → ℤˣ} {T : SignAssignment n} (hS : (2 : k) = 0 ∨ T.sign = S)
    (v : (State n × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.hexOp k S ∅ c.left c.right c.a c.b v) =
      c.hexagonMap k T (monomialEquiv n k v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | single g t =>
    obtain ⟨x, m⟩ := g
    have ht : (Finsupp.single (x, m) t : (State n × (Fin n → ℕ)) →₀ k) =
        t • Finsupp.single (x, m) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [monomialEquiv_single, hexagonMap, Finsupp.linearCombination_single, ht, map_smul,
      hexOp_single, smul_sum, map_sum, smul_sum]
    refine sum_congr (filter_congr fun r _ => by simp) fun r _ => ?_
    have h : ∏ i ∈ {c.left, c.right}ᶜ, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
          (r.rect.chain (i, G.O i)).toNat =
        ∏ i, MvPolynomial.X i ^ (if i = c.left ∨ i = c.right then 0 else
          (r.rect.chain (i, G.O i)).toNat) := by
      rw [← prod_subset (subset_univ ({c.left, c.right}ᶜ : Finset (Fin n))) fun i _ hi => by
        rw [if_pos (by simpa [or_iff_not_imp_left] using hi), pow_zero]]
      exact prod_congr rfl fun i hi => by rw [if_neg (by simpa using hi)]
    have hsign : ((S r : ℤ) : k) = ((T.sign r : ℤ) : k) := by
      rcases hS with hS | rfl
      · rw [cast_unit hS, cast_unit hS]
      · rfl
    rw [hsign, h, prod_X_pow_eq_monomial_fun, Finsupp.smul_single, monomialEquiv_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      ← map_intCast (MvPolynomial.C (σ := Fin n) (R := k)), MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul]
    exact congrArg (fun e => Finsupp.single r.tgt (MvPolynomial.monomial e _))
      (Finsupp.ext fun i => rfl)

/-- **Hexagon maps with weights**: if the `i`-th `O` has the weight `U_i` and the other cells have
the weight `1`, `Grid.hexMap` is the official hexagon map. -/
theorem hexagonMap_eq_hexMap (T : SignAssignment n) :
    c.hexagonMap k T =
      hexMap T (fun p => if p.2 = G.O p.1 then MvPolynomial.X p.1 else 1)
        c.left c.right c.a c.b := by
  refine congrArg (Finsupp.linearCombination _) (funext fun x => ?_)
  rw [← filter_filter, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  dsimp only
  by_cases hr : c.IsHexagon r
  · rw [if_pos hr, if_pos ((isHexagon_iff c r).1 hr), cellWeight_O, Finsupp.smul_single,
      zsmul_eq_mul]
    congr 2
    rw [← prod_subset (subset_univ ({c.left, c.right}ᶜ : Finset (Fin n))) fun i _ hi => ?_]
    · refine prod_congr rfl fun i hi => ?_
      rw [hexChain_O c r hr, if_neg (by simpa using hi)]
    · rw [hexChain_O c r hr, if_pos (by simpa [or_iff_not_imp_left] using hi)]
      exact pow_zero _
  · rw [if_neg hr, if_neg fun h' => hr ((isHexagon_iff c r).2 h'), Finsupp.single_zero, smul_zero]

end Published3.Links.CommutationMaps
