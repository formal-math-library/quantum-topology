/-
The saddle map between the Khovanov chains of the two smoothings of a crossing.
-/
import Canon.Khovanov.Saddle
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.KinkDecomposition
import Canon.Lemmas.Lee.Saddle

/-!
# The saddle map and the differentials

`KhovanovB.saddleMap R D c` goes from the chains of the `0`-smoothing of the crossing `c` of `D`
to the chains of its `1`-smoothing.  This file proves that, inside the chains of `D`, it is the
map of the edges of the cube that change `c`, and that it commutes with the differentials of the
two smoothed diagrams.

The differential of `D` has three blocks on the chains of the two smoothings of `c`: the
differential of the `0`-smoothing, the differential of the `1`-smoothing with the signs
`KhovanovB.resolveSign` of the `1`-smoothings after `c`, and the saddle map with the sign of the
edge at `c`.  The square of the differential of `D` vanishes, and the signs cancel.

## Main results

* `KhovanovB.resolveIncl_saddleMap`: the saddle map inside the chains of `D`.
* `KhovanovB.saddleMap_mem_bracketPiece`: the saddle map has degree `-1`.
* `KhovanovB.signMap_differential`: the signs of the enhanced states anticommute with the
  differential.
* `KhovanovB.differential_resolveIncl_false`, `KhovanovB.differential_resolveIncl_true`: the
  differential of `D` on the chains of the two smoothings of a crossing.
* `KhovanovB.differential_saddleMap`: the saddle map is a chain map, at every crossing.
-/

namespace KhovanovB

open Diagram Finset

variable (R : Type*) [CommRing R] {D : PD} {c : D.Crossing}

/-- The part of a chain over the enhanced states with the smoothing `e` at `c`, at the
restriction of such an enhanced state. -/
theorem resolvePart_apply_restrict {e : Bool} (f : EnhancedState D → R) {T : EnhancedState D}
    (hT : T.state c = e) : resolvePart R D c e f (T.restrict c e) = f T := by
  show ∑ T' : EnhancedState D,
    (if T'.state c = e ∧ T'.restrict c e = T.restrict c e then f T' else 0) = _
  rw [Finset.sum_eq_single T]
  · rw [if_pos ⟨hT, rfl⟩]
  · intro T' _ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hne (by rw [← T'.lift_restrict h1, h2, T.lift_restrict hT])
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The part of a chain over the enhanced states with the smoothing `e` at `c`, at an enhanced
state of the smoothed diagram: the value of the chain at its lift. -/
theorem resolvePart_apply {e : Bool} (f : EnhancedState D → R)
    (x : EnhancedState (D.resolve c e)) : resolvePart R D c e f x = f x.lift := by
  have h := resolvePart_apply_restrict R f (T := x.lift) x.lift_state_self
  rwa [x.restrict_lift] at h

/-- The part of a chain over the enhanced states with the smoothing `e` at `c` consists of its
coefficients at the lifts: the map `KhovanovB.resolvePart`, written as a sum so that its values
can be computed, is the map `KhovanovB.resolveCoeff`. -/
theorem resolvePart_eq_resolveCoeff (D : PD) (c : D.Crossing) (e : Bool) :
    resolvePart R D c e = resolveCoeff R D c e :=
  LinearMap.ext fun f => funext fun x => resolvePart_apply R f x

/-- The map of the edges that change `c` takes its values in the chains over the enhanced states
with the `1`-smoothing at `c`. -/
theorem edgeMap_apply_of_state_false (f : EnhancedState D → R) {T : EnhancedState D}
    (hT : T.state c ≠ true) : edgeMap R D c f T = 0 := by
  rw [edgeMap_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h0 : edgeIncidence mulCoeff comulCoeff D c x T = 0 := by
    by_contra h
    obtain ⟨-, h2⟩ := edgeIncidence_ne_zero h
    exact hT (by rw [h2, Function.update_self])
  rw [h0, Int.cast_zero, mul_zero]

/-- The saddle map, inside the chains of `D`: it is the map of the edges of the cube that change
the crossing `c`, on the chains over the enhanced states with the `0`-smoothing at `c`. -/
theorem resolveIncl_saddleMap (y : EnhancedState (D.resolve c false) → R) :
    resolveIncl R D c true (saddleMap R D c y) = edgeMap R D c (resolveIncl R D c false y) := by
  funext T
  rw [resolveIncl_apply]
  by_cases hT : T.state c = true
  · rw [if_pos hT]
    exact resolvePart_apply_restrict R _ hT
  · rw [if_neg hT, edgeMap_apply_of_state_false R _ hT]

/-- The value of the saddle map at an enhanced state of the `1`-smoothing: a sum over the
enhanced states of the `0`-smoothing, with the entries of the edges that change `c`. -/
theorem saddleMap_apply (y : EnhancedState (D.resolve c false) → R)
    (x₁ : EnhancedState (D.resolve c true)) :
    saddleMap R D c y x₁ =
      ∑ x₀ : EnhancedState (D.resolve c false),
        y x₀ * (edgeIncidence mulCoeff comulCoeff D c x₀.lift x₁.lift : R) := by
  show resolvePart R D c true (edgeMap R D c (resolveIncl R D c false y)) x₁ = _
  rw [resolvePart_apply, edgeMap_apply]
  have h1 : ∀ S : EnhancedState D,
      resolveIncl R D c false y S * (edgeIncidence mulCoeff comulCoeff D c S x₁.lift : R) =
        if S.state c = false then
          y (S.restrict c false) * (edgeIncidence mulCoeff comulCoeff D c S x₁.lift : R)
        else 0 := by
    intro S
    rw [resolveIncl_apply]
    by_cases hS : S.state c = false
    · rw [if_pos hS, if_pos hS]
    · rw [if_neg hS, if_neg hS, zero_mul]
  rw [Finset.sum_congr rfl (fun S _ => h1 S),
    sum_ite_state_eq (fun S =>
      y (S.restrict c false) * (edgeIncidence mulCoeff comulCoeff D c S x₁.lift : R))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [x.restrict_lift]

/-- The saddle map keeps the height and lowers the degree by one, the Euler characteristic of a
saddle. -/
theorem saddleMap_mem_bracketPiece {y : EnhancedState (D.resolve c false) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D.resolve c false) i j) :
    saddleMap R D c y ∈ bracketPiece R (D.resolve c true) i (j - 1) := by
  intro x₁ hx₁
  rw [saddleMap_apply] at hx₁
  obtain ⟨x₀, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx₁
  have hy0 : y x₀ ≠ 0 := left_ne_zero_of_mul h0
  have he : edgeIncidence mulCoeff comulCoeff D c x₀.lift x₁.lift ≠ 0 := fun h =>
    h0 (by rw [h, Int.cast_zero, mul_zero])
  have hinc : incidence D x₀.lift x₁.lift ≠ 0 := by
    rw [incidence_eq_edgeSign_mul c _ _ x₀.lift_state_self x₁.lift_state_self]
    rcases edgeSign_eq_one_or x₀.lift.state c with h | h
    · rw [h, one_mul]
      exact he
    · rw [h, neg_one_mul]
      exact neg_ne_zero.2 he
  obtain ⟨h1, h2⟩ := incidence_ne_zero D.isPlanar hinc
  obtain ⟨h3, h4⟩ := hy x₀ hy0
  rw [x₁.height_lift, x₀.height_lift, if_pos rfl, if_neg Bool.false_ne_true, add_zero] at h1
  rw [x₁.qDegree_lift, x₀.qDegree_lift, if_pos rfl, if_neg Bool.false_ne_true, add_zero] at h2
  exact ⟨by omega, by omega⟩

/-- The sign of an enhanced state changes along every entry of the differential. -/
theorem stateSign_eq_neg_of_incidence_ne_zero {E : PD} {x y : EnhancedState E}
    (h : incidence E x y ≠ 0) : stateSign y = -stateSign x := by
  obtain ⟨k, hk, hy⟩ := exists_of_incidence_ne_zero h
  unfold stateSign
  have hset : (Finset.univ.filter fun j => y.state j = true) =
      insert k (Finset.univ.filter fun j => x.state j = true) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, hy]
    by_cases hj : j = k
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      simp [hj]
  have hnot : k ∉ Finset.univ.filter fun j => x.state j = true := by
    rw [Finset.mem_filter]
    rintro ⟨-, h2⟩
    rw [hk] at h2
    exact Bool.false_ne_true h2
  rw [hset, Finset.card_insert_of_notMem hnot, pow_succ, mul_neg_one]

/-- The signs of the enhanced states anticommute with the Khovanov differential. -/
theorem signMap_differential (E : PD) (y : EnhancedState E → R) :
    signMap R E (differential R E y) = -differential R E (signMap R E y) := by
  funext x'
  show (stateSign x' : R) * differential R E y x' = -differential R E (signMap R E y) x'
  rw [differential_apply, differential_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  show _ = -((stateSign x : R) * y x * (incidence E x x' : R))
  by_cases h : incidence E x x' = 0
  · rw [h, Int.cast_zero, mul_zero, mul_zero, mul_zero, neg_zero]
  · rw [stateSign_eq_neg_of_incidence_ne_zero h, Int.cast_neg]
    ring

section Sign

variable {n : ℕ}

/-- The sign of the edge at the crossing `c` itself: the sign `KhovanovB.resolveSign` of the
`1`-smoothing, times `-1` to the number of `1`-smoothings of the other crossings. -/
theorem edgeSign_self (c : Fin n) (s : Fin n → Bool) (t : Fin (n - 1) → Bool)
    (hst : ∀ i, s (PD.skip c i) = t i) :
    CubeCommutes.edgeSign s c =
      resolveSign c true t * (-1) ^ (univ.filter fun k : Fin (n - 1) => t k = true).card := by
  have key : ∀ (p : Fin (n - 1) → Prop) [DecidablePred p],
      (-1 : ℤ) ^ (univ.filter p).card = ∏ j, if p j then -1 else 1 := by
    intro p _
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hset : (univ.filter fun k' : Fin n => k' < c ∧ s k' = true) =
      (univ.filter fun j : Fin (n - 1) => PD.skip c j < c ∧ t j = true).image (PD.skip c) := by
    ext k'
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, h1, h2⟩
      have hk' : k' ≠ c := ne_of_lt h1
      refine ⟨PD.unskip c k' hk', ?_, PD.skip_unskip c k' hk'⟩
      rw [mem_filter, PD.skip_unskip c k' hk', ← hst, PD.skip_unskip c k' hk']
      exact ⟨mem_univ _, h1, h2⟩
    · rintro ⟨j, hj, rfl⟩
      rw [mem_filter] at hj
      exact ⟨mem_univ _, hj.2.1, (hst j).trans hj.2.2⟩
  unfold CubeCommutes.edgeSign resolveSign
  rw [hset, card_image_of_injective _ (PD.skip_injective c), key, key, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hne := PD.skip_ne c j
  by_cases ht : t j = true
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_pos ⟨hlt, ht⟩, if_neg (fun h => absurd h.2.1 (not_lt_of_gt hlt)), if_pos ht, one_mul]
    · rw [if_neg (fun h => absurd h.1 (not_lt_of_gt hgt)), if_pos ⟨rfl, hgt, ht⟩, if_pos ht]
      norm_num
  · rw [if_neg (fun h => ht h.2), if_neg (fun h => ht h.2.2), if_neg ht, one_mul]

end Sign

/-- The sign of the edge at the crossing `c`, at an enhanced state with the `0`-smoothing at
`c`: the sign of its restriction to the other crossings, times `-1` to the number of
`1`-smoothings after `c`. -/
theorem edgeSign_eq_resolveSign_mul_stateSign (S : EnhancedState D) :
    edgeSign S.state c =
      resolveSign c true (S.restrict c false).state * stateSign (S.restrict c false) :=
  edgeSign_self c S.state (S.restrict c false).state fun _ => rfl

/-- Multiplication of the coefficient of every enhanced state of the diagram smoothed at `c` by
`-1` to the number of `1`-smoothings after `c`. -/
def laterSignMap (D : PD) (c : D.Crossing) (e : Bool) :
    (EnhancedState (D.resolve c e) → R) →ₗ[R] (EnhancedState (D.resolve c e) → R) where
  toFun y := fun x => (resolveSign c true x.state : R) * y x
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- Applying the map `laterSignMap` twice gives back the chain. -/
theorem laterSignMap_laterSignMap (e : Bool) (y : EnhancedState (D.resolve c e) → R) :
    laterSignMap R D c e (laterSignMap R D c e y) = y := by
  funext x
  have h : ((resolveSign c true x.state : ℤ) : R) * ((resolveSign c true x.state : ℤ) : R) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) (resolveSign_mul_self c true x.state)
  show (resolveSign c true x.state : R) * ((resolveSign c true x.state : R) * y x) = y x
  rw [← mul_assoc, h, one_mul]

/-- The differential of `D` on the chains of the `0`-smoothing of a crossing `c`: the
differential of the smoothed diagram, plus the saddle map to the `1`-smoothing applied to the
chain with signs. -/
theorem differential_resolveIncl_false (y : EnhancedState (D.resolve c false) → R) :
    differential R D (resolveIncl R D c false y) =
      resolveIncl R D c false (differential R (D.resolve c false) y) +
        resolveIncl R D c true (saddleMap R D c
          (laterSignMap R D c false (signMap R (D.resolve c false) y))) := by
  have hD := isMergeSplit_of_isPlanar D.isPlanar
  funext T
  rw [Pi.add_apply]
  cases hT : T.state c
  · have h0 : resolveIncl R D c true (saddleMap R D c
        (laterSignMap R D c false (signMap R (D.resolve c false) y))) T = 0 :=
      resolveIncl_apply_of_ne R _ (by rw [hT]; exact Bool.false_ne_true)
    rw [differential_resolveIncl_apply R hD 1 (fun k => if_neg fun h => Bool.false_ne_true h.1)
      y hT, Int.cast_one, one_mul, h0, add_zero]
  · have h0 : resolveIncl R D c false (differential R (D.resolve c false) y) T = 0 :=
      resolveIncl_apply_of_ne R _ (by rw [hT]; exact (Bool.false_ne_true ∘ Eq.symm))
    rw [h0, zero_add, resolveIncl_saddleMap, differential_apply, edgeMap_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [resolveIncl_apply, resolveIncl_apply]
    by_cases hS : S.state c = false
    · rw [if_pos hS, if_pos hS, incidence_eq_edgeSign_mul c S T hS hT,
        edgeSign_eq_resolveSign_mul_stateSign S, Int.cast_mul, Int.cast_mul]
      show _ = (resolveSign c true (S.restrict c false).state : R) *
        ((stateSign (S.restrict c false) : R) * y (S.restrict c false)) * _
      ring
    · rw [if_neg hS, if_neg hS, zero_mul, zero_mul]

/-- The differential of `D` on the chains of the `1`-smoothing of a crossing `c`: the
differential of the smoothed diagram, with the signs of the `1`-smoothings after `c`. -/
theorem differential_resolveIncl_true (y : EnhancedState (D.resolve c true) → R) :
    differential R D (resolveIncl R D c true y) =
      resolveIncl R D c true (laterSignMap R D c true
        (differential R (D.resolve c true) (laterSignMap R D c true y))) := by
  have hD := isMergeSplit_of_isPlanar D.isPlanar
  funext T
  cases hT : T.state c
  · rw [differential_resolveIncl_true_apply R y hT,
      resolveIncl_apply_of_ne R _ (by rw [hT]; exact Bool.false_ne_true)]
  · rw [differential_resolveIncl_apply_eq_sum, resolveIncl_apply, if_pos hT]
    show _ = (resolveSign c true (T.restrict c true).state : R) *
      differential R (D.resolve c true) (laterSignMap R D c true y) (T.restrict c true)
    rw [differential_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : incidence D x.lift T = resolveSign c true x.state *
        incidence (D.resolve c true) x (T.restrict c true) *
          resolveSign c true (T.restrict c true).state :=
      x.isResolveLift_lift.cubeIncidence_eq hD mulCoeff comulCoeff (by decide) (by decide)
        (isResolveLift_restrict T hT)
    rw [h2]
    show _ = _ * ((resolveSign c true x.state : R) * y x * _)
    push_cast
    ring

/-- The saddle map commutes with the signs of the `1`-smoothings after `c`. -/
theorem saddleMap_laterSignMap (y : EnhancedState (D.resolve c false) → R) :
    saddleMap R D c (laterSignMap R D c false y) =
      laterSignMap R D c true (saddleMap R D c y) := by
  funext x₁
  show _ = (resolveSign c true x₁.state : R) * saddleMap R D c y x₁
  rw [saddleMap_apply, saddleMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  by_cases h : edgeIncidence mulCoeff comulCoeff D c x₀.lift x₁.lift = 0
  · rw [h, Int.cast_zero, mul_zero, mul_zero, mul_zero]
  · obtain ⟨-, h2⟩ := edgeIncidence_ne_zero h
    have hst : (x₁.state : Fin (D.numCrossings - 1) → Bool) = x₀.state := by
      funext j
      have h1 := x₁.lift_state_skip j
      have h0 := x₀.lift_state_skip j
      rw [h2, Function.update_of_ne (PD.skip_ne c j)] at h1
      exact h1.symm.trans h0
    show (resolveSign c true x₀.state : R) * y x₀ * _ = _
    rw [hst]
    ring

/-- **The saddle map is a chain map**: at every crossing `c` of a diagram it commutes with the
Khovanov differentials of the two smoothings of `c`. -/
theorem differential_saddleMap (y : EnhancedState (D.resolve c false) → R) :
    differential R (D.resolve c true) (saddleMap R D c y) =
      saddleMap R D c (differential R (D.resolve c false) y) := by
  have hD := isMergeSplit_of_isPlanar D.isPlanar
  -- the square of the differential of `D` on a chain of the `0`-smoothing
  have key : ∀ z : EnhancedState (D.resolve c false) → R,
      saddleMap R D c (laterSignMap R D c false (signMap R (D.resolve c false)
          (differential R (D.resolve c false) z))) +
        laterSignMap R D c true (differential R (D.resolve c true) (laterSignMap R D c true
          (saddleMap R D c (laterSignMap R D c false (signMap R (D.resolve c false) z))))) =
      0 := by
    intro z
    have h := LinearMap.congr_fun (hD.differential_comp_differential R)
      (resolveIncl R D c false z)
    rw [LinearMap.comp_apply, LinearMap.zero_apply, differential_resolveIncl_false R,
      map_add, differential_resolveIncl_false R, differential_resolveIncl_true R] at h
    funext x₁
    have h1 := congrFun h x₁.lift
    have h0 : resolveIncl R D c false
        (differential R (D.resolve c false) (differential R (D.resolve c false) z)) x₁.lift = 0 :=
      resolveIncl_apply_of_ne R _ (by
        rw [x₁.lift_state_self]
        exact (Bool.false_ne_true ∘ Eq.symm))
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, h0, zero_add, resolveIncl_apply_lift,
      resolveIncl_apply_lift] at h1
    exact h1
  have h2 := key (signMap R (D.resolve c false) y)
  rw [signMap_signMap, signMap_differential, signMap_signMap, map_neg, map_neg] at h2
  simp only [saddleMap_laterSignMap, laterSignMap_laterSignMap] at h2
  have h3 := congrArg (laterSignMap R D c true) (neg_add_eq_zero.1 h2)
  rw [laterSignMap_laterSignMap, laterSignMap_laterSignMap] at h3
  exact h3.symm

end KhovanovB
