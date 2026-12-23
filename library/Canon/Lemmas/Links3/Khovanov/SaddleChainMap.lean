/-
The saddle map of a rank two Frobenius system is a chain map.
-/
import Canon.Lemmas.Khovanov.RankTwoPlanar
import Canon.Lemmas.Khovanov.SaddleMap
import Canon.Published3.Khovanov.RankTwoSaddle

/-!
# The saddle map of a rank two system and the differentials

The maps of the edges of the cube of smoothings for `R[X]/(X² - hX - t)` that change two different
crossings commute.  Inside the chains of a diagram `D` the saddle at the crossing `c` is the map of
the edges that change `c`, and the edge maps of the two smoothings of `c` are the edge maps of `D`
at the other crossings.  So the saddle map commutes with the edge maps of the two smoothed diagrams,
and with their differentials.

## Main results

* `Published3.rankTwoEdgeCoeff_resolve`: the edge maps of a smoothed diagram.
* `Published3.sum_rankTwoEdgeCoeff_comm`: the edge maps at two crossings commute.
* `Published3.sum_rankTwoIncidence_saddle`: the saddle map commutes with the differentials.
-/

namespace Published3

open Diagram KhovanovB KhovanovB.CubeFace ReidemeisterII

universe u

variable {R : Type u} [CommRing R] (h t : R) {D : PD}

/-- The map of an edge goes from a state with the 0-smoothing at the crossing to the state with this
crossing changed. -/
theorem rankTwoEdgeCoeff_ne_zero {c : D.Crossing} {x y : EnhancedState D}
    (hne : rankTwoEdgeCoeff h t D c x y ≠ 0) :
    x.state c = false ∧ y.state = Function.update x.state c true := by
  by_contra hno
  exact hne (if_neg fun hh => hno ⟨hh.1, hh.2.1⟩)

/-- The edge maps that change the crossing `k` are an incidence function of the cube of circles of a
diagram, with the sign `1` at `k` and `0` at the other crossings. -/
theorem isCubeIncidence_rankTwoEdgeCoeff (D : PD) (k : D.Crossing) :
    IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      (rankTwoMulCoeff h t) (rankTwoComulCoeff h t) (fun _ c => if c = k then 1 else 0)
      (fun x y => rankTwoEdgeCoeff h t D k ((EnhancedState.equivSigma D).symm x)
        ((EnhancedState.equivSigma D).symm y)) := by
  have hP := D.isPlanar
  have key : ∀ (x y : Gen D.Circle) (c : D.Crossing), x.1 c = false →
      y.1 = Function.update x.1 c true →
      rankTwoEdgeCoeff h t D k ((EnhancedState.equivSigma D).symm x)
        ((EnhancedState.equivSigma D).symm y) ≠ 0 → c = k := fun x y c hc hy hne =>
    eq_of_update_eq_update hc (hy.symm.trans (rankTwoEdgeCoeff_ne_zero h t hne).2)
  refine ⟨fun x y hne => ⟨k, rankTwoEdgeCoeff_ne_zero h t hne⟩, ?_, ?_, ?_⟩
  · rintro ⟨s, l⟩ ⟨s', l'⟩ c hc hy hag
    by_contra hne
    obtain rfl := key _ _ c hc hy hne
    refine hne (if_neg fun hh => hag ?_)
    exact (label_condition_iff c s s' l l').1 hh.2.2
  · rintro ⟨s, l⟩ ⟨s', l'⟩ c hc hy hag hpq
    by_cases hck : c = k
    · subst hck
      dsimp only at hc hy hpq
      subst hy
      rw [if_pos rfl, one_mul]
      have hcond := (label_condition_iff c s (Function.update s c true) l l').2 hag
      refine (if_pos ⟨hc, rfl, hcond⟩).trans ?_
      rcases hP.circleOf_merge_or_split s c hc with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
      · exact absurd hpq k1
      · exact (if_neg fun h' => h'.1 k1).trans (if_pos ⟨k1, k2⟩)
    · rw [if_neg hck, zero_mul]
      by_contra hne
      exact hck (key _ _ c hc hy hne)
  · rintro ⟨s, l⟩ ⟨s', l'⟩ c hc hy hag hpq
    by_cases hck : c = k
    · subst hck
      dsimp only at hc hy hpq
      subst hy
      rw [if_pos rfl, one_mul]
      have hcond := (label_condition_iff c s (Function.update s c true) l l').2 hag
      refine (if_pos ⟨hc, rfl, hcond⟩).trans ?_
      rcases hP.circleOf_merge_or_split s c hc with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
      · exact if_pos ⟨k1, k2⟩
      · exact absurd k1 hpq
    · rw [if_neg hck, zero_mul]
      by_contra hne
      exact hck (key _ _ c hc hy hne)

/-- The product of `R[X]/(X² - hX - t)` is commutative. -/
theorem rankTwoMulCoeff_comm (a b c : Bool) :
    rankTwoMulCoeff h t a b c = rankTwoMulCoeff h t b a c := by
  cases a <;> cases b <;> rfl

/-- The comultiplication of `R[X]/(X² - hX - t)` is cocommutative. -/
theorem rankTwoComulCoeff_comm (a b c : Bool) :
    rankTwoComulCoeff h t a b c = rankTwoComulCoeff h t a c b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **The edge maps of a smoothed diagram** are those of the diagram at the other crossings. -/
theorem rankTwoEdgeCoeff_resolve {c : D.Crossing} {e : Bool} (k : (D.resolve c e).Crossing)
    (x y : EnhancedState (D.resolve c e)) :
    rankTwoEdgeCoeff h t (D.resolve c e) k x y =
      rankTwoEdgeCoeff h t D (PD.skip c k) x.lift y.lift := by
  have hD := isMergeSplit_of_isPlanar D.isPlanar
  refine (inc_lift (D.isFace_resolve c e) (isCubeIncidence_rankTwoEdgeCoeff h t (D.resolve c e) k)
    (isCubeIncidence_rankTwoEdgeCoeff h t D (PD.skip c k)) (rankTwoMulCoeff_comm h t)
    (rankTwoComulCoeff_comm h t) ?_ (hD.resolve c e) ?_ (x.isResolveLift_lift.lift false)
    (y.isResolveLift_lift.lift false)).symm
  · intro s k' _
    by_cases hk : k' = k
    · rw [if_pos hk, hk]
      exact if_pos rfl
    · rw [if_neg hk]
      exact if_neg fun h' => hk (PD.skip_injective c h')
  · intro s k' hk'
    have h1 := hD (D.insertState c e s) (PD.skip c k') ((D.insertState_skip c e s k').trans hk')
    rw [← D.insertState_update c e s k' true] at h1
    exact h1

/-- The product of the signed matrices of the cube, at a middle state: only the two ways round the
square of the crossings `c` and `k` count. -/
theorem mul_sum_rankTwoEdgeCoeff {c k : D.Crossing} (hne : c ≠ k) {x z : EnhancedState D}
    (hz : z.state = Function.update (Function.update x.state c true) k true)
    (hc : x.state c = false) (hk : x.state k = false) (y : EnhancedState D) :
    (∑ a, (edgeSign x.state a : R) * rankTwoEdgeCoeff h t D a x y) *
        (∑ b, (edgeSign y.state b : R) * rankTwoEdgeCoeff h t D b y z) =
      ((edgeSign x.state c * edgeSign (Function.update x.state c true) k : ℤ) : R) *
          (rankTwoEdgeCoeff h t D c x y * rankTwoEdgeCoeff h t D k y z) +
        ((edgeSign x.state k * edgeSign (Function.update x.state k true) c : ℤ) : R) *
          (rankTwoEdgeCoeff h t D k x y * rankTwoEdgeCoeff h t D c y z) := by
  -- if `y` is reached from `x` by changing `a`, only the entry at `a` counts
  have hfst : ∀ a, y.state = Function.update x.state a true → x.state a = false →
      ∑ a', (edgeSign x.state a' : R) * rankTwoEdgeCoeff h t D a' x y =
        (edgeSign x.state a : R) * rankTwoEdgeCoeff h t D a x y := by
    intro a hy ha
    refine Finset.sum_eq_single a (fun a' _ haa' => ?_) fun hno => absurd (Finset.mem_univ a) hno
    by_contra hne'
    have h1 := rankTwoEdgeCoeff_ne_zero h t (right_ne_zero_of_mul hne')
    exact haa' (eq_of_update_eq_update ha (hy.symm.trans h1.2)).symm
  have hsnd : ∀ b, z.state = Function.update y.state b true → y.state b = false →
      ∑ b', (edgeSign y.state b' : R) * rankTwoEdgeCoeff h t D b' y z =
        (edgeSign y.state b : R) * rankTwoEdgeCoeff h t D b y z := by
    intro b hz' hb
    refine Finset.sum_eq_single b (fun b' _ hbb' => ?_) fun hno => absurd (Finset.mem_univ b) hno
    by_contra hne'
    have h1 := rankTwoEdgeCoeff_ne_zero h t (right_ne_zero_of_mul hne')
    exact hbb' (eq_of_update_eq_update hb (hz'.symm.trans h1.2)).symm
  by_cases hyc : y.state = Function.update x.state c true
  · have h0 : rankTwoEdgeCoeff h t D k x y = 0 := by
      by_contra h1
      exact hne (eq_of_update_eq_update hc (hyc.symm.trans (rankTwoEdgeCoeff_ne_zero h t h1).2))
    rw [hfst c hyc hc, hsnd k (by rw [hyc, hz]) (by rw [hyc, Function.update_of_ne hne.symm, hk]),
      h0, hyc]
    push_cast
    ring
  · have h0 : rankTwoEdgeCoeff h t D c x y = 0 := by
      by_contra h1
      exact hyc (rankTwoEdgeCoeff_ne_zero h t h1).2
    rw [h0, zero_mul, mul_zero, zero_add]
    by_cases hyk : y.state = Function.update x.state k true
    · rw [hfst k hyk hk, hsnd c (by rw [hyk, hz, Function.update_comm hne])
        (by rw [hyk, Function.update_of_ne hne, hc]), hyk]
      push_cast
      ring
    · have h1 : rankTwoEdgeCoeff h t D k x y = 0 := by
        by_contra h1
        exact hyk (rankTwoEdgeCoeff_ne_zero h t h1).2
      rw [h1, zero_mul, mul_zero]
      -- no other middle state lies between the two states
      by_contra hno
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hno)
      obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hno)
      obtain ⟨ha1, ha2⟩ := rankTwoEdgeCoeff_ne_zero h t (right_ne_zero_of_mul ha)
      obtain ⟨hb1, hb2⟩ := rankTwoEdgeCoeff_ne_zero h t (right_ne_zero_of_mul hb)
      have hac : a ≠ c := fun e => hyc (by rw [ha2, e])
      have hak : a ≠ k := fun e => hyk (by rw [ha2, e])
      have hza : z.state a = true := by
        rw [hb2]
        by_cases hab : a = b
        · rw [hab, Function.update_self]
        · rw [Function.update_of_ne hab, ha2, Function.update_self]
      rw [hz, Function.update_of_ne hak, Function.update_of_ne hac, ha1] at hza
      exact Bool.false_ne_true hza

/-- **The edge maps at two crossings commute.** -/
theorem sum_rankTwoEdgeCoeff_comm {c k : D.Crossing} (hne : c ≠ k) (x z : EnhancedState D) :
    ∑ y, rankTwoEdgeCoeff h t D c x y * rankTwoEdgeCoeff h t D k y z =
      ∑ y, rankTwoEdgeCoeff h t D k x y * rankTwoEdgeCoeff h t D c y z := by
  -- unless the two states are opposite corners of the square of `c` and `k`, both sides vanish
  have hzero : ∀ a b : D.Crossing, a ≠ b →
      ∑ y, rankTwoEdgeCoeff h t D a x y * rankTwoEdgeCoeff h t D b y z ≠ 0 →
      x.state a = false ∧ x.state b = false ∧
        z.state = Function.update (Function.update x.state a true) b true := by
    intro a b hab hsum
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨h1, h2⟩ := rankTwoEdgeCoeff_ne_zero h t (left_ne_zero_of_mul hy)
    obtain ⟨h3, h4⟩ := rankTwoEdgeCoeff_ne_zero h t (right_ne_zero_of_mul hy)
    rw [h2, Function.update_of_ne hab.symm] at h3
    exact ⟨h1, h3, by rw [h4, h2]⟩
  by_cases hsq : x.state c = false ∧ x.state k = false ∧
      z.state = Function.update (Function.update x.state c true) k true
  · obtain ⟨hc, hk, hz⟩ := hsq
    have key := RankTwo.sum_edgeSum_mul_eq_zero D.isPlanar h t (rankTwoMulCoeff h t)
      (rankTwoComulCoeff h t) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (rankTwoEdgeCoeff h t D)
      (fun _ _ _ => rfl) x z
    simp only [mul_sum_rankTwoEdgeCoeff h t hne hz hc hk, Finset.sum_add_distrib,
      ← Finset.mul_sum] at key
    have hs : edgeSign x.state c * edgeSign (Function.update x.state c true) k =
        -(edgeSign x.state k * edgeSign (Function.update x.state k true) c) :=
      CubeCommutes.edgeSign_antisymm x.state hne hc hk
    have hu : ((edgeSign x.state k * edgeSign (Function.update x.state k true) c : ℤ) : R) *
        ((edgeSign x.state k * edgeSign (Function.update x.state k true) c : ℤ) : R) = 1 := by
      have h1 : ∀ (s : D.State) (a : D.Crossing), edgeSign s a * edgeSign s a = 1 := fun s a => by
        rcases edgeSign_eq_one_or s a with e | e <;> rw [e] <;> norm_num
      have h2 : edgeSign x.state k * edgeSign (Function.update x.state k true) c *
          (edgeSign x.state k * edgeSign (Function.update x.state k true) c) = 1 := by
        rw [mul_mul_mul_comm, h1, h1, one_mul]
      exact_mod_cast congrArg (Int.cast : ℤ → R) h2
    rw [hs, Int.cast_neg, neg_mul, neg_add_eq_sub, ← mul_sub] at key
    have h3 := congrArg (((edgeSign x.state k *
      edgeSign (Function.update x.state k true) c : ℤ) : R) * ·) key
    simp only [mul_zero, ← mul_assoc, hu, one_mul] at h3
    exact (sub_eq_zero.1 h3).symm
  · have h1 : ∑ y, rankTwoEdgeCoeff h t D c x y * rankTwoEdgeCoeff h t D k y z = 0 := by
      by_contra h1
      exact hsq (hzero c k hne h1)
    have h2 : ∑ y, rankTwoEdgeCoeff h t D k x y * rankTwoEdgeCoeff h t D c y z = 0 := by
      by_contra h2
      obtain ⟨e1, e2, e3⟩ := hzero k c hne.symm h2
      exact hsq ⟨e2, e1, by rw [e3, Function.update_comm hne]⟩
    rw [h1, h2]

/-- The value of the saddle map at an enhanced state of the `1`-smoothing: a sum over the enhanced
states of the `0`-smoothing, with the entries of the edges that change `c`. -/
theorem rankTwoSaddleMap_apply {c : D.Crossing} (f : EnhancedState (D.resolve c false) → R)
    (x₁ : EnhancedState (D.resolve c true)) :
    rankTwoSaddleMap h t D c f x₁ =
      ∑ x₀ : EnhancedState (D.resolve c false),
        f x₀ * rankTwoEdgeCoeff h t D c x₀.lift x₁.lift := by
  show resolvePart R D c true (rankTwoEdgeMap h t D c (resolveIncl R D c false f)) x₁ = _
  rw [resolvePart_apply]
  show ∑ S : EnhancedState D, resolveIncl R D c false f S * rankTwoEdgeCoeff h t D c S x₁.lift = _
  have h1 : ∀ S : EnhancedState D,
      resolveIncl R D c false f S * rankTwoEdgeCoeff h t D c S x₁.lift =
        if S.state c = false then
          f (S.restrict c false) * rankTwoEdgeCoeff h t D c S x₁.lift
        else 0 := by
    intro S
    rw [resolveIncl_apply]
    by_cases hS : S.state c = false
    · rw [if_pos hS, if_pos hS]
    · rw [if_neg hS, if_neg hS, zero_mul]
  rw [Finset.sum_congr rfl (fun S _ => h1 S),
    sum_ite_state_eq (fun S => f (S.restrict c false) * rankTwoEdgeCoeff h t D c S x₁.lift)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [x.restrict_lift]

/-- **The saddle map commutes with the edge maps** of the two smoothings of its crossing. -/
theorem sum_rankTwoEdgeCoeff_saddle {c : D.Crossing} (k : (D.resolve c false).Crossing)
    (x₀ : EnhancedState (D.resolve c false)) (x₁ : EnhancedState (D.resolve c true)) :
    ∑ z₁ : EnhancedState (D.resolve c true), rankTwoEdgeCoeff h t D c x₀.lift z₁.lift *
        rankTwoEdgeCoeff h t (D.resolve c true) k z₁ x₁ =
      ∑ z₀ : EnhancedState (D.resolve c false), rankTwoEdgeCoeff h t (D.resolve c false) k x₀ z₀ *
        rankTwoEdgeCoeff h t D c z₀.lift x₁.lift := by
  have hck : c ≠ PD.skip c k := (PD.skip_ne c k).symm
  have key := sum_rankTwoEdgeCoeff_comm h t hck x₀.lift x₁.lift
  have h1 : ∀ Z : EnhancedState D, rankTwoEdgeCoeff h t D c x₀.lift Z *
      rankTwoEdgeCoeff h t D (PD.skip c k) Z x₁.lift =
        if Z.state c = true then rankTwoEdgeCoeff h t D c x₀.lift Z *
          rankTwoEdgeCoeff h t D (PD.skip c k) Z x₁.lift else 0 := by
    intro Z
    by_cases hZ : Z.state c = true
    · rw [if_pos hZ]
    · rw [if_neg hZ]
      by_contra hno
      exact hZ (by rw [(rankTwoEdgeCoeff_ne_zero h t (left_ne_zero_of_mul hno)).2,
        Function.update_self])
  have h2 : ∀ Z : EnhancedState D, rankTwoEdgeCoeff h t D (PD.skip c k) x₀.lift Z *
      rankTwoEdgeCoeff h t D c Z x₁.lift =
        if Z.state c = false then rankTwoEdgeCoeff h t D (PD.skip c k) x₀.lift Z *
          rankTwoEdgeCoeff h t D c Z x₁.lift else 0 := by
    intro Z
    by_cases hZ : Z.state c = false
    · rw [if_pos hZ]
    · rw [if_neg hZ]
      by_contra hno
      exact hZ (rankTwoEdgeCoeff_ne_zero h t (right_ne_zero_of_mul hno)).1
  rw [Finset.sum_congr rfl fun Z _ => h1 Z, Finset.sum_congr rfl fun Z _ => h2 Z,
    sum_ite_state_eq (fun Z => rankTwoEdgeCoeff h t D c x₀.lift Z *
      rankTwoEdgeCoeff h t D (PD.skip c k) Z x₁.lift),
    sum_ite_state_eq (fun Z => rankTwoEdgeCoeff h t D (PD.skip c k) x₀.lift Z *
      rankTwoEdgeCoeff h t D c Z x₁.lift)] at key
  exact (Finset.sum_congr rfl fun z₁ _ => congrArg (rankTwoEdgeCoeff h t D c x₀.lift z₁.lift * ·)
    (rankTwoEdgeCoeff_resolve h t (e := true) k z₁ x₁)).trans (key.trans
      (Finset.sum_congr rfl fun z₀ _ => congrArg (· * rankTwoEdgeCoeff h t D c z₀.lift x₁.lift)
        (rankTwoEdgeCoeff_resolve h t k x₀ z₀).symm))

/-- **The saddle map is a chain map**: it commutes with the differentials of the two smoothings of
its crossing, for every family of signs that is a sign assignment of both cubes. -/
theorem sum_rankTwoIncidence_saddle {c : D.Crossing}
    {σ : (D.resolve c false).State → (D.resolve c false).Crossing → ℤ}
    (hσ₀ : IsSignAssignment (D.resolve c false) σ) (hσ₁ : IsSignAssignment (D.resolve c true) σ)
    (f : EnhancedState (D.resolve c false) → R) (x₁ : EnhancedState (D.resolve c true)) :
    ∑ z₁, rankTwoSaddleMap h t D c f z₁ * rankTwoIncidence h t (D.resolve c true) σ hσ₁ z₁ x₁ =
      rankTwoSaddleMap h t D c
        (fun z₀ => ∑ x₀, f x₀ * rankTwoIncidence h t (D.resolve c false) σ hσ₀ x₀ z₀) x₁ := by
  -- the saddle keeps the state of the other crossings, so the signs agree
  have hstate : ∀ (x₀ : EnhancedState (D.resolve c false)) (z₁ : EnhancedState (D.resolve c true)),
      rankTwoEdgeCoeff h t D c x₀.lift z₁.lift ≠ 0 →
        (z₁.state : Fin (D.numCrossings - 1) → Bool) = x₀.state := by
    intro x₀ z₁ hne
    funext j
    have h1 := z₁.lift_state_skip j
    have h0 := x₀.lift_state_skip j
    rw [(rankTwoEdgeCoeff_ne_zero h t hne).2, Function.update_of_ne (PD.skip_ne c j)] at h1
    exact h1.symm.trans h0
  have hL : ∀ x₀ : EnhancedState (D.resolve c false),
      ∑ z₁, rankTwoEdgeCoeff h t D c x₀.lift z₁.lift *
          rankTwoIncidence h t (D.resolve c true) σ hσ₁ z₁ x₁ =
        ∑ k, (σ x₀.state k : R) * ∑ z₁ : EnhancedState (D.resolve c true),
          rankTwoEdgeCoeff h t D c x₀.lift z₁.lift *
            rankTwoEdgeCoeff h t (D.resolve c true) k z₁ x₁ := by
    intro x₀
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    unfold rankTwoIncidence
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : rankTwoEdgeCoeff h t D c x₀.lift z₁.lift = 0
    · rw [h0]
      ring
    · rw [show σ z₁.state k = σ x₀.state k from congrFun (congrArg σ (hstate x₀ z₁ h0)) k]
      ring
  have hR : ∀ x₀ : EnhancedState (D.resolve c false),
      ∑ z₀, rankTwoIncidence h t (D.resolve c false) σ hσ₀ x₀ z₀ *
          rankTwoEdgeCoeff h t D c z₀.lift x₁.lift =
        ∑ k, (σ x₀.state k : R) * ∑ z₀ : EnhancedState (D.resolve c false),
          rankTwoEdgeCoeff h t (D.resolve c false) k x₀ z₀ *
            rankTwoEdgeCoeff h t D c z₀.lift x₁.lift := by
    intro x₀
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₀ _ => ?_
    unfold rankTwoIncidence
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  simp only [rankTwoSaddleMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun z₀ x₀ =>
    f x₀ * rankTwoIncidence h t (D.resolve c false) σ hσ₀ x₀ z₀ *
      rankTwoEdgeCoeff h t D c z₀.lift x₁.lift)]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [hL, hR]
  refine congrArg (f x₀ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [sum_rankTwoEdgeCoeff_saddle]

end Published3
