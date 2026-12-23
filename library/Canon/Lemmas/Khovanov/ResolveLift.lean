/-
Enhanced states of a diagram over the enhanced states of the diagram with one crossing smoothed.
-/
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# Enhanced states over a smoothed diagram

Let `c` be a crossing of the diagram code `D` and `e` one of its smoothings.  An enhanced state
of `D` lies over at most one enhanced state of the diagram `D.resolve c e`
(`KhovanovB.IsResolveLift`), and every enhanced state of the smoothed diagram has exactly one
enhanced state of `D` over it.  Heights, degrees and the incidence numbers of the Khovanov
differential are compared.

## Main results

* `KhovanovB.edgeSign_of_skip`: the signs of the edges of the two cubes.
* `KhovanovB.exists_isResolveLift`, `KhovanovB.IsResolveLift.unique_right`,
  `KhovanovB.IsResolveLift.unique_left`: existence and uniqueness of the lifts.
* `KhovanovB.IsResolveLift.height`, `KhovanovB.IsResolveLift.qDegree`.
* `KhovanovB.IsResolveLift.incidence_eq`, with the case
  `KhovanovB.IsResolveLift.incidence_eq_of_last` of the last crossing.
-/

namespace KhovanovB

open Diagram CubeCommutes ReidemeisterII Finset

section Sign

/-- Leaving out a crossing keeps the order of the other crossings. -/
theorem skip_lt_skip_iff {n : ℕ} (c : Fin n) (i j : Fin (n - 1)) :
    PD.skip c i < PD.skip c j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, PD.skip_val, PD.skip_val]
  split_ifs <;> omega

/-- Let the state `s` of `n` crossings have the value `e` at the crossing `c` and restrict to the
state `t` of the other crossings.  The signs of the edges of the two cubes at a crossing other
than `c` differ by `-1` exactly when `c` carries the `1`-smoothing and comes before the crossing
that changes. -/
theorem edgeSign_of_skip {n : ℕ} (c : Fin n) (e : Bool) (s : Fin n → Bool)
    (t : Fin (n - 1) → Bool) (hs : s c = e) (hst : ∀ i, s (PD.skip c i) = t i)
    (k : Fin (n - 1)) :
    CubeCommutes.edgeSign s (PD.skip c k) =
      (if e = true ∧ c < PD.skip c k then -1 else 1) * CubeCommutes.edgeSign t k := by
  unfold CubeCommutes.edgeSign
  have himg : ∀ k' : Fin n, k' ≠ c →
      (k' ∈ (univ.filter fun k'' : Fin (n - 1) => k'' < k ∧ t k'' = true).image (PD.skip c) ↔
        k' < PD.skip c k ∧ s k' = true) := by
    intro k' hk'
    obtain ⟨k'', rfl⟩ : ∃ k'', PD.skip c k'' = k' :=
      ⟨PD.unskip c k' hk', PD.skip_unskip c k' hk'⟩
    rw [mem_image]
    constructor
    · rintro ⟨j, hj, hjk⟩
      have hjk' : j = k'' := PD.skip_injective c hjk
      subst hjk'
      rw [mem_filter] at hj
      exact ⟨(skip_lt_skip_iff c j k).2 hj.2.1, (hst j).trans hj.2.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨k'', ?_, rfl⟩
      rw [mem_filter]
      exact ⟨mem_univ _, (skip_lt_skip_iff c k'' k).1 h1, (hst k'').symm.trans h2⟩
  have hc : c ∉ (univ.filter fun k'' : Fin (n - 1) => k'' < k ∧ t k'' = true).image
      (PD.skip c) := by
    rw [mem_image]
    rintro ⟨j, -, hj⟩
    exact PD.skip_ne c j hj
  by_cases hec : e = true ∧ c < PD.skip c k
  · rw [if_pos hec]
    have hset : (univ.filter fun k' : Fin n => k' < PD.skip c k ∧ s k' = true) =
        insert c ((univ.filter fun k'' : Fin (n - 1) => k'' < k ∧ t k'' = true).image
          (PD.skip c)) := by
      ext k'
      rw [mem_filter, mem_insert]
      by_cases hk' : k' = c
      · subst hk'
        simp only [mem_univ, true_and, true_or, iff_true]
        exact ⟨hec.2, hs.trans hec.1⟩
      · rw [himg k' hk']
        simp only [mem_univ, true_and, hk', false_or]
    rw [hset, card_insert_of_notMem hc, card_image_of_injective _ (PD.skip_injective c), pow_succ]
    ring
  · rw [if_neg hec, one_mul]
    have hset : (univ.filter fun k' : Fin n => k' < PD.skip c k ∧ s k' = true) =
        (univ.filter fun k'' : Fin (n - 1) => k'' < k ∧ t k'' = true).image (PD.skip c) := by
      ext k'
      rw [mem_filter]
      by_cases hk' : k' = c
      · subst hk'
        simp only [mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact absurd ⟨hs.symm.trans h2, h1⟩ hec
        · intro h
          exact absurd h hc
      · rw [himg k' hk']
        simp only [mem_univ, true_and]
    rw [hset, card_image_of_injective _ (PD.skip_injective c)]

/-- The sign of the edge at the crossing `c` itself, when `c` is the last crossing: `-1` to the
number of `1`-smoothings of the other crossings. -/
theorem edgeSign_self_of_last {n : ℕ} (c : Fin n) (hc : ∀ k, k ≤ c) (s : Fin n → Bool)
    (t : Fin (n - 1) → Bool) (hst : ∀ i, s (PD.skip c i) = t i) :
    CubeCommutes.edgeSign s c = (-1) ^ (univ.filter fun k : Fin (n - 1) => t k = true).card := by
  unfold CubeCommutes.edgeSign
  have hset : (univ.filter fun k' : Fin n => k' < c ∧ s k' = true) =
      (univ.filter fun k'' : Fin (n - 1) => t k'' = true).image (PD.skip c) := by
    ext k'
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, h1, h2⟩
      have hk' : k' ≠ c := ne_of_lt h1
      refine ⟨PD.unskip c k' hk', ?_, PD.skip_unskip c k' hk'⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← hst, PD.skip_unskip c k' hk']
      exact h2
    · rintro ⟨j, hj, rfl⟩
      rw [mem_filter] at hj
      exact ⟨mem_univ _, lt_of_le_of_ne (hc _) (PD.skip_ne c j), (hst j).trans hj.2⟩
  rw [hset, card_image_of_injective _ (PD.skip_injective c)]

end Sign

namespace CubeFace

open Function ReidemeisterII CubeCommutes

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {ext : (ι → Bool) → ι' → Bool} {φ : X → X'}

/-- For a face without spectator circle, the circles of a state of the small cube correspond
bijectively to the circles of the state of the face, and a lift carries the same labels: every
sum over the labels of the circles is the same for a generator and for its lift. -/
theorem Lift.sum_label {M : Type*} [AddCommMonoid M]
    (hF : IsFace circ p q circ' p' q' j ext φ ∅) {x : Gen Circ} {x' : Gen Circ'} {ℓ : Bool}
    [Fintype (Circ x.1)] [Fintype (Circ' x'.1)]
    (hx : Lift circ circ' ext φ ∅ ℓ x x') (w : Bool → M) :
    ∑ C' : Circ' x'.1, w (x'.2 C') = ∑ C : Circ x.1, w (x.2 C) := by
  classical
  obtain ⟨s, l⟩ := x
  obtain ⟨s', L⟩ := x'
  obtain ⟨h1, h2, -⟩ := hx
  dsimp only at h1 h2 ⊢
  subst h1
  symm
  refine Fintype.sum_bijective (fun C => circ' (ext s) (φ (surjInv (hF.surj s) C))) ⟨?_, ?_⟩
    _ _ fun C => ?_
  · intro C₁ C₂ h
    have h' := (hF.iff s _ _).1 h
    rw [surjInv_eq (hF.surj s), surjInv_eq (hF.surj s)] at h'
    exact h'
  · intro C'
    obtain ⟨pt, rfl⟩ := hF.surj' s C'
    obtain ⟨z, hz⟩ := hF.cover s pt (Set.notMem_empty pt)
    refine ⟨circ s z, ?_⟩
    rw [hz]
    exact (hF.iff s _ _).2 (surjInv_eq (hF.surj s) (circ s z))
  · show w (l C) = w (L (circ' (ext s) (φ (surjInv (hF.surj s) C))))
    rw [h2, surjInv_eq (hF.surj s)]

end CubeFace

end KhovanovB

namespace ReidemeisterII

open Function

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}

/-- Multiplying the signs and the incidence numbers of a cube by the same constant gives again an
incidence function. -/
theorem IsCubeIncidence.const_mul {circ : ∀ s, X → Circ s} {p q : ι → X}
    {m Δ : Bool → Bool → Bool → ℤ} {sgn : (ι → Bool) → ι → ℤ}
    {inc : Gen Circ → Gen Circ → ℤ}
    (h : IsCubeIncidence circ p q m Δ sgn inc) (ε : ℤ) :
    IsCubeIncidence circ p q m Δ (fun s c => ε * sgn s c) (fun x y => ε * inc x y) where
  support x y hxy := h.support x y (right_ne_zero_of_mul hxy)
  of_not_agree x y c hc hy ha := by
    show ε * inc x y = 0
    rw [h.of_not_agree x y c hc hy ha, mul_zero]
  split x y c hc hy ha hpq := by
    show ε * inc x y = ε * sgn x.1 c * _
    rw [h.split x y c hc hy ha hpq, mul_assoc]
  merge x y c hc hy ha hpq := by
    show ε * inc x y = ε * sgn x.1 c * _
    rw [h.merge x y c hc hy ha hpq, mul_assoc]

end ReidemeisterII

namespace Diagram.PD

variable (D : PD) (c : D.Crossing) (e : Bool)

/-- A state of `D` with the value `e` at `c` is determined by its values at the other
crossings. -/
theorem insertState_of_skip (s : D.State) (hs : s c = e) (t : (D.resolve c e).State)
    (ht : ∀ k, s (skip c k) = t k) : D.insertState c e t = s := by
  funext k'
  by_cases h : k' = c
  · rw [h, insertState_self, hs]
  · obtain ⟨k'', rfl⟩ : ∃ k'', skip c k'' = k' := ⟨unskip c k' h, skip_unskip c k' h⟩
    exact (D.insertState_skip c e t k'').trans (ht k'').symm

end Diagram.PD

namespace KhovanovB

open Diagram CubeCommutes ReidemeisterII Finset

section Lift

variable (D : PD) (c : D.Crossing) (e : Bool)

/-- The enhanced state `S` of `D` lies over the enhanced state `x` of the diagram smoothed at the
crossing `c`: its state has the value `e` at `c` and the values of the state of `x` at the other
crossings, and it labels the circle that contains an arc of the smoothed diagram as `x` labels
the circle of that arc. -/
def IsResolveLift (x : EnhancedState (D.resolve c e)) (S : EnhancedState D) : Prop :=
  S.state = D.insertState c e x.state ∧
    ∀ z : (D.resolve c e).Edge,
      S.label (D.circleOf S.state (D.resolveArc c e z)) =
        x.label ((D.resolve c e).circleOf x.state z)

variable {D c e}

/-- The relation `KhovanovB.IsResolveLift` is the lifting relation of the face formed by the
smoothed diagram. -/
theorem IsResolveLift.lift {x : EnhancedState (D.resolve c e)} {S : EnhancedState D}
    (h : IsResolveLift D c e x S) (ℓ : Bool) :
    CubeFace.Lift (fun s => (D.resolve c e).circleOf s) (fun s => D.circleOf s)
      (D.insertState c e) (D.resolveArc c e) ∅ ℓ (EnhancedState.equivSigma _ x)
      (EnhancedState.equivSigma D S) :=
  ⟨h.1, h.2, fun w hw => absurd hw (Set.notMem_empty w)⟩

/-- Every enhanced state of the smoothed diagram has an enhanced state of `D` over it. -/
theorem exists_isResolveLift (x : EnhancedState (D.resolve c e)) :
    ∃ S : EnhancedState D, IsResolveLift D c e x S := by
  obtain ⟨x', hx'⟩ := CubeFace.exists_lift (D.isFace_resolve c e)
    (EnhancedState.equivSigma _ x) false
  exact ⟨(EnhancedState.equivSigma D).symm x', hx'.1, hx'.2.1⟩

/-- At most one enhanced state of `D` lies over a given enhanced state of the smoothed diagram. -/
theorem IsResolveLift.unique_right {x : EnhancedState (D.resolve c e)} {S S' : EnhancedState D}
    (h : IsResolveLift D c e x S) (h' : IsResolveLift D c e x S') : S = S' :=
  (EnhancedState.equivSigma D).injective
    (CubeFace.Lift.unique_right (D.isFace_resolve c e) (h.lift false) (h'.lift false))

/-- An enhanced state of `D` lies over at most one enhanced state of the smoothed diagram. -/
theorem IsResolveLift.unique_left {x y : EnhancedState (D.resolve c e)} {S : EnhancedState D}
    (h : IsResolveLift D c e x S) (h' : IsResolveLift D c e y S) : x = y :=
  (EnhancedState.equivSigma _).injective
    (CubeFace.Lift.unique_left (D.isFace_resolve c e) (h.lift false) (h'.lift false))

/-- The state of an enhanced state over one of the smoothed diagram has the value `e` at the
smoothed crossing. -/
theorem IsResolveLift.state_self {x : EnhancedState (D.resolve c e)} {S : EnhancedState D}
    (h : IsResolveLift D c e x S) : S.state c = e := by
  rw [h.1]
  exact D.insertState_self c e x.state

/-- The state of an enhanced state over `x` has the values of the state of `x` at the other
crossings. -/
theorem IsResolveLift.state_skip {x : EnhancedState (D.resolve c e)} {S : EnhancedState D}
    (h : IsResolveLift D c e x S) (k : (D.resolve c e).Crossing) :
    S.state (PD.skip c k) = x.state k := by
  rw [h.1]
  exact D.insertState_skip c e x.state k

/-- The number of `1`-smoothings of a state with the value `e` at `c`. -/
theorem card_filter_of_skip {n : ℕ} (c : Fin n) (e : Bool) (s : Fin n → Bool)
    (t : Fin (n - 1) → Bool) (hs : s c = e) (hst : ∀ i, s (PD.skip c i) = t i) :
    (univ.filter fun k : Fin n => s k = true).card =
      (univ.filter fun k : Fin (n - 1) => t k = true).card + if e = true then 1 else 0 := by
  have himg : ∀ k' : Fin n, k' ≠ c →
      (k' ∈ (univ.filter fun k'' : Fin (n - 1) => t k'' = true).image (PD.skip c) ↔
        s k' = true) := by
    intro k' hk'
    obtain ⟨k'', rfl⟩ : ∃ k'', PD.skip c k'' = k' :=
      ⟨PD.unskip c k' hk', PD.skip_unskip c k' hk'⟩
    rw [mem_image]
    constructor
    · rintro ⟨j, hj, hjk⟩
      have hjk' : j = k'' := PD.skip_injective c hjk
      subst hjk'
      rw [mem_filter] at hj
      exact (hst j).trans hj.2
    · intro h2
      refine ⟨k'', ?_, rfl⟩
      rw [mem_filter]
      exact ⟨mem_univ _, (hst k'').symm.trans h2⟩
  have hc : c ∉ (univ.filter fun k'' : Fin (n - 1) => t k'' = true).image (PD.skip c) := by
    rw [mem_image]
    rintro ⟨j, -, hj⟩
    exact PD.skip_ne c j hj
  by_cases he : e = true
  · rw [if_pos he]
    have hset : (univ.filter fun k' : Fin n => s k' = true) =
        insert c ((univ.filter fun k'' : Fin (n - 1) => t k'' = true).image (PD.skip c)) := by
      ext k'
      rw [mem_filter, mem_insert]
      by_cases hk' : k' = c
      · subst hk'
        simp only [mem_univ, true_and, true_or, iff_true]
        exact hs.trans he
      · rw [himg k' hk']
        simp only [mem_univ, true_and, hk', false_or]
    rw [hset, card_insert_of_notMem hc, card_image_of_injective _ (PD.skip_injective c)]
  · rw [if_neg he, add_zero]
    have hset : (univ.filter fun k' : Fin n => s k' = true) =
        (univ.filter fun k'' : Fin (n - 1) => t k'' = true).image (PD.skip c) := by
      ext k'
      rw [mem_filter]
      by_cases hk' : k' = c
      · subst hk'
        simp only [mem_univ, true_and]
        constructor
        · intro h2
          exact absurd (hs.symm.trans h2) he
        · intro h
          exact absurd h hc
      · rw [himg k' hk']
        simp only [mem_univ, true_and]
    rw [hset, card_image_of_injective _ (PD.skip_injective c)]

/-- An enhanced state over `x` has the height of `x`, plus one if the smoothed crossing carries
the `1`-smoothing. -/
theorem IsResolveLift.height {x : EnhancedState (D.resolve c e)} {S : EnhancedState D}
    (h : IsResolveLift D c e x S) : S.height = x.height + if e = true then 1 else 0 := by
  unfold EnhancedState.height
  have key := congrArg (fun n : ℕ => (n : ℤ))
    (card_filter_of_skip c e S.state x.state h.state_self h.state_skip)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at key
  exact key

/-- An enhanced state over `x` has the degree of `x`, plus one if the smoothed crossing carries
the `1`-smoothing. -/
theorem IsResolveLift.qDegree {x : EnhancedState (D.resolve c e)} {S : EnhancedState D}
    (h : IsResolveLift D c e x S) : S.qDegree = x.qDegree + if e = true then 1 else 0 := by
  rw [qDegree_eq_cube, qDegree_eq_cube]
  unfold CubeDegree.qDegree CubeDegree.labelSum
  rw [← height_eq_cube, ← height_eq_cube, h.height]
  have key := CubeFace.Lift.sum_label (D.isFace_resolve c e) (h.lift false)
    (fun b => if b then (-1 : ℤ) else 1)
  rw [key]
  ring

end Lift

section Incidence

/-- A nonzero entry of the matrix of the Khovanov differential joins two enhanced states whose
states differ at exactly one crossing, which changes from the `0`- to the `1`-smoothing. -/
theorem exists_of_incidence_ne_zero {D : PD} {x y : EnhancedState D} (h : incidence D x y ≠ 0) :
    ∃ c, x.state c = false ∧ y.state = Function.update x.state c true := by
  unfold incidence cubeIncidence at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : edgeIncidence mulCoeff comulCoeff D c x y ≠ 0 := right_ne_zero_of_mul hc
  unfold edgeIncidence at h1
  by_contra hno
  rw [if_neg] at h1
  · exact h1 rfl
  · rintro ⟨h2, h3, -⟩
    exact hno ⟨c, h2, h3⟩

/-- There is no entry of the Khovanov differential from an enhanced state with the `1`-smoothing
at a crossing to one with the `0`-smoothing there. -/
theorem incidence_eq_zero_of_state {D : PD} {x y : EnhancedState D} (c : D.Crossing)
    (hx : x.state c = true) (hy : y.state c = false) : incidence D x y = 0 := by
  by_contra h
  obtain ⟨k, hk, hyx⟩ := exists_of_incidence_ne_zero h
  rw [hyx] at hy
  by_cases hkc : c = k
  · rw [hkc, Function.update_self] at hy
    exact Bool.noConfusion hy
  · rw [Function.update_of_ne hkc, hx] at hy
    exact Bool.noConfusion hy

variable {D : PD} {c : D.Crossing} {e : Bool}

/-- **Incidence numbers of a smoothed diagram.**  Let every edge of the cube of `D` merge or
split, and let the sign `(-1)` raised to `1` if the smoothed crossing `c` carries the
`1`-smoothing and comes before the crossing that changes, and to `0` otherwise, be the same
number `ε` for all other crossings.  Then the incidence number of two enhanced states of `D`
that lie over enhanced states of the smoothed diagram is `ε` times the incidence number of
these. -/
theorem IsResolveLift.incidence_eq (hD : IsMergeSplit D) (ε : ℤ)
    (hε : ∀ k : (D.resolve c e).Crossing,
      (if e = true ∧ c < PD.skip c k then (-1 : ℤ) else 1) = ε)
    {x y : EnhancedState (D.resolve c e)} {S T : EnhancedState D}
    (hx : IsResolveLift D c e x S) (hy : IsResolveLift D c e y T) :
    incidence D S T = ε * incidence (D.resolve c e) x y := by
  rw [hD.incidence_eq_planarCube, (hD.resolve c e).incidence_eq_planarCube]
  have hI' := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun k => D.edgeOf (k, 0))
    (fun k => D.edgeOf (k, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  have hI := (CubeFace.isCubeIncidence_cubeIncidence (D.resolve c e).circleOf
    (fun k => (D.resolve c e).edgeOf (k, 0)) (fun k => (D.resolve c e).edgeOf (k, 2))
    CubeCommutes.mulCoeff CubeCommutes.comulCoeff).const_mul ε
  refine CubeFace.inc_lift (D.isFace_resolve c e) hI hI' (by decide) (by decide) ?_
    (hD.resolve c e) ?_ (hx.lift false) (hy.lift false)
  · intro s k _
    exact (edgeSign_of_skip c e (D.insertState c e s) s (D.insertState_self c e s)
      (D.insertState_skip c e s) k).trans (congrArg (· * CubeCommutes.edgeSign s k) (hε k))
  · intro s k hk
    have h1 := hD (D.insertState c e s) (PD.skip c k) ((D.insertState_skip c e s k).trans hk)
    rw [← D.insertState_update c e s k true] at h1
    exact h1

/-- Incidence numbers of a smoothed diagram, when the smoothed crossing is the last one. -/
theorem IsResolveLift.incidence_eq_of_last (hD : IsMergeSplit D) (hc : ∀ k, k ≤ c)
    {x y : EnhancedState (D.resolve c e)} {S T : EnhancedState D}
    (hx : IsResolveLift D c e x S) (hy : IsResolveLift D c e y T) :
    incidence D S T = incidence (D.resolve c e) x y := by
  rw [hx.incidence_eq hD 1 (fun k => if_neg fun h => absurd h.2 (not_lt_of_ge (hc _))) hy,
    one_mul]

end Incidence

end KhovanovB
