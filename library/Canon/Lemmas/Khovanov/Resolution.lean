/-
Properties of the inclusion of the chains of a smoothed diagram into the chains of the diagram.
-/
import Canon.Khovanov.Resolution
import Canon.Lemmas.Khovanov.ResolveLift

/-!
# The chains of a smoothed diagram inside the chains of the diagram

Properties of `KhovanovB.resolveIncl R D c e`, the inclusion of the Khovanov chains of the diagram
`D.resolve c e` into those of `D`.

## Main results

* `KhovanovB.EnhancedState.lift`: the enhanced state of `D` with a given restriction, and
  `KhovanovB.EnhancedState.restrict_lift`, `KhovanovB.EnhancedState.lift_restrict`: restriction is
  a bijection from the enhanced states of `D` with the value `e` at `c` onto the enhanced states
  of `D.resolve c e`.
* `KhovanovB.resolveIncl_single`: basis vectors go to basis vectors.
* `KhovanovB.resolveIncl_injective`, `KhovanovB.mem_range_resolveIncl`: the inclusion is injective
  and its range consists of the chains supported on the enhanced states with the value `e` at `c`.
* `KhovanovB.resolveIncl_mem_bracketPiece_iff`: the inclusion shifts the height and the degree by
  one if `e` is the `1`-smoothing, and not at all otherwise.
* `KhovanovB.differential_resolveIncl_apply`: on the enhanced states with the value `e` at `c`,
  the differential of `D` restricts to the differential of the smoothed diagram, up to a sign.
-/

namespace KhovanovB

open Diagram

variable {D : PD} {c : D.Crossing} {e : Bool}

/-- The circle of `D` given by the circle of the smoothed diagram through a dart is the circle
through the dart of `D` it comes from. -/
theorem resolveCircle_dartCircle {s : D.State} (hs : s c = e) (d : (D.resolve c e).Dart) :
    resolveCircle D c e s ((D.resolve c e).dartCircle (fun k => s (PD.skip c k)) d) =
      D.dartCircle s (D.resolveDart c e d) := by
  show D.dartCircle s (D.resolveDart c e ((D.resolve c e).circleRoot _ d)) = _
  exact (D.dartCircle_eq_iff s _ _).2 ((D.circleRel_resolve_iff c e hs _ _).1
    (((D.resolve c e).circleSetoid _).symm ((D.resolve c e).circleRel_circleRoot _ d)))

/-- The circle of `D` given by the circle of an arc of the smoothed diagram is the circle of the
arc of `D` chosen by `Diagram.PD.resolveArc`. -/
theorem resolveCircle_circleOf {s : D.State} (hs : s c = e) (z : (D.resolve c e).Edge) :
    resolveCircle D c e s ((D.resolve c e).circleOf (fun k => s (PD.skip c k)) z) =
      D.circleOf s (D.resolveArc c e z) := by
  induction z using (D.resolve c e).edge_cases with
  | dart d =>
    rw [PD.circleOf_edgeOf, resolveCircle_dartCircle hs, D.circleOf_resolveArc_edgeOf c hs]
  | loop l =>
    have hL : resolveCircle D c e s
        ((D.resolve c e).circleOf (fun k => s (PD.skip c k)) (Sum.inr l)) =
        (if h : l.1 < D.loops then D.loopCircle s ⟨l.1, h⟩
        else if l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0) then
          D.dartCircle s (c, 0)
        else D.dartCircle s (c, 2)) := rfl
    rw [hL]
    by_cases hl : l.1 < D.loops
    · rw [dif_pos hl, D.resolveArc_inr_of_lt c e l hl]
      rfl
    · rw [dif_neg hl]
      have hR : D.resolveArc c e (Sum.inr l) =
          if l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0) then D.edgeOf (c, 0)
          else D.edgeOf (c, 2) := dif_neg hl
      rw [hR]
      by_cases h2 : l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
      · rw [if_pos h2, if_pos h2]
        rfl
      · rw [if_neg h2, if_neg h2]
        rfl

/-- Different circles of the smoothed diagram give different circles of `D`. -/
theorem resolveCircle_injective {s : D.State} (hs : s c = e) :
    Function.Injective (resolveCircle D c e s) := by
  intro C₁ C₂ hC
  obtain ⟨z₁, rfl⟩ := (D.resolve c e).circleOf_surjective _ C₁
  obtain ⟨z₂, rfl⟩ := (D.resolve c e).circleOf_surjective _ C₂
  rw [resolveCircle_circleOf hs, resolveCircle_circleOf hs] at hC
  exact (D.circleOf_resolveArc_eq_iff c hs z₁ z₂).1 hC

/-- Every circle of a state of `D` with the value `e` at `c` is given by a circle of the smoothed
diagram. -/
theorem resolveCircle_surjective {s : D.State} (hs : s c = e) :
    Function.Surjective (resolveCircle D c e s) := by
  intro C
  obtain ⟨x', rfl⟩ := D.circleOf_surjective s C
  obtain ⟨x, hx⟩ := D.exists_circleOf_resolveArc_eq c hs x'
  exact ⟨(D.resolve c e).circleOf _ x, (resolveCircle_circleOf hs x).trans hx.symm⟩

/-- A component without crossings of `D` is the same component of the smoothed diagram. -/
theorem resolveCircle_loopCircle_of_lt (s : D.State) (l : Fin (D.resolve c e).loops)
    (hl : l.1 < D.loops) :
    resolveCircle D c e s ((D.resolve c e).loopCircle (fun k => s (PD.skip c k)) l) =
      D.loopCircle s ⟨l.1, hl⟩ :=
  dif_pos hl

/-- A circle without crossings that the smoothing closes up is the circle of `D` through the
dart `0` or through the dart `2` of `c`. -/
theorem resolveCircle_loopCircle_of_not_lt (s : D.State) (l : Fin (D.resolve c e).loops)
    (hl : ¬ l.1 < D.loops) :
    resolveCircle D c e s ((D.resolve c e).loopCircle (fun k => s (PD.skip c k)) l) =
        D.dartCircle s (c, 0) ∨
      resolveCircle D c e s ((D.resolve c e).loopCircle (fun k => s (PD.skip c k)) l) =
        D.dartCircle s (c, 2) := by
  have hL : resolveCircle D c e s ((D.resolve c e).loopCircle (fun k => s (PD.skip c k)) l) =
      if l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0) then
        D.dartCircle s (c, 0)
      else D.dartCircle s (c, 2) := dif_neg hl
  rw [hL]
  by_cases h2 : l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0)
  · exact Or.inl (if_pos h2)
  · exact Or.inr (if_neg h2)

/-- An enhanced state of `D` with the value `e` at `c` lies over its restriction. -/
theorem isResolveLift_restrict (S : EnhancedState D) (hS : S.state c = e) :
    IsResolveLift D c e (S.restrict c e) S :=
  ⟨(D.insertState_of_skip c e S.state hS _ (fun _ => rfl)).symm,
    fun z => congrArg S.label (resolveCircle_circleOf hS z).symm⟩

/-- An enhanced state of `D` lies over an enhanced state of the smoothed diagram exactly when its
state has the value `e` at `c` and its restriction is that enhanced state. -/
theorem isResolveLift_iff (x : EnhancedState (D.resolve c e)) (S : EnhancedState D) :
    IsResolveLift D c e x S ↔ S.state c = e ∧ S.restrict c e = x :=
  ⟨fun h => ⟨h.state_self, (isResolveLift_restrict S h.state_self).unique_left h⟩,
    fun h => h.2 ▸ isResolveLift_restrict S h.1⟩

/-- The enhanced state of `D` with the smoothing `e` at `c` whose restriction is a given enhanced
state of the smoothed diagram. -/
noncomputable def EnhancedState.lift (x : EnhancedState (D.resolve c e)) : EnhancedState D :=
  (exists_isResolveLift x).choose

/-- The lift of an enhanced state of the smoothed diagram lies over it. -/
theorem EnhancedState.isResolveLift_lift (x : EnhancedState (D.resolve c e)) :
    IsResolveLift D c e x x.lift :=
  (exists_isResolveLift x).choose_spec

/-- The state of a lift has the value `e` at the smoothed crossing. -/
theorem EnhancedState.lift_state_self (x : EnhancedState (D.resolve c e)) :
    x.lift.state c = e :=
  x.isResolveLift_lift.state_self

/-- The state of a lift has the values of the given state at the other crossings. -/
theorem EnhancedState.lift_state_skip (x : EnhancedState (D.resolve c e))
    (k : (D.resolve c e).Crossing) : x.lift.state (PD.skip c k) = x.state k :=
  x.isResolveLift_lift.state_skip k

/-- The restriction of the lift is the given enhanced state. -/
theorem EnhancedState.restrict_lift (x : EnhancedState (D.resolve c e)) :
    x.lift.restrict c e = x :=
  ((isResolveLift_iff x x.lift).1 x.isResolveLift_lift).2

/-- An enhanced state of `D` with the value `e` at `c` is the lift of its restriction. -/
theorem EnhancedState.lift_restrict (S : EnhancedState D) (hS : S.state c = e) :
    (S.restrict c e).lift = S :=
  (S.restrict c e).isResolveLift_lift.unique_right (isResolveLift_restrict S hS)

/-- The height of a lift: one more if the smoothed crossing carries the `1`-smoothing. -/
theorem EnhancedState.height_lift (x : EnhancedState (D.resolve c e)) :
    x.lift.height = x.height + if e = true then 1 else 0 :=
  x.isResolveLift_lift.height

/-- The degree of a lift: one more if the smoothed crossing carries the `1`-smoothing. -/
theorem EnhancedState.qDegree_lift (x : EnhancedState (D.resolve c e)) :
    x.lift.qDegree = x.qDegree + if e = true then 1 else 0 :=
  x.isResolveLift_lift.qDegree

/-- A sum over the enhanced states of `D` with the value `e` at `c` is a sum over the enhanced
states of the smoothed diagram. -/
theorem sum_ite_state_eq {M : Type*} [AddCommMonoid M] (g : EnhancedState D → M) :
    ∑ S : EnhancedState D, (if S.state c = e then g S else 0) =
      ∑ x : EnhancedState (D.resolve c e), g x.lift := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun S _ => S.restrict c e) (fun x _ => x.lift)
    (fun _ _ => Finset.mem_univ _) (fun x _ => ?_) (fun S hS => ?_)
    (fun x _ => x.restrict_lift) (fun S hS => ?_)
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, x.lift_state_self⟩
  · rw [Finset.mem_filter] at hS
    exact S.lift_restrict hS.2
  · rw [Finset.mem_filter] at hS
    rw [S.lift_restrict hS.2]

section Incl

variable (R : Type*) [CommRing R]

/-- The value of the image of a chain at an enhanced state of `D`. -/
theorem resolveIncl_apply (y : EnhancedState (D.resolve c e) → R) (S : EnhancedState D) :
    resolveIncl R D c e y S = if S.state c = e then y (S.restrict c e) else 0 :=
  rfl

/-- The value of the image of a chain at a lift. -/
theorem resolveIncl_apply_lift (y : EnhancedState (D.resolve c e) → R)
    (x : EnhancedState (D.resolve c e)) : resolveIncl R D c e y x.lift = y x := by
  rw [resolveIncl_apply, if_pos x.lift_state_self, x.restrict_lift]

/-- The image of a chain vanishes at the enhanced states with the other smoothing at `c`. -/
theorem resolveIncl_apply_of_ne (y : EnhancedState (D.resolve c e) → R) {S : EnhancedState D}
    (hS : S.state c ≠ e) : resolveIncl R D c e y S = 0 := by
  rw [resolveIncl_apply, if_neg hS]

/-- The inclusion sends the basis vector of an enhanced state to the basis vector of its lift. -/
theorem resolveIncl_single (x : EnhancedState (D.resolve c e)) (r : R) :
    resolveIncl R D c e (Pi.single x r) = Pi.single x.lift r := by
  funext S
  rw [resolveIncl_apply]
  by_cases hS : S.state c = e
  · rw [if_pos hS]
    by_cases hx : S.restrict c e = x
    · have hSx : S = x.lift := by rw [← hx, S.lift_restrict hS]
      rw [hx, hSx, Pi.single_eq_same, Pi.single_eq_same]
    · have hSx : S ≠ x.lift := fun h => hx (by rw [h, x.restrict_lift])
      rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hSx]
  · have hSx : S ≠ x.lift := fun h => hS (by rw [h, x.lift_state_self])
    rw [if_neg hS, Pi.single_eq_of_ne hSx]

/-- The inclusion of the chains of a smoothed diagram is injective. -/
theorem resolveIncl_injective : Function.Injective (resolveIncl R D c e) := by
  intro y z h
  funext x
  rw [← resolveIncl_apply_lift R y x, h, resolveIncl_apply_lift]

/-- The range of the inclusion consists of the chains that vanish at the enhanced states with the
other smoothing at `c`. -/
theorem mem_range_resolveIncl {f : EnhancedState D → R} :
    f ∈ LinearMap.range (resolveIncl R D c e) ↔ ∀ S, f S ≠ 0 → S.state c = e := by
  constructor
  · rintro ⟨y, rfl⟩ S hS
    by_contra hne
    exact hS (resolveIncl_apply_of_ne R y hne)
  · intro h
    refine ⟨fun x => f x.lift, ?_⟩
    funext S
    rw [resolveIncl_apply]
    by_cases hS : S.state c = e
    · rw [if_pos hS, S.lift_restrict hS]
    · rw [if_neg hS]
      by_contra hne
      exact hS (h S (Ne.symm hne))

/-- The inclusion shifts the height and the degree by one if the crossing carries the
`1`-smoothing, and keeps them otherwise. -/
theorem resolveIncl_mem_bracketPiece_iff (y : EnhancedState (D.resolve c e) → R) (i j : ℤ) :
    resolveIncl R D c e y ∈
        bracketPiece R D (i + if e = true then 1 else 0) (j + if e = true then 1 else 0) ↔
      y ∈ bracketPiece R (D.resolve c e) i j := by
  constructor
  · intro h x hx
    have h1 := h x.lift (by rw [resolveIncl_apply_lift]; exact hx)
    rw [x.height_lift, x.qDegree_lift] at h1
    exact ⟨add_right_cancel h1.1, add_right_cancel h1.2⟩
  · intro h S hS
    rw [resolveIncl_apply] at hS
    by_cases hSe : S.state c = e
    · rw [if_pos hSe] at hS
      have h1 := h _ hS
      rw [← S.lift_restrict hSe, EnhancedState.height_lift, EnhancedState.qDegree_lift, h1.1,
        h1.2]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hSe] at hS
      exact absurd rfl hS

/-- The differential of the image of a chain, as a sum over the enhanced states of the smoothed
diagram. -/
theorem differential_resolveIncl_apply_eq_sum (y : EnhancedState (D.resolve c e) → R)
    (T : EnhancedState D) :
    differential R D (resolveIncl R D c e y) T =
      ∑ x : EnhancedState (D.resolve c e), y x * (incidence D x.lift T : R) := by
  rw [differential_apply]
  have h1 : ∀ S : EnhancedState D, resolveIncl R D c e y S * (incidence D S T : R) =
      if S.state c = e then y (S.restrict c e) * (incidence D S T : R) else 0 := by
    intro S
    rw [resolveIncl_apply]
    by_cases hS : S.state c = e
    · rw [if_pos hS, if_pos hS]
    · rw [if_neg hS, if_neg hS, zero_mul]
  rw [Finset.sum_congr rfl (fun S _ => h1 S),
    sum_ite_state_eq (fun S => y (S.restrict c e) * (incidence D S T : R))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [x.restrict_lift]

/-- **The differential of a smoothed diagram.**  Let every edge of the cube of `D` merge or
split, and let `ε` be the sign by which the edges of the cube of `D` at the other crossings
differ from the edges of the cube of the smoothed diagram.  Then, at the enhanced states with
the value `e` at `c`, the differential of the image of a chain is `ε` times the image of its
differential. -/
theorem differential_resolveIncl_apply (hD : IsMergeSplit D) (ε : ℤ)
    (hε : ∀ k : (D.resolve c e).Crossing,
      (if e = true ∧ c < PD.skip c k then (-1 : ℤ) else 1) = ε)
    (y : EnhancedState (D.resolve c e) → R) {T : EnhancedState D} (hT : T.state c = e) :
    differential R D (resolveIncl R D c e y) T =
      (ε : R) * resolveIncl R D c e (differential R (D.resolve c e) y) T := by
  rw [differential_resolveIncl_apply_eq_sum, resolveIncl_apply, if_pos hT, differential_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [x.isResolveLift_lift.incidence_eq hD ε hε (isResolveLift_restrict T hT), Int.cast_mul]
  ring

/-- The differential of the image of a chain of the diagram with the `1`-smoothing at `c`
vanishes at the enhanced states with the `0`-smoothing at `c`. -/
theorem differential_resolveIncl_true_apply (y : EnhancedState (D.resolve c true) → R)
    {T : EnhancedState D} (hT : T.state c = false) :
    differential R D (resolveIncl R D c true y) T = 0 := by
  rw [differential_resolveIncl_apply_eq_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [incidence_eq_zero_of_state c x.lift_state_self hT, Int.cast_zero, mul_zero]

/-- When `c` is the last crossing, the inclusion of the chains of the diagram with the
`1`-smoothing at `c` commutes with the differentials. -/
theorem differential_resolveIncl_true_of_last (hD : IsMergeSplit D) (hc : ∀ k, k ≤ c)
    (y : EnhancedState (D.resolve c true) → R) :
    differential R D (resolveIncl R D c true y) =
      resolveIncl R D c true (differential R (D.resolve c true) y) := by
  funext T
  by_cases hT : T.state c = true
  · rw [differential_resolveIncl_apply R hD 1
      (fun k => if_neg fun h => absurd h.2 (not_lt_of_ge (hc _))) y hT, Int.cast_one, one_mul]
  · have hT' : T.state c = false := by
      cases h : T.state c
      · rfl
      · exact absurd h hT
    rw [differential_resolveIncl_true_apply R y hT', resolveIncl_apply_of_ne R _ hT]

/-- When `c` is the first crossing, the differential of the image of a chain of the diagram with
the smoothing `e` at `c` is, at the enhanced states with the value `e` at `c`, the image of the
differential up to the sign `-1` for the `1`-smoothing. -/
theorem differential_resolveIncl_apply_of_first (hD : IsMergeSplit D) (hc : ∀ k, c ≤ k)
    (y : EnhancedState (D.resolve c e) → R) {T : EnhancedState D} (hT : T.state c = e) :
    differential R D (resolveIncl R D c e y) T =
      (if e = true then -1 else 1) *
        resolveIncl R D c e (differential R (D.resolve c e) y) T := by
  have key := differential_resolveIncl_apply R hD (if e = true then -1 else 1) (fun k => by
    have hlt : c < PD.skip c k := lt_of_le_of_ne (hc _) (PD.skip_ne c k).symm
    by_cases he : e = true
    · rw [if_pos ⟨he, hlt⟩, if_pos he]
    · rw [if_neg (fun h => he h.1), if_neg he]) y hT
  rw [key]
  congr 1
  split_ifs <;> simp

end Incl

end KhovanovB
