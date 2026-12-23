import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.SO3Weight
import Mathlib.Tactic.Abel

/-!
# Closed diagrams of degree two

The orderings of the four legs of two struts on a circle give two chords side by side sixteen
times and two crossing chords eight times, so that the average is two thirds of the first plus one
third of the second. The wheel with two spokes, placed on a circle, is twice the difference of
these two chord diagrams, and this difference is not zero: the weight system of the cross product
takes the values `12` and `6` on them.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram SmallDiagram

variable {k : Type*} [CommRing k]

/-- The permutation of four points with the given values and the given values of its inverse. -/
def perm4 (a b c d a' b' c' d' : Fin 4)
    (h₁ : ∀ x, ![a', b', c', d'] (![a, b, c, d] x) = x := by decide)
    (h₂ : ∀ x, ![a, b, c, d] (![a', b', c', d'] x) = x := by decide) : Equiv.Perm (Fin 4) :=
  ⟨![a, b, c, d], ![a', b', c', d'], h₁, h₂⟩

/-- The list of the orderings of four points. -/
theorem permutations_four : ([0, 1, 2, 3] : List (Fin 4)).permutations =
    [[0, 1, 2, 3], [1, 0, 2, 3], [2, 1, 0, 3], [1, 2, 0, 3], [2, 0, 1, 3], [0, 2, 1, 3],
      [3, 2, 1, 0], [2, 3, 1, 0], [2, 1, 3, 0], [3, 1, 2, 0], [1, 3, 2, 0], [1, 2, 3, 0],
      [3, 0, 1, 2], [0, 3, 1, 2], [0, 1, 3, 2], [3, 1, 0, 2], [1, 3, 0, 2], [1, 0, 3, 2],
      [3, 0, 2, 1], [0, 3, 2, 1], [0, 2, 3, 1], [3, 2, 0, 1], [2, 3, 0, 1], [2, 0, 3, 1]] := by
  simp [List.permutations, List.permutationsAux_cons, List.permutationsAux_nil,
    List.permutationsAux2]

/-- On a circle, a diagram with two chords whose legs are listed in the order `l` is the chord
diagram `chords τ` as soon as a bijection `g` of the legs carries the chords to the chords of `τ`
and the list `l` to a rotation of the standard list. -/
theorem of_setLegs_chords (σ τ : Equiv.Perm (Fin 4)) (hσ : ∀ l, σ (σ l) = l)
    (hσ' : ∀ l, σ l ≠ l) (hτ : ∀ l, τ (τ l) = l) (hτ' : ∀ l, τ l ≠ l) (l : List (Fin 4))
    (g : Equiv.Perm (Fin 4)) (hl : l.Perm [0, 1, 2, 3]) (hg : ∀ x, τ (g x) = g (σ x))
    (hr : List.IsRotated [0, 1, 2, 3] (l.map g)) :
    of k (fun _ : Unit => SiteKind.circle) ((chords σ hσ hσ').setLegs () l) =
      of k _ (chords τ hτ hτ') := by
  refine (of_iso (show Iso (fun _ : Unit => SiteKind.circle)
    ((chords σ hσ hσ').setLegs () l) (chords τ hτ hτ') from
      ⟨Equiv.refl Empty, g, ?_, fun s => ?_⟩)).symm
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, _⟩ | x
    · exact v.elim
    · have h : ∀ y : Fin 4, τ y = g (σ (g.symm y)) := fun y => by
        have h' := hg (g.symm y)
        rwa [Equiv.apply_symm_apply] at h'
      exact congrArg Sum.inr (h x)
  · have h : ((chords σ hσ hσ').setLegs () l).legs () = l :=
      setLegs_legs_self (chords σ hσ hσ') hl
    exact (congrArg (fun m : List (Fin 4) => List.IsRotated [0, 1, 2, 3] (m.map g)) h).mpr hr

/-- An ordering `l` of the legs of two struts on a circle gives two chords side by side, as soon
as a bijection of the legs that keeps the two struts carries `l` to a rotation of the standard
list. -/
theorem of_setLegs_parallelChords (l : List (Fin 4)) (g : Equiv.Perm (Fin 4))
    (hl : l.Perm [0, 1, 2, 3] := by decide)
    (hg : ∀ x, (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) (g x) =
      g ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) := by decide)
    (hr : List.IsRotated [0, 1, 2, 3] (l.map g) := by decide) :
    of k (fun _ : Unit => SiteKind.circle) (parallelChords.setLegs () l) =
      of k _ parallelChords :=
  of_setLegs_chords _ _ _ _ _ _ l g hl hg hr

/-- An ordering `l` of the legs of two struts on a circle gives two crossing chords, as soon as
a bijection of the legs that carries the two struts to the two crossing chords carries `l` to a
rotation of the standard list. -/
theorem of_setLegs_parallelChords_eq_crossedChords (l : List (Fin 4)) (g : Equiv.Perm (Fin 4))
    (hl : l.Perm [0, 1, 2, 3] := by decide)
    (hg : ∀ x, (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) (g x) =
      g ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) := by decide)
    (hr : List.IsRotated [0, 1, 2, 3] (l.map g) := by decide) :
    of k (fun _ : Unit => SiteKind.circle) (parallelChords.setLegs () l) =
      of k _ crossedChords :=
  of_setLegs_chords _ _ _ _ _ _ l g hl hg hr

/-- The twenty-four orderings of the legs of two struts on a circle: sixteen give two chords side
by side and eight give two crossing chords. -/
theorem sum_of_setLegs_parallelChords :
    ((([0, 1, 2, 3] : List (Fin 4)).permutations.map fun l : List (Fin 4) =>
      of k (fun _ : Unit => SiteKind.circle) (parallelChords.setLegs () l)).sum) =
      16 • of k (fun _ : Unit => SiteKind.circle) parallelChords +
        8 • of k (fun _ : Unit => SiteKind.circle) crossedChords := by
  rw [permutations_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [
    of_setLegs_parallelChords [0, 1, 2, 3] (perm4 0 1 2 3 0 1 2 3),
    of_setLegs_parallelChords [1, 0, 2, 3] (perm4 1 0 2 3 1 0 2 3),
    of_setLegs_parallelChords [2, 1, 0, 3] (perm4 3 2 1 0 3 2 1 0),
    of_setLegs_parallelChords_eq_crossedChords [1, 2, 0, 3] (perm4 2 0 1 3 1 2 0 3),
    of_setLegs_parallelChords [2, 0, 1, 3] (perm4 2 3 1 0 3 2 0 1),
    of_setLegs_parallelChords_eq_crossedChords [0, 2, 1, 3] (perm4 0 2 1 3 0 2 1 3),
    of_setLegs_parallelChords [3, 2, 1, 0] (perm4 3 2 1 0 3 2 1 0),
    of_setLegs_parallelChords [2, 3, 1, 0] (perm4 3 2 0 1 2 3 1 0),
    of_setLegs_parallelChords_eq_crossedChords [2, 1, 3, 0] (perm4 3 1 0 2 2 1 3 0),
    of_setLegs_parallelChords_eq_crossedChords [3, 1, 2, 0] (perm4 3 1 2 0 3 1 2 0),
    of_setLegs_parallelChords [1, 3, 2, 0] (perm4 0 1 3 2 0 1 3 2),
    of_setLegs_parallelChords [1, 2, 3, 0] (perm4 0 1 2 3 0 1 2 3),
    of_setLegs_parallelChords [3, 0, 1, 2] (perm4 2 3 0 1 2 3 0 1),
    of_setLegs_parallelChords_eq_crossedChords [0, 3, 1, 2] (perm4 0 2 3 1 0 3 1 2),
    of_setLegs_parallelChords [0, 1, 3, 2] (perm4 0 1 3 2 0 1 3 2),
    of_setLegs_parallelChords [3, 1, 0, 2] (perm4 3 2 0 1 2 3 1 0),
    of_setLegs_parallelChords_eq_crossedChords [1, 3, 0, 2] (perm4 2 0 3 1 1 3 0 2),
    of_setLegs_parallelChords [1, 0, 3, 2] (perm4 1 0 3 2 1 0 3 2),
    of_setLegs_parallelChords_eq_crossedChords [3, 0, 2, 1] (perm4 1 3 2 0 3 0 2 1),
    of_setLegs_parallelChords [0, 3, 2, 1] (perm4 1 0 3 2 1 0 3 2),
    of_setLegs_parallelChords [0, 2, 3, 1] (perm4 1 0 2 3 1 0 2 3),
    of_setLegs_parallelChords [3, 2, 0, 1] (perm4 2 3 1 0 3 2 0 1),
    of_setLegs_parallelChords [2, 3, 0, 1] (perm4 2 3 0 1 2 3 0 1),
    of_setLegs_parallelChords_eq_crossedChords [2, 0, 3, 1] (perm4 1 3 0 2 2 0 3 1)]
  abel

/-- The sum over the orderings of the legs of two struts, placed on a circle. -/
theorem orderingSum_parallelChords (c : ℕ → k) :
    orderingSum (fun _ : Unit => SiteKind.circle) () c parallelChords =
      c 4 • (16 • of k (fun _ : Unit => SiteKind.circle) parallelChords +
        8 • of k (fun _ : Unit => SiteKind.circle) crossedChords) :=
  congrArg (c 4 • ·) sum_of_setLegs_parallelChords

/-- The vertices of the tripod with two legs merged, as the vertices of the wheel with two
spokes. -/
def fuseTripodVertex : Option Unit ≃ Fin 2 where
  toFun o := o.elim 1 fun _ => 0
  invFun i := if i = 0 then some () else none
  left_inv := by decide
  right_inv := by decide

/-- The legs of the tripod with the last leg merged into the middle one, as the legs of the wheel
with two spokes. -/
def fuseTripodLeg : {l : Fin 3 // l ≠ 2} ≃ Fin 2 where
  toFun l := if l.1 = 0 then 0 else 1
  invFun i := if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- The wheel with two spokes is the tripod with two neighbouring legs merged. -/
theorem iso_fuse_tripod_wheelDiagram :
    Iso (fun _ : Unit => SiteKind.circle)
      (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2)) (wheelDiagram 2) := by
  refine ⟨fuseTripodVertex, fuseTripodLeg, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases v <;> fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · change List.IsRotated [(0 : Fin 2), 1]
      (([(0 : Fin 3), 1, 2].filterMap fun l => if h : l ≠ 2 then some ⟨l, h⟩ else none).map
        fuseTripodLeg)
    exact ⟨0, by decide⟩

/-- The vertex of the tripod as the vertex made by merging two legs of a chord diagram. -/
def fuseChordsVertex : Option Empty ≃ Unit where
  toFun _ := ()
  invFun _ := none
  left_inv o := by
    rcases o with _ | o
    · rfl
    · exact o.elim
  right_inv _ := rfl

/-- The legs of a diagram with two chords in which the second leg is merged into the first, as
the legs of the tripod. -/
def fuseChordsLeg : {l : Fin 4 // l ≠ 1} ≃ Fin 3 where
  toFun l := if l.1 = 0 then 0 else if l.1 = 2 then 1 else 2
  invFun i := if i = 0 then ⟨0, by decide⟩ else if i = 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- The tripod is the diagram of two nested chords with two neighbouring legs merged. -/
theorem iso_fuse_nestedChords_tripod :
    Iso (fun _ : Unit => SiteKind.circle)
      (nestedChords.fuse (0 : Fin 4) (1 : Fin 4) (by decide : (0 : Fin 4) ≠ 1)) tripod := by
  refine ⟨fuseChordsVertex, fuseChordsLeg, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · change List.IsRotated [(0 : Fin 3), 1, 2]
      (([(0 : Fin 4), 1, 2, 3].filterMap fun l => if h : l ≠ 1 then some ⟨l, h⟩ else none).map
        fuseChordsLeg)
    exact ⟨0, by decide⟩

/-- The tripod with two legs exchanged is the tripod with the cyclic order at its vertex
reversed. -/
theorem iso_swapSlots_tripod_permLegs :
    Iso (fun _ : Unit => SiteKind.circle) (tripod.swapSlots () 1 2)
      (tripod.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3))) := by
  refine ⟨Equiv.refl _, Equiv.swap (1 : Fin 3) (2 : Fin 3), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · change List.IsRotated ([(0 : Fin 3), 1, 2].map (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
      ([(0 : Fin 3), 1, 2].map (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
    exact List.IsRotated.refl _

/-- Two nested chords with the first two legs exchanged are two crossing chords. -/
theorem iso_permLegs_nestedChords_crossedChords :
    Iso (fun _ : Unit => SiteKind.circle)
      (nestedChords.permLegs (Equiv.swap (0 : Fin 4) (1 : Fin 4))) crossedChords := by
  refine ⟨Equiv.refl _, Equiv.swap (0 : Fin 4) (1 : Fin 4), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · change List.IsRotated [(0 : Fin 4), 1, 2, 3]
      (([(0 : Fin 4), 1, 2, 3].map (Equiv.swap (0 : Fin 4) (1 : Fin 4))).map
        (Equiv.swap (0 : Fin 4) (1 : Fin 4)))
    exact ⟨0, by decide⟩

/-- Rotating two chords side by side along the circle gives two nested chords. -/
theorem iso_parallelChords_nestedChords :
    Iso (fun _ : Unit => SiteKind.circle) parallelChords nestedChords := by
  refine ⟨Equiv.refl _, finRotate 4, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · change List.IsRotated [(0 : Fin 4), 1, 2, 3] ([(0 : Fin 4), 1, 2, 3].map (finRotate 4))
    exact ⟨1, by decide⟩

/-- The tripod on a circle is the difference of two chords side by side and two crossing
chords. -/
theorem of_tripod_eq_sub :
    of k (fun _ : Unit => SiteKind.circle) tripod =
      of k (fun _ : Unit => SiteKind.circle) parallelChords -
        of k (fun _ : Unit => SiteKind.circle) crossedChords := by
  have h1 := of_stu (k := k) (κ := fun _ : Unit => SiteKind.circle) nestedChords (s := ())
    (l₁ := []) (l₂ := ([2, 3] : List (Fin 4))) (p := (0 : Fin 4)) (q := (1 : Fin 4))
    (by decide : (0 : Fin 4) ≠ 1) (Or.inr rfl) rfl
  rw [of_iso iso_fuse_nestedChords_tripod, h1, of_iso iso_parallelChords_nestedChords,
    of_iso iso_permLegs_nestedChords_crossedChords]

/-- The wheel with two spokes on a circle is twice the difference of two chords side by side and
two crossing chords. -/
theorem of_wheelDiagram_two :
    of k (fun _ : Unit => SiteKind.circle) (wheelDiagram 2) =
      2 • (of k (fun _ : Unit => SiteKind.circle) parallelChords -
        of k (fun _ : Unit => SiteKind.circle) crossedChords) := by
  have h1 := of_stu (k := k) (κ := fun _ : Unit => SiteKind.circle) tripod (s := ())
    (l₁ := [(0 : Fin 3)]) (l₂ := []) (p := (1 : Fin 3)) (q := (2 : Fin 3))
    (by decide : (1 : Fin 3) ≠ 2) (Or.inr rfl) rfl
  have h2 : of k (fun _ : Unit => SiteKind.circle)
      (tripod.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3))) =
      - of k (fun _ : Unit => SiteKind.circle) tripod :=
    (of_iso iso_swapSlots_tripod_permLegs).trans (of_swapSlots tripod () (by decide))
  rw [of_iso iso_fuse_tripod_wheelDiagram, h1, h2, sub_neg_eq_add, of_tripod_eq_sub, two_nsmul]

end TangleSpace

section weight

open Diagram SmallDiagram

/-- The chord of two chords side by side to which a half-edge belongs. -/
def parallelChordsEdge : HalfEdge Empty (Fin 4) → Fin 2
  | Sum.inl (v, _) => v.elim
  | Sum.inr l => ![0, 0, 1, 1] l

/-- The chord of two crossing chords to which a half-edge belongs. -/
def crossedChordsEdge : HalfEdge Empty (Fin 4) → Fin 2
  | Sum.inl (v, _) => v.elim
  | Sum.inr l => ![0, 1, 0, 1] l

/-- Each of two chords side by side has a half-edge. -/
theorem parallelChordsEdge_surjective : Function.Surjective parallelChordsEdge := by decide

/-- Each of two crossing chords has a half-edge. -/
theorem crossedChordsEdge_surjective : Function.Surjective crossedChordsEdge := by decide

/-- Two half-edges of two chords side by side lie on the same chord exactly when they are equal
or partners. -/
theorem parallelChordsEdge_eq_iff : ∀ x y : HalfEdge Empty (Fin 4),
    parallelChordsEdge x = parallelChordsEdge y ↔
      y = x ∨ y = Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1 * Equiv.swap 2 3) x := by
  decide

/-- Two half-edges of two crossing chords lie on the same chord exactly when they are equal or
partners. -/
theorem crossedChordsEdge_eq_iff : ∀ x y : HalfEdge Empty (Fin 4),
    crossedChordsEdge x = crossedChordsEdge y ↔
      y = x ∨ y = Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 2 * Equiv.swap 1 3) x := by
  decide

/-- The integral state sum of two chords side by side on the Wilson loop. -/
theorem so3Sum_so3Loop_parallelChords :
    parallelChords.so3Sum (fun _ => so3Loop ℤ) = 12 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ parallelChords parallelChordsEdge
    parallelChordsEdge_surjective parallelChordsEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The integral state sum of two crossing chords on the Wilson loop. -/
theorem so3Sum_so3Loop_crossedChords :
    crossedChords.so3Sum (fun _ => so3Loop ℤ) = 6 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ crossedChords crossedChordsEdge
    crossedChordsEdge_surjective crossedChordsEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The weight system of the cross product on two chords side by side. -/
theorem so3Closed_parallelChords (R : Type*) [CommRing R] :
    so3Closed R (TangleSpace.of R _ parallelChords) = 12 := by
  rw [so3Closed_of_intCast, so3Sum_so3Loop_parallelChords]
  norm_num

/-- The weight system of the cross product on two crossing chords. -/
theorem so3Closed_crossedChords (R : Type*) [CommRing R] :
    so3Closed R (TangleSpace.of R _ crossedChords) = 6 := by
  rw [so3Closed_of_intCast, so3Sum_so3Loop_crossedChords]
  norm_num

end weight

namespace TangleSpace

open TangleDiagram SmallDiagram

/-- On a circle, two chords side by side and two crossing chords are different: the weight
system of the cross product separates them. -/
theorem of_parallelChords_sub_of_crossedChords_ne_zero (k : Type*) [CommRing k] [CharZero k] :
    of k (fun _ : Unit => SiteKind.circle) parallelChords -
      of k (fun _ : Unit => SiteKind.circle) crossedChords ≠ 0 := by
  intro h
  have h1 := congrArg (so3Closed k) h
  rw [map_sub, so3Closed_parallelChords, so3Closed_crossedChords, map_zero] at h1
  norm_num at h1

end TangleSpace

end Jacobi

end
