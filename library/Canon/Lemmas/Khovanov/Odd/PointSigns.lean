/-
Signs of the odd cube on the arcs of a diagram code, prescribed square by square.
-/
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Lemmas.Khovanov.Odd.CircleCube
import Canon.Lemmas.Khovanov.Odd.FaceAlgebra
import Canon.Lemmas.Khovanov.Odd.SquareSigns

/-!
# Sign assignments of the odd cube in the point model

An arrow at every crossing `c` of a code is recorded by a dart `(c, k c)`: it runs from the arc
at this dart to the arc at `(c, k c + 2)`.  In the point model a split is the inclusion of point
spaces and a merge the product with the difference of the two arcs, so the product of the four
signs of a square that makes it anticommute is `1` for two merges on either side, `-1` for two
edges of which one always splits, and for two parallel arcs that merge and then split it is read
from their tails.  On a ladybug configuration both composites vanish and the two conventions
differ by a sign.

## Main definitions and results

* `KhovanovOdd.pointSquare`, `KhovanovOdd.IsPointSign`: the prescribed products.
* `KhovanovOdd.IsPointSign.isOddSign`: they make the cube of the arcs anticommute.
* `KhovanovOdd.IsPointSign.flip`: reversing arrows, the signs of some merges change.
* `KhovanovOdd.pointSquare_not`: the two conventions differ by reversing the arrows on one side of
  a checkerboard colouring.
-/

namespace KhovanovOdd

open Diagram Function KhovanovB KhovanovB.CubeCommutes

variable {D : PD}

/-- The arc at the tail of the arrow of a crossing. -/
def tailMark (D : PD) (k : D.Crossing → ZMod 4) (c : D.Crossing) : D.Edge := D.edgeOf (c, k c)

/-- The arc at the head of the arrow of a crossing. -/
def headMark (D : PD) (k : D.Crossing → ZMod 4) (c : D.Crossing) : D.Edge :=
  D.edgeOf (c, k c + 2)

/-- The cube of a code is a point cube at the arcs of any arrows. -/
theorem isPointCube_marks (D : PD) (k : D.Crossing → ZMod 4) :
    IsPointCube D.circleOf (tailMark D k) (headMark D k) :=
  fun s c hs => D.isPlanar.mergeOrSplit_dart s c hs (k c)

/-- The product of the signs prescribed around the square at `s` in the directions `a`, `b`. -/
def pointSquare (D : PD) (k : D.Crossing → ZMod 4) (ty : Bool) (s : D.State)
    (a b : D.Crossing) : ℤ :=
  if D.dartCircle s (a, 0) = D.dartCircle s (a, 2) then
    if D.dartCircle s (b, 0) = D.dartCircle s (b, 2) ∧
        D.dartCircle (update s a true) (b, 0) ≠ D.dartCircle (update s a true) (b, 2) then
      (if ty then -1 else 1) *
        if D.dartCircle (update s b true) (a, k a) = D.dartCircle (update s b true) (b, k b) then 1
        else -1
    else -1
  else if D.dartCircle s (b, 0) = D.dartCircle s (b, 2) then -1
  else if D.dartCircle (update s a true) (b, 0) = D.dartCircle (update s a true) (b, 2) then
    if D.dartCircle s (a, k a) = D.dartCircle s (b, k b) then -1 else 1
  else 1

/-- The signs `ε` have the prescribed product around every square. -/
def IsPointSign (D : PD) (k : D.Crossing → ZMod 4) (ty : Bool)
    (ε : D.State → D.Crossing → ℤˣ) : Prop :=
  ∀ s a b, a ≠ b → s a = false → s b = false →
    ((ε s a * ε (update s a true) b * (ε s b * ε (update s b true) a) : ℤˣ) : ℤ) =
      pointSquare D k ty s a b

/-- **The squares of a cube of circles**, for any arrows: both crossings keep their kind, or two
parallel arcs merge and then split, or a ladybug configuration. -/
theorem pointSquare_cases {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (ha : s a = false)
    (hb : s b = false) :
    ((D.dartCircle s (a, 0) = D.dartCircle s (a, 2) ↔
          D.dartCircle (update s b true) (a, 0) = D.dartCircle (update s b true) (a, 2)) ∧
        (D.dartCircle s (b, 0) = D.dartCircle s (b, 2) ↔
          D.dartCircle (update s a true) (b, 0) = D.dartCircle (update s a true) (b, 2)) ∧
        ∀ k ty, pointSquare D k ty s a b = if D.dartCircle s (a, 0) = D.dartCircle s (a, 2) ∨
          D.dartCircle s (b, 0) = D.dartCircle s (b, 2) then -1 else 1) ∨
      (D.dartCircle s (a, 0) ≠ D.dartCircle s (a, 2) ∧
        D.dartCircle (update s b true) (a, 0) = D.dartCircle (update s b true) (a, 2) ∧
        D.dartCircle s (b, 0) ≠ D.dartCircle s (b, 2) ∧
        D.dartCircle (update s a true) (b, 0) = D.dartCircle (update s a true) (b, 2) ∧
        ∀ k : D.Crossing → ZMod 4,
          ((D.dartCircle s (a, k a) = D.dartCircle s (b, k b) ∧
              D.dartCircle s (a, k a + 2) = D.dartCircle s (b, k b + 2)) ∨
            (D.dartCircle s (a, k a) = D.dartCircle s (b, k b + 2) ∧
              D.dartCircle s (a, k a + 2) = D.dartCircle s (b, k b))) ∧
          ∀ ty, pointSquare D k ty s a b =
            if D.dartCircle s (a, k a) = D.dartCircle s (b, k b) then -1 else 1) ∨
      (D.dartCircle s (a, 0) = D.dartCircle s (a, 2) ∧
        D.dartCircle (update s b true) (a, 0) ≠ D.dartCircle (update s b true) (a, 2) ∧
        D.dartCircle s (b, 0) = D.dartCircle s (b, 2) ∧
        D.dartCircle (update s a true) (b, 0) ≠ D.dartCircle (update s a true) (b, 2) ∧
        (∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j)) ∧
        ∀ k ty, pointSquare D k ty s a b = (if ty then -1 else 1) *
          if D.dartCircle (update s b true) (a, k a) = D.dartCircle (update s b true) (b, k b)
            then 1 else -1) := by
  have h := D.isPlanar
  have ha' : update s b true a = false := by rw [update_of_ne hab, ha]
  have hb' : update s a true b = false := by rw [update_of_ne hab.symm, hb]
  have types := fun i j => face_types (f11 := D.circleOf (update (update s a true) b true))
    (h.mergeOrSplit_dart s a ha i) (h.mergeOrSplit_dart s b hb j)
    (by rw [update_comm hab]; exact h.mergeOrSplit_dart (update s b true) a ha' i)
    (h.mergeOrSplit_dart (update s a true) b hb' j)
  have opp : ∀ t c (i : ZMod 4), D.circleOf t (D.edgeOf (c, i)) =
      D.circleOf t (D.edgeOf (c, i + 2)) ↔ D.dartCircle t (c, 0) = D.dartCircle t (c, 2) :=
    fun t c i => D.dartCircle_opp_iff_zero t c i
  rcases types 0 0 with ⟨t1, t2⟩ | ⟨n1, e1', n2, e2', -⟩ | ⟨e1, n1', e2, n2', hp⟩
  · simp only [zero_add, PD.circleOf_edgeOf] at t1 t2
    refine Or.inl ⟨t1, t2, fun k ty => ?_⟩
    by_cases A : D.dartCircle s (a, 0) = D.dartCircle s (a, 2) <;>
      by_cases B : D.dartCircle s (b, 0) = D.dartCircle s (b, 2) <;>
      simp_all [pointSquare]
  · simp only [zero_add, PD.circleOf_edgeOf] at n1 e1' n2 e2'
    refine Or.inr (Or.inl ⟨n1, e1', n2, e2', fun k => ⟨?_, fun ty => ?_⟩⟩)
    · rcases types (k a) (k b) with ⟨t1, -⟩ | ⟨-, -, -, -, hcl⟩ | ⟨e, -⟩
      · exact absurd ((opp _ _ _).1 (t1.2 ((opp _ _ _).2 e1'))) n1
      · exact hcl
      · exact absurd ((opp _ _ _).1 e) n1
    · rw [pointSquare, if_neg (show ¬ D.dartCircle s (a, 0) = _ from n1),
        if_neg (show ¬ D.dartCircle s (b, 0) = _ from n2), if_pos e2']
  · simp only [zero_add, PD.circleOf_edgeOf] at e1 n1' e2 n2' hp
    refine Or.inr (Or.inr ⟨e1, n1', e2, n2', fun i j => ?_, fun k ty => ?_⟩)
    · have z : ∀ c, D.dartCircle s (c, 0) = D.dartCircle s (c, 2) → ∀ i,
          D.dartCircle s (c, i) = D.dartCircle s (c, 0) := fun c e i =>
        (LadybugFace.dartCircle_eq_or s c i).elim id fun e' => e'.trans e.symm
      exact (z a e1 i).trans (Eq.trans hp (z b e2 j).symm)
    · rw [pointSquare, if_pos (show D.dartCircle s (a, 0) = _ from e1), if_pos ⟨e2, n2'⟩]

/-- **The prescribed products make the squares anticommute.** -/
theorem IsPointSign.isOddSign (R : Type*) [CommRing R] {k : D.Crossing → ZMod 4} {ty : Bool}
    {ε : D.State → D.Crossing → ℤˣ} (h : IsPointSign D k ty ε) :
    IsOddSign R D.circleOf (tailMark D k) (headMark D k) ε := by
  intro s a b hab ha hb ω hω
  have hu : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by rw [← Units.val_mul, Int.units_mul_self]; rfl
  have hprod := h s a b hab ha hb
  simp only [Units.val_mul] at hprod
  have hP := isPointCube_marks D k
  have ha' : update s b true a = false := by rw [update_of_ne hab, ha]
  have hb' : update s a true b = false := by rw [update_of_ne hab.symm, hb]
  have opp : ∀ t c, D.circleOf t (tailMark D k c) = D.circleOf t (headMark D k c) ↔
      D.dartCircle t (c, 0) = D.dartCircle t (c, 2) :=
    fun t c => D.dartCircle_opp_iff_zero t c (k c)
  have key := face_anticommute_pointSpace (R := R)
    (f11 := D.circleOf (update (update s a true) b true)) hω (hP s a ha) (hP s b hb)
    (by rw [update_comm hab]; exact hP (update s b true) a ha')
    (hP (update s a true) b hb') (εa := ε s a) (εb' := ε (update s a true) b)
    (εb := ε s b) (εa' := ε (update s b true) a) (hu _) (hu _) ?_ ?_ ?_ ?_ ?_
  · have e : ∀ t c (x : ExteriorAlgebra R (D.Edge → R)),
        pointEdge R D.circleOf (tailMark D k) (headMark D k) t c x =
          edgeFactor (fun y => ExteriorAlgebra.ι R (Pi.single y 1 : D.Edge → R)) (D.circleOf t)
            (tailMark D k c) (headMark D k c) * x := by
      intro t c x
      by_cases hc : D.circleOf t (tailMark D k c) = D.circleOf t (headMark D k c)
      · rw [pointEdge_of_eq hc, edgeFactor_of_eq _ hc, one_mul]
      · rw [pointEdge_of_ne hc, edgeFactor_ι _ hc]
    simp only [e, Units.val_mul]
    rw [mul_comm (ε s a : ℤ), mul_comm (ε s b : ℤ)]
    exact key
  all_goals
    rw [hprod]
    rcases pointSquare_cases hab ha hb with ⟨t1, t2, hv⟩ | ⟨n1, e1', n2, e2', hv⟩ |
      ⟨e1, n1', e2, n2', -, hv⟩
  all_goals simp only [ne_eq, opp]
  all_goals first
    | (rw [hv k ty]; simp +contextual [← t1, ← t2])
    | (rw [(hv k).2 ty]; simp +contextual [tailMark, PD.circleOf_edgeOf, n1, n2, e1'])
    | simp_all

/-- The arrows reversed at the crossings of `S`. -/
def flipArrows (k : D.Crossing → ZMod 4) (S : D.Crossing → Bool) (c : D.Crossing) : ZMod 4 :=
  k c + if S c then 2 else 0

/-- The sign by which an edge changes when arrows are reversed at `S`: `-1` at a merge in `S`. -/
def flipSign (D : PD) (S : D.Crossing → Bool) (s : D.State) (c : D.Crossing) : ℤˣ :=
  if S c = true ∧ D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) then -1 else 1

/-- After a split of the circle through both crossings of a ladybug, each arc at one of them is
on the circle of exactly one of the two arcs at the other. -/
theorem ladybug_toggle {s : D.State} {a b : D.Crossing} (hb : s b = false)
    (e2 : D.dartCircle s (b, 0) = D.dartCircle s (b, 2))
    (hall : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j)) (i j : ZMod 4) :
    D.dartCircle (update s b true) (a, i) = D.dartCircle (update s b true) (b, j + 2) ↔
      ¬ D.dartCircle (update s b true) (a, i) = D.dartCircle (update s b true) (b, j) := by
  have r := (D.isPlanar.mergeOrSplit_dart s b hb j).split ((D.dartCircle_opp_iff_zero s b j).2 e2)
  constructor
  · exact fun h h' => r.1 (h'.symm.trans h)
  · intro h
    rcases (r.2.2 (D.edgeOf (a, i)) (D.edgeOf (b, j))).1 (hall i j) with h' | ⟨h', -⟩
    · exact absurd h' h
    · exact h'.resolve_left h

/-- Reversing parallel arrows keeps their tails on one circle exactly if both or none are
reversed. -/
theorem parallel_tails {s : D.State} {a b : D.Crossing} {k : D.Crossing → ZMod 4}
    (n1 : D.dartCircle s (a, 0) ≠ D.dartCircle s (a, 2))
    (hcl : (D.dartCircle s (a, k a) = D.dartCircle s (b, k b) ∧
        D.dartCircle s (a, k a + 2) = D.dartCircle s (b, k b + 2)) ∨
      (D.dartCircle s (a, k a) = D.dartCircle s (b, k b + 2) ∧
        D.dartCircle s (a, k a + 2) = D.dartCircle s (b, k b))) (S : D.Crossing → Bool) :
    D.dartCircle s (a, flipArrows k S a) = D.dartCircle s (b, flipArrows k S b) ↔
      (D.dartCircle s (a, k a) = D.dartCircle s (b, k b) ↔ S a = S b) := by
  have na : D.dartCircle s (a, k a) ≠ D.dartCircle s (a, k a + 2) :=
    fun e => n1 ((D.dartCircle_opp_iff_zero s a (k a)).1 e)
  rcases hcl with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [x, y] at na <;> cases SA : S a <;> cases SB : S b <;>
    simp [flipArrows, SA, SB, x, y, na, Ne.symm na]

/-- Reversing the arrows of a ladybug keeps the comparison of the tails exactly if both or none
are reversed. -/
theorem ladybug_tails {s : D.State} {a b : D.Crossing} {k : D.Crossing → ZMod 4}
    (hb : s b = false)
    (n1' : D.dartCircle (update s b true) (a, 0) ≠ D.dartCircle (update s b true) (a, 2))
    (e2 : D.dartCircle s (b, 0) = D.dartCircle s (b, 2))
    (hall : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j))
    (S : D.Crossing → Bool) :
    D.dartCircle (update s b true) (a, flipArrows k S a) =
        D.dartCircle (update s b true) (b, flipArrows k S b) ↔
      (D.dartCircle (update s b true) (a, k a) = D.dartCircle (update s b true) (b, k b) ↔
        S a = S b) := by
  have t := ladybug_toggle (a := a) hb e2 hall
  have ta : D.dartCircle (update s b true) (a, k a + 2) =
        D.dartCircle (update s b true) (b, k b) ↔
      ¬ D.dartCircle (update s b true) (a, k a) = D.dartCircle (update s b true) (b, k b) := by
    have na : D.dartCircle (update s b true) (a, k a) ≠
        D.dartCircle (update s b true) (a, k a + 2) :=
      fun e => n1' ((D.dartCircle_opp_iff_zero _ a (k a)).1 e)
    exact ⟨fun e e' => na (e'.trans e.symm), fun e => by
      by_contra e'
      exact na (((t (k a) (k b)).2 e).trans ((t (k a + 2) (k b)).2 e').symm)⟩
  cases SA : S a <;> cases SB : S b <;> simp [flipArrows, SA, SB, t, ta]

/-- **Reversing arrows**: with the signs of the merges at the reversed arrows changed, the
products are the prescribed ones. -/
theorem IsPointSign.flip {k : D.Crossing → ZMod 4} {ty : Bool} {ε : D.State → D.Crossing → ℤˣ}
    (h : IsPointSign D k ty ε) (S : D.Crossing → Bool) :
    IsPointSign D (flipArrows k S) ty fun s c => ε s c * flipSign D S s c := by
  intro s a b hab ha hb
  have hprod := h s a b hab ha hb
  show ((_ : ℤˣ) : ℤ) = _
  rw [show ε s a * flipSign D S s a * (ε (update s a true) b * flipSign D S (update s a true) b) *
      (ε s b * flipSign D S s b * (ε (update s b true) a * flipSign D S (update s b true) a)) =
    ε s a * ε (update s a true) b * (ε s b * ε (update s b true) a) *
      (flipSign D S s a * flipSign D S (update s b true) a *
        (flipSign D S s b * flipSign D S (update s a true) b)) by ac_rfl, Units.val_mul, hprod]
  rcases pointSquare_cases hab ha hb with ⟨t1, t2, hv⟩ | ⟨n1, e1', n2, e2', hv⟩ |
    ⟨e1, n1', e2, n2', hall, hv⟩
  · rw [hv k ty, hv (flipArrows k S) ty]
    simp only [flipSign, ne_eq, ← t1, ← t2, Int.units_mul_self, mul_one, Units.val_one]
  · rw [(hv k).2 ty, (hv (flipArrows k S)).2 ty]
    by_cases hT : D.dartCircle s (a, k a) = D.dartCircle s (b, k b) <;>
      cases SA : S a <;> cases SB : S b <;>
      simp [flipSign, parallel_tails n1 (hv k).1, SA, SB, n1, e1', n2, e2', hT]
  · rw [hv k ty, hv (flipArrows k S) ty]
    by_cases hT : D.dartCircle (update s b true) (a, k a) = D.dartCircle (update s b true) (b, k b)
      <;> cases SA : S a <;> cases SB : S b <;>
      simp [flipSign, ladybug_tails hb n1' e2 hall, SA, SB, e1, n1', e2, n2', hT]

/-- Two parallel arcs that merge and then split lie on one side of the colouring. -/
theorem checkerState_eq_of_parallel {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {s : D.State} {a b : D.Crossing} (hab : a ≠ b)
    (ha : s a = false) (hb : s b = false)
    (n1 : D.dartCircle s (a, 0) ≠ D.dartCircle s (a, 2))
    (e1' : D.dartCircle (update s b true) (a, 0) = D.dartCircle (update s b true) (a, 2))
    (n2 : D.dartCircle s (b, 0) ≠ D.dartCircle s (b, 2))
    (e2' : D.dartCircle (update s a true) (b, 0) = D.dartCircle (update s a true) (b, 2)) :
    D.checkerState χ a = D.checkerState χ b := by
  have ha' : update s b true a = false := by rw [update_of_ne hab, ha]
  have hb' : update s a true b = false := by rw [update_of_ne hab.symm, hb]
  have h02 : (0 : ZMod 4) + 2 = 2 := zero_add 2
  cases σa : D.checkerState χ a <;> cases σb : D.checkerState χ b <;> try rfl
  · exfalso
    have A := (split_iff_region h1 h2 (k := fun _ => 0) σa ha').1 (by rwa [h02])
    refine n1 ?_
    rw [← h02]
    refine (split_iff_region h1 h2 (k := fun _ => 0) σa ha).2 ?_
    rw [region_update_remove (k := fun _ => 0) σb hb]
    exact Setoid.le_def.1 le_sup_left A
  · exfalso
    have A := (split_iff_region h1 h2 (k := fun _ => 0) σb hb').1 (by rwa [h02])
    refine n2 ?_
    rw [← h02]
    refine (split_iff_region h1 h2 (k := fun _ => 0) σb hb).2 ?_
    rw [region_update_remove (k := fun _ => 0) σa ha]
    exact Setoid.le_def.1 le_sup_left A

/-- **The two conventions** differ by reversing the arrows on one side of a checkerboard
colouring. -/
theorem pointSquare_not {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (k : D.Crossing → ZMod 4) (ty : Bool) {s : D.State}
    {a b : D.Crossing} (hab : a ≠ b) (ha : s a = false) (hb : s b = false) :
    pointSquare D k (!ty) s a b =
      pointSquare D (flipArrows k (D.checkerState χ)) ty s a b := by
  rcases pointSquare_cases hab ha hb with ⟨-, -, hv⟩ | ⟨n1, e1', n2, e2', hv⟩ |
    ⟨e1, n1', e2, n2', hall, hv⟩
  · rw [hv k (!ty), hv (flipArrows k (D.checkerState χ)) ty]
  · rw [(hv k).2, (hv (flipArrows k (D.checkerState χ))).2 ty]
    simp [parallel_tails n1 (hv k).1,
      checkerState_eq_of_parallel h1 h2 hab ha hb n1 e1' n2 e2']
  · rw [hv k (!ty), hv (flipArrows k (D.checkerState χ)) ty]
    have hS : D.checkerState χ a ≠ D.checkerState χ b :=
      LadybugFace.checkerboard_ne D.isPlanar h1 h2 hab ha hb hall n2'
    by_cases hT : D.dartCircle (update s b true) (a, k a) = D.dartCircle (update s b true) (b, k b)
      <;> cases ty <;> simp [ladybug_tails hb n1' e2 hall, hS, hT]

/-- The arrows of under darts differ by reversals. -/
theorem exists_flipArrows {k k' : D.Crossing → ZMod 4} (hk : ∀ c, D.isOver (c, k c) = false)
    (hk' : ∀ c, D.isOver (c, k' c) = false) : ∃ S, flipArrows k S = k' := by
  refine ⟨fun c => decide (k' c ≠ k c), funext fun c => ?_⟩
  unfold flipArrows
  by_cases e : k' c = k c
  · simp [e]
  · have key : ∀ x y : ZMod 4, y = x ∨ y = x + 2 ∨ y = x + 1 ∨ y = x + 3 := by decide
    have r1 : D.isOver (c, k c + 1) = !D.isOver (c, k c) := D.isOver_rot c _
    have r3 : D.isOver (c, k c + 3) = !D.isOver (c, k c + 2) := by
      rw [show k c + 3 = k c + 2 + 1 by ring]
      exact D.isOver_rot c _
    rcases key (k c) (k' c) with x | x | x | x
    · exact absurd x e
    · simp +decide [x]
    · have := hk' c
      rw [x, r1, hk c] at this
      exact absurd this (by decide)
    · have := hk' c
      rw [x, r3, show D.isOver (c, k c + 2) = D.isOver (c, k c) from
        LadybugFace.isOver_add_two D c _, hk c] at this
      exact absurd this (by decide)

end KhovanovOdd
