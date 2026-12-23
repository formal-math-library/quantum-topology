/-
Homology of the odd cube on the arcs of a code, and its passage to a face.
-/
import Canon.Lemmas.Diagram.StrandCount
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Khovanov.Odd.CubeTransport
import Canon.Lemmas.Khovanov.Odd.MoveCancellation
import Canon.Lemmas.Khovanov.Odd.PointSigns

/-!
# The odd cube of a code in the point model

If the cube of circles of a code `Y` is the face of that of a code `D` given on the darts by a
relabelling `f`, `r`, then signs of `D` with the prescribed products restrict to signs of `Y`
with the prescribed products for the arrows pulled back, and the face of the cube of `D` has the
homology of the cube of `Y`.  Two oriented codes are related when the cubes have the same
homology in the degrees shifted by their numbers of positive and negative crossings.

## Main definitions and results

* `KhovanovOdd.pointHomology`: the homology of the cube on the arcs.
* `KhovanovOdd.IsPointSign.restrict`, `KhovanovOdd.nonempty_homologyEquiv_pointHomology_face`.
* `KhovanovOdd.IsPointRelated`, `KhovanovOdd.SamePointHomology`: the two ways of saying that
  oriented codes have the same homology.
-/

namespace KhovanovOdd

open Diagram Function KhovanovB

universe u

variable {D Y : PD} {k : D.Crossing → ZMod 4} {ty : Bool} {ε : D.State → D.Crossing → ℤˣ}

/-- The homology of the cube on the arcs of a code, for arrows and signs with the prescribed
products, at a height and a quantum degree not yet shifted by an orientation. -/
abbrev pointHomology (R : Type u) [CommRing R] (h : IsPointSign D k ty ε) (i j : ℤ) : Type u :=
  (circleCube (isPointCube_marks D k) D.circleOf_surjective (h.isOddSign R) j).Homology i

section Face

variable {f : Y.Crossing → D.Crossing} {r : Y.Crossing → ZMod 4} {ext : Y.State → D.State}
  {φ : Y.Edge → D.Edge}

/-- The arrows of a face, pulled back along a relabelling of the darts. -/
def pullArrows (f : Y.Crossing → D.Crossing) (r : Y.Crossing → ZMod 4)
    (k : D.Crossing → ZMod 4) (c : Y.Crossing) : ZMod 4 :=
  k (f c) - r c

/-- Pulled back arrows at under darts are at under darts. -/
theorem isOver_pullArrows (hover : ∀ x i, D.isOver (f x, i + r x) = Y.isOver (x, i))
    (hk : ∀ c, D.isOver (c, k c) = false) (c : Y.Crossing) :
    Y.isOver (c, pullArrows f r k c) = false := by
  rw [← hover, pullArrows, sub_add_cancel]
  exact hk _

/-- **Signs with the prescribed products restrict to a face.** -/
theorem IsPointSign.restrict (h : IsPointSign D k ty ε)
    (hF : CubeFace.IsFace Y.circleOf (fun c => Y.edgeOf (c, 0)) (fun c => Y.edgeOf (c, 2))
      D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) f ext φ ∅)
    (hdart : ∀ (t : Y.State) (x : Y.Dart),
      D.circleOf (ext t) (φ (Y.edgeOf x)) = D.dartCircle (ext t) (PD.relabelDart f r x)) :
    IsPointSign Y (pullArrows f r k) ty fun w c => ε (ext w) (f c) := by
  intro w a b hab ha hb
  have key := h (ext w) (f a) (f b) (hF.inj.ne hab) ((hF.ext_apply w a).trans ha)
    ((hF.ext_apply w b).trans hb)
  simp only [← hF.ext_update] at key
  refine key.trans ?_
  have eq_iff : ∀ (t : Y.State) (c c' : Y.Crossing) (i i' : ZMod 4),
      D.dartCircle (ext t) (f c, i + r c) = D.dartCircle (ext t) (f c', i' + r c') ↔
        Y.dartCircle t (c, i) = Y.dartCircle t (c', i') := by
    intro t c c' i i'
    have e := hF.iff t (Y.edgeOf (c, i)) (Y.edgeOf (c', i'))
    rw [hdart, hdart] at e
    exact e
  have split : ∀ (t : Y.State) (c : Y.Crossing),
      D.dartCircle (ext t) (f c, 0) = D.dartCircle (ext t) (f c, 2) ↔
        Y.dartCircle t (c, 0) = Y.dartCircle t (c, 2) := by
    intro t c
    rw [← D.dartCircle_opp_iff_zero (ext t) (f c) (r c), ← eq_iff t c c 0 2, zero_add,
      add_comm (2 : ZMod 4)]
  have tails : ∀ (t : Y.State),
      D.dartCircle (ext t) (f a, k (f a)) = D.dartCircle (ext t) (f b, k (f b)) ↔
        Y.dartCircle t (a, pullArrows f r k a) = Y.dartCircle t (b, pullArrows f r k b) := by
    intro t
    rw [← eq_iff, pullArrows, pullArrows, sub_add_cancel, sub_add_cancel]
  simp only [pointSquare, ne_eq]
  have sa := split (update w a true) b
  have tb := tails (update w b true)
  rw [hF.ext_update] at sa tb
  simp only [split w, tails w, sa, tb]

/-- **The face of a cube on arcs is the cube of the code of the face.** -/
theorem nonempty_homologyEquiv_pointHomology_face (R : Type u) [CommRing R]
    (h : IsPointSign D k ty ε)
    (hF : CubeFace.IsFace Y.circleOf (fun c => Y.edgeOf (c, 0)) (fun c => Y.edgeOf (c, 2))
      D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) f ext φ ∅)
    (hdart : ∀ (t : Y.State) (x : Y.Dart),
      D.circleOf (ext t) (φ (Y.edgeOf x)) = D.dartCircle (ext t) (PD.relabelDart f r x))
    (hP : IsPointCube (Circ := fun w => D.Circle (ext w)) (fun w => D.circleOf (ext w))
      (tailMark D k ∘ f) (headMark D k ∘ f))
    (hε : IsOddSign R (Circ := fun w => D.Circle (ext w)) (fun w => D.circleOf (ext w))
      (tailMark D k ∘ f) (headMark D k ∘ f) fun w c => ε (ext w) (f c)) (i j : ℤ) :
    Nonempty ((circleCube hP (fun w => D.circleOf_surjective (ext w)) hε j).Homology i ≃ₗ[R]
      pointHomology R (h.restrict hF hdart) i j) := by
  refine nonempty_homologyEquiv_of_cover φ hF.iff
    (fun s x => hF.cover s x (Set.notMem_empty x)) (fun s c => ?_) (fun s c => ?_) hP _ hε _ _ _ i j
  · refine Eq.trans ?_ (hdart s (c, pullArrows f r k c)).symm
    show D.dartCircle (ext s) (f c, k (f c)) =
      D.dartCircle (ext s) (f c, pullArrows f r k c + r c)
    rw [pullArrows, sub_add_cancel]
  · refine Eq.trans ?_ (hdart s (c, pullArrows f r k c + 2)).symm
    show D.dartCircle (ext s) (f c, k (f c) + 2) =
      D.dartCircle (ext s) (f c, pullArrows f r k c + 2 + r c)
    rw [pullArrows, show k (f c) - r c + 2 + r c = k (f c) + 2 by ring]

end Face

/-- The height of a cube that lies in homological degree `i` of an oriented code. -/
def rawHeight (X : Σ D : PD, D.Orientation) (i : ℤ) : ℤ :=
  i + (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card

/-- The quantum degree of a cube that lies in quantum degree `j` of an oriented code. -/
def rawDegree (X : Σ D : PD, D.Orientation) (j : ℤ) : ℤ :=
  j - (Finset.univ.filter fun c => X.1.sign X.2 c = 1).card +
    2 * (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card

/-- Some arrows at under darts and some signs with the prescribed products give two oriented
codes the same homology in every bidegree. -/
def IsPointRelated (R : Type u) [CommRing R] (X Y : Σ D : PD, D.Orientation) : Prop :=
  ∃ (kX : X.1.Crossing → ZMod 4) (tX : Bool) (εX : X.1.State → X.1.Crossing → ℤˣ)
    (hX : IsPointSign X.1 kX tX εX) (kY : Y.1.Crossing → ZMod 4) (tY : Bool)
    (εY : Y.1.State → Y.1.Crossing → ℤˣ) (hY : IsPointSign Y.1 kY tY εY),
    (∀ c, X.1.isOver (c, kX c) = false) ∧ (∀ c, Y.1.isOver (c, kY c) = false) ∧
      ∀ i j : ℤ, Nonempty (pointHomology R hX (rawHeight X i) (rawDegree X j) ≃ₗ[R]
        pointHomology R hY (rawHeight Y i) (rawDegree Y j))

/-- All arrows at under darts and all signs with the prescribed products give two oriented codes
the same homology in every bidegree. -/
def SamePointHomology (R : Type u) [CommRing R] (X Y : Σ D : PD, D.Orientation) : Prop :=
  ∀ (kX : X.1.Crossing → ZMod 4) (tX : Bool) (εX : X.1.State → X.1.Crossing → ℤˣ)
    (hX : IsPointSign X.1 kX tX εX) (kY : Y.1.Crossing → ZMod 4) (tY : Bool)
    (εY : Y.1.State → Y.1.Crossing → ℤˣ) (hY : IsPointSign Y.1 kY tY εY),
    (∀ c, X.1.isOver (c, kX c) = false) → (∀ c, Y.1.isOver (c, kY c) = false) →
      ∀ i j : ℤ, Nonempty (pointHomology R hX (rawHeight X i) (rawDegree X j) ≃ₗ[R]
        pointHomology R hY (rawHeight Y i) (rawDegree Y j))

/-- Being related is symmetric. -/
theorem IsPointRelated.symm {R : Type u} [CommRing R] {X Y : Σ D : PD, D.Orientation}
    (h : IsPointRelated R X Y) : IsPointRelated R Y X := by
  obtain ⟨kX, tX, εX, hX, kY, tY, εY, hY, uX, uY, e⟩ := h
  exact ⟨kY, tY, εY, hY, kX, tX, εX, hX, uY, uX, fun i j => (e i j).map LinearEquiv.symm⟩

end KhovanovOdd
