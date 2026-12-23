/-
Classes of boundary arcs and weights of discs in coordinates of the conormal lift.
-/
import Canon.KnotContact.DiscWeight

/-!
# Classes and weights in coordinates

Coordinates of the two ends of every chord stand for endpoint paths to one base point, namely the
straight ones in the plane of the coordinates.  The boundary arcs are run upwards here, from `-∞` to
`+∞`, so that the turns have the signs of the weight.

## Main definitions

* `KnotContact.CappingCoord`: coordinates of the ends of a chord.
* `KnotContact.ConeDisc.HasArcTurns`, `KnotContact.ConeDisc.HasWeight`: the turns of the arcs and
  the weight of a disc for such coordinates.
-/

open scoped ContDiff Topology Manifold

noncomputable section

namespace KnotContact

/-- Coordinates of the two ends of a chord. -/
structure CappingCoord (K : SpaceKnot) (N : ℝ → Space) (c : ReebChord K) where
  /-- Coordinates of the beginning of the chord. -/
  startCoord : ℝ × ℝ
  /-- Coordinates of the end of the chord. -/
  finishCoord : ℝ × ℝ
  /-- They are coordinates of it. -/
  torusPoint_start : torusPoint K N startCoord.1 startCoord.2 = c.start
  /-- They are coordinates of it. -/
  torusPoint_finish : torusPoint K N finishCoord.1 finishCoord.2 = c.finish

/-- The coordinates of the beginning of the chord. -/
def CappingCoord.startAngles {K : SpaceKnot} {N : ℝ → Space} {c : ReebChord K}
    (γ : CappingCoord K N c) : Fin 2 → ℝ :=
  ![γ.startCoord.1, γ.startCoord.2]

/-- The coordinates of the end of the chord. -/
def CappingCoord.finishAngles {K : SpaceKnot} {N : ℝ → Space} {c : ReebChord K}
    (γ : CappingCoord K N c) : Fin 2 → ℝ :=
  ![γ.finishCoord.1, γ.finishCoord.2]

/-- The ways from `first` to `last`, continued from `origin` and on to `terminus`, are `A` turns. -/
def HasTurns {n : ℕ} (origin terminus first last : Fin n → Fin 2 → ℝ) (A : Fin n → Fin 2 → ℤ) :
    Prop :=
  ∀ j l, origin j l + (last j l - first j l) - terminus j l = 2 * Real.pi * A j l

namespace ConeDisc

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

/-- The boundary arcs, run from `-∞` to `+∞` and closed up in coordinates, turn `A j 0` times along
the knot and `A j 1` times about it. -/
def HasArcTurns (D : ConeDisc K J) (_ : IsSeifertNormal K N)
    (path : ∀ c, CappingCoord K N c) (A : Fin (D.arity + 1) → Fin 2 → ℤ) : Prop :=
  ∃ (lift : ℝ → Fin 2 → ℝ) (top bot : Fin 2 → ℝ) (left right : Fin D.arity → Fin 2 → ℝ),
    (∀ s : ℝ, (∀ i, s ≠ D.puncture i) → ContinuousAt lift s ∧
      torusPoint K N (lift s 0) (lift s 1) = ((D.toFun s).1, direction (D.toFun s))) ∧
    Filter.Tendsto lift Filter.atTop (𝓝 top) ∧ Filter.Tendsto lift Filter.atBot (𝓝 bot) ∧
    (∀ i, Filter.Tendsto lift (𝓝[<] D.puncture i) (𝓝 (left i)) ∧
      Filter.Tendsto lift (𝓝[>] D.puncture i) (𝓝 (right i))) ∧
    HasTurns
      (Fin.cons (path D.positive).finishAngles fun i => (path (D.negative i)).startAngles)
      (Fin.snoc (fun i => (path (D.negative i)).finishAngles) (path D.positive).startAngles)
      (Fin.cons bot right) (Fin.snoc left top) A

/-- The exponents of `λ`, `μ` and `U` for coordinates of the ends of the chords and arcs that are run
from `-∞` to `+∞`.  For arcs run from `+∞` to `-∞` they are `-m 0`, `-m 1` and `m 2 + m 0 + m 1`. -/
def HasWeight (D : ConeDisc K J) (hN : IsSeifertNormal K N)
    (path : ∀ c, CappingCoord K N c) {w : Space → Space} (_ : IsDualField K w) (m : Fin 3 → ℤ) :
    Prop :=
  (∃ A, D.HasArcTurns hN path A ∧ ∀ l, m (Fin.castSucc l) = ∑ j, A j l) ∧
  Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) D.interior (rays w) ∧
  Manifold.intersectionNumber
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (-(lineOrientation.prod lineOrientation)))
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
    (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (-(spaceOrientation.prod spaceOrientation)))
    D.interior (rays w) = m 2 + m 0 + m 1

end ConeDisc

end KnotContact
