/-
A cube of circles with Khovanov's incidence matrix, as one object.
-/
import Canon.Lemmas.Homology.MatchingHomotopy
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Khovanov.CubeDegree

/-!
# Cubes of circles

The cubes of circles of the closures of one tangle diagram are compared member by member, so it
is convenient to carry the points, the circles of each state and the marked points at the
crossings together.

## Main definitions and results

* `KhovanovB.CircleCube`: a cube of circles in which every edge merges or splits and whose
  incidence matrix squares to zero;
* `KhovanovB.CircleCube.mat_supported`: the matrix keeps the degree and raises the height by one.
-/

namespace KhovanovB

open Function CubeCommutes ReidemeisterII Homology

/-- A cube of circles on `n` crossings: for every state the circles through the points `Pt`, and
two marked points at every crossing, such that each edge merges two circles or splits one and
Khovanov's incidence matrix squares to zero. -/
structure CircleCube (n : ℕ) where
  /-- The points that lie on circles. -/
  Pt : Type
  /-- The circles of a state. -/
  Circle : (Fin n → Bool) → Type
  [fintypePt : Fintype Pt]
  [fintypeCircle : ∀ s, Fintype (Circle s)]
  [decidableEqCircle : ∀ s, DecidableEq (Circle s)]
  /-- The circle through a point. -/
  circ : ∀ s, Pt → Circle s
  /-- The first marked point at a crossing. -/
  p : Fin n → Pt
  /-- The second marked point at a crossing. -/
  q : Fin n → Pt
  surj : ∀ s, Surjective (circ s)
  ms : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c)
  sq : (Matrix.of fun x y : ReidemeisterII.Gen Circle =>
      cubeIncidence circ p q mulCoeff comulCoeff x y) *
    (Matrix.of fun x y : ReidemeisterII.Gen Circle =>
      cubeIncidence circ p q mulCoeff comulCoeff x y) = 0

namespace CircleCube

variable {n : ℕ} (C : CircleCube n)

/-- The points of a cube of circles form a finite type. -/
instance : Fintype C.Pt := C.fintypePt

/-- The circles of a state form a finite type. -/
instance (s : Fin n → Bool) : Fintype (C.Circle s) := C.fintypeCircle s

/-- Equality of circles is decidable. -/
instance (s : Fin n → Bool) : DecidableEq (C.Circle s) := C.decidableEqCircle s

/-- The generators: a state with a labelling of its circles. -/
abbrev Gen : Type := ReidemeisterII.Gen C.Circle

/-- The incidence matrix. -/
def mat : Matrix C.Gen C.Gen ℤ :=
  Matrix.of fun x y => cubeIncidence C.circ C.p C.q mulCoeff comulCoeff x y

/-- The entries of the matrix form an incidence function with the standard signs. -/
theorem isCubeIncidence :
    IsCubeIncidence C.circ C.p C.q mulCoeff comulCoeff edgeSign fun x y => C.mat x y :=
  CubeFace.isCubeIncidence_cubeIncidence C.circ C.p C.q mulCoeff comulCoeff

/-- The matrix keeps the degree and raises the height by one. -/
theorem mat_supported : Supported C.mat fun x y =>
    CubeDegree.qDegree x = CubeDegree.qDegree y ∧
      CubeDegree.height y = CubeDegree.height x + 1 := fun x y h => by
  obtain ⟨h1, h2⟩ := CubeDegree.qDegree_of_cubeIncidence_mulCoeff_ne_zero C.circ C.p C.q C.surj
    (fun s s' c hc hs' => hs' ▸ C.ms s c hc) h
  exact ⟨h2.symm, h1⟩

end CircleCube

end KhovanovB
