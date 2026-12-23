/-
Framed tangles inside coordinate balls of a thickened surface.
-/
import Canon.Skein.SLn.Relations
import Canon.Tangle.Category
import Canon.Lemmas.Tangle.IsotopyExtension

/-!
# Framed tangles inside coordinate balls

A framed tangle is drawn in the coordinate space of the pictures of the skein relations, its
height along the first coordinate and its framing at the end points upwards.  A web has the tangle
plugged into a coordinate ball if it is its picture in the box of the tangle.

## Main definitions

* `FurtherTheorems.SLnInjective.boxCoord`: the change of coordinates.
* `FurtherTheorems.SLnInjective.tanglePicture`: the oriented framed points of a framed tangle.
* `FurtherTheorems.SLnInjective.IsPlugged`: a web with a tangle plugged in.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The point `(x, y, z)` of the space of a tangle as the point `(z, -x, -y)` of the coordinate
space of the pictures of webs. -/
def boxCoord : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.2.2, -p.1, -p.2.1]
      invFun := fun q => (-q 1, -q 2, q 0)
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by
        ext i
        fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun q => by
        ext i
        fin_cases i <;> simp }

theorem boxCoord_apply (p : ℝ × ℝ × ℝ) : boxCoord p = !₂[p.2.2, -p.1, -p.2.1] := rfl

/-- The closed box of a tangle of width `w` and height `h` in the coordinate space. -/
def tangleBox (w h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  boxCoord '' TangleB.closedBox w h

/-- The oriented framed points of a framed tangle in the coordinate space. -/
def tanglePicture {a c : ℕ} (T : FramedTangleB a c) :
    Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  {x | ∃ p v f : ℝ × ℝ × ℝ, (p, v) ∈ T.orientedCarrier ∧ (p, f) ∈ T.framing ∧ ∃ b r : ℝ, 0 < b ∧
    x = ⟨boxCoord p, boxCoord v, b • boxCoord f + r • boxCoord v⟩}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

/-- The web `W` is, in the image under `φ` of the box of the framed tangle `T`, the image of the
picture of `T`. -/
def IsPlugged (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) {a c : ℕ} (T : FramedTangleB a c)
    (W : FramedWeb I S n) : Prop :=
  W.HasPicture φ (tangleBox T.width T.height) (tanglePicture T) ∅ fun _ => ∅

end FurtherTheorems.SLnInjective
