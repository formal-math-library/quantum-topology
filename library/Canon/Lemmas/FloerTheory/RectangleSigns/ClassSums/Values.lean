/-
The values of isolated rectangles from their signs in the four frames.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Absorption
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass

/-!
# Values of rectangles for the class sums

An isolated rectangle has a sign in the frame itself above the height a fifth and in the turned
frame below it.  At two given middle corners these signs are its value.  At another second or third
corner it is read in the frame whose vertices at the ends see that corner, so the signs of those
frames, times the signs of the turns at the class and a unit of the two pairs, are its value.

## Main definitions

* `FloerTheory.RectangleSigns.topValue`: the values at the two corners.
* `FloerTheory.RectangleSigns.secondValue`, `FloerTheory.RectangleSigns.thirdValue`: the values beside
  discs at the middle corners.
* `FloerTheory.RectangleSigns.cornerValue`: the values of the class sums.
-/

open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Degeneration (Gen)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ENNReal) ≤ 4)] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {d : ℕ} (a b c e : Fin d → Circle → S)
  (Jr : RectangleFields S d)
  (o₀ o₁ o₂ o₃ : Gen a b → Gen b c → Gen c e → Gen a e → RectangleSignFunction S d)

/-- The sign above the height a fifth, and the sign of the turn times `η` below it. -/
def topValue (η : Gen a b → Gen b c → Gen c e → Gen a e → ℤ) (x : Gen a b) (y : Gen b c)
    (z : Gen c e) (v : Gen a e) (t : Weighted.Rectangle a b c e Jr x y z v) : ℤ :=
  if 1 / 5 < t.2.1.1 then rigidRectangleSign a b c e Jr (o₀ x y z v) t.2.1
  else η x y z v * rigidRectangleSign b c e a (turnedFamily Jr) (o₁ x y z v) (turnPair t.2.1)

variable (ε₁ ε₂ ε₃ : Gen a b → Gen a e → ℤ)

/-- Beside a disc at the second corner: the sign in the second turn above the height a fifth and in
the first below it, with the signs of the turns and the units `c` and `c'`. -/
def secondValue (k k' : Gen a b → Gen b c → Gen a e → ℤ) (x : Gen a b) (y : Gen b c)
    (z : Gen c e) (v : Gen a e) (t : Weighted.Rectangle a b c e Jr x y z v) : ℤ :=
  if 1 / 5 < t.2.1.1 then ε₂ x v * ε₁ x v * (k x y v * rigidRectangleSign c e a b
    (turnedFamily (turnedFamily Jr)) (o₂ x y z v) (turnPair (turnPair t.2.1)))
  else ε₁ x v * (k' x y v * rigidRectangleSign b c e a (turnedFamily Jr) (o₁ x y z v)
    (turnPair t.2.1))

/-- Beside a disc at the third corner: the sign in the second turn above the height a fifth and in
the third below it, with the signs of the turns and the units `c` and `c'`. -/
def thirdValue (k k' : Gen a b → Gen c e → Gen a e → ℤ) (x : Gen a b) (y : Gen b c)
    (z : Gen c e) (v : Gen a e) (t : Weighted.Rectangle a b c e Jr x y z v) : ℤ :=
  if 1 / 5 < t.2.1.1 then ε₂ x v * ε₁ x v * (k x z v * rigidRectangleSign c e a b
    (turnedFamily (turnedFamily Jr)) (o₂ x y z v) (turnPair (turnPair t.2.1)))
  else ε₃ x v * ε₂ x v * ε₁ x v * (k' x z v * rigidRectangleSign e a b c
    (turnedFamily (turnedFamily (turnedFamily Jr))) (o₃ x y z v)
    (turnPair (turnPair (turnPair t.2.1))))

/-- The values of the class sums at the middle corners `θ` and `θ'`. -/
def cornerValue (θ : Gen b c) (θ' : Gen c e) (η : Gen a b → Gen b c → Gen c e → Gen a e → ℤ)
    (k₂ k₂' : Gen a b → Gen b c → Gen a e → ℤ) (k₃ k₃' : Gen a b → Gen c e → Gen a e → ℤ) :
    ∀ x y z v, Weighted.Rectangle a b c e Jr x y z v → ℤ :=
  absorbedValue θ θ' (secondValue a b c e Jr o₁ o₂ ε₁ ε₂ k₂ k₂')
    (thirdValue a b c e Jr o₂ o₃ ε₁ ε₂ ε₃ k₃ k₃') (topValue a b c e Jr o₀ o₁ η)

end FloerTheory.RectangleSigns

end
