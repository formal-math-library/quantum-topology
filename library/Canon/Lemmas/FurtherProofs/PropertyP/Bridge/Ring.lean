/-
Cylinders with holes which are changed in a ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn

/-!
# Holes in a ring

Let two sheets of the holes of a cylinder cross along a circle.  Around the circle there is a ring, a
circle times a ball, and in the ring the holes are changed: the sheets may cross at different times,
or they are cut along the circle and joined in one of two ways.

## Main definitions

* `FurtherProofs.PropertyP.ring r`: the ring.
* `FurtherProofs.PropertyP.crossingHole`, `FurtherProofs.PropertyP.smoothHole`,
  `FurtherProofs.PropertyP.foldHole`: functions whose zeros are the holes.
* `FurtherProofs.PropertyP.HoledCylinder.IsRing C κ F`: in the ring `κ` the holes of the cylinder
  are given by `F`.
* `FurtherProofs.PropertyP.HoledCylinder.IsReplaceable n C F K`: the holes of the cylinder can be
  replaced by the zeros of `F`, where nothing is changed off `K`.
* `FurtherProofs.PropertyP.HoledCylinder.IsInvisible n C K`: with these holes all numbers are zero.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The ring: the points `(exp (x + i θ), z)` where `(x, z)` is in the ball of radius `r`. -/
def ring (r : ℝ) : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < r ^ 2}

/-- A function on the ring which is `1` near its core and `0` near its boundary. -/
def ringBump (q : ℂ × ℂ) : ℝ := Real.smoothTransition (2 - Real.log ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2)

/-- Two surfaces which cross at different times. -/
def crossingHole (q : ℂ × ℂ) : ℂ := q.2 ^ 2 + (Real.log ‖q.1‖ - ringBump q * Complex.I) ^ 2

/-- The surfaces are cut at the crossing and joined so that the orientations fit. -/
def smoothHole (q : ℂ × ℂ) : ℂ := q.2 ^ 2 + Real.log ‖q.1‖ ^ 2 + ringBump q / 2

/-- The surfaces are cut at the crossing and joined in the other way. -/
def foldHole (q : ℂ × ℂ) : ℂ :=
  ‖q.2‖ ^ 2 - Real.log ‖q.1‖ ^ 2 - 2 * Real.log ‖q.1‖ * q.2.re * Complex.I + ringBump q / 2

namespace HoledCylinder

/-- **A ring in a cylinder with holes**: the holes in the ring are the zeros of `F`.  The second
label has odd degree along the ring. -/
structure IsRing (C : HoledCylinder) (κ : ℂ × ℂ → ℝ × C) (F : ℂ × ℂ → ℂ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) ∞ κ (ring 3)
  injOn : InjOn κ (ring 3)
  mapsTo : MapsTo κ (ring 3) C.region
  exists_matrix {q : ℂ × ℂ} : q ∈ ring 3 → ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q
      ((![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i) =
        ∑ k, A i k • InstantonFloer.cylinderFrame C.frame k (κ q)
  exists_right : ∃ r : ℂ × ℂ → ℂ, ContinuousOn r (ring 3) ∧
    ∀ q ∈ ring 3, C.right (κ q).2 = r q ^ 2 * q.1
  exists_left : ∃ (r : ℂ × ℂ → ℂ) (m : ℕ), ContinuousOn r (ring 3 ∩ {q | F q ≠ 0}) ∧
    ∀ q ∈ ring 3, F q ≠ 0 → C.left (κ q).2 * C.hole (κ q) = r q ^ 2 * (q.1 ^ m * F q)
  hole_eq_zero {q : ℂ × ℂ} : q ∈ ring 3 → (C.hole (κ q) = 0 ↔ F q = 0)

/-- The holes of `C` and those given by `F` are the same off `K`, and the coverings are, too. -/
structure IsEqualOff (C : HoledCylinder) (F : ℝ × C → ℂ) (K : Set (ℝ × C)) : Prop where
  hole_eq_zero {p : ℝ × C} : p ∈ C.region → p ∉ K → (F p = 0 ↔ C.hole p = 0)
  exists_root : ∃ r : ℝ × C → ℂ, ContinuousOn r (C.part \ K) ∧
    ∀ p ∈ (C.part : Set (ℝ × C)) \ K, F p = r p ^ 2 * C.hole p

/-- The twisted space `X'` is `X` with other holes in the part `K` of the cylinder: it is `X` with
another piece in place of `Z`. -/
structure IsExchange {C : HoledCylinder} {F : ℝ × C → ℂ}
    {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region} (K : Set (ℝ × C))
    {X X' : TwistedSpace} (j : C.piece → X.toPiece) (j' : (C.withHole F hF).piece → X'.toPiece)
    (Z : Set X.toPiece) (ι : X.toPiece → X'.toPiece) : Prop where
  isCompact : IsCompact Z
  subset_image : Z ⊆ j '' (C.base ⁻¹' K)
  isPartOn : Piece.IsPartOn ι Zᶜ
  apply_eq {x : C.piece} {y : (C.withHole F hF).piece} : C.base x = (C.withHole F hF).base y →
    C.base x ∉ K → ∃ g : Fin 2 → ℤˣ, ι (j x) = g • j' y
  notMem_range {x : X.toPiece} : x ∉ range j → ι x ∉ range j'

/-- **Every twisted space with the holes of `C` can be replaced by one with the holes of `F`**, where
nothing is changed off `K`, and the numbers are proportional. -/
def IsReplaceable (n : Counting) (C : HoledCylinder) (F : ℝ × C → ℂ) (K : Set (ℝ × C)) : Prop :=
  ∀ (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region) {v : C → ℍ[ℝ]},
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
    ∀ {X : TwistedSpace} {j : C.piece → X.toPiece}, C.IsIn v X j → X.IsConnected →
      ∃ (X' : TwistedSpace) (j' : (C.withHole F hF).piece → X'.toPiece) (Z : Set X.toPiece)
        (ι : X.toPiece → X'.toPiece) (c : ℚ), (C.withHole F hF).IsIn v X' j' ∧ X'.IsConnected ∧
        IsExchange K j j' Z ι ∧ c ≠ 0 ∧ ∀ l l', IsSeparated l →
          (∀ p ∈ l, Disjoint p.zeros (j '' (C.base ⁻¹' K)) ∧ Disjoint p.region Z) →
          List.Forall₂ (Place.IsImage ι) l l' → (n X' l' : ℚ) = c * n X l

/-- **The holes of `C` make all numbers zero**, if there is no insertion over `K`. -/
def IsInvisible (n : Counting) (C : HoledCylinder) (K : Set (ℝ × C)) : Prop :=
  ∀ ⦃v : C → ℍ[ℝ]⦄, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
    ∀ ⦃X : TwistedSpace⦄ ⦃j : C.piece → X.toPiece⦄, C.IsIn v X j → X.IsConnected →
      ∀ l, IsSeparated l → (∀ p ∈ l, Disjoint p.zeros (j '' (C.base ⁻¹' K))) → n X l = 0

end HoledCylinder

end FurtherProofs.PropertyP
