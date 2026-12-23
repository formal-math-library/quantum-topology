/-
Moves of closed 3-manifolds with a surface and a curve.
-/
import Canon.Clasper.FramedSurgery
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Knot.Tube
import Canon.Lemmas.InstantonFloer.Admissible.AdmissibleCurve

/-!
# Moves of closed 3-manifolds with a surface

The instanton homology of a closure of a sutured manifold is read from a closed oriented 3-manifold
with a surface, a second surface that grades it, and a closed curve dual to the bundle.  Two
closures are compared by moves that keep the top summand.

## Main definitions

* `InstantonKnot.Marked`: closed 3-manifolds with two surfaces, given by their duals, and a curve.
* `InstantonKnot.BoundsModTwo δ`: curves that bound modulo two.
* `InstantonKnot.Marked.IsDiffeo A B`: a diffeomorphism.
* `InstantonKnot.Marked.IsTriangle A B C`: three fillings of one exterior.
-/

open scoped Manifold ContDiff
open Set Topology
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A closed oriented 3-manifold with a surface, a second surface and a closed curve, as instanton
knot homology needs them.  The surfaces are given by maps to the circle dual to them. -/
structure Marked where
  /-- The manifold. -/
  Y : Type
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace Y]
  /-- Its charts. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  /-- It is smooth. -/
  [isManifold : IsManifold (𝓡 3) ∞ Y]
  /-- It is Hausdorff. -/
  [t2Space : T2Space Y]
  /-- It is compact. -/
  [compactSpace : CompactSpace Y]
  /-- It is connected. -/
  [connectedSpace : ConnectedSpace Y]
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡 3) Y
  /-- The map dual to the surface. -/
  surface : Y → ℂ
  /-- It is smooth. -/
  contMDiff_surface : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ surface
  /-- It has values in the circle. -/
  norm_surface : ∀ y, ‖surface y‖ = 1
  /-- The surface is a regular fibre. -/
  regular_surface : ∀ y, surface y = 1 → Manifold.angularForm (𝓡 3) surface y ≠ 0
  /-- The map dual to the second surface. -/
  grading : Y → ℂ
  /-- It is smooth. -/
  contMDiff_grading : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ grading
  /-- It has values in the circle. -/
  norm_grading : ∀ y, ‖grading y‖ = 1
  /-- The curve dual to the bundle. -/
  curve : Set Y
  /-- It is a closed curve which crosses the surface transversely. -/
  isTransverseCurve : IsTransverseCurve (𝓡 3) surface curve
  /-- It crosses the surface an odd number of times. -/
  odd_ncard : Odd (curve ∩ {y | surface y = 1}).ncard
  /-- The genus for which the top summand is taken. -/
  genus : ℤ

instance (A : Marked) : TopologicalSpace A.Y := A.topologicalSpace

instance (A : Marked) : ChartedSpace (EuclideanSpace ℝ (Fin 3)) A.Y := A.chartedSpace

instance (A : Marked) : IsManifold (𝓡 3) ∞ A.Y := A.isManifold

instance (A : Marked) : T2Space A.Y := A.t2Space

instance (A : Marked) : CompactSpace A.Y := A.compactSpace

instance (A : Marked) : ConnectedSpace A.Y := A.connectedSpace

/-- The curve is admissible. -/
theorem Marked.isAdmissibleCurve (A : Marked) : IsAdmissibleCurve A.orientation A.curve :=
  A.isTransverseCurve.isAdmissibleCurve A.contMDiff_surface A.norm_surface A.regular_surface
    A.odd_ncard

/-- The set `δ`, meant to be a closed curve, bounds modulo two: a double cover of its complement is
trivial near no point of `δ`.  The cover is given by the signs `ε` that compare its sheets, numbered
in any way, over two nearby points. -/
def BoundsModTwo {Y : Type*} [TopologicalSpace Y] (δ : Set Y) : Prop :=
  ∃ ε : Y → Y → ℤˣ,
    (∀ z ∉ δ, ∃ N ∈ 𝓝 z, ∀ x ∈ N, ∀ y ∈ N, ∀ t ∈ N, ε x y * ε y t = ε x t) ∧
      ∀ z ∈ δ, ∀ N ∈ 𝓝 z, ¬ ∃ s : Y → ℤˣ, ∀ y ∈ N \ δ, ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
        ε a b = s a * s b

/-- Two maps to the circle are homotopic on a set: they differ by the exponential of a function. -/
def SameClassOn {Y : Type*} [TopologicalSpace Y] (s : Set Y) (θ η : Y → ℂ) : Prop :=
  ∃ h : Y → ℝ, ContinuousOn h s ∧ ∀ y ∈ s, η y = θ y * Complex.exp (h y * Complex.I)

/-- The solid torus of a tube. -/
def solidTorus {Y : Type*} (κ : ℝ × ℂ → Y) : Set Y :=
  κ '' (univ ×ˢ Metric.closedBall 0 1)

/-- The tube with its parallels turned `n` times about the core. -/
def turnedTube {Y : Type*} (κ : ℝ × ℂ → Y) (n : ℤ) (p : ℝ × ℂ) : Y :=
  κ (p.1, p.2 * Complex.exp ((n * p.1 : ℝ) * Complex.I))

namespace Marked

variable (A B C : Marked)

/-- The two manifolds are diffeomorphic, with the classes of the surfaces and of the curve. -/
def IsDiffeo : Prop :=
  A.genus = B.genus ∧ ∃ f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y, A.orientation.Preserves B.orientation f ∧
    SameClassOn univ A.surface (B.surface ∘ f) ∧ SameClassOn univ A.grading (B.grading ∘ f) ∧
      BoundsModTwo (symmDiff (f '' A.curve) B.curve)

/-- By the maps `f` and `ν` the manifold `B` is the surgery on `A` along the tube `κ`, which is off
the curve, and the surfaces have the same classes off the tube. -/
structure IsSurgery (κ : ℝ × ℂ → A.Y) (f : A.Y → B.Y) (ν : ℝ × ℂ → B.Y) : Prop where
  /-- The solid torus has a collar. -/
  exists_tube : ∃ (K : Knot.Link (𝓡 3) A.Y 1) (T : Knot.Tube K), κ = T 0
  isFramedSurgery :
    Clasper.IsFramedSurgery A.orientation (fun _ : Unit => κ) B.orientation f fun _ => ν
  surface : SameClassOn (solidTorus κ)ᶜ A.surface (B.surface ∘ f)
  grading : SameClassOn (solidTorus κ)ᶜ A.grading (B.grading ∘ f)
  disjoint : Disjoint A.curve (solidTorus κ)

/-- The manifolds `A`, `B` and `C` make up a surgery triangle: `B` and `C` are surgeries on `A`
along one tube, the framing of `C` with one turn more.  The bundle of `B` is changed along the new
core. -/
def IsTriangle : Prop :=
  ∃ (κ : ℝ × ℂ → A.Y) (f : A.Y → B.Y) (ν : ℝ × ℂ → B.Y) (f' : A.Y → C.Y) (ν' : ℝ × ℂ → C.Y),
    A.IsSurgery B κ f ν ∧ A.IsSurgery C (turnedTube κ 1) f' ν' ∧
      B.curve = f '' A.curve ∪ range (fun s : ℝ => ν (s, 0)) ∧ C.curve = f' '' A.curve

end Marked

end FurtherProofs.InstantonKnot
