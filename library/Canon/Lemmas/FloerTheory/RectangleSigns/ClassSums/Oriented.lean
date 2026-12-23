/-
A class of rectangles oriented through its four frames.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FrameDirections
import Canon.Lemmas.FloerTheory.SignedRectangles.TurnedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNearbySections

/-!
# A class oriented through four frames

Each of the four turned frames orients the rectangles of a class above the height a fifth of that
frame.  The class is oriented through them when coordinates orient it, the three turns carry them
with signs, and in each frame they agree near every rectangle of that piece with coordinates of
sign one.  In a moved family these pieces are spaces, so each frame has the two criteria at the
ends.

## Main definitions

* `FloerTheory.RectangleSigns.ExtendsFrame`: coordinates that extend those of a frame.
* `FloerTheory.RectangleSigns.IsOrientedClass`: a class oriented through four frames.

## Main results

* `FloerTheory.RectangleSigns.isRectangleSpace_high`: the piece of a frame is a space.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The coordinates `C` of `M` extend those of sign one for the orientation `o` of the rectangles
of `M` above the height a fifth. -/
structure ExtendsFrame (a b c e : Fin d → Circle → S) (J : RectangleFields S d)
    (M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))
    (C : Set (Set M × (M → ℝ))) (o : RectangleSignFunction S d) : Prop where
  /-- The sign function orients the piece. -/
  orientation : IsRectangleOrientation a b c e J {q ∈ M | 1 / 5 < q.1} o
  /-- Near each rectangle of the piece they agree with a coordinate of sign one. -/
  agree : ∀ f ∈ positiveRectangleCoordinates a b c e J {q ∈ M | 1 / 5 < q.1} o, ∀ w ∈ f.1,
    ∃ g ∈ C, inclusion (sep_subset M fun q => 1 / 5 < q.1) w ∈ g.1 ∧
      ∀ᶠ n in 𝓝 w, g.2 (inclusion (sep_subset M fun q => 1 / 5 < q.1) n) = f.2 n

section Class

variable (a b c e : Fin d → Circle → S) {x y z v : SymmetricProductSpace S d}
  (J : RectangleFields S d)
  (k : RectangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
    (torus (range ∘ e)) x y z v)

/-- The coordinates `C` orient the class, the three turns carry them to `C₁`, `C₂`, `C₃` with the
signs `ε₁`, `ε₂`, `ε₃`, and they extend those of the orientations of the four frames. -/
structure IsOrientedClass (C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ)))
    (C₁ : Set (Set ↥(rectangleModuli (turnedFamily J) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily J) (turnClass k)) → ℝ)))
    (C₂ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) ×
      (↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) → ℝ)))
    (C₃ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
      (turnClass (turnClass (turnClass k)))) × (↥(rectangleModuli (turnedFamily (turnedFamily
      (turnedFamily J))) (turnClass (turnClass (turnClass k)))) → ℝ)))
    (ε₁ ε₂ ε₃ : ℤ) (o₀ o₁ o₂ o₃ : RectangleSignFunction S d) : Prop where
  orienting : GLUB.IsOrientingFamily C
  carried₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁
  carried₂ : CarriesCoordinates (turnHomeomorph (turnClass k)) C₁ C₂ ε₂
  carried₃ : CarriesCoordinates (turnHomeomorph (turnClass (turnClass k))) C₂ C₃ ε₃
  sign₁ : ε₁ = 1 ∨ ε₁ = -1
  sign₂ : ε₂ = 1 ∨ ε₂ = -1
  sign₃ : ε₃ = 1 ∨ ε₃ = -1
  frame₀ : ExtendsFrame a b c e J (rectangleModuli J k) C o₀
  frame₁ : ExtendsFrame b c e a (turnedFamily J)
    (rectangleModuli (turnedFamily J) (turnClass k)) C₁ o₁
  frame₂ : ExtendsFrame c e a b (turnedFamily (turnedFamily J))
    (rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) C₂ o₂
  frame₃ : ExtendsFrame e a b c (turnedFamily (turnedFamily (turnedFamily J)))
    (rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
      (turnClass (turnClass (turnClass k)))) C₃ o₃

end Class

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)

include hij hjl hlo hio hP hJ

/-- **The rectangles of a class above a fifth are a space** in a moved family. -/
theorem isRectangleSpace_high [Fact ((1 : ℝ≥0∞) ≤ 4)] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e)
    {x y z v : SymmetricProductSpace D.Surface D.d}
    (k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v) :
    IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v
      {q ∈ rectangleModuli J k | 1 / 5 < q.1} :=
  have hcoef := Δ.hasRectangleCoefficients hij hjl hlo P σ
  isRectangleSpace_of_moved hcoef hJ (fun _ hq => isSmoothRectangle_of_mem hq.1)
    (Δ.hasNearbyRectangleSections_const hij hjl hlo hio hP he (by norm_num) (by norm_num) hJ hcoef
      _)

end FloerTheory.RectangleSigns

end
