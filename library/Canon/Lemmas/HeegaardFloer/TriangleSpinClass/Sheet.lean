/-
Three-dimensional sheets in a four-manifold with an almost complex structure.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.SectionTurn
import Canon.Lemmas.FloerAnalysis.SpinClass.CapTurning

/-!
# Sheets in an almost complex four-manifold

A sheet is a family of points of a four-manifold with a frame of three tangent vectors at each of
them, such as a three-manifold in it or its product with an interval.  The complex tangencies of the
sheet have a positive normal, unique up to homotopy, and over a handlebody this normal lifts to
spinors.  Against the lift a tangent vector of the sheet has a normal coordinate, and the turns of
this coordinate along loops give the values of the first Chern class.

## Main definitions

* `FloerAnalysis.TriangleSpinClass.IsNormal J ℓ n`: `n` is a positive normal.
* `FloerAnalysis.TriangleSpinClass.IsSheet S p ℓ n s`: a sheet with a normal and its lift.
* `FloerAnalysis.TriangleSpinClass.IsMatched`: one vector of two sheets, with normals on one side.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis.SpinClass PoleDegree

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The vector `n` of a frame `ℓ` is a *positive normal* of the complex tangencies: `J` carries it
out of the frame, and `(n, y, J y)` is positive for the complex tangencies `y`. -/
def IsNormal {x : X} (J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (ℓ : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x) (n : ℝ × ℂ) : Prop :=
  (∀ y, J (ℓ n) ≠ ℓ y) ∧ ∀ y y', J (ℓ y) = ℓ y' → y ≠ 0 → 0 < triple n y y'

/-- The vectors `y` and `y'` of two frames, with the normals `n` and `n'`, are one tangent vector,
and the normals are on one side of a plane of the first frame that contains it: the vector `n'` is
there a positive normal `m`. -/
def IsMatched {x x' : X} (J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (ℓ : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x) (n y : ℝ × ℂ)
    (ℓ' : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x') (n' y' : ℝ × ℂ) : Prop :=
  ∃ (m : ℝ × ℂ) (f : ℝ × ℂ →ₗ[ℝ] ℝ), (⟨x, ℓ y⟩ : TangentBundle (𝓡∂ 4) X) = ⟨x', ℓ' y'⟩ ∧
    (⟨x, ℓ m⟩ : TangentBundle (𝓡∂ 4) X) = ⟨x', ℓ' n'⟩ ∧ IsNormal J ℓ m ∧ f y = 0 ∧ 0 < f n ∧ 0 < f m

variable [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The points `p a` with the frames `ℓ a` are a *sheet*, with the normals `n a` of its complex
tangencies and the spinors `s a` of these. -/
structure IsSheet (S : AlmostComplexPair oX) {A : Type} [TopologicalSpace A] (p : A → X)
    (ℓ : ∀ a, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (p a)) (n : A → ℝ × ℂ) (s : A → ℂ × ℂ) : Prop where
  /-- The points and frames are continuous. -/
  continuous_frame : ∀ y, Continuous fun a => (⟨p a, ℓ a y⟩ : TangentBundle (𝓡∂ 4) X)
  /-- The vectors of a frame are independent. -/
  injective : ∀ a, Injective (ℓ a)
  /-- The points are no punctures. -/
  notMem_punctures : ∀ a, p a ∉ S.punctures
  /-- The normal is continuous. -/
  continuous_normal : Continuous n
  /-- It is a positive normal. -/
  isNormal : ∀ a, IsNormal (S.J (p a)) (ℓ a) (n a)
  /-- The lift is continuous. -/
  continuous_lift : Continuous s
  /-- It consists of spinors of the normal. -/
  isSpinor : ∀ a, IsSpinor (n a) (s a) ∧ s a ≠ 0

end FloerAnalysis.TriangleSpinClass

end
