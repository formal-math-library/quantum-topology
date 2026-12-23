/-
Lemmas only: the classes of a plumbed family oriented through the orientations of the four frames.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.OrientedFrames
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.FromEnds

/-!
# The classes of a plumbed family in four frames

In a regular plumbed family the rectangles of a class of index zero form a one-manifold and, above
the height a fifth, a space in each frame.  So orientations of the four frames with regular
readings and signs of the turns orient the class.

## Main results

* `FloerTheory.RectangleSigns.exists_isOrientedClass_of_plumbing`: the oriented class.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {Jr : RectangleFields D.Surface D.d} {Δ : MultiAnalyticData D}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o)
  {P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o}, D.RectClass x y z v → Prop} {ς : ℝ → ℝ} {T a₀ b₀ : ℝ}
  (hPl : IsPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ P ς T a₀ b₀ Jr)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} {hemb : IsEmbedding e}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
include hJ hij hjl hlo hPl he

/-- **The oriented class.** -/
theorem exists_isOrientedClass_of_plumbing {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {k : D.RectClass x y z v}
    (hends : D.HasEndsOver hemb (D.indexSelection i j l o) J Jr K₁ K₂ K₃ K₄ k)
    {o₀ o₁ o₂ o₃ : RectangleSignFunction D.Surface D.d} {σ η₂ η₃ : ℤ}
    (ho : IsRectangleOrientation (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1} o₀)
    (hreg : HasRegularReadings (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1})
    (ho₁ : IsRectangleOrientation (D.curve j) (D.curve l) (D.curve o) (D.curve i)
      (turnedFamily Jr) {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1} o₁)
    (hreg₁ : HasRegularReadings (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1})
    (ho₂ : IsRectangleOrientation (D.curve l) (D.curve o) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily Jr))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)) |
        1 / 5 < q.1} o₂)
    (hreg₂ : HasRegularReadings (D.curve l) (D.curve o) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily Jr))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)) |
        1 / 5 < q.1})
    (ho₃ : IsRectangleOrientation (D.curve o) (D.curve i) (D.curve j) (D.curve l)
      (turnedFamily (turnedFamily (turnedFamily Jr)))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass k))) | 1 / 5 < q.1} o₃)
    (hreg₃ : HasRegularReadings (D.curve o) (D.curve i) (D.curve j) (D.curve l)
      (turnedFamily (turnedFamily (turnedFamily Jr)))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass k))) | 1 / 5 < q.1})
    (hσ : σ = 1 ∨ σ = -1) (hη₂ : η₂ = 1 ∨ η₂ = -1) (hη₃ : η₃ = 1 ∨ η₃ = -1)
    (hturn : IsTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1} o₀ o₁ σ)
    (h₀₂ : IsDoubleTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr k | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)) |
        1 / 5 < q.1} o₀ o₂ η₂)
    (h₁₃ : IsDoubleTurnSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass k) | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass k))) | 1 / 5 < q.1} o₁ o₃ η₃) :
    ∃ C C₁ C₂ C₃, IsOrientedClass (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr k C C₁ C₂ C₃
      (-σ) (-σ * η₂) (-σ * η₂ * η₃) o₀ o₁ o₂ o₃ := by
  have hio := (hij.trans hjl).trans hlo
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hP₂ := isNearlySymmetricPathFor_turnedPaths hP₁
  exact exists_isOrientedClass
    (isRectangleSpace_high Δ hij.ne hjl.ne hlo.ne hio.ne hP hPl.family.moved (he i j hij.ne) k)
    ho hreg
    (isRectangleSpace_high Δ hjl.ne hlo.ne hio.ne' hij.ne' hP₁ hPl.family.moved.turned
      (he i j hij.ne) (turnClass k)) ho₁ hreg₁
    (isRectangleSpace_high Δ hlo.ne hio.ne' hij.ne hjl.ne' hP₂ hPl.family.moved.turned.turned
      (he i j hij.ne) (turnClass (turnClass k))) ho₂ hreg₂
    (isRectangleSpace_high Δ hio.ne' hij.ne hjl.ne hlo.ne'
      (isNearlySymmetricPathFor_turnedPaths hP₂) hPl.family.moved.turned.turned.turned
      (he i j hij.ne) (turnClass (turnClass (turnClass k)))) ho₃ hreg₃
    hends.chart hσ hη₂ hη₃ hturn h₀₂ h₁₃

end FloerTheory.RectangleSigns

end
