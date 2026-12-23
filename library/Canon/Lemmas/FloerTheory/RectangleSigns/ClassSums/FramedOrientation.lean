/-
Lemmas only: the orientations of the high pieces of a plumbed family in the four frames.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FrameOrientations
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Oriented
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Laws
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedAssociativity

/-!
# The orientations of the high pieces in four frames

In a moved family of a multi-diagram the orientation that gauges of a framed quadruple define
orients, in each of the four frames, the rectangles of a class above the height a fifth.

## Main results

* `FloerTheory.RectangleSigns.isRectangleOrientation_frameOrientation`: the four orientations.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
  (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
include hij hjl hlo hio hP hJ he hF hsgn

/-- **The orientations of the high pieces** in the four frames. -/
theorem isRectangleOrientation_frameOrientation {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} (k : D.RectClass x y z v) :
    IsRectangleOrientation (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
        {q ∈ rectangleModuli J k | 1 / 5 < q.1} (frameOrientation J F sgn x.1 y.1 z.1 v.1 0) ∧
      IsRectangleOrientation (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily J)
        {q ∈ rectangleModuli (turnedFamily J) (turnClass k) | 1 / 5 < q.1}
        (frameOrientation J F sgn x.1 y.1 z.1 v.1 1) ∧
      IsRectangleOrientation (D.curve l) (D.curve o) (D.curve i) (D.curve j)
        (turnedFamily (turnedFamily J))
        {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k)) |
          1 / 5 < q.1} (frameOrientation J F sgn x.1 y.1 z.1 v.1 2) ∧
      IsRectangleOrientation (D.curve o) (D.curve i) (D.curve j) (D.curve l)
        (turnedFamily (turnedFamily (turnedFamily J)))
        {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
          (turnClass (turnClass (turnClass k))) | 1 / 5 < q.1}
        (frameOrientation J F sgn x.1 y.1 z.1 v.1 3) := by
  have hv' : v.1 ∈ torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve i) := ⟨v.2.2, v.2.1⟩
  have hx' : x.1 ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve i) := ⟨x.2.2, x.2.1⟩
  have hy' : y.1 ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve j) := ⟨y.2.2, y.2.1⟩
  have hz' : z.1 ∈ torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve l) := ⟨z.2.2, z.2.1⟩
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hP₂ := isNearlySymmetricPathFor_turnedPaths hP₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isRectangleSpace_high Δ hij hjl hlo hio hP hJ he k
      ).isRectangleOrientation_rectangleOrientation Δ hij hjl hlo hio hP hJ
        (fun q hq => hq.2.le) hF
        (fun m => hsgn _ (F.isGenericEnds_angles x.2 y.2 z.2 v.2 m)) x.2 y.2 z.2 v.2
  · exact (isRectangleSpace_high Δ hjl hlo hio.symm hij.symm hP₁ hJ.turned he (turnClass k)
      ).isRectangleOrientation_rectangleOrientation Δ hjl hlo hio.symm hij.symm hP₁ hJ.turned
        (fun q hq => hq.2.le) hF.turned
        (fun m => hsgn _ (F.turned.isGenericEnds_angles y.2 z.2 hv' hx' m)) y.2 z.2 hv' hx'
  · exact (isRectangleSpace_high Δ hlo hio.symm hij hjl.symm hP₂ hJ.turned.turned he
        (turnClass (turnClass k))).isRectangleOrientation_rectangleOrientation Δ hlo hio.symm hij
        hjl.symm hP₂ hJ.turned.turned (fun q hq => hq.2.le) hF.turned.turned
        (fun m => hsgn _ (F.turned.turned.isGenericEnds_angles z.2 hv' x.2 hy' m))
        z.2 hv' x.2 hy'
  · exact (isRectangleSpace_high Δ hio.symm hij hjl hlo.symm
        (isNearlySymmetricPathFor_turnedPaths hP₂) hJ.turned.turned.turned he
        (turnClass (turnClass (turnClass k)))).isRectangleOrientation_rectangleOrientation Δ
        hio.symm hij hjl hlo.symm (isNearlySymmetricPathFor_turnedPaths hP₂)
        hJ.turned.turned.turned (fun q hq => hq.2.le) hF.turned.turned.turned
        (fun m => hsgn _ (F.turned.turned.turned.isGenericEnds_angles hv' x.2 y.2 hz' m))
        hv' x.2 y.2 hz'

end FloerTheory.RectangleSigns

end
