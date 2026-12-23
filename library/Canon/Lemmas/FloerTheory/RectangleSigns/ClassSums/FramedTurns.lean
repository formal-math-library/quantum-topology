/-
Lemmas only: the signs of the turns between the orientations in the frames of a quadruple.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FrameOrientations
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Oriented
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ShiftClass
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.OrientationDoubleTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.OrientationTurn
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedIndex
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedAssociativity

/-!
# The turns between the frames of a quadruple

The gauges along the rectangles of a class have one shift, a function of the corners and of the
index of the class, and the turned quadruple has the same.  So the sign of the turn between the
orientations of the first two frames and those of two turns are signs on potentials and depend on
the corners and the index alone.

## Main definitions

* `FloerTheory.RectangleSigns.FramedQuadruple.classShift`: the shift at the corners and an index.

## Main results

* `FloerTheory.RectangleSigns.FramedQuadruple.classShift_turned`: the turned quadruple has it too.
* `FloerTheory.RectangleSigns.isTurnSign_frameOrientation`: the sign of the turn.
* `FloerTheory.RectangleSigns.isDoubleTurnSign_frameOrientation₀₂`,
  `FloerTheory.RectangleSigns.isDoubleTurnSign_frameOrientation₁₃`: the signs of two turns.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The floors of the negated levels. -/
theorem floor_neg_div_pi {a : ℝ} (h : ∀ n : ℤ, a ≠ n * π) : ⌊-a / π⌋ = -⌊a / π⌋ - 1 := by
  rw [neg_div, Int.floor_neg, neg_eq_iff_eq_neg, Int.ceil_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast
    have hne : ((⌊a / π⌋ : ℤ) : ℝ) ≠ a / π := fun e =>
      h ⌊a / π⌋ (by rw [e]; field_simp)
    linarith [lt_of_le_of_ne (Int.floor_le (a / π)) hne]
  · push_cast
    linarith [Int.lt_floor_add_one (a / π)]

namespace FramedQuadruple

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
  (F : FramedQuadruple (d := d) Ta Tb Tc Td)

/-- The shift of the gauges along rectangles with the vertices `x`, `y`, `z`, `v` of a class of
index `μ`. -/
def classShift (x y z v : X) (μ : ℤ) : ℤ :=
  (μ + 2 * d - (∑ r, ⌊F.acd.ac.angle v r / π⌋ - ∑ r, ⌊F.abc.ab.angle x r / π⌋ -
    ∑ r, ⌊F.abc.bc.angle y r / π⌋ - ∑ r, ⌊F.acd.bc.angle z r / π⌋)) / 2

/-- **The turned quadruple has the same shifts.** -/
theorem classShift_turned {x v : X} (y z : X) (hx : x ∈ Ta ∩ Tb) (hv : v ∈ Ta ∩ Td) (μ : ℤ) :
    F.turned.classShift y z v x μ = F.classShift x y z v μ := by
  have e : ∀ {a : Fin d → ℝ}, IsGeneric a →
      ∑ r, ⌊-a r / π⌋ = -∑ r, ⌊a r / π⌋ - d := fun ha => by
    simp [floor_neg_div_pi fun n => ha _ n, Finset.sum_sub_distrib]
  show (μ + 2 * (d : ℤ) - (∑ r, ⌊-F.abc.ab.angle x r / π⌋ - ∑ r, ⌊F.abc.bc.angle y r / π⌋ -
    ∑ r, ⌊F.acd.bc.angle z r / π⌋ - ∑ r, ⌊-F.acd.ac.angle v r / π⌋)) / 2 = _
  rw [e (F.abc.ab.isGeneric x hx), e (F.acd.ac.isGeneric v hv), classShift]
  congr 1
  ring

end FramedQuadruple

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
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

/-- **The sign of the turn** between the orientations of the first two frames. -/
theorem isTurnSign_frameOrientation {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} (k : D.RectClass x y z v) {μ : ℤ}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ)
    {σ : ℤ} (hσ : IsTurnModelSign (F.classShift x.1 y.1 z.1 v.1 μ)
      (F.angles x.1 y.1 z.1 v.1 (F.classShift x.1 y.1 z.1 v.1 μ))
      (sgn (F.angles x.1 y.1 z.1 v.1 (F.classShift x.1 y.1 z.1 v.1 μ)))
      (sgn (F.turned.angles y.1 z.1 v.1 x.1 (F.classShift x.1 y.1 z.1 v.1 μ))) σ) :
    IsTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
      {q ∈ rectangleModuli J k | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily J) (turnClass k) | 1 / 5 < q.1}
      (frameOrientation J F sgn x.1 y.1 z.1 v.1 0) (frameOrientation J F sgn x.1 y.1 z.1 v.1 1)
      σ := by
  have hS := isRectangleSpace_high Δ hij hjl hlo hio hP hJ he k
  exact isTurnSign_rectangleOrientation Δ hij hjl hlo hio hP hJ hS
    (isRectangleSpace_high Δ hjl hlo hio.symm hij.symm (isNearlySymmetricPathFor_turnedPaths hP)
      hJ.turned he (turnClass k)) hF x.2 y.2 z.2 v.2
    (fun m => hsgn _ (F.isGenericEnds_angles x.2 y.2 z.2 v.2 m))
    (fun m => hsgn _ (F.turned.isGenericEnds_angles y.2 z.2 ⟨v.2.2, v.2.1⟩ ⟨x.2.2, x.2.1⟩ m))
    hσ fun q hq h hh Φ Ψ ξ hr m G hG => by
      have := hG.shift_of_class Δ hij hjl hlo hio hP hJ hF hS x.2 y.2 z.2 v.2 hμ hq hq.1 hr
      unfold FramedQuadruple.classShift
      omega

/-- **The sign of two turns** between the orientations of the first and third frames. -/
theorem isDoubleTurnSign_frameOrientation₀₂ {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} (k : D.RectClass x y z v) {μ : ℤ}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ)
    {σ : ℤ} (hσ : IsDoubleTurnModelSign (F.classShift x.1 y.1 z.1 v.1 μ)
      (F.angles x.1 y.1 z.1 v.1 (F.classShift x.1 y.1 z.1 v.1 μ))
      (sgn (F.angles x.1 y.1 z.1 v.1 (F.classShift x.1 y.1 z.1 v.1 μ)))
      (sgn (F.turned.turned.angles z.1 v.1 x.1 y.1 (F.classShift x.1 y.1 z.1 v.1 μ))) σ) :
    IsDoubleTurnSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
      {q ∈ rectangleModuli J k | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k)) |
        1 / 5 < q.1}
      (frameOrientation J F sgn x.1 y.1 z.1 v.1 0) (frameOrientation J F sgn x.1 y.1 z.1 v.1 2)
      σ := by
  have hS := isRectangleSpace_high Δ hij hjl hlo hio hP hJ he k
  exact isDoubleTurnSign_rectangleOrientation Δ hij hjl hlo hio hP hJ hS
    (isRectangleSpace_high Δ hlo hio.symm hij hjl.symm
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
      hJ.turned.turned he (turnClass (turnClass k))) hF x.2 y.2 z.2 v.2
    (fun m => hsgn _ (F.isGenericEnds_angles x.2 y.2 z.2 v.2 m))
    (fun m => hsgn _ (F.turned.turned.isGenericEnds_angles z.2 ⟨v.2.2, v.2.1⟩ x.2
      ⟨y.2.2, y.2.1⟩ m))
    hσ fun q hq h hh Φ Ψ ξ hr m G hG => by
      have := hG.shift_of_class Δ hij hjl hlo hio hP hJ hF hS x.2 y.2 z.2 v.2 hμ hq hq.1 hr
      unfold FramedQuadruple.classShift
      omega

/-- **The sign of two turns** between the orientations of the second and fourth frames. -/
theorem isDoubleTurnSign_frameOrientation₁₃ {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} (k : D.RectClass x y z v) {μ : ℤ}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ)
    {σ : ℤ} (hσ : IsDoubleTurnModelSign (F.classShift x.1 y.1 z.1 v.1 μ)
      (F.turned.angles y.1 z.1 v.1 x.1 (F.classShift x.1 y.1 z.1 v.1 μ))
      (sgn (F.turned.angles y.1 z.1 v.1 x.1 (F.classShift x.1 y.1 z.1 v.1 μ)))
      (sgn (F.turned.turned.turned.angles v.1 x.1 y.1 z.1 (F.classShift x.1 y.1 z.1 v.1 μ))) σ) :
    IsDoubleTurnSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily J)
      {q ∈ rectangleModuli (turnedFamily J) (turnClass k) | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass k))) | 1 / 5 < q.1}
      (frameOrientation J F sgn x.1 y.1 z.1 v.1 1) (frameOrientation J F sgn x.1 y.1 z.1 v.1 3)
      σ := by
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hS₁ := isRectangleSpace_high Δ hjl hlo hio.symm hij.symm hP₁ hJ.turned he (turnClass k)
  have hμ₁ := hμ.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses
  have hv : v.1 ∈ torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve i) := ⟨v.2.2, v.2.1⟩
  have hx : x.1 ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve i) := ⟨x.2.2, x.2.1⟩
  exact isDoubleTurnSign_rectangleOrientation Δ hjl hlo hio.symm hij.symm hP₁ hJ.turned hS₁
    (isRectangleSpace_high Δ hio.symm hij hjl hlo.symm
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP₁))
      hJ.turned.turned.turned he (turnClass (turnClass (turnClass k)))) hF.turned y.2 z.2 hv hx
    (fun m => hsgn _ (F.turned.isGenericEnds_angles y.2 z.2 hv hx m))
    (fun m => hsgn _ (F.turned.turned.turned.isGenericEnds_angles hv x.2 y.2
      ⟨z.2.2, z.2.1⟩ m))
    hσ fun q hq h hh Φ Ψ ξ hr m G hG => by
      have h' := hG.shift_of_class Δ hjl hlo hio.symm hij.symm hP₁ hJ.turned hF.turned hS₁ y.2
        z.2 hv hx hμ₁ hq hq.1 hr
      rw [← F.classShift_turned y.1 z.1 x.2 v.2 μ]
      unfold FramedQuadruple.classShift
      omega

end FloerTheory.RectangleSigns

end
