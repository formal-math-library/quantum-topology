import Canon.Lemmas.FloerTheory.SignedRectangles.Cancellation
import Canon.Lemmas.FloerTheory.SignedRectangles.LabelledLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.LabelWeights

/-!
# The weighted product of the tops

Where the labelled counts of the triangles of the three upper families in one multiplicity take
at `1 - k` the value at `k` times a sign `σ`, weights by powers of `-σ⁻¹` of the jump across the
meridian cancel them, over any commutative ring.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.levelCount_jumpWeight_eq_zero`: the weighted
  count is zero.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open FloerAnalysis.Degeneration (Gen)

open FloerAnalysis.Weighted FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerTheory.SignedRectangles (jumpWeight coeff_levelCount_single levelCount_alternating_eq_zero)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.RectangleSigns

open _root_.FloerTheory _root_.FloerTheory.RectangleSigns

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- The power by a difference of a unit of square one. -/
theorem zpow_neg_sub_mul {R : Type*} [CommRing R] (σ : Rˣ) (hσ : σ * σ = 1) (k : ℤ) :
    σ ^ (-(1 - k)) * σ = σ ^ (-k) := by
  have h : σ ^ (k + k) = 1 := by rw [← two_mul, zpow_mul, zpow_two, hσ, one_zpow]
  rw [← zpow_add_one, show -(1 - k) + 1 = -k + (k + k) by ring, zpow_add, h, mul_one]

/-- **The weighted count of the tops is zero** where the labelled one is symmetric up to `σ`. -/
theorem levelCount_jumpWeight_eq_zero {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius}
    {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
    {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
    {J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {T : ℝ}
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L)
    {R : Type*} [CommRing R] (σ : Rˣ) (hσ : σ * σ = 1)
    {x : Gen F.meridianSystem (F.middleSystem hε hε')}
    {y : Gen (F.middleSystem hε hε') (F.longitudeSystem ε)}
    {z : Gen F.meridianSystem (F.longitudeSystem ε)}
    (sg : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L x y z → R)
    (n : ℤ)
    [Finite {s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
      x y z // IsTriangleMultiplicity F.base s.1.1 n}]
    (hrefl : ∀ k : ℤ,
      let f := (SignedRectangles.levelCount (fun s : Triangle F.meridianSystem
        (F.middleSystem hε hε') (F.longitudeSystem ε) L x y z => AddMonoidAlgebra.single
          (∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
            (F.auxPoints ε) s.1.1 i • auxSteps t i) (sg s))
          (fun s m => IsTriangleMultiplicity F.base s.1.1 m) n).coeff
      f (1 - k, 0) = σ * f (k, 0)) :
    SignedRectangles.levelCount (fun s => jumpWeight (-σ⁻¹)
        (fun m => IsTriangleMultiplicity (RectangleSigns.meridianPoint F ε true) s.1.1 m)
        (fun m => IsTriangleMultiplicity (RectangleSigns.meridianPoint F ε false) s.1.1 m) * sg s)
      (fun s m => IsTriangleMultiplicity F.base s.1.1 m) n = 0 := by
  set lab := fun s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
    x y z => ∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε')
      (F.longitudeSystem ε) (F.auxPoints ε) s.1.1 i • auxSteps t i with hlab
  have hcount : ∀ k : ℤ, SignedRectangles.levelCount sg
      (fun s m => IsTriangleMultiplicity F.base s.1.1 m ∧ (lab s).1 = k) n =
      (SignedRectangles.levelCount (fun s => AddMonoidAlgebra.single (lab s) (sg s))
        (fun s m => IsTriangleMultiplicity F.base s.1.1 m) n).coeff (k, 0) := fun k => by
    rw [coeff_levelCount_single]
    congr 1
    funext s m
    exact propext (and_congr_right fun _ =>
      ⟨fun e => Prod.ext e (jumpWeight_upperTriangle (-σ⁻¹) Δ hfam s).2, fun e => by rw [e]⟩)
  refine levelCount_alternating_eq_zero (fun s => (lab s).1) sg _ σ 1
    (fun s _ => by rw [one_mul]; exact (jumpWeight_upperTriangle (-σ⁻¹) Δ hfam s).1) fun k => ?_
  rw [hcount, hcount, show (SignedRectangles.levelCount (fun s => AddMonoidAlgebra.single (lab s)
      (sg s)) (fun s m => IsTriangleMultiplicity F.base s.1.1 m) n).coeff (1 - k, 0) =
      (σ : R) * _ from hrefl k, ← mul_assoc, ← Units.val_mul, zpow_neg_sub_mul σ hσ]

end FurtherProofs.DInvariant.FloerTheory.RectangleSigns

end
