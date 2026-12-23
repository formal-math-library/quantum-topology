import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedCounts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.TopsCancel

/-!
# The weighted signed triangles at the tops

In the auxiliary quadruple let the signed labelled triangles of the three upper families at two
corners take at `1 - k` the value at `k` times a sign `σ`.  Weighted by the powers of `-σ⁻¹` of
the change across the meridian they count zero, in that multiplicity at the basepoint.  Other
weights may be on both sides.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.weightedTriangles_eq_zero_of_reflect`: the
  count is zero.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open FloerAnalysis.Weighted FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FarFloer.ContactIndependence (TriangleOrientation)

open FloerTheory.SignedRectangles (multiWeight weightedTriangles)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.RectangleSigns

open _root_.FloerTheory _root_.FloerTheory.RectangleSigns

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}

variable (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
    (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
      (F.auxQuadruple hε hε' hε8 hr hS hc).d))}
  {oab : CoherentOrientation 𝒥ab
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1))
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2))}
  {obc : CoherentOrientation 𝒥bc
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2))
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3))}
  {oac : CoherentOrientation 𝒥ac
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1))
    (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
    (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
      (F.auxQuadruple hε hε' hε8 hr hS hc).d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
    (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
      (F.auxQuadruple hε hε' hε8 hr hS hc).d))}
  {G : Set ((F.auxQuadruple hε hε' hε8 hr hS hc).Generator 1 2)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
    (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
      (F.auxQuadruple hε hε' hε8 hr hS hc).d)}
  (hfam : IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
    (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
    (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)

include hfam

/-- **Symmetric signed labels cancel at the tops.** -/
theorem weightedTriangles_eq_zero_of_reflect {R : Type*} [CommRing R] (σ : Rˣ) (hσ : σ * σ = 1)
    {ι : Type*} [Fintype ι] (us : ι → Rˣ) (Ps Qs : ι → (F.auxQuadruple hε hε' hε8 hr hS hc).Surface)
    (x : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator 1 2)
    (y : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator 2 3)
    (z : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator 1 3)
    (m : Fin (F.auxQuadruple hε hε' hε8 hr hS hc).k) (n : ℤ)
    (hfin : Finite {s : Triangle ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
        ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
        ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 3) K x y z //
      IsTriangleMultiplicity ((F.auxQuadruple hε hε' hε8 hr hS hc).w m) s.1.1 n})
    (hrefl : ∀ k : ℤ,
      let f := (SignedRectangles.levelCount (fun s : Triangle
          ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
          ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
          ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 3) K x y z => AddMonoidAlgebra.single
        (∑ i, triangleExponent ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
          ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
          ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 3) (F.auxPoints ε) s.1.1 i • auxSteps t i)
        (multiWeight us (fun e => IsTriangleMultiplicity (Ps e) s.1.1)
            (fun e => IsTriangleMultiplicity (Qs e) s.1.1) *
          (o.triangleSign (x := x) (y := y) (v := z) K s.1.1 s.2.1 : R)))
        (fun s r => IsTriangleMultiplicity
          ((F.auxQuadruple hε hε' hε8 hr hS hc).w m) s.1.1 r) n).coeff
      f (1 - k, 0) = σ * f (k, 0)) :
    weightedTriangles (D := F.auxQuadruple hε hε' hε8 hr hS hc) (Option.elim' (-σ⁻¹) us)
      (Option.elim' (RectangleSigns.meridianPoint (S := S) F ε true) Ps)
      (Option.elim' (RectangleSigns.meridianPoint (S := S) F ε false) Qs) o K
      ((F.auxQuadruple hε hε' hε8 hr hS hc).w m) x y z n = 0 := by
  have h := @levelCount_jumpWeight_eq_zero S _ _ _ _ _ t F ε hε hε' hε8 hr hS hc Δ _ _ _ T K hfam
    R _ σ hσ x y z _ n hfin hrefl
  refine Eq.trans ?_ h
  simp only [weightedTriangles, TriangleLevels.triangleWeightCount, SignedRectangles.levelCount,
    multiWeight, Fintype.prod_option, Option.elim'_none, Option.elim'_some, mul_assoc]
  rfl

end FurtherProofs.DInvariant.FloerTheory.RectangleSigns

end
