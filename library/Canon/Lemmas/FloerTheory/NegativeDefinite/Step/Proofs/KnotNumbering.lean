/-
The numbering of the structures on the trace of a saddle flow.
-/
import Canon.Lemmas.FloerTheory.CorrectionTermInvariance.CobordismBordism
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Dictionary.Cylinder
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Dictionary.Proofs.Difference
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Dictionary.Proofs.SaddleShift
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Dictionary.Trace
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Dictionary.Framing
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.TraceModelFlow
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Proofs.RootedFillings
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists

/-!
# The numbering of the structures on the trace of a saddle flow

A negative definite bordism of rational homology spheres with a saddle flow is the trace of a
surgery along the framed circle of its low feet, whose longitude is carried by the flow to a
meridian circle of the filling of the outgoing end.  So the rational framing is positive and the
structures over one structure of the incoming end are numbered with their restrictions and
degrees, the number being read on that longitude and the cylinder over it.

## Main results

* `FloerTheory.NegativeDefinite.IsSaddleFlow.exists_numbering`: the numbering.
-/

open Set Function Metric AlgebraicTopology SingularSimplex
open Canon (coreCircle)
open FloerAnalysis (planeIso IsNegativeDefinite IsChernSquare RestrictsTo SpinCStructure)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.NegativeDefinite

open SpinC TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]

/-- **The numbering on the trace of a saddle flow.**  For gluing data of the outgoing end with the
high feet as core and with the pushed off framed circles carried to its meridian circles, the
framing is positive and, for every loop and chain of the cylinder over the longitude, the
structures over each class of the incoming end are numbered as soon as there is one. -/
theorem IsSaddleFlow.exists_numbering (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K}
    {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2} (hlow : IsLowSphere φ κ b Fs)
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → Fs.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes))
    (h₀ : Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) N.orientation)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hneg : IsNegativeDefinite W.orientation) {a : ℚ}
    (ha : ∀ g ∈ SingularCochain.oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
      (∀ t : unitInterval, (l t : M.carrier) = T 0 (2 * Real.pi * t, 1)) →
      (∀ t : unitInterval,
        (m t : M.carrier) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      g (ofPath l) = a * g (ofPath m))
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1}
    {T' : Knot.Tube K'} {F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N.carrier N.orientation}
    (hB : F₁.coreCircle = coreCircle (highFoot φ κ' b))
    (hmer : ∀ (c : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (c * Complex.I) →
      F₁.h (c, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
        crossMap φ κ κ' (Fs.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1,
      W.outEnd (γ u) = cylinderMap W φ κ κ' b C ((longitudeLoop Fs u : M.carrier), 1))
    {A : singularChain W.carrier 2}
    (hA : A ∈ singularChainsIn W.carrier (range (cylinderMap W φ κ κ' b C)) 2)
    (hAb : singularChainBoundary W.carrier 2 A = Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1) :
    0 < a ∧ ∀ t : Manifold.VectorFieldClass (𝓡 3) M.carrier,
      (∃ (s : SpinCStructure W.orientation) (t' : _),
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t ∧
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t') →
    ∃ (Tn : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ),
      (∀ C : ℚ, {k | C ≤ R k}.Finite) ∧
      (∀ (s : SpinCStructure W.orientation) t' q,
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
        IsChernSquare W.orientation s q → ∃ k, t' = Tn k ∧ (q + 1) / 4 = R k) ∧
      ∀ (I : Set ℤ) (l₀ : ℚ) (ε : ℤˣ) (s : ℤ → SpinCStructure W.orientation)
        (t' : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier), (0 : ℤ) ∈ I →
        (∀ i ∈ I, RestrictsTo M.orientation (fun x => W.inCollar (0, x)) (s i) t ∧
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) (s i) (t' i) ∧
          HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A (s i)
            (l₀ + 2 * ((ε : ℤ) * i : ℤ))) →
        ∃ k₀ : ℤ, ∀ i ∈ I, t' i = Tn (k₀ + ε * i) ∧
          turnDegree a (l₀ + 2 * ((ε : ℤ) * i : ℤ)) = R (k₀ + ε * i) ∧
          ∀ q, IsChernSquare W.orientation (s i) q → (q + 1) / 4 = R (k₀ + ε * i) := by
  refine ⟨framing_pos hS hM hN h₀ hTS hneg ha, ?_⟩
  obtain ⟨FM⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace M.orientation
  obtain ⟨FN⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace N.orientation
  set D := traceModelOfFlow S FM FN
  obtain ⟨hlo, hup⟩ := isPositive_traceModelOfFlow S FM FN
  have hrange : D.across '' D.coreᶜ = F₁.coreCircleᶜ :=
    (image_across_traceModelOfFlow S FM FN).trans (by rw [hB])
  have hfootM := fun y : M.carrier => ((traceModelOfFlow_inEnd S FM FN y).imp_right fun h =>
    (⟨h.1, h.2.1⟩ : D.lower.base (W.inEnd y) = y ∧ D.lower.time (W.inEnd y) = 0))
  have hfootN := fun y : N.carrier => ((traceModelOfFlow_outEnd S FM FN y).imp_right fun h =>
    (⟨h.1, h.2.1⟩ : D.upper.base (W.outEnd y) = y ∧ D.upper.time (W.outEnd y) = 0))
  obtain ⟨C₀, hC₀⟩ := exists_annulusChain
  have hband := TraceModel.hasTraceValue_band_iff hS hfootM hfootN hM hN hrange
    (S.meridianBack_eq_longitude FM FN hlow hrange hmer)
    (fun u σ => traceModelOfFlow_cylinder S FM FN (_, σ)) hγ hA hAb hC₀
  intro t hsome
  refine exists_traceNumbering hS hM hN (framing_pos hS hM hN h₀ hTS hneg ha)
    (fun g hg => apply_longitude_eq_of_tube hTS ha hg) hγ hA hAb t ?_ hsome
  intro σ σ' Λ Λ' hσ hσ' hv hv'
  refine TraceModel.exists_sub_eq_two_mul_of_restrictsTo (isRegular_traceModelOfFlow S FM FN) hlo
    hup hfootM hfootN
    (FloerAnalysis.isEndFrame_inEnd W 0 (FloerAnalysis.isPositiveFrame_frameMap FM))
    (κ := coordEquiv) (fun y u => ?_) (fun y => ?_) hM hN
    (interior_core_traceModelOfFlow S FM FN) hrange (a := 0) (fun E hE => ?_) hC₀ hσ hσ'
    ((hband σ Λ).1 hv) ((hband σ' Λ').1 hv')
  · rw [CorrectionTermInvariance.halfLine_zero]
    exact (traceModelOfFlow_inEnd S FM FN y).2.2.2.2 u
  · rw [CorrectionTermInvariance.halfLine_zero]
    exact (traceModelOfFlow_inEnd S FM FN y).2.2.2.1
  · exact traceModelOfFlow_lines S FM FN (z₀ := F₁.h (0 + π, 0)) (hB ▸ ⟨0 + π, rfl⟩) E hE

end FloerTheory.NegativeDefinite

end
