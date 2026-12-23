import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTermInvariance.CobordismBordism
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.TwoHandleTrace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Proofs.Shift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.TraceModelFlow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.InstantonFloer.Closed.Proofs.FrameExists

/-!
# The shift of the numbers on the trace of a saddle flow

On the trace of a saddle flow the longitude of the framed low sphere is the meridian circle of the
filling of the outgoing end carried back, so the shift of the numbers applies: a pair of structures
over one pair of ends with numbers `L₁`, `L₂` moves the number of every structure over the same
incoming class by any multiple of `L₁ - L₂`, keeping its restrictions.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.meridianBack_eq_longitude`:
  the longitude.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.exists_shift`: the shift.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.exists_shift_of_pair`: the
  shift by twice `a j`.
-/

open Set Function Metric AlgebraicTopology SingularSimplex

open Canon (coreCircle)

open FurtherProofs.DInvariant.FloerAnalysis (planeIso)
open FloerAnalysis (RestrictsTo SpinCStructure)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

open SpinC _root_.FloerTheory.NegativeDefinite.SpinC TraceSquare
  _root_.FloerTheory.NegativeDefinite.TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1}
  {T' : Knot.Tube K'} {F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N.carrier N.orientation}

/-- **The longitude is the meridian circle carried back.** -/
theorem IsSaddleFlow.meridianBack_eq_longitude (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
    (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
    (FN : InstantonFloer.Closed.OrientedFrame N.orientation)
    {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2} (hlow : IsLowSphere φ κ b Fs)
    (hrange : (traceModelOfFlow S FM FN).across '' (traceModelOfFlow S FM FN).coreᶜ =
      F₁.coreCircleᶜ)
    (hmer : ∀ (c : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (c * Complex.I) →
      F₁.h (c, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
        crossMap φ κ κ' (Fs.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩))) (u : ℝ) :
    TraceModel.meridianBack hrange 0 one_pos (Circle.exp (2 * π * u)) =
      (longitudeLoop Fs u : M.carrier) := by
  set D := traceModelOfFlow S FM FN
  have hy : (longitudeLoop Fs u : M.carrier) ∉ D.core := by
    rw [traceModelOfFlow_core, ← IsSaddleFlow.core_eq hlow]
    rintro ⟨w, hw⟩
    exact (longitudeLoop Fs u).2 ⟨_, by simp, hw⟩
  have hh : TraceModel.meridianCircle F₁ 0 1 (Circle.exp (2 * π * u)) =
      D.across (longitudeLoop Fs u) := by
    rw [traceModelOfFlow_across S FM FN hy]
    show F₁.h (0, ((1 : ℝ) : ℂ) * (Circle.exp (2 * π * u) : ℂ)) = _
    rw [Complex.ofReal_one, one_mul, Circle.coe_exp, ← FloerAnalysis.planeIso_eq_exp
      (u := (circlePoint u : EuclideanSpace ℝ (Fin 2))) (t := 2 * π * u)
      (by simp [coe_circlePoint]) (by simp [coe_circlePoint])]
    exact hmer 0 (circlePoint u) (circlePoint 0)
      (FloerAnalysis.planeIso_eq_exp (by simp [circlePoint_zero]) (by simp [circlePoint_zero]))
  show D.backPoint (TraceModel.meridianCircle F₁ 0 1 (Circle.exp (2 * π * u))) = _
  rw [hh]
  exact TraceModel.base_point_across hy

/-- **The shift.**  Two structures over one pair of ends with numbers `L₁`, `L₂` give for every
structure over the same incoming class and every integer `w` a structure with the restrictions of
that one and number greater by `w (L₁ - L₂)`. -/
theorem IsSaddleFlow.exists_shift (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
    {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2} (hlow : IsLowSphere φ κ b Fs)
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes))
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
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
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {t₁ : Manifold.VectorFieldClass (𝓡 3) N.carrier} {σ₁ σ₂ : SpinCStructure W.orientation}
    {L₁ L₂ : ℚ}
    (hσ₁ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ₁ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ₁ t₁)
    (hσ₂ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ₂ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ₂ t₁)
    (h₁ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ₁ L₁)
    (h₂ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ₂ L₂)
    {t' : Manifold.VectorFieldClass (𝓡 3) N.carrier} {σ : SpinCStructure W.orientation} {Λ : ℚ}
    (hσM : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ t)
    (hσN : RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ t')
    (hΛ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ Λ) (w : ℤ) :
    ∃ σ' : SpinCStructure W.orientation,
      RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ' t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ' t' ∧
      HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ' (Λ + w * (L₁ - L₂)) := by
  obtain ⟨FM⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace M.orientation
  obtain ⟨FN⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace N.orientation
  obtain ⟨hlo, hup⟩ := isPositive_traceModelOfFlow S FM FN
  have hrange : (traceModelOfFlow S FM FN).across '' (traceModelOfFlow S FM FN).coreᶜ =
      F₁.coreCircleᶜ := (image_across_traceModelOfFlow S FM FN).trans (by rw [hB])
  refine TraceModel.exists_restrictsTo_add_mul hS (isRegular_traceModelOfFlow S FM FN) hlo hup
    (fun y => ⟨(traceModelOfFlow_inEnd S FM FN y).1, (traceModelOfFlow_inEnd S FM FN y).2.1,
      (traceModelOfFlow_inEnd S FM FN y).2.2.1⟩)
    (fun y => ⟨(traceModelOfFlow_outEnd S FM FN y).1, (traceModelOfFlow_outEnd S FM FN y).2.1,
      (traceModelOfFlow_outEnd S FM FN y).2.2.1⟩)
    (FloerAnalysis.isEndFrame_inEnd W 0 (FloerAnalysis.isPositiveFrame_frameMap FM))
    (κ := coordEquiv) (κ' := coordEquiv) (fun y u => ?_) (fun y => ?_)
    (FloerAnalysis.isEndFrame_outEnd W 0 (FloerAnalysis.isPositiveFrame_frameMap FN))
    (fun y u => ?_) (fun y => ?_) hM hN
    (interior_core_traceModelOfFlow S FM FN) hrange
    (S.meridianBack_eq_longitude FM FN hlow hrange hmer)
    (fun u σ => traceModelOfFlow_cylinder S FM FN (_, σ)) hγ hA hAb hσ₁ hσ₂ h₁ h₂ hσM hσN hΛ w
  · rw [CorrectionTermInvariance.halfLine_zero]
    exact (traceModelOfFlow_inEnd S FM FN y).2.2.2.2 u
  · rw [CorrectionTermInvariance.halfLine_zero]
    exact (traceModelOfFlow_inEnd S FM FN y).2.2.2.1
  · rw [CorrectionTermInvariance.halfLine_zero]
    exact (traceModelOfFlow_outEnd S FM FN y).2.2.2.2 u
  · rw [CorrectionTermInvariance.halfLine_zero]
    exact (traceModelOfFlow_outEnd S FM FN y).2.2.2.1

/-- **The shift by twice the framing times the jump.**  A pair over one pair of ends with numbers
`τ l₁ / j` and `τ l₂ / j`, where `l₁ - l₂ = ±2 q` and `a j² = -q`, moves the numbers of all
structures over the same incoming class by the multiples of `2 a j`. -/
theorem IsSaddleFlow.exists_shift_of_pair (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
    {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2} (hlow : IsLowSphere φ κ b Fs)
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes))
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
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
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    {aF : ℚ} {j qP : ℤ} (hj : j ≠ 0) (hsq : aF * (j : ℚ) ^ 2 = -qP) {τ e : ℤˣ} {l₁ l₂ : ℤ}
    (hl : l₁ - l₂ = 2 * e * qP)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {t₁ : Manifold.VectorFieldClass (𝓡 3) N.carrier} {σ₁ σ₂ : SpinCStructure W.orientation}
    (hσ₁ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ₁ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ₁ t₁)
    (hσ₂ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ₂ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ₂ t₁)
    (h₁ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ₁
      (((τ : ℤ) : ℚ) * l₁ / j))
    (h₂ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ₂
      (((τ : ℤ) : ℚ) * l₂ / j))
    {t' : Manifold.VectorFieldClass (𝓡 3) N.carrier} {σ : SpinCStructure W.orientation} {Λ : ℚ}
    (hσM : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ t)
    (hσN : RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ t')
    (hΛ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ Λ) (w : ℤ) :
    ∃ σ' : SpinCStructure W.orientation,
      RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ' t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ' t' ∧
      HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ'
        (Λ + 2 * (aF * j) * w) := by
  obtain ⟨σ', h', h'', hv⟩ := S.exists_shift hlow hS hM hN hB hmer hγ hA hAb hσ₁ hσ₂ h₁ h₂ hσM hσN
    hΛ (-(((τ * e : ℤˣ) : ℤ) * w))
  refine ⟨σ', h', h'', ?_⟩
  convert hv using 1
  have hu : ∀ u : ℤˣ, ((u : ℤ) : ℚ) ^ 2 = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have hj' : (j : ℚ) ≠ 0 := Int.cast_ne_zero.2 hj
  have hl' : (l₁ : ℚ) - l₂ = 2 * ((e : ℤ) : ℚ) * qP := by exact_mod_cast hl
  rw [← sub_div, ← mul_sub, hl']
  push_cast [Units.val_mul]
  field_simp
  linear_combination (2 * (w : ℚ)) * hsq +
    2 * (w : ℚ) * qP * ((((e : ℤ) : ℚ) ^ 2) * hu τ + hu e)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
