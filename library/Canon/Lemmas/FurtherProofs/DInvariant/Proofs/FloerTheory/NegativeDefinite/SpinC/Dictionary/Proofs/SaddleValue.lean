import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Proofs.SaddleShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.Proofs.MiddleNumber

/-!
# The number of glued fields from the middle circles

The number of a structure on the trace of a saddle flow is read on a chain of the cylinder over the
longitude, or on the band over the meridian circle of the outgoing filling carried back.  Of the
middle circles of a frame on the two fillings only the last has a number, which is that one; so a
weighted sum of the numbers of the middle circles is the number times the last weight.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.hasTraceValue_of_bandNumber`:
  from the band.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.hasTraceValue_of_sum_middle`:
  from the middle circles.
-/

open Set Function Metric AlgebraicTopology SingularSimplex Manifold3 Manifold3.TunnelFilling
  FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery
  FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Diag

open Canon (coreCircle)

open FurtherProofs.DInvariant.FloerAnalysis (planeIso)
open FloerAnalysis (SpinCStructure)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

open SpinC TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {F₁ : Filling oY T 1 1 0 1 N.carrier N.orientation}

/-- **The number from the band.**  If every choice of cochains reads `Λ` on the band over the
meridian circle carried back, the number of the structure is `Λ`. -/
theorem IsSaddleFlow.hasTraceValue_of_bandNumber (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
    (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
    (FN : InstantonFloer.Closed.OrientedFrame N.orientation)
    {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2} (hlow : IsLowSphere φ κ b Fs)
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes))
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hmer : ∀ (c : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (c * Complex.I) →
      F₁.h (c, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
        crossMap φ κ κ' (Fs.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)))
    (hrange : (traceModelOfFlow S FM FN).across '' (traceModelOfFlow S FM FN).coreᶜ =
      F₁.coreCircleᶜ)
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1,
      W.outEnd (γ u) = cylinderMap W φ κ κ' b C ((longitudeLoop Fs u : M.carrier), 1))
    {A : singularChain W.carrier 2}
    (hA : A ∈ singularChainsIn W.carrier (range (cylinderMap W φ κ κ' b C)) 2)
    (hAb : singularChainBoundary W.carrier 2 A = Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    {P : FloerAnalysis.AlmostComplexPair W.orientation} {Λ : ℚ}
    (hval : ∀ (ψ : singularCochain W.carrier ℚ 2) (η : singularCochain P.Pairs ℚ 1)
      (ζM : singularCochain M.carrier ℚ 1) (ξ : singularCochain N.carrier ℚ 1)
      (B : singularChain (unitInterval × Circle) 2),
      singularCoboundary ℚ W.carrier ℚ 2 ψ = 0 → IsPairPrimitive P ψ η →
      singularCoboundary ℚ M.carrier ℚ 1 ζM = singularCochainMap ℚ ℚ 2 W.inEnd ψ →
      singularCoboundary ℚ N.carrier ℚ 1 ξ = singularCochainMap ℚ ℚ 2 W.outEnd ψ →
      singularChainBoundary _ 2 B = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
        Finsupp.single (ofPath (loopPath (annulusRim 0))) 1 →
      (traceModelOfFlow S FM FN).bandNumber ψ ζM ξ B (TraceModel.meridianBack hrange 0 one_pos)
        (TraceModel.meridianBack_notMem hrange 0 one_pos) = Λ) :
    HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A P.spinC Λ := by
  set D := traceModelOfFlow S FM FN
  obtain ⟨B, hB⟩ := exists_annulusChain
  have hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0 := fun y =>
    ⟨(traceModelOfFlow_inEnd S FM FN y).1, (traceModelOfFlow_inEnd S FM FN y).2.1,
      (traceModelOfFlow_inEnd S FM FN y).2.2.1⟩
  have hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0 := fun y =>
    ⟨(traceModelOfFlow_outEnd S FM FN y).1, (traceModelOfFlow_outEnd S FM FN y).2.1,
      (traceModelOfFlow_outEnd S FM FN y).2.2.1⟩
  refine (TraceModel.hasTraceValue_band_iff hS hfootM hfootN hM hN hrange
    (S.meridianBack_eq_longitude FM FN hlow hrange hmer)
    (fun u σ => traceModelOfFlow_cylinder S FM FN (_, σ)) hγ hA hAb hB P.spinC Λ).2 ?_
  set f := TraceModel.meridianCircle F₁ 0 1
  set l := TraceModel.meridianBack hrange 0 one_pos
  have hl := TraceModel.meridianBack_notMem hrange 0 one_pos
  have hrims : (D.band l hl).comp (annulusRim 0) = W.inEnd.comp l ∧
      (D.band l hl).comp (annulusRim 1) = W.outEnd.comp f := by
    refine ⟨ContinuousMap.ext fun z => ?_, ContinuousMap.ext fun z => ?_⟩
    · show D.lower.point (((0 : unitInterval) : ℝ) * _) _ = _
      rw [Set.Icc.coe_zero, zero_mul]
      exact (TraceModel.band_ends hrange hfootM hfootN
        (TraceModel.meridianCircle_notMem F₁ 0 one_pos z)).1
    · show D.lower.point (((1 : unitInterval) : ℝ) * _) _ = _
      rw [Set.Icc.coe_one, one_mul]
      exact (TraceModel.band_ends hrange hfootM hfootN
        (TraceModel.meridianCircle_notMem F₁ 0 one_pos z)).2
  have hbd : singularChainBoundary W.carrier 2 (singularChainPush 2 (D.band l hl) B) =
      Finsupp.single (seg (W.outEnd.comp (circleLoop f)) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp (circleLoop l)) 0 1) 1 := by
    rw [TraceModel.boundary_push_annulus hB, hrims.1, hrims.2,
      show W.outEnd.comp (circleLoop f) = circleLoop (W.outEnd.comp f) from rfl,
      show W.inEnd.comp (circleLoop l) = circleLoop (W.inEnd.comp l) from rfl,
      seg_circleLoop, seg_circleLoop]
  obtain ⟨Λ', h'⟩ := exists_hasTraceValue hM hN (circleLoop f) (circleLoop l)
    (singularChainPush 2 (D.band l hl) B) P.spinC
  obtain ⟨ψ, η, ζM, ξ, hψ, hη, hζM, hξ, e⟩ := h'.exists_pairPrimitive hM hN hbd
  have hf : D.acrossLoop l hl = f := ContinuousMap.ext fun z =>
    (TraceModel.backPoint_spec hrange (TraceModel.meridianCircle_notMem F₁ 0 one_pos z)).2
  have h := hval ψ η ζM ξ B hψ hη hζM hξ hB
  rw [TraceModel.bandNumber, hf] at h
  rwa [← h, ← e]

variable {p₀ q₀ r₀ s₀ : ℤ} {F₀ : Filling oY T p₀ q₀ r₀ s₀ M.carrier M.orientation}

/-- **The number from the middle circles.**  If the numbers of the middle circles, weighted by
`pc`, always sum to `Λ`, the number of the structure is `Λ` over the last weight. -/
theorem IsSaddleFlow.hasTraceValue_of_sum_middle (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
    (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
    (FN : InstantonFloer.Closed.OrientedFrame N.orientation)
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
    (hcore : F₀.coreCircle = coreCircle (lowFoot φ κ b))
    (hcross : ∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1,
      W.outEnd (γ u) = cylinderMap W φ κ κ' b C ((longitudeLoop Fs u : M.carrier), 1))
    {A : singularChain W.carrier 2}
    (hA : A ∈ singularChainsIn W.carrier (range (cylinderMap W φ κ κ' b C)) 2)
    (hAb : singularChainBoundary W.carrier 2 A = Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    -- the surface
    {n : ℕ} {χ : Fin n → EuclideanSpace ℝ (Fin 3) → Y} (hχ : IsTunnelCharts T.closedTube χ)
    {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [CompactSpace X₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X₀] [IsManifold (𝓡 2) ∞ X₀]
    {oX : Manifold.Orientation (𝓡 2) X₀} {Col : X₀ × ℝ → Y}
    (hCol : SurfaceCollar oY T χ oX Col) {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]
    [RiemannSurface S₀] [CompactSpace S₀] [Nonempty S₀] (Φ : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X₀)
    {a₀ θ₀ R : ℝ} {F : TriangleFrame S₀ n}
    (H : IsTriangleCoordinates T χ (level Col ∘ Φ) a₀ θ₀ R F.band F.torus) (hFR : F.radius ≤ R)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) {ιM : C(S₀, M.carrier)}
    (hι : ∀ x, ιM x = (F₀.extend ∘ level Col ∘ Φ) x)
    (hoff : ∀ x, ιM x ∉ (traceModelOfFlow S FM FN).core)
    (hc : ∀ i, Continuous (F.middleSystem hε hε' i))
    -- the weights
    {P : FloerAnalysis.AlmostComplexPair W.orientation} {pc : Fin (n + 1) → ℤ}
    (hpc : pc (Fin.last n) ≠ 0) {Λ : ℚ}
    (hval : ∀ (ψ : singularCochain W.carrier ℚ 2) (η : singularCochain P.Pairs ℚ 1)
      (ζM : singularCochain M.carrier ℚ 1) (ξ : singularCochain N.carrier ℚ 1)
      (B : singularChain (unitInterval × Circle) 2),
      singularCoboundary ℚ W.carrier ℚ 2 ψ = 0 → IsPairPrimitive P ψ η →
      singularCoboundary ℚ M.carrier ℚ 1 ζM = singularCochainMap ℚ ℚ 2 W.inEnd ψ →
      singularCoboundary ℚ N.carrier ℚ 1 ξ = singularCochainMap ℚ ℚ 2 W.outEnd ψ →
      singularChainBoundary _ 2 B = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
        Finsupp.single (ofPath (loopPath (annulusRim 0))) 1 →
      ∑ i, (pc i : ℚ) * (traceModelOfFlow S FM FN).bandNumber ψ ζM ξ B
        (ιM.comp ⟨F.middleSystem hε hε' i, hc i⟩) (fun _ => hoff _) = Λ) :
    HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A P.spinC
      (Λ / pc (Fin.last n)) := by
  set D := traceModelOfFlow S FM FN with hD
  have hDc : D.core = F₀.coreCircle := (traceModelOfFlow_core S FM FN).trans hcore.symm
  have hoff₀ : ∀ y, F₀.e y ∉ D.core := fun y => by
    rw [hDc]
    rintro ⟨v, hv⟩
    exact SurgeryData.core_notMem_range F₀.isOpenEmbedding.isInducing
      (fun _ : Fin 1 => F₀.contMDiff_h.continuous) F₀.glue' 0 v ⟨y, hv.symm⟩
  have hrange : D.across '' D.coreᶜ = F₁.coreCircleᶜ :=
    (image_across_traceModelOfFlow S FM FN).trans (by rw [hB])
  refine S.hasTraceValue_of_bandNumber FM FN hlow hS hM hN hmer hrange hγ hA hAb
    fun ψ η ζM ξ B hψ hη hζM hξ hB' => ?_
  rw [← hval ψ η ζM ξ B hψ hη hζM hξ hB', Finset.sum_eq_single (Fin.last n) (fun i _ hi => ?_)
    fun hi => absurd (Finset.mem_univ _) hi, eq_div_iff (Int.cast_ne_zero.2 hpc), mul_comm]
  all_goals
    rw [TraceModel.bandNumber_middleSystem
      (fun y => ⟨(traceModelOfFlow_inEnd S FM FN y).1, (traceModelOfFlow_inEnd S FM FN y).2.1,
        (traceModelOfFlow_inEnd S FM FN y).2.2.1⟩)
      (fun y => ⟨(traceModelOfFlow_outEnd S FM FN y).1, (traceModelOfFlow_outEnd S FM FN y).2.1,
        (traceModelOfFlow_outEnd S FM FN y).2.2.1⟩)
      hψ hζM hξ hB' hDc
      (fun y => (traceModelOfFlow_across S FM FN (hoff₀ y)).trans (hcross y).symm)
      hrange hχ hCol Φ H hFR hε hε' hr hι hoff hc]
  · rw [if_pos rfl]
  · rw [if_neg hi, mul_zero]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
