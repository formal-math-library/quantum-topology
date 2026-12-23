import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Proofs.SaddleValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep

/-!
# The structure of a member

The corners of a triangle are read from the lifts of its edges, so the two generators of a member
are the ends of its lower arcs.  If glued fields of their classes have numbers on the middle
circles that, weighted by the jumps, always sum to `L`, their structure restricts to the classes
and its number on the longitude is `L` over the last jump.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.corners_of_boundaryLifts`: the two corners.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_structure_of_member`: the structure.
-/

open scoped Manifold ContDiff Real

open Set Function Metric AlgebraicTopology SingularSimplex HeegaardFloer HeegaardFloer.CurveFamily
  Manifold3 FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
  FloerAnalysis.Winding FloerAnalysis.Diag

open Canon (coreCircle)

open FloerTheory.NegativeDefinite.TraceSquare
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare FloerTheory.NegativeDefinite.SpinC
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **The corners of a triangle from the lifts of its edges.** -/
theorem corners_of_boundaryLifts {S : Type} [TopologicalSpace S] {d : ℕ}
    {b c : Fin d → Circle → S} {Ta Tb Tc : Set (SymmetricProductSpace S d)}
    {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle Ta Tb Tc x y v u) {vb vc : Fin d → ℝ → ℝ}
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) (hvc : IsBoundaryLift c u (π / 2) π vc) :
    SymmetricProductSpace.mk (fun k => b k (Circle.exp (vb k (3 * π / 2)))) = x ∧
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (vc k (π / 2)))) = v := by
  have hπ := Real.pi_pos
  have e₁ : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi]
    simp
  have e₂ : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hn : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz => by simp [hz]
  constructor
  · rw [hvb.2 _ ⟨by linarith, le_rfl⟩, e₁, diskExtension, dif_pos (hn _ (by simp))]
    exact hu.1 _ rfl
  · rw [hvc.2 _ ⟨le_rfl, by linarith⟩, e₂, diskExtension, dif_pos (hn _ (by simp))]
    exact hu.2.2.1 _ rfl

variable {M N : BordismB.ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
  {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {V : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p₀ : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1}
  {T' : Knot.Tube K'} {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {n : ℕ} {F : TriangleFrame S n} {a : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q K : Set S} {circ : S → Fin (n + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (n + 1) 0 0}

/-- **The structure of a member.**  If the glued fields of the classes of a member restrict to
them and their numbers on the middle circles, weighted by jumps whose last is not zero, sum to
`L`, a structure over the classes has the number `L` over the last jump. -/
theorem exists_structure_of_member
    -- the trace
    (hflow : IsSaddleFlow W ι φ V b p₀ κ κ' oU C C') (hlow : IsLowSphere φ κ b Fs)
    (hW : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes))
    (F₀ : Filling oY T' 0 1 (-1) 0 M.carrier M.orientation)
    (F₁ : Filling oY T' 1 1 0 1 N.carrier N.orientation)
    (hcore : F₀.coreCircle = coreCircle (lowFoot φ κ b))
    (hcross : ∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y))
    (hB : F₁.coreCircle = coreCircle (highFoot φ κ' b))
    (hmer : ∀ (c : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (c * Complex.I) →
      F₁.h (c, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
        crossMap φ κ κ' (Fs.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ r ∈ Icc (0 : ℝ) 1,
      W.outEnd (γ r) = cylinderMap W φ κ κ' b C ((longitudeLoop Fs r : M.carrier), 1))
    {A : singularChain W.carrier 2}
    (hA : A ∈ singularChainsIn W.carrier (range (cylinderMap W φ κ κ' b C)) 2)
    (hAb : singularChainBoundary W.carrier 2 A = Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
    (FN : InstantonFloer.Closed.OrientedFrame N.orientation)
    -- the surface
    {χ : Fin n → EuclideanSpace ℝ (Fin 3) → Y}
    (hχ : Manifold3.TunnelFilling.IsTunnelCharts T'.closedTube χ) {X₀ : Type} [TopologicalSpace X₀]
    [T2Space X₀] [CompactSpace X₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X₀]
    [IsManifold (𝓡 2) ∞ X₀] {oX : Manifold.Orientation (𝓡 2) X₀} {Col : X₀ × ℝ → Y}
    (hCol : SurfaceCollar oY T' χ oX Col) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X₀) {a₀ θ₀ R : ℝ}
    (H : IsTriangleCoordinates T' χ (level Col ∘ Φ) a₀ θ₀ R F.band F.torus) (hFR : F.radius ≤ R)
    {ιM : C(S, M.carrier)} (hι : ∀ x, ιM x = (F₀.extend ∘ level Col ∘ Φ) x)
    (hoff : ∀ x, ιM x ∉ (traceModelOfFlow hflow FM FN).core)
    -- the frame
    (h : IsPush F a w) (ha : 0 < a) {m j : ℕ} (hm : m ≤ a)
    {hs : (h.frame ha hm).IsSmall Q K circ lo up ch q hε hε'}
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hm).quadruple hs hS hc)}
    {hz : pushPoint F w a j ∈ Δ.marked}
    (hcc : ∀ i, Continuous ((h.frame ha hm).middleSystem hε hε' i))
    {d₀ : IsComplexHeegaardDiagram M.orientation (n + 1) 1 (F₀.lowerBody χ) (F₀.upperBody χ)
      (fun k : Fin (n + 1 + 1 - 1) => (F₀.extend ∘ (level Col ∘ Φ)) ∘
        ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) => (F₀.extend ∘ (level Col ∘ Φ)) ∘
        ((h.frame ha hm).quadruple hs hS hc).curve 1 k)
      (fun _ => (F₀.extend ∘ (level Col ∘ Φ)) (pushPoint F w a j))
      (F₀.extend ∘ (level Col ∘ Φ))}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1) → ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram N.orientation (n + 1) 1 (F₁.lowerBody χ) (F₁.upperBody χ)
      (fun k : Fin (n + 1 + 1 - 1) => (F₁.extend ∘ (level Col ∘ Φ)) ∘
        ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) => (F₁.extend ∘ (level Col ∘ Φ)) ∘
        ((h.frame ha hm).quadruple hs hS hc).curve 2 k)
      (fun _ => (F₁.extend ∘ (level Col ∘ Φ)) (pushPoint F w a j))
      (F₁.extend ∘ (level Col ∘ Φ))}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2) → ∀ z, u z = u 0}
    -- the weights
    {pc : Fin (n + 1) → ℤ} (hpc : pc (Fin.last n) ≠ 0)
    -- the member
    (x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator)
    {p v : SymmetricProductSpace S (n + 1)} (hxp : x.1 = p)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (n + 1))}
    (hu : IsWhitneyTriangle (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p ((h.frame ha hm).topFirst ε) v u)
    {vb vc : Fin (n + 1) → ℝ → ℝ}
    (hvb : IsBoundaryLift (h.frame ha hm).meridianSystem u π (3 * π / 2) vb)
    (hvc : IsBoundaryLift ((h.frame ha hm).middleSystem hε hε') u (π / 2) π vc)
    {i : Equiv.Perm (Fin (n + 1))} {α β φb : Fin (n + 1) → ℝ}
    (hφb : ∀ k, vb k (3 * π / 2) = φb k)
    (hα : ∀ k, (h.frame ha hm).lower (i k) (Circle.exp (α k)) =
      (h.frame ha hm).meridianSystem k (Circle.exp (φb k)))
    (hβ : ∀ k, (h.frame ha hm).lower (i k) (Circle.exp (β k)) =
      (h.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k (π / 2))))
    {L : ℚ}
    (hval : ∀ (sx : Manifold.VectorFieldClass (𝓡 3) M.carrier)
      (sy : Manifold.VectorFieldClass (𝓡 3) N.carrier),
      (∃ q : Fin (n + 1) → S, SymmetricProductSpace.mk q =
          SymmetricProductSpace.mk (fun k => (h.frame ha hm).lower (i k) (Circle.exp (α k))) ∧
        IsGeneratorSpinClass (F₀.lowerBody χ) (F₀.upperBody χ)
          (fun k => (F₀.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).lower k)
          (fun k => (F₀.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).meridianSystem k)
          ((F₀.extend ∘ level Col ∘ Φ) (pushPoint F w a j))
          ((F₀.extend ∘ level Col ∘ Φ) ∘ q) sx) →
      (∃ q : Fin (n + 1) → S, SymmetricProductSpace.mk q =
          SymmetricProductSpace.mk (fun k => (h.frame ha hm).lower (i k) (Circle.exp (β k))) ∧
        IsGeneratorSpinClass (F₁.lowerBody χ) (F₁.upperBody χ)
          (fun k => (F₁.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).lower k)
          (fun k => (F₁.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).middleSystem hε hε' k)
          ((F₁.extend ∘ level Col ∘ Φ) (pushPoint F w a j))
          ((F₁.extend ∘ level Col ∘ Φ) ∘ q) sy) →
      ∃ S₀ : AlmostComplexPair W.orientation,
        RestrictsTo M.orientation (fun q => W.inCollar (0, q)) S₀.spinC sx ∧
        RestrictsTo N.orientation (fun q => W.outCollar (0, q)) S₀.spinC sy ∧
        ∀ (ψ : singularCochain W.carrier ℚ 2) (η : singularCochain S₀.Pairs ℚ 1)
          (ζM : singularCochain M.carrier ℚ 1) (ξ : singularCochain N.carrier ℚ 1)
          (Z : singularChain (unitInterval × Circle) 2),
          singularCoboundary ℚ W.carrier ℚ 2 ψ = 0 → IsPairPrimitive S₀ ψ η →
          singularCoboundary ℚ M.carrier ℚ 1 ζM = singularCochainMap ℚ ℚ 2 W.inEnd ψ →
          singularCoboundary ℚ N.carrier ℚ 1 ξ = singularCochainMap ℚ ℚ 2 W.outEnd ψ →
          singularChainBoundary _ 2 Z = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
            Finsupp.single (ofPath (loopPath (annulusRim 0))) 1 →
          ∑ k, (pc k : ℚ) * (traceModelOfFlow hflow FM FN).bandNumber ψ ζM ξ Z
            (ιM.comp ⟨(h.frame ha hm).middleSystem hε hε' k, hcc k⟩) (fun _ => hoff _) = L)
    (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) (s' : Manifold.VectorFieldClass (𝓡 3) N.carrier)
    (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator)
    (hx : x ∈ (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).spinGenerators s) (hy₁ : y.1 = v)
    (hy : y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).spinGenerators s') :
    ∃ S₁ : SpinCStructure W.orientation,
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
      SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
        (L / pc (Fin.last n)) := by
  obtain ⟨hcx, hcv⟩ := corners_of_boundaryLifts hu hvb hvc
  obtain ⟨qx, hqx, hsx⟩ := hx
  obtain ⟨qy, hqy, hsy⟩ := hy
  obtain ⟨S₀, h₁, h₂, hsum⟩ := hval s s'
    ⟨qx, (hqx.trans (hxp.trans hcx.symm)).trans (congrArg _ (funext fun k => by
      rw [hφb k, ← hα k])), hsx⟩
    ⟨qy, (hqy.trans (hy₁.trans hcv.symm)).trans (congrArg _ (funext fun k => (hβ k).symm)), hsy⟩
  exact ⟨_, h₁, h₂, hflow.hasTraceValue_of_sum_middle (F := h.frame ha hm) FM FN hlow hW hM hN hB
    hmer hcore hcross hγ hA hAb hχ hCol Φ H
    (show w ≤ R by linarith [h.le_radius, h.pos]) hε hε' hs.le_radius hι hoff hcc hpc hsum⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
