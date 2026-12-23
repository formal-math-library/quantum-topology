import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.TurnStructures
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Classes.Proofs.TurnDifference
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Proofs.SaddleShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.LeastJump

/-!
# The shift of the numbers at a turn

At a turn of a pushed frame of a saddle trace let `P` have least jump `j` at the middle circle and
coefficient `p` at the meridian one.  Members at one generator whose middle edges are `p` turns
apart have joined third vertices and values two squares of `P` apart.  So their structures have
one pair of restrictions and numbers twice `a j` apart, and every number over the class of the
generator moves by the multiples of that (Ozsváth and Szabó, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_disc_and_chernPairing_eq_of_turns`:
  the pair of members.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_shift_at_turn_of_pair`: the shift.
-/

open scoped Manifold ContDiff Real unitInterval

open Set Function Manifold Metric AlgebraicTopology SingularSimplex HeegaardFloer
  HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding

open Canon (coreCircle)

open FloerTheory.NegativeDefinite.TraceSquare
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **The pair of members.**  If the middle edges of two members of a frame are apart by `w` times
the coefficient of `P` at the last meridian, their third vertices are joined and their values
differ by `2 w` squares. -/
theorem exists_disc_and_chernPairing_eq_of_turns {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {t : ℕ} {ε : ℝ} {z : S}
    (G : TriangleFrame S t) (hε : 0 < ε) (hε' : ε ≤ 1) (ht : 0 < t)
    (hT : IsPointedTriple G.lower G.meridianSystem (G.middleSystem hε hε') z)
    (hlike : ∀ i j, j ≠ Fin.last t → algebraicIntersection (G.lower i)
      (G.middleSystem hε hε' j) = algebraicIntersection (G.lower i) (G.meridianSystem j))
    (hbc : ∀ i j, (i ≠ Fin.last t ∨ j ≠ Fin.last t) →
      algebraicIntersection (G.meridianSystem i) (G.middleSystem hε hε' j) = 0)
    (hab : (intersectionMatrix G.lower G.meridianSystem).det ≠ 0) {P : S → ℤ}
    {pa pb pc : Fin (t + 1) → ℤ} {qP : ℤ}
    (hP : HasPeriodicBoundary G.lower G.meridianSystem (G.middleSystem hε hε') z P pa pb pc)
    (hqP : HasIntersectionPairing G.lower G.meridianSystem (G.middleSystem hε hε') z P P qP)
    {x θ v v' : SymmetricProductSpace S (t + 1)} (la : Path x v) (lb : Path x θ) (lc : Path θ v)
    (la' : Path x v') (lb' : Path x θ) (lc' : Path θ v')
    (hla : ∀ r, la r ∈ torus (range ∘ G.lower))
    (hlc : ∀ r, lc r ∈ torus (range ∘ G.middleSystem hε hε'))
    (hla' : ∀ r, la' r ∈ torus (range ∘ G.lower))
    (hlc' : ∀ r, lc' r ∈ torus (range ∘ G.middleSystem hε hε'))
    (hsum : ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) la =
      Circle.displacement (ClassExistence.productMap f) lb +
        Circle.displacement (ClassExistence.productMap f) lc)
    (hsum' : ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) la' =
      Circle.displacement (ClassExistence.productMap f) lb' +
        Circle.displacement (ClassExistence.productMap f) lc') (w : ℤ)
    (hturn : ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) lb' =
      Circle.displacement (ClassExistence.productMap f) lb + pb (Fin.last t) * w *
        Circle.degree (f.comp ⟨G.meridianSystem (Fin.last t),
          hT.2.2.1.isCurveFamily.continuous (Fin.last t)⟩))
    {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (t + 1))}
    (hu : IsWhitneyTriangle (torus (range ∘ G.lower)) (torus (range ∘ G.meridianSystem))
      (torus (range ∘ G.middleSystem hε hε')) x θ v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ G.lower)) (torus (range ∘ G.meridianSystem))
      (torus (range ∘ G.middleSystem hε hε')) x θ v' u')
    {vb vb' : Fin (t + 1) → ℝ → ℝ} (hvb : IsBoundaryLift G.meridianSystem u π (3 * π / 2) vb)
    (hvb' : IsBoundaryLift G.meridianSystem u' π (3 * π / 2) vb') {m₀ m₁ : ℤ}
    (h₀ : vb' (Fin.last t) π = vb (Fin.last t) π + m₀ * (2 * π))
    (h₁ : vb' (Fin.last t) (3 * π / 2) = vb (Fin.last t) (3 * π / 2) + m₁ * (2 * π))
    {e : ℤˣ} (hw : m₁ - m₀ = pb (Fin.last t) * ((e : ℤ) * w)) :
    Nonempty (WhitneyClass (torus (range ∘ G.lower)) (torus (range ∘ G.middleSystem hε hε'))
      v v') ∧
    ∀ l l', HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ G.lower))
        (torus (range ∘ G.meridianSystem)) (torus (range ∘ G.middleSystem hε hε')) x θ v) P l →
      HasTriangleChernPairing z (Quot.mk _ ⟨u', hu'⟩ : TriangleClass (torus (range ∘ G.lower))
        (torus (range ∘ G.meridianSystem)) (torus (range ∘ G.middleSystem hε hε')) x θ v') P l' →
      l' = l + 2 * qP * ((e : ℤ) * w) := by
  classical
  have hspan := exists_span_middle G hε hε' hT.2.2.1.isCurveFamily.continuous
    hT.2.2.2.1.isCurveFamily.continuous
  obtain ⟨μ, ν, hμν⟩ := exists_outer_turns_of_periodic hT hP hspan
  obtain ⟨φ⟩ := nonempty_whitneyClass_of_middle_turns hT.1 (Or.inl (by omega))
    hT.2.1.isCurveFamily hT.2.2.1.isCurveFamily hT.2.2.2.1.isCurveFamily la lb lc hla hlc la' lb'
    lc' hla' hlc' hsum hsum' (n := Pi.single (Fin.last t) (pb (Fin.last t) * w))
    (μ := w • μ) (ν := w • ν) (fun f => by
      rw [hturn f, Finset.sum_eq_single (Fin.last t) (fun i _ hi => by
        rw [Pi.single_eq_of_ne hi, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
        Pi.single_eq_same]
      push_cast
      ring) fun f => by
      rw [Finset.sum_eq_single (Fin.last t) (fun i _ hi => by
        rw [Pi.single_eq_of_ne hi, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
        Pi.single_eq_same, mul_right_comm, hμν f]
      simp only [Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  exact ⟨⟨φ⟩, fun l l' hl hl' => chernPairing_eq_add_of_turns (by omega) hT hlike hbc hab hP hqP
    hu hu' φ hvb hvb' h₀ h₁ hw hl hl'⟩

variable {M N : BordismB.ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
  {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p₀ : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1}
  {T' : Knot.Tube K'} {F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N.carrier N.orientation}
  {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q K : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

/-- **The shift at a turn.**  Two members with one first vertex whose middle edges are one
coefficient apart and whose values are numbers of structures over `s` move all numbers over `s`
by the multiples of twice `a j`. -/
theorem exists_shift_at_turn_of_pair
    -- the trace
    (hflow : IsSaddleFlow W ι φ X b p₀ κ κ' oU C C') (hlow : IsLowSphere φ κ b Fs)
    (hW : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes))
    (hB : F₁.coreCircle = coreCircle (highFoot φ κ' b))
    (hmer : ∀ (c : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (c * Complex.I) →
      F₁.h (c, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
        crossMap φ κ κ' (Fs.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)))
    {aF : ℚ}
    (hcount : aF * (Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) : ℚ) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ r ∈ Icc (0 : ℝ) 1,
      W.outEnd (γ r) = cylinderMap W φ κ κ' b C ((longitudeLoop Fs r : M.carrier), 1))
    {A : singularChain W.carrier 2}
    (hA : A ∈ singularChainsIn W.carrier (range (cylinderMap W φ κ κ' b C)) 2)
    (hAb : singularChainBoundary W.carrier 2 A = Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    (τ : ℤˣ)
    -- the frame
    (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a) (hi : i ≤ a) (ht : 0 < t)
    (hεw : 4 * ε ≤ w) {hs : (h.frame ha hm).IsSmall Q K circ lo up ch q hε hε'}
    (hsi : (h.frame ha hi).IsSmall Q K circ lo up ch q hε hε')
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hm).quadruple hs hS hc)}
    {hz : pushPoint F w a i ∈ Δ.marked}
    {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
    {A₃ B₃ : Set M₃} {ι₃ : S → M₃} {w₃ : Fin 1 → M₃}
    {d₀ : IsComplexHeegaardDiagram M.orientation (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a i)) ι₀}
    {d₁ : IsComplexHeegaardDiagram N.orientation (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a i)) ι₁}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2) → ∀ z, u z = u 0}
    (d₃ : IsComplexHeegaardDiagram o₃ (t + 1) 1 A₃ B₃
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).longitudeSystem ε k) w₃ ι₃)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    -- the domain
    {P : S → ℤ} {pa pb pc : Fin (t + 1) → ℤ}
    (hP : HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) P pa pb pc)
    (hleast : ∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower
      (h.frame ha hm).meridianSystem ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) R
      ra rb rc → pc (Fin.last t) ∣ rc (Fin.last t))
    -- the members
    {s : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {p θ v v' : SymmetricProductSpace S (t + 1)}
    (la : Path p v) (lb : Path p θ) (lc : Path θ v)
    (la' : Path p v') (lb' : Path p θ) (lc' : Path θ v')
    (hla : ∀ r, la r ∈ torus (range ∘ (h.frame ha hm).lower))
    (hlc : ∀ r, lc r ∈ torus (range ∘ (h.frame ha hm).middleSystem hε hε'))
    (hla' : ∀ r, la' r ∈ torus (range ∘ (h.frame ha hm).lower))
    (hlc' : ∀ r, lc' r ∈ torus (range ∘ (h.frame ha hm).middleSystem hε hε'))
    (hsum : ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) la =
      Circle.displacement (ClassExistence.productMap f) lb +
        Circle.displacement (ClassExistence.productMap f) lc)
    (hsum' : ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) la' =
      Circle.displacement (ClassExistence.productMap f) lb' +
        Circle.displacement (ClassExistence.productMap f) lc')
    (hturn : ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) lb' =
      Circle.displacement (ClassExistence.productMap f) lb + pb (Fin.last t) *
        Circle.degree (f.comp ⟨(h.frame ha hm).meridianSystem (Fin.last t),
          ((h.frame ha hm).isSmoothEmbedding_meridianSystem
            (Fin.last t)).isEmbedding.continuous⟩))
    {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (t + 1))}
    (hu : IsWhitneyTriangle (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p θ v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p θ v' u')
    {vb vb' : Fin (t + 1) → ℝ → ℝ}
    (hvb : IsBoundaryLift (h.frame ha hm).meridianSystem u π (3 * π / 2) vb)
    (hvb' : IsBoundaryLift (h.frame ha hm).meridianSystem u' π (3 * π / 2) vb') {m₀ m₁ : ℤ}
    (h₀ : vb' (Fin.last t) π = vb (Fin.last t) π + m₀ * (2 * π))
    (h₁ : vb' (Fin.last t) (3 * π / 2) = vb (Fin.last t) (3 * π / 2) + m₁ * (2 * π))
    {e : ℤˣ} (hm₀₁ : m₁ - m₀ = pb (Fin.last t) * (e : ℤ))
    (hval : ∀ (s' : Manifold.VectorFieldClass (𝓡 3) N.carrier)
      (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator) (l : ℤ),
      y.1 = v →
      y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).spinGenerators s' →
      HasTriangleChernPairing (pushPoint F w a i) (Quot.mk _ ⟨u, hu⟩ :
        TriangleClass (torus (range ∘ (h.frame ha hm).lower))
          (torus (range ∘ (h.frame ha hm).meridianSystem))
          (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p θ v) P l →
      ∃ S₁ : SpinCStructure W.orientation,
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
        SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
          (((τ : ℤ) : ℚ) * l / pc (Fin.last t)))
    (hval' : ∀ (s' : Manifold.VectorFieldClass (𝓡 3) N.carrier)
      (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator) (l : ℤ),
      y.1 = v' →
      y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).spinGenerators s' →
      HasTriangleChernPairing (pushPoint F w a i) (Quot.mk _ ⟨u', hu'⟩ :
        TriangleClass (torus (range ∘ (h.frame ha hm).lower))
          (torus (range ∘ (h.frame ha hm).meridianSystem))
          (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p θ v') P l →
      ∃ S₁ : SpinCStructure W.orientation,
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
        SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
          (((τ : ℤ) : ℚ) * l / pc (Fin.last t)))
    -- a number over `s`
    {S₁ : SpinCStructure W.orientation} {s' : Manifold.VectorFieldClass (𝓡 3) N.carrier} {Λ : ℚ}
    (hS₁ : RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s)
    (hS₁' : RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s')
    (hΛ : SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁ Λ) (k : ℤ) :
    ∃ S' : SpinCStructure W.orientation,
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S' s ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S' s' ∧
      SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S'
        (Λ + 2 * (aF * pc (Fin.last t)) * k) := by
  set G := h.frame ha hm with hG
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  obtain ⟨hT, -, -, -⟩ := frame_triples (F := G) (G := h.frame ha hi) rfl rfl rfl rfl hsi
    (by linarith) (show ε ≤ w / 2 by linarith) hS hc
  have hlike := algebraicIntersection_lower_middle hs
  have hbc := fun p r =>
    algebraicIntersection_meridian_middle_eq_zero G hε hs.lt_half hs.le_radius (i := p) (j := r)
  have hpos := crossing_mul_det_mul_det_pos hs hc d₀ hM d₁ hN d₃ hM₃ hcard
  have hab : (intersectionMatrix G.lower G.meridianSystem).det ≠ 0 := right_ne_zero_of_mul hpos.ne'
  obtain ⟨qP, hqP⟩ := IsTriplyPeriodicDomain.exists_intersectionPairing
    (⟨pa, pb, pc, hP⟩ : IsTriplyPeriodicDomain _ _ _ _ P) ⟨pa, pb, pc, hP⟩
  have hpc : pc (Fin.last t) ≠ 0 := by
    obtain ⟨R, ra, rb, rc, hR, hrc⟩ := exists_periodic_det hT (Nat.succ_pos t)
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ G.lower))
        (torus (range ∘ G.meridianSystem)) (torus (range ∘ G.middleSystem hε hε')) p θ v)
      hab (Fin.last t)
    exact fun h0 => hab (by simpa [h0, hrc] using hleast R ra rb rc hR)
  have hqne : qP ≠ 0 := fun h0 => by
    have e := pairing_mul_det hT hlike hbc hqP hP hP
    rw [h0, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero, neg_eq_zero] at e
    exact e.elim (fun e' => e'.elim (left_ne_zero_of_mul hpos.ne') hpc) hpc
  have hframe : aF * (intersectionMatrix G.lower G.meridianSystem).det.natAbs =
      ((intersectionMatrix G.lower (G.middleSystem hε hε')).det.natAbs : ℚ) := by
    have e₀ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.1 hT.2.2.2.2.1 d₀
    have e₁ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.2.1 hT.2.2.2.2.2.1 d₁
    rw [(finite_and_natCard_vectorFieldClass N.orientation hN).2,
      (finite_and_natCard_vectorFieldClass M.orientation hM).2, ← e₀, ← e₁] at hcount
    exact hcount
  obtain ⟨-, hsq⟩ := square_eq_framing hT hlike hbc
    (algebraicIntersection_last G hε hs.lt_half hs.le_radius) hab hP hqP
    (square_neg_of_pos hT hlike hbc hpos hqP hqne) hframe
  obtain ⟨⟨φ₀⟩, hdiff⟩ := exists_disc_and_chernPairing_eq_of_turns G hε hε' ht hT hlike hbc hab
    hP hqP la lb lc la' lb' lc' hla hlc hla' hlc' hsum hsum' 1 (fun f => by
      rw [hturn f]; push_cast; ring) hu hu' hvb hvb' h₀ h₁ (e := e) (by rw [mul_one, hm₀₁])
  let y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator :=
    ⟨v, la.target ▸ hla 1, lc.target ▸ hlc 1⟩
  let y' : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator :=
    ⟨v', la'.target ▸ hla' 1, lc'.target ▸ hlc' 1⟩
  obtain ⟨t₁, hy, -⟩ := SpinClass.existsUnique_mem_spinGenerators
    (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁) y
  have hy' : y' ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
      hs₁).spinGenerators t₁ := (SpinClass.mem_spinGenerators_iff_joined _ hy).2 ⟨φ₀⟩
  obtain ⟨L, -, -, hL⟩ := (hT.hasQuadraticIndex (by omega)).exists_pairing
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ G.lower))
      (torus (range ∘ G.meridianSystem)) (torus (range ∘ G.middleSystem hε hε')) p θ v)
  obtain ⟨L', -, -, hL'⟩ := (hT.hasQuadraticIndex (by omega)).exists_pairing
    (Quot.mk _ ⟨u', hu'⟩ : TriangleClass (torus (range ∘ G.lower))
      (torus (range ∘ G.meridianSystem)) (torus (range ∘ G.middleSystem hε hε')) p θ v')
  have hl := (hL P ⟨_, _, _, hP⟩ (L P)).2 rfl
  have hl' := (hL' P ⟨_, _, _, hP⟩ (L' P)).2 rfl
  obtain ⟨S₂, hσ, hσ', hv⟩ := hval t₁ y _ rfl hy hl
  obtain ⟨S₃, hσ₂, hσ₂', hv'⟩ := hval' t₁ y' _ rfl hy' hl'
  exact hflow.exists_shift_of_pair hlow hW hM hN hB hmer hγ hA hAb hpc hsq (τ := τ) (e := e)
    (l₁ := L' P) (l₂ := L P) (by rw [hdiff _ _ hl hl']; ring) ⟨hσ₂, hσ₂'⟩ ⟨hσ, hσ'⟩ hv' hv
    hS₁ hS₁' hΛ k

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
