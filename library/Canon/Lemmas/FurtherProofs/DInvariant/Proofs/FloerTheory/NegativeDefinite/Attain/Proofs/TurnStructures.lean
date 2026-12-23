import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.FrameRealised
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Value
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.BordismSquare

/-!
# The structures of the trace at one turn

Let a trace of a framed circle of rational framing `a` join the fillings `M` and `N` of a pushed
frame, `a` being the number of structures of `N` over that of `M`, and let `P` be the domain of
least jump `j` at the middle circle.  When structures of the trace carry the numbers `l / j` of
members in every residue of the turns and the numbers move by twice `a j`, every class of value
`l` lies under a structure with restrictions those of its ends and `c₁² = l² / P²`, and raises
the absolute degree by `(c₁² + 1) / 4` and twice its multiplicity (Ozsváth and Szabó, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.square_eq_framing`: `a j² = -P²`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.jump_ne_zero_and_isChernSquare`: the square
  of one structure.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_structures_at_turn`: the structures
  and the degrees. -/

open scoped Manifold ContDiff Real unitInterval

open Set Function AlgebraicTopology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
  FloerAnalysis.Winding SingularSimplex

open FloerTheory.NegativeDefinite.TraceSquare
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **The square is the framing times the square of the jump**, both counting the homology. -/
theorem square_eq_framing {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} {l : Fin d} {z : S}
    (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    (hcross : algebraicIntersection (b l) (c l) = -1)
    (hab : (intersectionMatrix a b).det ≠ 0) {P : S → ℤ} {pa pb pc : Fin d → ℤ} {qP : ℤ}
    (hP : HasPeriodicBoundary a b c z P pa pb pc) (hqP : HasIntersectionPairing a b c z P P qP)
    (hneg : qP < 0) {aF : ℚ}
    (hframe : aF * (intersectionMatrix a b).det.natAbs =
      ((intersectionMatrix a c).det.natAbs : ℚ)) :
    pc l ≠ 0 ∧ aF * (pc l : ℚ) ^ 2 = -qP := by
  have e := pairing_mul_det hT hlike hbc hqP hP hP
  rw [hcross] at e
  have hp : pc l ≠ 0 := fun h => by simp [h, hneg.ne, hab] at e
  refine ⟨hp, ?_⟩
  have h2 : qP.natAbs * (intersectionMatrix a b).det.natAbs =
      (intersectionMatrix a c).det.natAbs * (pc l).natAbs ^ 2 := by
    simpa [Int.natAbs_mul, sq, mul_assoc] using congrArg Int.natAbs e
  have h2' : ((qP.natAbs : ℕ) : ℚ) * (intersectionMatrix a b).det.natAbs =
      (intersectionMatrix a c).det.natAbs * ((pc l).natAbs : ℚ) ^ 2 := by exact_mod_cast h2
  rw [← hframe, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (Int.cast_lt_zero.2 hneg),
    show ((pc l).natAbs : ℚ) ^ 2 = (pc l : ℚ) ^ 2 by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]] at h2'
  have hd : ((intersectionMatrix a b).det.natAbs : ℚ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 hab
  refine mul_right_cancel₀ hd ?_
  linear_combination -h2'

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {ch' : Plane × Plane → W.carrier}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q K : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

/-- **The square of the structure of a member.** -/
theorem jump_ne_zero_and_isChernSquare
    -- the trace
    (hW : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c ch') {aF : ℚ}
    (hframing : ∀ g : singularCochain ↥(sphereExterior Fs) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior Fs) ℚ 1 g = 0 →
        g (seg (longitudeLoop Fs) 0 1) = aF * g (seg (meridianLoop Fs) 0 1))
    (hcount : aF * (Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) : ℚ) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ r ∈ Icc (0 : ℝ) 1, W.outEnd (γ r) = c ((longitudeLoop Fs r : M.carrier), 1))
    {A : singularChain W.carrier 2} (hA : A ∈ singularChainsIn W.carrier (range c) 2)
    (hAb : singularChainBoundary W.carrier 2 A =
      Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    -- the frame
    (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a) (hi : i ≤ a)
    (hεw : 4 * ε ≤ w)
    {hs : (h.frame ha hm).IsSmall Q K circ lo up ch q hε hε'}
    (hsi : (h.frame ha hi).IsSmall Q K circ lo up ch q hε hε')
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ}
    {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
    (d₀ : IsComplexHeegaardDiagram M.orientation (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a i)) ι₀)
    (d₁ : IsComplexHeegaardDiagram N.orientation (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a i)) ι₁)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    {P : S → ℤ} {pa pb pc : Fin (t + 1) → ℤ} {qP : ℤ}
    (hP : HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) P pa pb pc)
    (hqP : HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) P P qP) (hneg : qP < 0) :
    pc (Fin.last t) ≠ 0 ∧ ∀ (τ : ℤˣ) (l : ℤ) (S₁ : SpinCStructure W.orientation),
      SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
        (((τ : ℤ) : ℚ) * l / pc (Fin.last t)) →
      IsChernSquare W.orientation S₁ ((l : ℚ) ^ 2 / qP) := by
  have hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) :=
    have hw := h.pos
    have hle := h.le_radius
    have hr := F.radius_lt
    (frame_triples (F := h.frame ha hm) (G := h.frame ha hi) rfl rfl rfl rfl hsi (by linarith)
      (show ε ≤ w / 2 by linarith) hS hc).1
  have hab := det_ne_zero_of_isRationalHomologySphere hT.2.1 hT.2.2.1 hT.2.2.2.2.1 d₀ hM₀
  have hframe : aF * (intersectionMatrix (h.frame ha hm).lower
      (h.frame ha hm).meridianSystem).det.natAbs =
      ((intersectionMatrix (h.frame ha hm).lower
        ((h.frame ha hm).middleSystem hε hε')).det.natAbs : ℚ) := by
    have e₀ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.1 hT.2.2.2.2.1 d₀
    have e₁ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.2.1 hT.2.2.2.2.2.1 d₁
    rw [(finite_and_natCard_vectorFieldClass N.orientation hM₁).2,
      (finite_and_natCard_vectorFieldClass M.orientation hM₀).2, ← e₀, ← e₁] at hcount
    exact hcount
  obtain ⟨hpc, hsq⟩ := square_eq_framing hT (algebraicIntersection_lower_middle hs)
    (fun p r => algebraicIntersection_meridian_middle_eq_zero (h.frame ha hm) hε hs.lt_half
      hs.le_radius (i := p) (j := r))
    (algebraicIntersection_last (h.frame ha hm) hε hs.lt_half hs.le_radius) hab hP hqP hneg hframe
  refine ⟨hpc, fun τ l S₁ hv => ?_⟩
  have hqP' : (qP : ℚ) ≠ 0 := Int.cast_ne_zero.2 hneg.ne
  have hpc' : (pc (Fin.last t) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hpc
  obtain ⟨z, hz'⟩ := Manifold.exists_isFundamentalCycle_halfSpace W.orientation
  obtain ⟨q₀, hq₀, -⟩ :=
    existsUnique_isChernSquare (isRelativeRestrictionBijective_bordism W hM₀ hM₁) hz' S₁
  have e := hv.mul_chernSquare_eq hW hM₀ hM₁ hframing hγ hA hAb hq₀
  have hτ : ((τ : ℤ) : ℚ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or τ with rfl | rfl <;> norm_num
  suffices hq : (l : ℚ) ^ 2 / qP = q₀ by rwa [hq]
  rw [div_eq_iff hqP']
  rw [div_pow, mul_pow, hτ, one_mul] at e
  field_simp at e
  linear_combination e - q₀ * hsq

/-- **The structures and the degrees at one turn.** -/
theorem exists_structures_at_turn
    -- the trace
    (hW : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c ch') {aF : ℚ}
    (hframing : ∀ g : singularCochain ↥(sphereExterior Fs) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior Fs) ℚ 1 g = 0 →
        g (seg (longitudeLoop Fs) 0 1) = aF * g (seg (meridianLoop Fs) 0 1))
    (hcount : aF * (Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) : ℚ) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ r ∈ Icc (0 : ℝ) 1, W.outEnd (γ r) = c ((longitudeLoop Fs r : M.carrier), 1))
    {A : singularChain W.carrier 2} (hA : A ∈ singularChainsIn W.carrier (range c) 2)
    (hAb : singularChainBoundary W.carrier 2 A =
      Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    (τ : ℤˣ)
    -- the frame
    (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a) (hi : i ≤ a) (ht : 0 < t)
    (hεw : 4 * ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10)))
    {hs : (h.frame ha hm).IsSmall Q K circ lo up ch q hε hε'}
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
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1) → ∀ z, u z = u 0}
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
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {x' θ' v' : SymmetricProductSpace S (t + 1)}
    (ψ' : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x' θ' v')
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) :
    ∃ (P : S → ℤ) (pa pb pc : Fin (t + 1) → ℤ) (qP : ℤ),
      HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) P pa pb pc ∧
        HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) P P qP ∧
        qP < 0 ∧ pc (Fin.last t) ≠ 0 ∧ aF * (pc (Fin.last t) : ℚ) ^ 2 = -qP ∧
        (∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) R ra rb rc →
            pc (Fin.last t) ∣ rc (Fin.last t)) ∧
        (∀ (x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator)
          (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator)
          (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
            (torus (range ∘ (h.frame ha hm).meridianSystem))
            (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x.1
            ((h.frame ha hm).topFirst ε) y.1) (l n : ℤ),
          HasTriangleChernPairing (pushPoint F w a i) ψ P l →
          IsTriangleIndex (range ∘ (h.frame ha hm).lower)
            (range ∘ (h.frame ha hm).meridianSystem)
            (range ∘ (h.frame ha hm).middleSystem hε hε') ψ 0 →
          IsTriangleMultiplicity (pushPoint F w a i) ψ n →
            deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁) y -
                deg (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀) x =
              ((l : ℚ) ^ 2 / qP + 1) / 4 + 2 * n) ∧
        ∀ θ : SymmetricProductSpace S (t + 1),
        (∀ (S₁ : SpinCStructure W.orientation) s s' (Λ : ℚ) (k : ℤ),
          RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s →
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' →
          SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁ Λ →
          ∃ S' : SpinCStructure W.orientation,
            RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S' s ∧
            RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S' s' ∧
            SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S'
              (Λ + 2 * (aF * pc (Fin.last t)) * k)) →
        (∀ (x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator)
          (p : SymmetricProductSpace S (t + 1)), x.1 = p → ∃ (ι : Type) (v : ι → SymmetricProductSpace S (t + 1)) (turn : ι → ℤ)
            (pb₀ : Path p θ)
            (la : ∀ j, Path p (v j))
            (lb : ι → Path p θ) (lc : ∀ j, Path θ (v j)),
            (∀ r : ℤ, ∃ j, pb (Fin.last t) ∣ turn j - r) ∧
            (∀ r, pb₀ r ∈ torus (range ∘ (h.frame ha hm).meridianSystem)) ∧
            (∀ j r, la j r ∈ torus (range ∘ (h.frame ha hm).lower)) ∧
            (∀ j r, lc j r ∈ torus (range ∘ (h.frame ha hm).middleSystem hε hε')) ∧
            (∀ j (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (la j) =
              Circle.displacement (ClassExistence.productMap u) (lb j) +
                Circle.displacement (ClassExistence.productMap u) (lc j)) ∧
            (∀ j (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (lb j) =
              Circle.displacement (ClassExistence.productMap u) pb₀ + turn j * Circle.degree
                (u.comp ⟨(h.frame ha hm).meridianSystem (Fin.last t),
                  ((h.frame ha hm).isSmoothEmbedding_meridianSystem
                    (Fin.last t)).isEmbedding.continuous⟩)) ∧
            ∀ j, ∃ ψ₀ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
                (torus (range ∘ (h.frame ha hm).meridianSystem))
                (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p θ (v j),
              ∀ s s' (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
                  hs₁).Generator) l,
                x ∈ (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).spinGenerators s →
                y.1 = v j →
                y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁
                  hs₁).spinGenerators s' →
                HasTriangleChernPairing (pushPoint F w a i) ψ₀ P l →
                ∃ S₁ : SpinCStructure W.orientation,
                  RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
                  RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
                  SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
                    (((τ : ℤ) : ℚ) * l / pc (Fin.last t))) →
        ∀ (s : Manifold.VectorFieldClass (𝓡 3) M.carrier)
          (s' : Manifold.VectorFieldClass (𝓡 3) N.carrier)
          (x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator)
          (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator)
          (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
            (torus (range ∘ (h.frame ha hm).meridianSystem))
            (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x.1 θ y.1) (l : ℤ),
          x ∈ (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).spinGenerators s →
          y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).spinGenerators s' →
          HasTriangleChernPairing (pushPoint F w a i) ψ P l →
          ∃ S₁ : SpinCStructure W.orientation,
            RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
            RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
            SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
              (((τ : ℤ) : ℚ) * l / pc (Fin.last t)) ∧
            IsChernSquare W.orientation S₁ ((l : ℚ) ^ 2 / qP) := by
  obtain ⟨P, pa, pb, pc, qP, hP, hqP, hneg, hleast, hdegree, hred⟩ :=
    exists_degree_and_reduction_at_turn h ha hm hi ht hεw hg hsi (hS := hS) (hs := hs) (hc := hc)
      (Δ := Δ) (hz := hz) (d₀ := d₀) (hs₀ := hs₀) (d₁ := d₁) (hs₁ := hs₁) d₃ hM₀ hM₁ hM₃ hcard ψ'
      hdeg
  have hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) :=
    have hw := h.pos
    have hle := h.le_radius
    have hr := F.radius_lt
    (frame_triples (F := h.frame ha hm) (G := h.frame ha hi) rfl rfl rfl rfl hsi (by linarith)
      (show ε ≤ w / 2 by linarith) hS hc).1
  have hab := det_ne_zero_of_isRationalHomologySphere hT.2.1 hT.2.2.1 hT.2.2.2.2.1 d₀ hM₀
  have hframe : aF * (intersectionMatrix (h.frame ha hm).lower
      (h.frame ha hm).meridianSystem).det.natAbs =
      ((intersectionMatrix (h.frame ha hm).lower
        ((h.frame ha hm).middleSystem hε hε')).det.natAbs : ℚ) := by
    have e₀ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.1 hT.2.2.2.2.1 d₀
    have e₁ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.2.1 hT.2.2.2.2.2.1 d₁
    rw [(finite_and_natCard_vectorFieldClass N.orientation hM₁).2,
      (finite_and_natCard_vectorFieldClass M.orientation hM₀).2, ← e₀, ← e₁] at hcount
    exact hcount
  obtain ⟨hpc, hsq⟩ := square_eq_framing hT (algebraicIntersection_lower_middle hs)
    (fun p r => algebraicIntersection_meridian_middle_eq_zero (h.frame ha hm) hε hs.lt_half
      hs.le_radius (i := p) (j := r))
    (algebraicIntersection_last (h.frame ha hm) hε hs.lt_half hs.le_radius) hab hP hqP hneg hframe
  have hpc' : (pc (Fin.last t) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hpc
  have hqP' : (qP : ℚ) ≠ 0 := Int.cast_ne_zero.2 hneg.ne
  refine ⟨P, pa, pb, pc, qP, hP, hqP, hneg, hpc, hsq, hleast, hdegree,
    fun θ hshift hmem s s' x y ψ l hx hy hl => ?_⟩
  obtain ⟨S₁, hS₁, hS', hv⟩ := hred θ (fun s s' l => ∃ S₁ : SpinCStructure W.orientation,
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
      SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
        (((τ : ℤ) : ℚ) * l / pc (Fin.last t)))
    (fun s s' l k ⟨S₁, hS₁, hS', hv⟩ => by
      obtain ⟨S', h₁, h₂, h₃⟩ := hshift S₁ s s' _ (-((τ : ℤ) * k)) hS₁ hS' hv
      refine ⟨S', h₁, h₂, ?_⟩
      convert h₃ using 1
      push_cast
      field_simp
      linear_combination (2 * (k : ℚ)) * hsq)
    hmem s s' x y ψ l hx hy hl
  exact ⟨S₁, hS₁, hS', hv, (jump_ne_zero_and_isChernSquare hW hframing hcount hγ hA hAb h ha hm hi hεw
    hsi (hs := hs) (hS := hS) (hc := hc) d₀ d₁ hM₀ hM₁ hP hqP hneg).2 τ l S₁ hv⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
