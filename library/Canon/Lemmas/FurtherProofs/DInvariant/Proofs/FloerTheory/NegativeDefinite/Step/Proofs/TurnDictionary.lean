import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.TurnStructures
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Numbering
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameBlock

/-!
# The dictionary of a frame

Let the structures of a trace over one structure `s` of the incoming end be numbered by their
values. A class of value `l` on a domain `P` of jump `j` at the middle circle, read at the chosen
turn, lies at the turn `m + i` under a structure of value `τ (l - 2 i j) / j`, as this is `τ l' /
j'` for the domain of least jump there. So its structures and degrees at the inner turns are `T (k₀
- τ i)` and `R (k₀ - τ i)` (Ozsváth and Szabó, Section 9.1).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_dictionary_at_frame`: the
  dictionary. -/

open scoped Manifold ContDiff Real

open Set Function Manifold AlgebraicTopology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding SingularSimplex

open FloerTheory.NegativeDefinite.TraceSquare
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

/-- **The value on a multiple.**  Where a domain of jump zero at `l` has value zero, the value on
`P` is the multiple of that on `R` by which the jumps there differ. -/
theorem chern_value_eq_mul {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {l : Fin d} (hd : 2 ≤ d)
    (hT : IsPointedTriple a b c z) {x θ v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    (hnull : ∀ (U : S → ℤ) (ja jb jc : Fin d → ℤ), HasPeriodicBoundary a b c z U ja jb jc →
      jc l = 0 → HasTriangleChernPairing z ψ U 0)
    {P R : S → ℤ} {pa pb pc ra rb rc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P pa pb pc)
    (hR : HasPeriodicBoundary a b c z R ra rb rc) {k : ℤ} (hk : pc l = k * rc l) {lP lR : ℤ}
    (hlP : HasTriangleChernPairing z ψ P lP) (hlR : HasTriangleChernPairing z ψ R lR) :
    lP = k * lR := by
  obtain ⟨L, hadd, -, hL⟩ := (hT.hasQuadraticIndex hd).exists_pairing ψ
  have hzero : IsTriplyPeriodicDomain a b c z 0 :=
    ⟨_, _, _, by simpa using hP.combination 0 0 hP⟩
  let V : AddSubgroup (S → ℤ) :=
    { carrier := {U | IsTriplyPeriodicDomain a b c z U}
      add_mem' := IsTriplyPeriodicDomain.add
      zero_mem' := hzero
      neg_mem' := IsTriplyPeriodicDomain.neg }
  let LV : V →+ ℤ := AddMonoidHom.mk' (fun U => L U.1) fun U U' => hadd _ _ U.2 U'.2
  have hPV : P ∈ V := ⟨_, _, _, hP⟩
  have hRV : R ∈ V := ⟨_, _, _, hR⟩
  have hcomb := hP.combination 1 (-k) hR
  have e : L ((1 : ℤ) • P + (-k) • R) = 0 :=
    ((hL _ ⟨_, _, _, hcomb⟩ 0).1 (hnull _ _ _ _ hcomb (by simp [hk]))).symm
  have e' : LV ((1 : ℤ) • ⟨P, hPV⟩ + (-k) • ⟨R, hRV⟩) = 0 := e
  rw [map_add, map_zsmul, map_zsmul, one_zsmul, smul_eq_mul] at e'
  rw [(hL P hPV lP).1 hlP, (hL R hRV lR).1 hlR]
  exact by linarith [show L P + -k * L R = 0 from e']

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {ch' : Plane × Plane → W.carrier}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {n : ℕ} {F : TriangleFrame S n} {a m : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q K : Set S} {circ : S → Fin (n + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (n + 1) 0 0}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

/-- **The dictionary of a frame.** -/
theorem exists_dictionary_at_frame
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
    (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a) (hm₀ : 0 < m) (hma : m < a) (hn : 0 < n)
    (hεw : 4 * ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10)))
    (hall : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q K circ lo up ch q hε hε')
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hm).quadruple (hall m hm) hS hc)}
    (hmarked : ∀ i ≤ a, pushPoint F w a i ∈ Δ.marked)
    {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
    {A₃ B₃ : Set M₃} {ι₃ : S → M₃} {w₃ : Fin 1 → M₃}
    (d₀ : ∀ i ≤ a, IsComplexHeegaardDiagram M.orientation (n + 1) 1 A₀ B₀
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₀ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₀ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a i)) ι₀)
    (hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 1) → ∀ z, u z = u 0)
    (d₁ : ∀ i ≤ a, IsComplexHeegaardDiagram N.orientation (n + 1) 1 A₁ B₁
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₁ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₁ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a i)) ι₁)
    (hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 2) → ∀ z, u z = u 0)
    (d₃ : IsComplexHeegaardDiagram o₃ (n + 1) 1 A₃ B₃
      (fun k : Fin (n + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).lower k)
      (fun k : Fin (n + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).longitudeSystem ε k) w₃ ι₃)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    -- the translates and the members
    (hshift : ∀ j (_ : 0 < j) (_ : j < a) (P : S → ℤ) (pa pb pc : Fin (n + 1) → ℤ),
      HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j) P pa pb pc →
      (∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j) R ra rb rc →
            pc (Fin.last n) ∣ rc (Fin.last n)) →
      ∀ (S₁ : SpinCStructure W.orientation) s s' (Λ : ℚ) (k : ℤ),
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s →
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' →
        SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁ Λ →
        ∃ S' : SpinCStructure W.orientation,
          RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S' s ∧
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S' s' ∧
          SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S'
            (Λ + 2 * (aF * pc (Fin.last n)) * k))
    (hmem : ∀ j (_ : 0 < j) (hj : j < a) (P : S → ℤ) (pa pb pc : Fin (n + 1) → ℤ),
      HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j) P pa pb pc →
      (∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j) R ra rb rc →
            pc (Fin.last n) ∣ rc (Fin.last n)) →
      ∀ (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked j hj.le) (d₀ j hj.le) hs₀).Generator)
        (p : SymmetricProductSpace S (n + 1)), x.1 = p →
        ∃ (ι : Type) (v : ι → SymmetricProductSpace S (n + 1)) (turn : ι → ℤ)
          (pb₀ : Path p ((h.frame ha hm).topFirst ε))
          (la : ∀ i, Path p (v i))
          (lb : ι → Path p ((h.frame ha hm).topFirst ε))
          (lc : ∀ i, Path ((h.frame ha hm).topFirst ε) (v i)),
          (∀ r : ℤ, ∃ i, pb (Fin.last n) ∣ turn i - r) ∧
          (∀ r, pb₀ r ∈ torus (range ∘ (h.frame ha hm).meridianSystem)) ∧
          (∀ i r, la i r ∈ torus (range ∘ (h.frame ha hm).lower)) ∧
          (∀ i r, lc i r ∈ torus (range ∘ (h.frame ha hm).middleSystem hε hε')) ∧
          (∀ i (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (la i) =
            Circle.displacement (ClassExistence.productMap u) (lb i) +
              Circle.displacement (ClassExistence.productMap u) (lc i)) ∧
          (∀ i (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (lb i) =
            Circle.displacement (ClassExistence.productMap u) pb₀ + turn i * Circle.degree
              (u.comp ⟨(h.frame ha hm).meridianSystem (Fin.last n),
                ((h.frame ha hm).isSmoothEmbedding_meridianSystem
                  (Fin.last n)).isEmbedding.continuous⟩)) ∧
          ∀ i, ∃ ψ₀ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
              (torus (range ∘ (h.frame ha hm).meridianSystem))
              (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p
              ((h.frame ha hm).topFirst ε) (v i),
            ∀ s s' (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le)
                (d₁ j hj.le) hs₁).Generator) l,
              x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked j hj.le) (d₀ j hj.le)
                hs₀).spinGenerators s →
              y.1 = v i →
              y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le)
                (d₁ j hj.le) hs₁).spinGenerators s' →
              HasTriangleChernPairing (pushPoint F w a j) ψ₀ P l →
              ∃ S₁ : SpinCStructure W.orientation,
                RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
                RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
                SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
                  (((τ : ℤ) : ℚ) * l / pc (Fin.last n)))
    -- one structure of the incoming end
    (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    (∀ (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked m hm) (d₀ m hm) hs₀).Generator)
      (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hm) (d₁ m hm)
        hs₁).Generator)
      (_ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
        (torus (range ∘ (h.frame ha hm).meridianSystem))
        (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x.1
        ((h.frame ha hm).topFirst ε) y.1),
      x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked m hm) (d₀ m hm) hs₀).spinGenerators s →
      ∃ (S₁ : SpinCStructure W.orientation) (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier),
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ t') ∧
    ∀ (T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ),
      (∀ (I : Set ℤ) (l₀ : ℚ) (e : ℤˣ) (σs : ℤ → SpinCStructure W.orientation)
        (t' : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier), (0 : ℤ) ∈ I →
        (∀ i ∈ I, RestrictsTo M.orientation (fun x => W.inCollar (0, x)) (σs i) s ∧
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) (σs i) (t' i) ∧
          SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A (σs i)
            (l₀ + 2 * ((e : ℤ) * i : ℤ))) →
        ∃ k₀ : ℤ, ∀ i ∈ I, t' i = T (k₀ + e * i) ∧
          SpinC.turnDegree aF (l₀ + 2 * ((e : ℤ) * i : ℤ)) = R (k₀ + e * i) ∧
          ∀ q, IsChernSquare W.orientation (σs i) q → (q + 1) / 4 = R (k₀ + e * i)) →
      ∀ (P : S → ℤ) (qP : ℤ),
        HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) P P qP → qP < 0 →
        ∀ (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked m hm) (d₀ m hm) hs₀).Generator)
          (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hm) (d₁ m hm)
            hs₁).Generator)
          (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
            (torus (range ∘ (h.frame ha hm).meridianSystem))
            (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x.1
            ((h.frame ha hm).topFirst ε) y.1) (l : ℤ),
          x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked m hm) (d₀ m hm) hs₀).spinGenerators s →
          HasTriangleChernPairing (pushPoint F w a m) ψ P l →
          ∃ (k₀ : ℤ) (e : ℤˣ), ∀ j (_ : 0 < j) (hj : j < a),
            y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le)
              (d₁ j hj.le) hs₁).spinGenerators (T (k₀ + e * ((j : ℤ) - m))) ∧
            R (k₀ + e * ((j : ℤ) - m)) =
              (((l - 2 * P (pushPoint F w a j) : ℤ) : ℚ) ^ 2 / qP + 1) / 4 := by
  suffices main : ∀ (P : S → ℤ) (qP : ℤ),
      HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
        ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) P P qP → qP < 0 →
      ∀ (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked m hm) (d₀ m hm) hs₀).Generator)
        (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hm) (d₁ m hm)
          hs₁).Generator)
        (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
          (torus (range ∘ (h.frame ha hm).meridianSystem))
          (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x.1
          ((h.frame ha hm).topFirst ε) y.1) (l : ℤ),
        x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked m hm) (d₀ m hm) hs₀).spinGenerators s →
        HasTriangleChernPairing (pushPoint F w a m) ψ P l →
        ∃ pc : ℤ, pc ≠ 0 ∧ aF * (pc : ℚ) ^ 2 = -qP ∧
          (∀ j ≤ a, P (pushPoint F w a j) = ((j : ℤ) - m) * pc) ∧
          ∀ j, ∀ (_ : 0 < j) (hj : j < a), ∃ (S₁ : SpinCStructure W.orientation) (s' : _),
            RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
            RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
            y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le)
              (d₁ j hj.le) hs₁).spinGenerators s' ∧
            SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
              (((τ : ℤ) : ℚ) * l / pc + 2 * (((-τ : ℤˣ) : ℤ) * ((j : ℤ) - m) : ℤ)) by
    refine ⟨fun x y ψ hx => ?_, fun T R hnum P qP hqP hneg x y ψ l hx hl => ?_⟩
    · obtain ⟨P, qa, qb, qc, qP, hP, hqP, hneg, -⟩ :=
        exists_degree_and_reduction_at_turn h ha hm hm hn hεw hg (hs := hall m hm) (hall m hm)
          (hS := hS) (hc := hc) (Δ := Δ) (hz := hmarked m hm) (d₀ := d₀ m hm) (hs₀ := hs₀)
          (d₁ := d₁ m hm) (hs₁ := hs₁) d₃ hM hN hM₃ hcard ψ hdeg
      have hw := h.pos
      have hle := h.le_radius
      have hr := F.radius_lt
      obtain ⟨L, -, -, hL⟩ :=
        ((frame_triples (F := h.frame ha hm) (G := h.frame ha hm) rfl rfl rfl rfl (hall m hm)
          (by linarith) (show ε ≤ w / 2 by linarith) hS hc).1.hasQuadraticIndex
          (by omega)).exists_pairing ψ
      obtain ⟨pc, -, -, -, hreal⟩ :=
        main P qP hqP hneg x y ψ (L P) hx ((hL P ⟨_, _, _, hP⟩ (L P)).2 rfl)
      obtain ⟨S₁, s', h₁, h₂, -⟩ := hreal m hm₀ hma
      exact ⟨S₁, s', h₁, h₂⟩
    classical
    obtain ⟨pc, hpc, hsq, hPj, hreal⟩ := main P qP hqP hneg x y ψ l hx hl
    let I : Set ℤ := {i | 0 < i + m ∧ i + m < a}
    obtain ⟨σ₀, t₀, -⟩ := hreal m hm₀ hma
    choose σs t' hσt using fun j hj₀ hj => hreal j hj₀ hj
    let σI : ℤ → SpinCStructure W.orientation := fun i =>
      if hi : 0 < i + m ∧ i + m < a then σs (i + m).toNat (by omega) (by omega) else σ₀
    let tI : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier := fun i =>
      if hi : 0 < i + m ∧ i + m < a then t' (i + m).toNat (by omega) (by omega) else t₀
    obtain ⟨k₀, hk₀⟩ := hnum I (((τ : ℤ) : ℚ) * l / pc) (-τ) σI tI
      ⟨by omega, by omega⟩ fun i hi => by
        have hi' : 0 < i + m ∧ i + m < a := hi
        obtain ⟨h₁, h₂, -, h₃⟩ := hσt (i + m).toNat (by omega) (by omega)
        simp only [σI, tI, dif_pos hi']
        refine ⟨h₁, h₂, ?_⟩
        rwa [show (((i + m).toNat : ℕ) : ℤ) - m = i by omega] at h₃
    refine ⟨k₀, -τ, fun j hj₀ hj => ?_⟩
    have hjI : 0 < ((j : ℤ) - m) + m ∧ ((j : ℤ) - m) + m < a := ⟨by omega, by omega⟩
    obtain ⟨hT', hR', -⟩ := hk₀ ((j : ℤ) - m) hjI
    have hjn : (((j : ℤ) - m) + m).toNat = j := by omega
    constructor
    · rw [← hT']
      simp only [tI, dif_pos hjI]
      have key : ∀ i hi₀ (hi : i < a), i = j → y ∈ (pairDiagramAt Δ 2
          (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le) (d₁ j hj.le)
          hs₁).spinGenerators (t' i hi₀ hi) := by
        rintro i hi₀ hi rfl
        exact (hσt i hi₀ hi).2.2.1
      exact key _ _ _ hjn
    · rw [← hR', SpinC.turnDegree, hPj j hj.le]
      have hτ : ((τ : ℤ) : ℚ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or τ with rfl | rfl <;> norm_num
      have hpc' : (pc : ℚ) ≠ 0 := Int.cast_ne_zero.2 hpc
      have hqP' : (qP : ℚ) ≠ 0 := Int.cast_ne_zero.2 hneg.ne
      have haF : aF ≠ 0 := fun h0 => by simp [h0, hqP'] at hsq
      have e1 : ((τ : ℤ) : ℚ) * l / pc + 2 * (((-τ : ℤˣ) : ℤ) * ((j : ℤ) - m) : ℤ) =
          ((τ : ℤ) : ℚ) * ((l - 2 * (((j : ℤ) - m) * pc) : ℤ) : ℚ) /
            pc := by
        push_cast [Units.val_neg]
        field_simp
        ring
      rw [e1, div_pow, mul_pow, hτ, one_mul]
      generalize (((l - 2 * (((j : ℤ) - m) * pc) : ℤ)) : ℚ) = L'
      rw [show (qP : ℚ) = -(aF * (pc : ℚ) ^ 2) by linarith]
      field_simp
  intro P qP hqP hneg x y ψ l hx hl
  obtain ⟨pa, pb, pc, -, -, -, hP, -, -⟩ := id hqP
  set G := h.frame ha hm with hG
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  obtain ⟨hT, hzm, -, -⟩ := frame_triples (F := G) (G := G) rfl rfl rfl rfl (hall m hm)
    (by linarith) (show ε ≤ w / 2 by linarith) hS hc
  change pushPoint F w a m ∈ offTriple _ _ _ at hzm
  have hab := det_ne_zero_of_isRationalHomologySphere hT.2.1 hT.2.2.1 hT.2.2.2.2.1 (d₀ m hm) hM
  have hframe : aF * (intersectionMatrix G.lower G.meridianSystem).det.natAbs =
      ((intersectionMatrix G.lower (G.middleSystem hε hε')).det.natAbs : ℚ) := by
    have e₀ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.1 hT.2.2.2.2.1 (d₀ m hm)
    have e₁ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.2.1 hT.2.2.2.2.2.1 (d₁ m hm)
    have := hM.2.2.1
    have := hN.2.2.1
    rw [(finite_and_natCard_vectorFieldClass N.orientation hN).2,
      (finite_and_natCard_vectorFieldClass M.orientation hM).2, ← e₀, ← e₁] at hcount
    exact hcount
  obtain ⟨hpc, hsq⟩ := square_eq_framing hT (algebraicIntersection_lower_middle (hall m hm))
    (fun p r => algebraicIntersection_meridian_middle_eq_zero G hε (hall m hm).lt_half
      (hall m hm).le_radius (i := p) (j := r))
    (algebraicIntersection_last G hε (hall m hm).lt_half (hall m hm).le_radius) hab hP hqP hneg
    hframe
  -- the jumps from turn to turn
  have hprog : ∀ (U : S → ℤ) (ua ub uc : Fin (n + 1) → ℤ) (z : S),
      HasPeriodicBoundary G.lower G.meridianSystem (G.middleSystem hε hε') z U ua ub uc →
      ∀ i ≤ a, U (pushPoint F w a i) - U (pushPoint F w a m) =
        ((i : ℤ) - m) * uc (Fin.last n) := by
    intro U ua ub uc z hU i hi
    have hother : ∀ k, ∀ x ∈ cross F.radius,
        F.torus x ∉ range (G.middleSystem hε hε' (Fin.castSucc k)) := by
      rintro k x hx ⟨z, hz⟩
      simp only [G, IsPush.frame, TriangleFrame.middleSystem, Fin.snoc_castSucc, graphCircle,
        circleDescent] at hz
      exact F.band_ne_torus k _ (abs_middleGraph_lt hε (by linarith) _) x hx hz
    exact h.domain_sub_eq ha (c := G.middleSystem hε hε')
      (Diag.isCurveFamily_of_isSmoothEmbedding
        (G.isSmoothEmbedding_middleSystem hε (by linarith) (hall m hm).le_radius)
        (G.disjoint_middleSystem hε (by linarith) (hall m hm).le_radius)) hg
      (by simp [G, IsPush.frame, TriangleFrame.middleSystem]; rfl)
      hother (jc := uc) (by exact hU) hm hi
  have hPj : ∀ i ≤ a, P (pushPoint F w a i) = ((i : ℤ) - m) * pc (Fin.last n) := fun i hi => by
    have := hprog P pa pb pc _ hP i hi
    rw [hP.2.1] at this
    linarith
  refine ⟨pc (Fin.last n), hpc, hsq, hPj, ?_⟩
  -- the structure at each turn
  show ∀ j, ∀ (_ : 0 < j) (hj : j < a), ∃ (S₁ : SpinCStructure W.orientation) (s' : _),
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
      y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le)
        (d₁ j hj.le) hs₁).spinGenerators s' ∧
      SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
        (((τ : ℤ) : ℚ) * l / pc (Fin.last n) +
          2 * (((-τ : ℤˣ) : ℤ) * ((j : ℤ) - m) : ℤ))
  intro j hj₀ hj
  obtain ⟨Pj, qa, qb, qc, qj, hPj', -, -, hqc, -, hleast, -, hall'⟩ :=
    exists_structures_at_turn hW hframing hcount hγ hA hAb τ h ha hm hj.le hn hεw hg
      (hs := hall m hm) (hall j hj.le) (hS := hS) (hc := hc) (Δ := Δ) (hz := hmarked j hj.le)
      (d₀ := d₀ j hj.le) (hs₀ := hs₀) (d₁ := d₁ j hj.le) (hs₁ := hs₁) d₃ hM hN hM₃ hcard ψ hdeg
  have hx' : x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked j hj.le) (d₀ j hj.le)
      hs₀).spinGenerators s :=
    (Set.ext_iff.1 (spinGenerators_pairDiagramAt_pushPoint h ha hm hj.le hm s) x).2 hx
  obtain ⟨s', hy', -⟩ := SpinClass.existsUnique_mem_spinGenerators
    (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le) (d₁ j hj.le) hs₁) y
  obtain ⟨hTj, hzj, -, -⟩ := frame_triples (F := G) (G := h.frame ha hj.le) rfl rfl rfl rfl
    (hall j hj.le) (by linarith) (show ε ≤ w / 2 by linarith) hS hc
  change pushPoint F w a j ∈ offTriple _ _ _ at hzj
  obtain ⟨L, -, -, hL⟩ := (hTj.hasQuadraticIndex (by omega)).exists_pairing ψ
  have hl' := (hL Pj ⟨_, _, _, hPj'⟩ (L Pj)).2 rfl
  obtain ⟨S₁, h₁, h₂, h₃, -⟩ := hall' _ (hshift j hj₀ hj Pj qa qb qc hPj' hleast)
    (hmem j hj₀ hj Pj qa qb qc hPj' hleast) s s' x y ψ (L Pj) hx' hy' hl'
  refine ⟨S₁, s', h₁, h₂, hy', ?_⟩
  obtain ⟨k, hk⟩ := hleast _ pa pb pc (hasPeriodicBoundary_rebase hP)
  have hlm := hasTriangleChernPairing_rebase hzj hzm hPj'.2.1 hl'
  have e := chern_value_eq_mul (by omega) hT ψ
    (fun U ja jb jc hU h0 => hasTriangleChernPairing_frame_null (hall m hm) (by linarith)
      (show ε ≤ w / 2 by linarith) hS hc hab hqP hneg.ne ψ hU h0)
    hP (hasPeriodicBoundary_rebase hPj') (k := k) (by rw [hk]; ring) hl hlm
  have hjm : Pj (pushPoint F w a m) = -(((j : ℤ) - m) * qc (Fin.last n)) := by
    have := hprog Pj qa qb qc _ hPj' j hj.le
    rw [hPj'.2.1] at this
    linarith
  rw [hjm] at e
  convert h₃ using 1
  have hqc' : (qc (Fin.last n) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hqc
  have hk' : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h0 => hpc (by rw [hk, h0, mul_zero])
  rw [e, hk]
  push_cast
  field_simp
  ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
