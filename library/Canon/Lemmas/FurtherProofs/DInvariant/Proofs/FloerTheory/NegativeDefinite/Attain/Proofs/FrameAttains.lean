import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.PushedBasepoints
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.NullBands
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SelectedBijective
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedAttains
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameDegree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameSign

/-!
# A frame with spiral triangles attains the correction terms

At one turn of a pushed frame let every structure `s` of the incoming end have a bijection of its
generators with those of one structure of the outgoing end and triangles to the partners that
vanish at the basepoint, at separating test points off the bands, beside one angle of the middle
circle that their partners do not separate and at a point of each lens, each odd in number among
the triangles vanishing where it does.  They have one Chern value `l`, the map of the triangles of
this value is bijective at multiplicity zero, and where good classes of value `l` carry structures
of square `l² / P²` the trace attains the correction terms (Ozsváth and Szabó 2003, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.attains_of_frame`: both families of
  correction terms are attained.
-/

open scoped Manifold ContDiff Topology Polynomial

open Set Filter Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily AlgebraicTopology
  FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Surgery.Plus FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus
  FloerAnalysis.FlavourLevels FloerAnalysis.BasepointChange FloerAnalysis.Winding
  FloerTheory.CorrectionTerm FloerTheory.TriangleLevels

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {n : ℕ} {F : TriangleFrame S n} {a m : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q Kc : Set S} {circ : S → Fin (n + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (n + 1) 0 0}
  {M N : BordismB.ClosedOrientedManifold 3}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃] [CompactSpace M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

omit [CompactSpace M₃] in
/-- **A frame with spiral triangles attains.** -/
theorem attains_of_frame {W : BordismB M N}
    (hb2 : Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 1)
    (h : IsPush F a w) (ha : 0 < a) (hm₀ : 0 < m) (hma : m < a) (ht : 0 < n)
    (hε20 : ε < 1 / 20) (hεw : 4 * ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10)))
    (hall : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q Kc circ lo up ch q hε hε')
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hma.le).families hε hε' k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc)}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).d → ℂ)
      (SymmetricProductSpace ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).Surface
        ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).d))}
    (HT : PlusTops Δ O ((hall m hma.le).topFirst hS hc) ((hall m hma.le).topSecond hS hc))
    (hadm' : IsAdmissibleInside hall hS hc)
    (hmarked : ∀ i ≤ a, pushPoint F w a i ∈ Δ.marked)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
    {A₃ B₃ : Set M₃} {ι₃ : S → M₃} {w₃ : Fin 1 → M₃}
    (d₀ : ∀ i ≤ a, IsComplexHeegaardDiagram M.orientation (n + 1) 1 A₀ B₀
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₀ ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₀ ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a i)) ι₀)
    (hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 1) →
          ∀ z, u z = u 0)
    (d₁ : ∀ i ≤ a, IsComplexHeegaardDiagram N.orientation (n + 1) 1 A₁ B₁
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₁ ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₁ ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a i)) ι₁)
    (hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 2) →
          ∀ z, u z = u 0)
    (d₃ : IsComplexHeegaardDiagram o₃ (n + 1) 1 A₃ B₃
      (fun k : Fin (n + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hma.le).lower k)
      (fun k : Fin (n + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hma.le).longitudeSystem ε k) w₃ ι₃)
    (hTM : HasIntegralTowers M) (hTN : HasIntegralTowers N)
    {Good : ∀ x v : SymmetricProductSpace S (n + 1),
      TriangleClass (torus (range ∘ (h.frame ha hma.le).lower))
        (torus (range ∘ (h.frame ha hma.le).meridianSystem))
        (torus (range ∘ (h.frame ha hma.le).middleSystem hε hε')) x
        ((h.frame ha hma.le).topFirst ε) v → Prop}
    -- a good class of one value lies under a structure with that square
    (hdict : ∀ (P : S → ℤ) (qP : ℤ),
      HasIntersectionPairing (h.frame ha hma.le).lower (h.frame ha hma.le).meridianSystem
        ((h.frame ha hma.le).middleSystem hε hε') (pushPoint F w a m) P P qP → qP < 0 →
      ∀ (s : Manifold.VectorFieldClass (𝓡 3) M.carrier)
        (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) (d₀ m hma.le) hs₀).Generator)
        (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le) (d₁ m hma.le)
          hs₁).Generator)
        (ψ : TriangleClass (torus (range ∘ (h.frame ha hma.le).lower))
          (torus (range ∘ (h.frame ha hma.le).meridianSystem))
          (torus (range ∘ (h.frame ha hma.le).middleSystem hε hε')) x.1
          ((h.frame ha hma.le).topFirst ε) y.1) (l : ℤ),
        x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) (d₀ m hma.le) hs₀).spinGenerators s →
        Good x.1 y.1 ψ → HasTriangleChernPairing (pushPoint F w a m) ψ P l →
        ∃ (S₁ : SpinCStructure W.orientation)
          (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier),
          y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le)
            (d₁ m hma.le) hs₁).spinGenerators t' ∧
          RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ t' ∧
          IsChernSquare W.orientation S₁ ((l : ℚ) ^ 2 / qP))
    -- the spiral triangles of every structure of the incoming end
    (hspiral : ∀ s : Manifold.VectorFieldClass (𝓡 3) M.carrier,
      ∃ (s' : Manifold.VectorFieldClass (𝓡 3) N.carrier)
        (e : (pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) (d₀ m hma.le) hs₀).spinGenerators s ≃
          (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le) (d₁ m hma.le)
            hs₁).spinGenerators s')
        (ψ₀ : ∀ x, TriangleClass (torus (range ∘ (h.frame ha hma.le).lower))
          (torus (range ∘ (h.frame ha hma.le).meridianSystem))
          (torus (range ∘ (h.frame ha hma.le).middleSystem hε hε')) x.1.1
          ((h.frame ha hma.le).topFirst ε) (e x).1.1)
        (Dsep : Set S) (V : Fin (n + 1) → Set ℝ) (s₁ : ℝ),
      (∀ x, Good x.1.1 (e x).1.1 (ψ₀ x)) ∧
      (∀ x, IsTriangleMultiplicity (pushPoint F w a m) (ψ₀ x) 0 ∧
        HasOddCountAt Δ 0 1 2 x.1.1 ((hall m hma.le).topFirst hS hc).1 (e x).1.1
          {p | (∀ k,
              p ∉ circleSet (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve k)) ∧
            IsTriangleMultiplicity (S := S) p (ψ₀ x) 0}) ∧
      (∀ p ∈ Dsep, p ∈ offTriple (h.frame ha hma.le).lower (h.frame ha hma.le).meridianSystem
          ((h.frame ha hma.le).middleSystem hε hε') ∧
        (∀ i (p' : ℝ × ℝ), |p'.2| < ε → F.band i p' ≠ p) ∧
        ∀ x, IsTriangleMultiplicity p (ψ₀ x) 0) ∧
      (∀ k, ∀ u ∈ V k, (h.frame ha hma.le).lower k (Circle.exp u) ∉
          circleSet (h.frame ha hma.le).meridianSystem ∪
            circleSet ((h.frame ha hma.le).middleSystem hε hε') ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, FloerAnalysis.sidePoint ((h.frame ha hma.le).lower k) u r ∈ Dsep ∧
          FloerAnalysis.sidePoint ((h.frame ha hma.le).lower k) u (-r) ∈ Dsep) ∧
      (∀ k u u', (h.frame ha hma.le).lower k (Circle.exp u) ∈
          circleSet (h.frame ha hma.le).meridianSystem →
        (h.frame ha hma.le).lower k (Circle.exp u') ∈ circleSet (h.frame ha hma.le).meridianSystem →
        (∀ v ∈ V k, crossCount v u u' = 0) → Circle.exp u = Circle.exp u') ∧
      ((h.frame ha hma.le).middleSystem hε hε' (Fin.last n) (Circle.exp s₁) ∉
          circleSet (h.frame ha hma.le).lower ∪ circleSet (h.frame ha hma.le).meridianSystem ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          ∀ p ∈ ({FloerAnalysis.sidePoint
              ((h.frame ha hma.le).middleSystem hε hε' (Fin.last n)) s₁ r,
            FloerAnalysis.sidePoint
              ((h.frame ha hma.le).middleSystem hε hε' (Fin.last n)) s₁ (-r)} : Set S),
          (∀ k, p ∉ circleSet (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve k)) ∧
            ∀ x, IsTriangleMultiplicity p (ψ₀ x) 0) ∧
      (∀ x x', ∃ χ : WhitneyClass (torus (range ∘ (h.frame ha hma.le).lower))
          (torus (range ∘ (h.frame ha hma.le).middleSystem hε hε')) (e x).1.1 (e x').1.1,
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ k,
          IsClassMultiplicity (range ∘ (h.frame ha hma.le).lower)
            (range ∘ (h.frame ha hma.le).middleSystem hε hε')
            (FloerAnalysis.sidePoint
              ((h.frame ha hma.le).middleSystem hε hε' (Fin.last n)) s₁ r) χ k ∧
          IsClassMultiplicity (range ∘ (h.frame ha hma.le).lower)
            (range ∘ (h.frame ha hma.le).middleSystem hε hε')
            (FloerAnalysis.sidePoint
              ((h.frame ha hma.le).middleSystem hε hε' (Fin.last n)) s₁ (-r)) χ k) ∧
      (∀ i, ∃ u y, 0 < y ∧ y < ε * Real.sin u ∧
        F.band i (u, y) ∈ offTriple (h.frame ha hma.le).lower (h.frame ha hma.le).meridianSystem
          ((h.frame ha hma.le).middleSystem hε hε') ∧
        ∀ x, IsTriangleMultiplicity (F.band i (u, y)) (ψ₀ x) 0) ∧
      ∀ i, ∃ u y, ε * Real.sin u < y ∧ y < 0 ∧
        F.band i (u, y) ∈ offTriple (h.frame ha hma.le).lower (h.frame ha hma.le).meridianSystem
          ((h.frame ha hma.le).middleSystem hε hε') ∧
        ∀ x, IsTriangleMultiplicity (F.band i (u, y)) (ψ₀ x) 0) :
    Attains integralCorrectionTerms W ∧ Attains modTwoCorrectionTerms W := by
  classical
  have hm := hma.le
  refine attains_of_signedHatBijectiveMaps hM hN hTM hTN fun s => ?_
  set G := h.frame ha hm with hG
  have hs := hall m hm
  set D := pairDiagramAt Δ 1 zero_ne_one (hmarked m hm) (d₀ m hm) hs₀ with hD
  set D' := pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hm) (d₁ m hm) hs₁
    with hD'
  have hgD : 0 < D.genus := Nat.succ_pos n
  have hgD' : 0 < D'.genus := Nat.succ_pos n
  have hw := h.pos
  obtain ⟨s', e, ψ₀, Dsep, V₀, s₁, hgood, hψ, hsepD, hV₀, hsep, ⟨hw₁, hside₁⟩, hχ, hup, hlow⟩ :=
    hspiral s
  obtain ⟨x₀, hx₀⟩ := SpinClass.spinGenerators_nonempty D hM hgD s
  -- the domain of negative square and the sorting by its values
  obtain ⟨P, -, qP, hPer, hP, hqP, -, -, hσ⟩ := exists_frame_negative h ha hm hs hS hc hg
    (d₀ m hm) hM (d₁ m hm) hN d₃ hM₃ hcard (ψ₀ ⟨x₀, hx₀⟩)
  have hle := h.le_radius
  have hr := F.radius_lt
  obtain ⟨hT, -, hT', hθ⟩ := frame_triples (F := G) (G := G) rfl rfl rfl rfl hs (by linarith)
    (show ε ≤ w / 2 by linarith) hS hc
  have hab := det_ne_zero_of_isRationalHomologySphere hT.2.1 hT.2.2.1 hT.2.2.2.2.1 (d₀ m hm) hM
  obtain ⟨κ, hκ, hκ₁, hκ₂, hκ₃⟩ := exists_chern_sorting (by omega) hT hPer
  have hκu : ∀ {x y v} (ψ : TriangleClass (torus (range ∘ G.lower))
      (torus (range ∘ G.meridianSystem)) (torus (range ∘ G.middleSystem hε hε')) x y v) (l : ℤ),
      HasTriangleChernPairing (pushPoint F w a m) ψ P l → κ x y v ψ = l := fun {x y v} ψ l hl => by
    obtain ⟨L, -, -, hL⟩ := (hT.hasQuadraticIndex (by omega) (x := x) (y := y)
      (v := v)).exists_pairing ψ
    rw [(hL P hPer _).1 (hκ _ _ _ ψ), (hL P hPer _).1 hl]
  -- a domain is null when it does not jump across the middle circle
  have hlike := algebraicIntersection_lower_middle hs
  have hbc := fun (i j : Fin (n + 1)) (hij : i ≠ Fin.last n ∨ j ≠ Fin.last n) =>
    algebraicIntersection_meridian_middle_eq_zero G hε hs.lt_half hs.le_radius (i := i) (j := j) hij
  obtain ⟨_, _, pc, _, _, _, hPb, -, -⟩ := id hP
  have hsq := pairing_mul_det hT hlike hbc hP hPb hPb
  have hnull : ∀ {R : S → ℤ} {ra rb rc : Fin (n + 1) → ℤ},
      HasPeriodicBoundary G.lower G.meridianSystem (G.middleSystem hε hε') (pushPoint F w a m)
        R ra rb rc → (rc (Fin.last n) = 0 ↔ ∃ q q' : ℤ,
          HasIntersectionPairing G.lower G.meridianSystem (G.middleSystem hε hε')
            (pushPoint F w a m) P R q ∧
          HasIntersectionPairing G.lower G.meridianSystem (G.middleSystem hε hε')
            (pushPoint F w a m) R P q' ∧ q + q' = 0) := by
    intro R ra rb rc hR
    obtain ⟨q, hq⟩ := hPer.exists_intersectionPairing ⟨_, _, _, hR⟩
    obtain ⟨q', hq'⟩ := IsTriplyPeriodicDomain.exists_intersectionPairing ⟨_, _, _, hR⟩ hPer
    have e₁ := pairing_mul_det hT hlike hbc hq hPb hR
    have e₂ := pairing_mul_det hT hlike hbc hq' hR hPb
    constructor
    · intro h0
      rw [h0, mul_zero] at e₁
      rw [h0, mul_zero, zero_mul] at e₂
      obtain rfl := (mul_eq_zero.1 e₁).resolve_right hab
      obtain rfl := (mul_eq_zero.1 e₂).resolve_right hab
      exact ⟨_, _, hq, hq', rfl⟩
    · rintro ⟨u, u', hu, hu', hsum⟩
      have f₁ := pairing_mul_det hT hlike hbc hu hPb hR
      have f₂ := pairing_mul_det hT hlike hbc hu' hR hPb
      have hne : -(algebraicIntersection (G.meridianSystem (Fin.last n))
          (G.middleSystem hε hε' (Fin.last n)) *
            (intersectionMatrix G.lower (G.middleSystem hε hε')).det) * pc (Fin.last n) ≠ 0 :=
        fun h0 => mul_ne_zero hqP.ne hab (by rw [hsq, h0, zero_mul])
      refine (mul_eq_zero.1 ?_).resolve_left hne
      have h2 : 2 * (-(algebraicIntersection (G.meridianSystem (Fin.last n))
          (G.middleSystem hε hε' (Fin.last n)) *
            (intersectionMatrix G.lower (G.middleSystem hε hε')).det) * pc (Fin.last n) *
              rc (Fin.last n)) = 0 := by
        linear_combination (intersectionMatrix G.lower G.meridianSystem).det * hsum - f₁ - f₂
      linarith
  have hside : ∀ R, IsTriplyPeriodicDomain G.lower G.meridianSystem (G.middleSystem hε hε')
      (pushPoint F w a m) R →
      (∀ᶠ r : ℝ in 𝓝[>] 0, R (FloerAnalysis.sidePoint (G.middleSystem hε hε' (Fin.last n)) s₁ r) =
        R (FloerAnalysis.sidePoint (G.middleSystem hε hε' (Fin.last n)) s₁ (-r))) →
      ∃ q q' : ℤ, HasIntersectionPairing G.lower G.meridianSystem (G.middleSystem hε hε')
          (pushPoint F w a m) P R q ∧
        HasIntersectionPairing G.lower G.meridianSystem (G.middleSystem hε hε')
          (pushPoint F w a m) R P q' ∧ q + q' = 0 := by
    rintro R ⟨ra, rb, rc, hR⟩ heq
    refine (hnull hR).1 ?_
    have hj := hR.2.2.2.2 (Fin.last n) (Circle.exp s₁) (fun hmem => by
      rcases hmem with hmem | hmem
      · exact hw₁ hmem
      · obtain ⟨j, hj, hjmem⟩ := mem_iUnion₂.1 hmem
        exact Set.disjoint_left.1 (hT.2.2.2.1.isCurveFamily.disjoint (Ne.symm hj)) ⟨_, rfl⟩ hjmem)
    obtain ⟨r, h₁, h₂⟩ := (heq.and hj).exists
    simp only [FloerAnalysis.sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h₁
    rw [h₁, sub_self] at h₂
    exact h₂.symm
  -- one value
  have hoff : ∀ {p : S}, (∀ k, p ∉ circleSet ((G.quadruple hs hS hc).curve k)) →
      p ∈ offTriple G.lower G.meridianSystem (G.middleSystem hε hε') := fun {p} hp => by
    rintro ((h0 | h0) | h0)
    exacts [hp 0 h0, hp 1 h0, hp 2 h0]
  let x₁ : D.spinGenerators s := ⟨x₀, hx₀⟩
  set l := κ x₁.1.1 (G.topFirst ε) (e x₁).1.1 (ψ₀ x₁) with hl₀
  have hval : ∀ x, HasTriangleChernPairing (pushPoint F w a m) (ψ₀ x) P l := fun x => by
    obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D x.2 x₁.2
    obtain ⟨χ, hχ'⟩ := hχ x₁ x
    exact hasTriangleChernPairing_of_sides hT (by omega) hPer hw₁ hside φ χ
      (hside₁.mono fun r hr p hp => ⟨hoff (hr p hp).1, (hr p hp).2 x₁, (hr p hp).2 x⟩) hχ'
      (hκ _ _ _ (ψ₀ x₁))
  -- the structure
  obtain ⟨S₁, t', ht', hin, hout, hsquare⟩ :=
    hdict P qP hP hqP s x₁.1 (e x₁).1 (ψ₀ x₁) l x₁.2 (hgood x₁) (hval x₁)
  obtain rfl : t' = s' :=
    (SpinClass.existsUnique_mem_spinGenerators D' (e x₁).1).unique ht' (e x₁).2
  refine ⟨S₁, t', _, hin, hout, hsquare, hasSignedHatBijectiveMaps_of_selection h ha hm₀ hma hε20
    hεw hall HT hadm' hmarked hM hN (d₀ := d₀ m hm) (hs₀ := hs₀) (d₁ := d₁ m hm) (hs₁ := hs₁)
    fun deg hdeg => ⟨fun x y v ψ => κ x y v ψ = l,
      ⟨fun _ _ _ _ φ ψ => iff_of_eq (congrArg (· = l) (hκ₁ _ _ _ _ φ ψ)),
        fun _ _ _ _ φ ψ => iff_of_eq (congrArg (· = l) (hκ₂ _ _ _ _ φ ψ)),
        fun _ _ _ _ ψ φ => iff_of_eq (congrArg (· = l) (hκ₃ _ _ _ _ ψ φ))⟩,
      fun x y ψ k hψl hμ hk => ?_, ?_⟩⟩
  · rw [deg_sub_at_pushPoint h ha hm hm ht (by linarith) hg hdeg hM hN hT hT' hσ hP hqP hθ
      (hκ _ _ _ ψ) (fun R' ra rb rc hR h0 => hasTriangleChernPairing_frame_null hs (by linarith)
        (show ε ≤ w / 2 by linarith) hS hc hab hP hqP.ne ψ hR h0) hμ hk, hψl,
      show P (pushPoint F w a m) = 0 from hPb.2.1, hb2]
    push_cast
    ring
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite (D.spinGenerators s) := Subtype.finite
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨U, hU, hgood⟩ := exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 2).1
    (Q := fun K => ∀ x : D.spinGenerators s, Odd (trianglesVanishingAt (G.quadruple hs hS hc)
      0 1 2 K x.1.1 (hs.topFirst hS hc).1 (e x).1.1
      {p | (∀ k, p ∉ circleSet ((G.quadruple hs hS hc).curve k)) ∧
        IsTriangleMultiplicity (S := S) p (ψ₀ x) 0}).ncard)
    fun J hJ hlim K hK hKlim => eventually_all.2 fun x => (hψ x).2 J hJ hlim K hK hKlim
  refine ⟨U, hU, fun J₁ h₁ J₂ h₂ J₃ h₃ hp₁ hp₂ hp₃ PK hPK => ?_⟩
  obtain ⟨L, ⟨hPKL, T, hfam⟩, hodd⟩ := hgood J₁ h₁ J₂ h₂ J₃ h₃ hp₁ hp₂ hp₃
    (fun L => PK L ∧ ∃ T, IsTriangleFamily (range ∘ (G.quadruple hs hS hc).curve 0)
      (range ∘ (G.quadruple hs hS hc).curve 1) (range ∘ (G.quadruple hs hS hc).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L)
    fun T hT' => ⟨(hPK T hT').1, (hPK T hT').2.imp
      fun K hK => ⟨hK.1, hK.2.1, fun L hL => ⟨hK.2.2 L hL, T, L.2⟩⟩⟩
  refine ⟨L, hPKL, ?_⟩
  -- bijective at multiplicity zero
  have hbase : ∀ k, pushPoint F w a m ∉ circleSet ((G.quadruple hs hS hc).curve k) := fun k =>
    (G.quadruple hs hS hc).w_notMem ⟨0, Nat.one_pos⟩ k
  have hca : ∀ k, IsClosed ((range ∘ G.lower) k) := fun k =>
    (isCompact_range (hT.2.1.isCurveFamily.continuous k)).isClosed
  have hcb : ∀ k, IsClosed ((range ∘ G.meridianSystem) k) := fun k =>
    (isCompact_range (hT.2.2.1.isCurveFamily.continuous k)).isClosed
  have hoff₂ : ∀ {p : S}, p ∈ offTriple G.lower G.meridianSystem (G.middleSystem hε hε') →
      p ∈ offCurves (range ∘ G.lower) (range ∘ G.meridianSystem) := fun {p} hp => by
    obtain ⟨hpa, hpb, -⟩ := notMem_of_mem_offTriple hp
    rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [hpa k hk, hpb k hk]
  let gx : D.spinGenerators s → SymmetricProductSpace S (n + 1) := fun x => x.1.1
  have hpot : ∀ p, ∃ f : SymmetricProductSpace S (n + 1) → ℤ, p ∈ Dsep →
      IsPotential (S := S) (range ∘ G.lower) (range ∘ G.meridianSystem) (pushPoint F w a m) p
        (range gx) f := fun p => by
    by_cases hp : p ∈ Dsep
    · obtain ⟨f, hf⟩ := exists_isPotential (S := S) (hoff₂ (hoff hbase)) (hoff₂ (hsepD p hp).1)
        (G := range gx) (range_subset_iff.2 fun x => x.1.2) (x₀ := gx x₁) x₁.1.2
        (hasBalancedLoops_of_periodic hca hcb (hoff₂ (hoff hbase)) (hoff₂ (hsepD p hp).1)
          (fun R hR => quadruple_periodicDomain_eq_zero hs hS hc (i := 0) (j := 1) (by decide)
            ⟨A₀, B₀, ι₀, d₀ m hm⟩ hM hR p fun hmem => hoff₂ (hsepD p hp).1 hmem) _)
        (forall_mem_range.2 fun x => SpinClass.joined_of_mem_spinGenerators D x₁.2 x.2)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose pot hpot using hpot
  let K : ℂ → ∀ x : SymmetricProductSpace S (n + 1),
      TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) x := L
  have hpos : ∀ (x v : SymmetricProductSpace S (n + 1))
      (ψ : TriangleClass (torus (range ∘ G.lower)) (torus (range ∘ G.meridianSystem))
        (torus (range ∘ G.middleSystem hε hε')) x (G.topFirst ε) v),
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (n + 1) → ℂ) K ψ,
        ∀ p ∈ offTriple G.lower G.meridianSystem (G.middleSystem hε hε'), ∀ k,
          IsTriangleMultiplicity p ψ k → 0 ≤ k := fun x v ψ u hu p hp k hk => by
    obtain ⟨fd, -, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam hu
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    have hp' : p ∉ circleSet ((G.quadruple hs hS hc).curve 0) ∧
        p ∉ circleSet ((G.quadruple hs hS hc).curve 1) ∧
        p ∉ circleSet ((G.quadruple hs hS hc).curve 2) :=
      ⟨fun h => hp (Or.inl (Or.inl h)), fun h => hp (Or.inl (Or.inr h)), fun h => hp (Or.inr h)⟩
    rw [(hmult p hp'.1 hp'.2.1 hp'.2.2 k).1 hk]
    exact hnn p ⟨⟨trivial, fun h => h.elim hp'.1 hp'.2.1⟩, hp'.2.2⟩
  refine bijective_levelMap_selected hT (by omega) hPer (l := l) (K := K)
    (Sel := fun x v ψ => κ x (G.topFirst ε) v ψ = l)
    (fun x v ψ => ⟨fun h => h ▸ hκ _ _ _ ψ, hκu ψ l⟩) hpos
    (gx := gx) (fun x x' hx => Subtype.ext (Subtype.ext hx))
    (fun x => x.1.2.2) (gv := fun y : D'.spinGenerators t' => y.1.1) e ψ₀ hval
    (fun x => (hψ x).1) (fun p hp => (hsepD p hp).1) (fun x p hp => (hsepD p hp).2.2 x) ?_ V₀
    hV₀ hsep (fun p x => pot p x.1.1) ?_
    (Dpos := {p | ∃ i u y, ((0 < y ∧ y < ε * Real.sin u) ∨ (ε * Real.sin u < y ∧ y < 0)) ∧
      F.band i (u, y) = p ∧ p ∈ offTriple G.lower G.meridianSystem (G.middleSystem hε hε') ∧
      ∀ x, IsTriangleMultiplicity p (ψ₀ x) 0})
    (fun p ⟨_, _, _, _, _, h, _⟩ => h) (fun x p ⟨_, _, _, _, _, _, h⟩ => h x) ?_
    (Dodd := fun x => {p | (∀ k, p ∉ circleSet ((G.quadruple hs hS hc).curve k)) ∧
      IsTriangleMultiplicity p (ψ₀ x) 0})
    (fun x p hp => hoff hp.1) (fun x => ⟨hbase, (hψ x).1⟩) (fun x p hp => hp.2)
    (fun x R hR h0 => hside R hR (hside₁.mono fun r hr => by
      rw [h0 _ ⟨(hr _ (Or.inl rfl)).1, (hr _ (Or.inl rfl)).2 x⟩,
        h0 _ ⟨(hr _ (Or.inr rfl)).1, (hr _ (Or.inr rfl)).2 x⟩]))
    hodd (fun x y => rfl) fun x y k hk => ?_
  · rintro R ⟨ra, rb, rc, hR⟩ hRn p hp
    obtain ⟨nv, hnv⟩ := exists_lensValues_of_null hs (by linarith) (show ε ≤ w / 2 by linarith) hS
      hc hab hR ((hnull hR).2 hRn)
    by_cases hb : ∃ i u y, |y| < 1 ∧ F.band i (u, y) = p
    · obtain ⟨i, u, y, hy, hb⟩ := hb
      have hεy : ε ≤ |y| := not_lt.1 fun hlt => (hsepD p hp).2.1 i (u, y) hlt hb
      have hsin : |ε * Real.sin u| ≤ ε := by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one u)
      rw [(hnv p (hsepD p hp).1).1 i u y hy hb, if_neg (fun h => ?_), if_neg (fun h => ?_)]
      · linarith [h.1, h.2, (abs_le.1 hsin).1, abs_of_neg h.2]
      · linarith [h.1, h.2, (abs_le.1 hsin).2, abs_of_pos h.1]
    · push Not at hb
      exact (hnv p (hsepD p hp).1).2 fun i p' hp' e => hb i p'.1 p'.2 hp' e
  · intro x x'
    obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D x.2 x'.2
    refine ⟨φ, fun p hp n₁ m₁ hn₁ hm₁ => ?_⟩
    have := hpot p hp _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ φ m₁ n₁ hm₁ hn₁
    linarith
  · rintro R ⟨ra, rb, rc, hR⟩ hRn hpos
    refine eq_zero_of_null_of_nonneg hs (by linarith) (show ε ≤ w / 2 by linarith) hS hc hab hR
      ((hnull hR).2 hRn) (fun i => ?_) fun i => ?_
    · obtain ⟨u, y, h₁, h₂, h₃, h₄⟩ := hup i
      exact ⟨u, y, h₁, h₂, h₃, hpos _ ⟨i, u, y, Or.inl ⟨h₁, h₂⟩, rfl, h₃, h₄⟩⟩
    · obtain ⟨u, y, h₁, h₂, h₃, h₄⟩ := hlow i
      exact ⟨u, y, h₁, h₂, h₃, hpos _ ⟨i, u, y, Or.inr ⟨h₁, h₂⟩, rfl, h₃, h₄⟩⟩
  · show selectedLevelCount (range ∘ G.lower) (range ∘ G.meridianSystem)
      (range ∘ G.middleSystem hε hε') (pushPoint F w a m) (θ := G.topFirst ε)
      (fun x v ψ => κ x (G.topFirst ε) v ψ = l) K (gx x) y.1.1 k = 0
    unfold selectedLevelCount
    refine Eq.trans (congrArg Nat.cast (congrArg Set.ncard (eq_empty_of_forall_notMem ?_)))
      (by simp)
    rintro u ⟨ψ, -, -, hm', hu⟩
    exact hk.not_ge (hpos _ _ ψ u hu _ (hoff hbase) k ((hm' k).2 rfl))

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
