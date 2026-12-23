import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Proofs.TurnShift

/-!
# The members at a pushed frame and the dictionary

A frame with more turns than the outgoing end has structures has members at every generator in
every residue of the turns modulo the jump of a least periodic domain, and two of them one jump
apart.  If the value of each member is the number of a structure of the trace over the structures
of its ends, the dictionary of the frame has its shift and its members (Ozsváth and Szabó,
Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_member_turn`: a member in every
  residue.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eventually_shift_and_members`: the inputs
  of the dictionary. -/

open scoped Manifold ContDiff Real Topology unitInterval ComplexConjugate

open Set Function Filter Manifold Metric AlgebraicTopology SingularSimplex HeegaardFloer
  HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding

open Canon (coreCircle)

open FloerTheory.NegativeDefinite.TraceSquare
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {n : ℕ} {F : TriangleFrame S n} {a m : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q K : Set S} {circ : S → Fin (n + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- **A member in every residue.** -/
theorem exists_member_turn (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a)
    (hs : (h.frame ha hm).IsSmall Q K circ lo up ch q hε hε') {z : S}
    (hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') z) {x θ v : SymmetricProductSpace S (n + 1)}
    (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x θ v)
    (hab : (intersectionMatrix (h.frame ha hm).lower (h.frame ha hm).meridianSystem).det ≠ 0)
    (hac : (intersectionMatrix (h.frame ha hm).lower
      ((h.frame ha hm).middleSystem hε hε')).det ≠ 0)
    (hle : (intersectionMatrix (h.frame ha hm).lower
      ((h.frame ha hm).middleSystem hε hε')).det.natAbs ≤ a)
    {P : S → ℤ} {pa pb pc : Fin (n + 1) → ℤ}
    (hP : HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') z P pa pb pc)
    (hleast : ∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower
      (h.frame ha hm).meridianSystem ((h.frame ha hm).middleSystem hε hε') z R ra rb rc →
        pc (Fin.last n) ∣ rc (Fin.last n)) (r : ℤ) :
    ∃ j : Fin a, pb (Fin.last n) ∣ ((j : ℕ) + 1 : ℤ) - r := by
  obtain ⟨-, hdvd⟩ := least_jump_dvd_det hT (Nat.succ_pos n) ψ hab
    (fun i j hj => algebraicIntersection_lower_middle hs i j hj) hP hleast
  set p := pb (Fin.last n)
  have hp0 : p ≠ 0 := ne_zero_of_dvd_ne_zero hac hdvd
  have hpa : p.natAbs ≤ a :=
    le_trans (Nat.le_of_dvd (Int.natAbs_pos.2 hac) (Int.natAbs_dvd_natAbs.2 hdvd)) hle
  have h1 := Int.emod_nonneg (r - 1) hp0
  have h2 : (r - 1) % p < p.natAbs := Int.emod_lt (r - 1) hp0
  refine ⟨⟨((r - 1) % p).toNat, by omega⟩, ?_⟩
  have e : (((r - 1) % p).toNat : ℤ) = (r - 1) % p := Int.toNat_of_nonneg h1
  refine ⟨-((r - 1) / p), ?_⟩
  show (((r - 1) % p).toNat : ℤ) + 1 - r = _
  rw [e]
  linarith [Int.emod_def (r - 1) p]

variable {M N : BordismB.ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
  {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ₁ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p₀ : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1}
  {T' : Knot.Tube K'} {F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N.carrier N.orientation}
  {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

/-- **Shift and members.** -/
theorem eventually_shift_and_members
    -- the trace
    (hflow : IsSaddleFlow W ι φ₁ X b p₀ κ κ' oU C C') (hlow : IsLowSphere φ₁ κ b Fs)
    (hW : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ₁ κ κ' b C) (handleMap ι φ₁ κ' b C' ∘ handlePlanes))
    (hB : F₁.coreCircle = coreCircle (highFoot φ₁ κ' b))
    (hmer : ∀ (c : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (c * Complex.I) →
      F₁.h (c, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
        crossMap φ₁ κ κ' (Fs.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)))
    {aF : ℚ}
    (hcount : aF * (Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) : ℚ) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ r ∈ Icc (0 : ℝ) 1,
      W.outEnd (γ r) = cylinderMap W φ₁ κ κ' b C ((longitudeLoop Fs r : M.carrier), 1))
    {A : singularChain W.carrier 2}
    (hA : A ∈ singularChainsIn W.carrier (range (cylinderMap W φ₁ κ κ' b C)) 2)
    (hAb : singularChainBoundary W.carrier 2 A = Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    (τ : ℤˣ)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    -- the turns
    (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a) (hn : 0 < n)
    (hturns : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) < a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) (hε' : ε ≤ 1) (_ : 4 * ε ≤ w)
    (_ : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10)))
    {Q K : Set S} {circ : S → Fin (n + 1)} {lo up : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    {hS : _root_.Surface.IsOfType S (n + 1) 0 0}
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
    (_ : IsComplexHeegaardDiagram o₃ (n + 1) 1 A₃ B₃
      (fun k : Fin (n + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).lower k)
      (fun k : Fin (n + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).longitudeSystem ε k) w₃ ι₃),
    -- the value of a member
    (∀ j (_ : 0 < j) (hj : j < a) (P : S → ℤ) (pa pb pc : Fin (n + 1) → ℤ),
      HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j) P pa pb pc →
      (∀ R ra rb rc, HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j) R ra rb rc →
            pc (Fin.last n) ∣ rc (Fin.last n)) →
      ∀ (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked j hj.le) (d₀ j hj.le) hs₀).Generator)
        (p : SymmetricProductSpace S (n + 1)), x.1 = p →
        ∀ (r : ℤ), 1 ≤ r → r ≤ a → ∀ (v : SymmetricProductSpace S (n + 1))
          (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (n + 1)))
          (vb vc : Fin (n + 1) → ℝ → ℝ) (i : Equiv.Perm (Fin (n + 1)))
          (α β φ φ₀ φ' u₀ u₁ w₀ w₁ wc : Fin (n + 1) → ℝ)
          (hu : IsWhitneyTriangle (torus (range ∘ (h.frame ha hm).lower))
            (torus (range ∘ (h.frame ha hm).meridianSystem))
            (torus (range ∘ (h.frame ha hm).middleSystem hε hε'))
            p ((h.frame ha hm).topFirst ε) v u),
          (IsBoundaryLift ((h.frame ha hm).middleSystem hε hε') u (π / 2) π vc ∧
          IsBoundaryLift (h.frame ha hm).meridianSystem u π (3 * π / 2) vb ∧
          (∀ k, |β k - α k| < 2 * π) ∧
          (∀ (l : Fin n), ∀ r ∈ uIcc (α l.castSucc) (β l.castSucc),
            (h.frame ha hm).lower (i l.castSucc) (Circle.exp r) ∈ F.band l '' {q | |q.2| < 1}) ∧
          (∀ r ∈ uIcc (α (Fin.last n)) (β (Fin.last n)),
            (h.frame ha hm).lower (i (Fin.last n)) (Circle.exp r) ∈
              F.torus '' {q | q.1 ∈ Icc 0 (2 * w)}) ∧
          (∀ k, ∀ r ∈ uIcc (α k) (β k), r ≠ α k → (h.frame ha hm).lower (i k) (Circle.exp r) ∉
            circleSet (h.frame ha hm).meridianSystem) ∧
          (∀ k, vb k π = φ' k ∧ vb k (3 * π / 2) = φ k ∧ φ' k = φ₀ k +
            (Fin.snoc (α := fun _ => ℤ) (fun _ => 0) (r) k : ℤ) * (2 * π)) ∧
          ∀ k,
            (∀ r ∈ uIcc (vc k (π / 2)) (wc k), (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
              ∉ circleSet (h.frame ha hm).meridianSystem) ∧
            (∀ r ∈ uIcc (wc k) (vc k π), (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
              ∉ circleSet (h.frame ha hm).lower) ∧
            (∀ r ∈ uIcc (wc k) (vc k π), r ≠ vc k π →
              (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
                ∉ circleSet (h.frame ha hm).meridianSystem) ∧
            (h.frame ha hm).lower (i k) (Circle.exp (α k)) =
              (h.frame ha hm).meridianSystem k (Circle.exp (φ k)) ∧
            (h.frame ha hm).lower (i k) (Circle.exp (β k)) =
              (h.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k (π / 2))) ∧
            (h.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k π)) =
              (h.frame ha hm).meridianSystem k (Circle.exp (φ' k)) ∧
            (u₀ k - α k) * (u₁ k - α k) < 0 ∧ (w₀ k - β k) * (w₁ k - β k) < 0 ∧
            (∀ r ∈ uIcc (u₀ k) (u₁ k), r ≠ α k → (h.frame ha hm).lower (i k) (Circle.exp r) ∉
              circleSet (h.frame ha hm).meridianSystem ∪
                circleSet ((h.frame ha hm).middleSystem hε hε')) ∧
            (∀ r ∈ uIcc (w₀ k) (w₁ k), r ≠ β k → (h.frame ha hm).lower (i k) (Circle.exp r) ∉
              circleSet (h.frame ha hm).meridianSystem ∪
                circleSet ((h.frame ha hm).middleSystem hε hε')) ∧
            (0 < (wc k - vc k π) *
                (conj (velocity ((h.frame ha hm).middleSystem hε hε' k) (Circle.exp (vc k π))) *
                  velocity ((h.frame ha hm).meridianSystem k) (Circle.exp (φ' k))).im ↔
              0 < (u₁ k - α k) *
                (conj (velocity ((h.frame ha hm).lower (i k)) (Circle.exp (α k))) *
                  velocity ((h.frame ha hm).meridianSystem k) (Circle.exp (φ k))).im) ∧
            0 < (u₁ k - α k) * (β k - α k) ∧ 0 < (w₁ k - β k) * (β k - α k)) →
            ∀ s s' (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le)
                (d₁ j hj.le) hs₁).Generator) l,
              x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked j hj.le) (d₀ j hj.le)
                hs₀).spinGenerators s →
              y.1 = v →
              y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj.le)
                (d₁ j hj.le) hs₁).spinGenerators s' →
              HasTriangleChernPairing (pushPoint F w a j) (Quot.mk _ ⟨u, hu⟩ :
                TriangleClass (torus (range ∘ (h.frame ha hm).lower))
                  (torus (range ∘ (h.frame ha hm).meridianSystem))
                  (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) p
                  ((h.frame ha hm).topFirst ε) v) P l →
              ∃ S₁ : SpinCStructure W.orientation,
                RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
                RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ s' ∧
                SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A S₁
                  (((τ : ℤ) : ℚ) * l / pc (Fin.last n))) →
    (∀ j (_ : 0 < j) (_ : j < a) (P : S → ℤ) (pa pb pc : Fin (n + 1) → ℤ),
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
            (Λ + 2 * (aF * pc (Fin.last n)) * k)) ∧
    ∀ j (_ : 0 < j) (hj : j < a) (P : S → ℤ) (pa pb pc : Fin (n + 1) → ℤ),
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
                  (((τ : ℤ) : ℚ) * l / pc (Fin.last n)) := by
  filter_upwards [eventually_exists_members h ha hm] with ε hmem' hε hε' hεw hg Q K circ lo up ch q
    hS hall hc Δ hmarked A₀ B₀ ι₀ A₁ B₁ ι₁ A₃ B₃ ι₃ w₃ d₀ hs₀ d₁ hs₁ d₃ hvalue
  set G := h.frame ha hm with hG
  have key : ∀ j (_ : 0 < j) (hj : j < a),
      IsPointedTriple G.lower G.meridianSystem (G.middleSystem hε hε') (pushPoint F w a j) ∧
      (intersectionMatrix G.lower (G.middleSystem hε hε')).det.natAbs < a ∧
      (intersectionMatrix G.lower G.meridianSystem).det ≠ 0 ∧
      (intersectionMatrix G.lower (G.middleSystem hε hε')).det ≠ 0 := by
    intro j hj₀ hj
    obtain ⟨hT, -, -, -⟩ := frame_triples (F := G) (G := h.frame ha hj.le) rfl rfl rfl rfl
      (hall j hj.le) (by linarith [h.pos, h.le_radius, F.radius_lt])
      (show ε ≤ w / 2 by linarith [h.pos]) hS hc
    have e₁ := natAbs_det_eq_firstHomologyOrder hT.2.1 hT.2.2.2.1 hT.2.2.2.2.2.1 (d₁ j hj.le)
    refine ⟨hT, ?_,
      det_ne_zero_of_isRationalHomologySphere hT.2.1 hT.2.2.1 hT.2.2.2.2.1 (d₀ j hj.le) hM,
      det_ne_zero_of_isRationalHomologySphere hT.2.1 hT.2.2.2.1 hT.2.2.2.2.2.1 (d₁ j hj.le) hN⟩
    rw [(finite_and_natCard_vectorFieldClass N.orientation hN).2, ← e₁] at hturns
    exact hturns
  refine ⟨fun j hj₀ hj P pa pb pc hP hleast S₁ s s' Λ k hS₁ hS₁' hΛ => ?_,
    fun j hj₀ hj P pa pb pc hP hleast x p hxp => ?_⟩
  · obtain ⟨hT, hlt, hab, hac⟩ := key j hj₀ hj
    obtain ⟨x, hx⟩ := SpinClass.spinGenerators_nonempty
      (pairDiagramAt Δ 1 zero_ne_one (hmarked j hj.le) (d₀ j hj.le) hs₀) hM (Nat.succ_pos n) s
    obtain ⟨v, φ, φ₀, pb₀, la, lb, lc, -, hla, hlc, hsum, hturn, hdata⟩ :=
      hmem' hε hε' hg _ hT x.1 x.2
    obtain ⟨u₀', -, -, -, -, -, -, -, -, -, -, -, hu₀', -⟩ := hdata ⟨0, ha⟩
    obtain ⟨-, hdvd⟩ := least_jump_dvd_det hT (Nat.succ_pos n)
      (Quot.mk _ ⟨u₀', hu₀'⟩ : TriangleClass (torus (range ∘ G.lower))
        (torus (range ∘ G.meridianSystem)) (torus (range ∘ G.middleSystem hε hε')) x.1
        (G.topFirst ε) (v ⟨0, ha⟩))
      hab (fun i j hj => algebraicIntersection_lower_middle (hall m hm) i j hj) hP hleast
    set p := pb (Fin.last n) with hp
    have hp0 : p ≠ 0 := ne_zero_of_dvd_ne_zero hac hdvd
    have hpa : p.natAbs < a := lt_of_le_of_lt
      (Nat.le_of_dvd (Int.natAbs_pos.2 hac) (Int.natAbs_dvd_natAbs.2 hdvd)) hlt
    -- two members one jump apart
    obtain ⟨j₀, j₁, hj₀₁⟩ : ∃ j₀ j₁ : Fin a, ((j₁ : ℕ) : ℤ) - (j₀ : ℕ) = p := by
      rcases le_total 0 p with hp' | hp'
      · exact ⟨⟨0, ha⟩, ⟨p.toNat, by omega⟩, by simp [Int.toNat_of_nonneg hp']⟩
      · exact ⟨⟨(-p).toNat, by omega⟩, ⟨0, ha⟩, by simp [Int.toNat_of_nonneg (neg_nonneg.2 hp')]⟩
    obtain ⟨u, vb, vc, i, α, β, φ', a₀, a₁, b₀, b₁, wc, hu, hdu⟩ := hdata j₀
    obtain ⟨u', vb', vc', i', α', β', φ'', a₀', a₁', b₀', b₁', wc', hu', hdu'⟩ := hdata j₁
    obtain ⟨hvc, hvb, hb1, hb2, hb3, -, hturns₀, hk⟩ := id hdu
    obtain ⟨hvc', hvb', -, -, -, -, hturns₁, -⟩ := id hdu'
    obtain ⟨e₀, e₁, e₂⟩ := hturns₀ (Fin.last n)
    obtain ⟨e₀', e₁', e₂'⟩ := hturns₁ (Fin.last n)
    simp only [Fin.snoc_last] at e₂ e₂'
    exact exists_shift_at_turn_of_pair hflow hlow hW hB hmer hcount hγ hA hAb τ h ha hm hj.le hn
      hεw (hall j hj.le) (hS := hS) (hc := hc) (Δ := Δ) (hz := hmarked j hj.le) (d₀ := d₀ j hj.le)
      (d₁ := d₁ j hj.le) (hs₁ := hs₁) d₃ hM hN hM₃ hcard hP hleast (la j₀) (lb j₀) (lc j₀) (la j₁)
      (lb j₁) (lc j₁) (hla _) (hlc _) (hla _) (hlc _) (hsum _) (hsum _)
      (fun f => by
        rw [hturn j₁ f, hturn j₀ f, ← hp]
        have e := congrArg (Int.cast : ℤ → ℝ) hj₀₁
        push_cast at e ⊢
        linear_combination (Circle.degree (f.comp ⟨G.meridianSystem (Fin.last n),
          (G.isSmoothEmbedding_meridianSystem (Fin.last n)).isEmbedding.continuous⟩) : ℝ) * e)
      hu hu' hvb hvb' (m₀ := p) (m₁ := 0)
      (by
        rw [e₀', e₀, e₂', e₂, ← hj₀₁]
        push_cast
        ring)
      (by rw [e₁', e₁]; simp) (e := -1) (by simp [hp])
      (fun t₁ y l hy hy' hl => hvalue j hj₀ hj P pa pb pc hP hleast x x.1 rfl _ (by omega)
        (by omega) _ u vb vc i α β φ φ₀ φ' a₀ a₁ b₀ b₁ wc hu hdu s t₁ y l hx hy hy' hl)
      (fun t₁ y l hy hy' hl => hvalue j hj₀ hj P pa pb pc hP hleast x x.1 rfl _ (by omega)
        (by omega) _ u' vb' vc' i' α' β' φ φ₀ φ'' a₀' a₁' b₀' b₁' wc' hu' hdu' s t₁ y l hx hy hy'
        hl)
      hS₁ hS₁' hΛ k
  · obtain ⟨hT, hlt, hab, hac⟩ := key j hj₀ hj
    subst hxp
    obtain ⟨v, φ, φ₀, pb₀, la, lb, lc, hpb₀, hla, hlc, hsum, hturn, hdata⟩ :=
      hmem' hε hε' hg _ hT x.1 x.2
    choose u vb vc i α β φ' a₀ a₁ b₀ b₁ wc hu hdu using hdata
    refine ⟨Fin a, v, fun j => ((j : ℕ) + 1 : ℤ), pb₀, la, lb, lc,
      exists_member_turn h ha hm (hall m hm) hT
        (Quot.mk _ ⟨u ⟨0, ha⟩, hu _⟩ : TriangleClass (torus (range ∘ G.lower))
          (torus (range ∘ G.meridianSystem)) (torus (range ∘ G.middleSystem hε hε')) x.1
          (G.topFirst ε) (v ⟨0, ha⟩))
        hab hac hlt.le hP hleast, hpb₀, hla, hlc, hsum, hturn,
      fun k => ⟨Quot.mk _ ⟨u k, hu k⟩, fun s s' y l => ?_⟩⟩
    exact hvalue j hj₀ hj P pa pb pc hP hleast x x.1 rfl _ (by omega) (by omega) _ (u k) (vb k)
      (vc k) (i k) (α k) (β k) φ φ₀ (φ' k) (a₀ k) (a₁ k) (b₀ k) (b₁ k) (wc k) (hu k) (hdu k)
      s s' y l

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
