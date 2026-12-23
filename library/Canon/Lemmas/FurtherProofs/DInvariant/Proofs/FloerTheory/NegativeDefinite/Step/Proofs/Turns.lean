import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedTurn
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedWindow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameBlock
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameDegree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameSign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.NullDomains
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.TurnMember
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.SelectedClasses

/-!
# A window of turns at one frame

In a pushed frame the member of bounded correction term at the chosen turn moves to all turns
near it: the sorting of the triangles by their Chern values on the domain of negative square is
kept, its classes differ by discs between the basepoints, so the selected counts stay onto, and
one of finitely many systems makes them chain maps over the integers.  With the structures and
degrees that the values give at the turns this is a signed window of turns.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_class_at_top`: a triangle class at
  the top.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasSignedTurnWindow_of_frame`: the window.
  -/

open scoped Manifold ContDiff Topology Polynomial

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily AlgebraicTopology FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus FloerAnalysis.FlavourLevels
  FloerAnalysis.BasepointChange FloerAnalysis.Winding FloerTheory.CorrectionTerm
  FurtherProofs.DInvariant.FloerTheory.CorrectionTerm FloerTheory.TriangleLevels

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {n : ℕ} {F : TriangleFrame S n} {a m K : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q Kc : Set S} {circ : S → Fin (n + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (n + 1) 0 0}
  {M N : BordismB.ClosedOrientedManifold 3}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃] [CompactSpace M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

omit [CompactSpace S] in
/-- **A class at the top.**  Some triangle class at the top leaves each generator at the chosen
turn. -/
theorem exists_class_at_top (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a)
    (hε20 : ε < 1 / 20) (hεw : 4 * ε ≤ w)
    (hall : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q Kc circ lo up ch q hε hε')
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hm).quadruple (hall m hm) hS hc)}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin ((h.frame ha hm).quadruple (hall m hm) hS hc).d → ℂ)
      (SymmetricProductSpace ((h.frame ha hm).quadruple (hall m hm) hS hc).Surface
        ((h.frame ha hm).quadruple (hall m hm) hS hc).d))}
    {z : Finset S}
    {g : ((h.frame ha hm).quadruple (hall m hm) hS hc).Generator 0 1 ⊕
        ((h.frame ha hm).quadruple (hall m hm) hS hc).Generator 0 3 ≃
      ((h.frame ha hm).quadruple (hall m hm) hS hc).Generator 0 2}
    (H : TriangleModel Δ (h.frame ha hm).coarseSystem Q Kc circ lo up ch q z O
      ((hall m hm).topFirst hS hc) ((hall m hm).topSecond hS hc) g)
    (HT : PlusTops Δ O ((hall m hm).topFirst hS hc) ((hall m hm).topSecond hS hc))
    (hadm : ((h.frame ha hm).quadruple (hall m hm) hS hc).IsAdmissible)
    (hmarked : ∀ i ≤ a, pushPoint F w a i ∈ Δ.marked)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
    (d₀ : IsComplexHeegaardDiagram M.orientation (n + 1) 1 A₀ B₀
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₀ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₀ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a m)) ι₀)
    (hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 1) → ∀ z, u z = u 0)
    (d₁ : IsComplexHeegaardDiagram N.orientation (n + 1) 1 A₁ B₁
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₁ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₁ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a m)) ι₁)
    (hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 2) → ∀ z, u z = u 0)
    (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked m hm) d₀ hs₀).Generator) :
    ∃ y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hm) d₁ hs₁).Generator,
      Nonempty (TriangleClass (torus (range ∘ (h.frame ha hm).lower))
        (torus (range ∘ (h.frame ha hm).meridianSystem))
        (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x.1
        ((h.frame ha hm).topFirst ε) y.1) := by
  obtain ⟨V, hV, o₁, o₂, hsg⟩ := exists_signedStep_pushPoints hε20 hεw hall Δ hmarked
  obtain ⟨s, -, -⟩ := SpinClass.existsUnique_mem_spinGenerators _ x
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_vectorFieldClass N.orientation hN
  have := hN.2.2.2.2.2
  obtain ⟨s'⟩ : Nonempty (Manifold.VectorFieldClass (𝓡 3) N.carrier) :=
    (Nat.card_pos_iff.1 (hcard ▸ Nat.card_pos)).1
  obtain ⟨J, L, -, -, -, -, -, -, -, -, -, e, lt, -, f₂, H', hD⟩ := exists_paths_of_quadruple H HT
    hadm (hasPlusSquareZero MinusParity.systemInputs) hasPlusTriangleFacts
    (d₀ := d₀) (hs₀ := hs₀) (d₁ := d₁) (hs₁ := hs₁)
    (P₀ := fun _ => True) (P₁ := fun _ => True)
    (holdsForGenericPath_imp _ (holdsForGenericPath_signedLevels hM (Nat.succ_pos n) s)
      fun _ _ => trivial)
    (holdsForGenericPath_imp _ (holdsForGenericPath_signedLevels hN (Nat.succ_pos n) s')
      fun _ _ => trivial)
    (R₀ := fun _ => True) (R₁ := fun _ => True) (R₃ := fun _ => True)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial) hsg
  obtain ⟨ψ, -, -⟩ :=
    MinusTriangle.exists_class_of_triangleLevelCount_ne_zero ((hD.f_diag x).trans_ne one_ne_zero)
  exact ⟨⟨(e (Sum.inl x)).1, (e (Sum.inl x)).2⟩, ⟨ψ⟩⟩

omit [CompactSpace M₃] in
/-- **A signed window of turns at one frame.**  If the value of a member at the turn `m` gives
its structures and degrees at the inner turns `m + i` as `T (k₀ + ε i)`, `R (k₀ + ε i)`, there is a
signed window of the turns `-K, …, K` above every `C` with `C + d(s) + 2 nb ≤ d(s')` for all
`s'`. -/
theorem hasSignedTurnWindow_of_frame (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a) (hKm : K < m)
    (hma : m + K < a) (ht : 0 < n) (hε20 : ε < 1 / 20) (hεw : 4 * ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10)))
    (hall : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q Kc circ lo up ch q hε hε')
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hm).quadruple (hall m hm) hS hc)}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin ((h.frame ha hm).quadruple (hall m hm) hS hc).d → ℂ)
      (SymmetricProductSpace ((h.frame ha hm).quadruple (hall m hm) hS hc).Surface
        ((h.frame ha hm).quadruple (hall m hm) hS hc).d))}
    {z : Finset S}
    {g : ((h.frame ha hm).quadruple (hall m hm) hS hc).Generator 0 1 ⊕
        ((h.frame ha hm).quadruple (hall m hm) hS hc).Generator 0 3 ≃
      ((h.frame ha hm).quadruple (hall m hm) hS hc).Generator 0 2}
    (H : TriangleModel Δ (h.frame ha hm).coarseSystem Q Kc circ lo up ch q z O
      ((hall m hm).topFirst hS hc) ((hall m hm).topSecond hS hc) g)
    (HT : PlusTops Δ O ((hall m hm).topFirst hS hc) ((hall m hm).topSecond hS hc))
    (hadm' : IsAdmissibleInside hall hS hc)
    (hmarked : ∀ i ≤ a, pushPoint F w a i ∈ Δ.marked)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
    {A₃ B₃ : Set M₃} {ι₃ : S → M₃}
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
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₃ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₃ ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 3 k)
      (fun _ => ι₃ (pushPoint F w a m)) ι₃)
    (hs₃ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple (hall m hm) hS hc).curve 3) → ∀ z, u z = u 0)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (hinf : MirrorDegree.HaveInfinityTowers)
    (hd₀ : ∀ s, ∃! e, IsCorrectionTermModTwo M.orientation s e)
    (hd₁ : ∀ s, ∃! e, IsCorrectionTermModTwo N.orientation s e)
    {nb : ℕ}
    (hn : (pairDiagramAt Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm (hmarked m hm) d₃
        hs₃).HoldsForGenericPath fun J =>
      HasPlusBound (pairDiagramAt Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm (hmarked m hm) d₃ hs₃) J
        nb)
    (s : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier} {R : ℤ → ℚ} {C : ℚ}
    (hC : ∀ s' e e', IsCorrectionTermModTwo M.orientation s e →
      IsCorrectionTermModTwo N.orientation s' e' → C + e + 2 * nb ≤ e')
    (hdict : ∀ (P : S → ℤ) (qP : ℤ),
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
            (((l - 2 * P (pushPoint F w a j) : ℤ) : ℚ) ^ 2 / qP + 1) / 4) :
    HasSignedTurnWindow deg s T R C K := by
  classical
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  let G := h.frame ha hm
  let hs := hall m hm
  let D := fun j (hj : j ≤ a) => pairDiagramAt Δ 1 zero_ne_one (hmarked j hj) (d₀ j hj) hs₀
  let D' := fun j (hj : j ≤ a) =>
    pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked j hj) (d₁ j hj) hs₁
  have hma' : m < a := by omega
  have hm₀ : 0 < m := by omega
  obtain ⟨V, hV, o₁, o₂, hsg⟩ := exists_signedStep_pushPoints hε20 hεw hall Δ hmarked
  -- some class at the top
  obtain ⟨x', -⟩ := SpinClass.spinGenerators_nonempty (D m hm) hM (Nat.succ_pos n) s
  obtain ⟨y', ⟨ψ'⟩⟩ := exists_class_at_top h ha hm hε20 hεw hall H HT (hadm' m hm₀ hma') hmarked
    hM hN (d₀ m hm) hs₀ (d₁ m hm) hs₁ x'
  obtain ⟨P, u, qP, hPer, hP, hqP, -, -, hσ⟩ := exists_frame_negative h ha hm hs hS hc hg
    (d₀ m hm) hM (d₁ m hm) hN d₃ hM₃ hcard ψ'
  obtain ⟨hT, -, -, -⟩ := frame_triples (F := G) (G := G) rfl rfl rfl rfl hs (by linarith)
    (show ε ≤ w / 2 by linarith) hS hc
  have hab := det_ne_zero_of_isRationalHomologySphere hT.2.1 hT.2.2.1 hT.2.2.2.2.1 (d₀ m hm) hM
  obtain ⟨κ, hκ, hκ₁, hκ₂, hκ₃⟩ := exists_chern_sorting (by omega) hT hPer
  have hdegree : ∀ j (hj : j ≤ a) (x : (D j hj).Generator) (y : (D' j hj).Generator)
      (ψ : TriangleClass (torus (range ∘ G.lower)) (torus (range ∘ G.meridianSystem))
        (torus (range ∘ G.middleSystem hε hε')) x.1 (G.topFirst ε) y.1) (k : ℤ),
      IsTriangleIndex (range ∘ G.lower) (range ∘ G.meridianSystem)
        (range ∘ G.middleSystem hε hε') ψ 0 →
      IsTriangleMultiplicity (pushPoint F w a j) ψ k →
      deg (D' j hj) y - deg (D j hj) x =
        (((κ _ _ _ ψ - 2 * P (pushPoint F w a j) : ℤ) : ℚ) ^ 2 / qP + 1) / 4 + 2 * k := by
    intro j hj x y ψ k hμ hk
    obtain ⟨-, -, hT', hθ⟩ := frame_triples (F := G) (G := h.frame ha hj) rfl rfl rfl rfl
      (hall j hj) (by linarith) (show ε ≤ w / 2 by linarith) hS hc
    exact deg_sub_at_pushPoint h ha hm hj ht (by linarith) hg hdeg hM hN hT hT' hσ hP hqP hθ
      (hκ _ _ _ ψ) (fun R' ra rb rc hR h0 => hasTriangleChernPairing_frame_null hs (by linarith)
        (show ε ≤ w / 2 by linarith) hS hc hab hP hqP.ne ψ hR h0) hμ hk
  let r : ℤ → ℚ := fun γ => (((γ - 2 * P (pushPoint F w a m) : ℤ) : ℚ) ^ 2 / qP + 1) / 4
  have hrfin : ∀ c : ℚ, {γ | c ≤ r γ}.Finite := fun c => by
    obtain ⟨b, hb⟩ := exists_nat_gt |(c * 4 - 1) * qP|
    refine (Set.finite_Icc (2 * P (pushPoint F w a m) - b)
      (2 * P (pushPoint F w a m) + b)).subset fun γ hγ => ?_
    replace hγ : c ≤ r γ := hγ
    simp only [r] at hγ
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4), ← sub_le_iff_le_add,
      le_div_iff_of_neg (by exact_mod_cast hqP)] at hγ
    have hsq : (γ - 2 * P (pushPoint F w a m)) ^ 2 < (b : ℤ) := by
      exact_mod_cast hγ.trans_lt ((le_abs_self _).trans_lt hb)
    have h1 := Int.le_self_sq (γ - 2 * P (pushPoint F w a m))
    have h2 := Int.le_self_sq (-(γ - 2 * P (pushPoint F w a m)))
    rw [neg_sq] at h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨γ₀, k₀, e, hCk, hdeg₀, hmem⟩ := exists_turnMember (hma := hma') hm₀
    (H.mono inter_subset_left (Filter.inter_mem H.nhds hV)) (HT.mono inter_subset_left) hadm' hεw
    hmarked hs₀ hs₁ hs₃ hM hN d₀ d₁ d₃ hdeg hinf hd₀ hd₁ hn hcard κ
    (fun _ _ _ _ φ ψ => hκ₁ _ _ _ _ φ ψ) (fun _ _ _ _ φ ψ => hκ₂ _ _ _ _ φ ψ)
    (fun _ _ _ _ ψ φ => hκ₃ _ _ _ _ ψ φ) (r := r) (fun x y ψ k hμ hk => hdegree m hm x y ψ k hμ hk)
    hrfin
    (fun i _ hia x₀ x v₀ v hx hv ψ₀ ψ he => differByDiscs_of_selection h ha hm hia.le ht hs.lt_half
      (by linarith) hg hT (frame_triples (F := G) (G := h.frame ha hia.le) rfl rfl rfl rfl
        (hall i hia.le) (by linarith) (show ε ≤ w / 2 by linarith) hS hc).2.1 hP hqP.ne (hs.topFirst hS hc).2 (fun x' v ψ => κ x' _ v ψ) (fun _ _ ψ => hκ _ _ _ ψ)
      (fun _ _ _ φ ψ => hκ₁ _ _ _ _ φ ψ) (fun _ _ φ ψ => hκ₂ _ _ _ _ φ ψ)
      (fun _ _ _ ψ φ => hκ₃ _ _ _ _ ψ φ) x.2 x₀.2 hx hv he)
    s
    (fun i _ hia x =>
      Set.ext_iff.1 (spinGenerators_pairDiagramAt_pushPoint h ha hm hia.le hm s) x)
    (fun s' γ ⟨x, y, ψ, hx, hy, hψ⟩ => by
      obtain ⟨k₀, e, hblk⟩ := hdict P qP hP hqP x y ψ γ hx (hψ ▸ hκ _ _ _ ψ)
      refine ⟨k₀, e, ?_, fun i hi₀ hia => ?_⟩
      · obtain ⟨-, hR⟩ := hblk m hm₀ hma'
        simpa [r] using hR
      obtain ⟨hy', hR⟩ := hblk i hi₀ hia
      have eN := spinGenerators_pairDiagramAt_eq_of_mem hy hy'
      refine ⟨Set.ext_iff.1 eN, fun x y ψ k hψ hμ hk => ?_⟩
      rw [hR, ← hψ]
      exact hdegree i hia.le x.1 y.1 ψ k hμ hk)
    hC hsg
  let jx : Finset.Icc (-(K : ℤ)) K → ℕ := fun i => ((m : ℤ) + i.1).toNat
  have hjx : ∀ i, jx i ≤ a ∧ 0 < jx i ∧ jx i < a ∧ (jx i : ℤ) - m = i.1 := fun i => by
    have := Finset.mem_Icc.1 i.2
    simp only [jx]
    omega
  let num : (Fin n → ℤˣ) ≃ Fin (Fintype.card (Fin n → ℤˣ)) := Fintype.equivFin _
  refine ⟨fun i => D (jx i) (hjx i).1, fun i => D' (jx i) (hjx i).1, _,
    fun i σ => o₁ ⟨jx i, Nat.lt_succ_of_le (hjx i).1⟩ (num.symm σ),
    fun i σ => o₂ ⟨jx i, Nat.lt_succ_of_le (hjx i).1⟩ (num.symm σ),
    fun i => ⟨Nat.succ_pos n, Nat.succ_pos n⟩, fun P₀ P₁ hP₀ hP₁ => ⟨k₀, e, hCk, ?_⟩⟩
  -- the properties at the turns of the window, at every turn
  obtain ⟨J, L, hsigned, hJO, hcyc, hprops, hat⟩ := hmem
    (fun j _ J => ∀ i ∈ (Finset.univ : Finset (Finset.Icc (-(K : ℤ)) K)), jx i = j → P₀ i J)
    (fun j _ J => ∀ i ∈ (Finset.univ : Finset (Finset.Icc (-(K : ℤ)) K)), jx i = j → P₁ i J)
    (fun j hj => holdsForGenericPath_imp (D j hj) (holdsForGenericPath_finset (D j hj)
      (holdsForGenericPath_signedLevels hM (Nat.succ_pos n) s)
      (P := fun i (J : (D j hj).StructurePath) => jx i = j → P₀ i J)
      (fun i => holdsForGenericPath_imp (D (jx i) (hjx i).1) (hP₀ i) fun _ h _ => h) Finset.univ)
      fun _ h => h.2)
    (fun j hj => holdsForGenericPath_imp (D' j hj) (holdsForGenericPath_finset (D' j hj)
      (holdsForGenericPath_signedLevels hN (Nat.succ_pos n) (T 0))
      (P := fun i (J : (D' j hj).StructurePath) => jx i = j → P₁ i J)
      (fun i => holdsForGenericPath_imp (D' (jx i) (hjx i).1) (hP₁ i) fun _ h _ => h) Finset.univ)
      fun _ h => h.2)
  intro i
  obtain ⟨hj, hj₀, hja, hjeq⟩ := hjx i
  obtain ⟨hend, -, -, -, honto⟩ := hat (jx i) hj₀ hja
  obtain ⟨σ, hsel⟩ := hsigned (hJO 1 2 (by decide)).2 hcyc ⟨jx i, Nat.lt_succ_of_le hj⟩ hend
  obtain ⟨f, hneg, hfdeg, hcomm, hred⟩ := exists_signedCoefficients_of_selection hM hN hdeg
    (hp := hmarked _ hj) (d₀ := d₀ _ hj) (hs₀ := hs₀) (d₁ := d₁ _ hj) (hs₁ := hs₁) _ _ hend hsel
    (fun x y v ψ => κ x y v ψ = γ₀)
    (fun _ _ _ _ φ ψ => iff_of_eq (congrArg (· = γ₀) (hκ₁ _ _ _ _ φ ψ)))
    (fun _ _ _ _ φ ψ => iff_of_eq (congrArg (· = γ₀) (hκ₂ _ _ _ _ φ ψ)))
    (fun _ _ _ _ ψ φ => iff_of_eq (congrArg (· = γ₀) (hκ₃ _ _ _ _ ψ φ)))
    (fun x y ψ k hψ hμ hk => hdeg₀ _ hj₀ hja x y ψ k hψ hμ hk)
  obtain ⟨h₁, h₂⟩ := hprops (jx i) hj
  rw [← hjeq]
  refine ⟨num σ, J 0 1, J 0 2, h₁ i (Finset.mem_univ i) rfl, h₂ i (Finset.mem_univ i) rfl, f, hneg,
    hfdeg, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact hcomm
  · rw [hred]
    exact honto

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
