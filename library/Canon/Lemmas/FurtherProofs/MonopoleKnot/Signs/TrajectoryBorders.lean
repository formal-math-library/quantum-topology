/-
The signs of the borders of trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GivenBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PairBorder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPoints
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectorySigns

/-!
# Signs of the borders of trajectories

Conditions on the variations of pairs at one time make the linearised monopole equations along a
flow line an isomorphism, and they give borders of the trajectory of the blow-up above it.  The sign
of such a border after a small weight is the sign of this isomorphism.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.ArePointPaths.eventually_isSigned`
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff BoundedContinuousFunction unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- Operators with conditions, carried over by isomorphisms. -/
private theorem carried_eq {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {k : ℕ}
    {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} {L : G →L[ℝ] H} {ℓ : G →L[ℝ] Fin k → ℝ}
    (h : ∀ u, b (S (u, 0)).1 = L (a u)) (h' : ∀ u, (S (u, 0)).2 = ℓ (a u)) :
    carried a b S = withForms L ℓ := by
  refine ContinuousLinearMap.ext fun ⟨v, c⟩ => ?_
  obtain ⟨u, rfl⟩ := a.surjective v
  obtain rfl : c = 0 := Subsingleton.elim _ _
  have h1 : (b (S (u, 0)).1, (S (u, 0)).2) = withForms L ℓ (a u, 0) := Prod.ext (h u) (h' u)
  exact (congrArg (fun u => (b (S (u, 0)).1, (S (u, 0)).2)) (a.symm_apply_apply u)).trans h1

/-- Operators with `0 + k` conditions, carried over by isomorphisms. -/
private theorem exists_carried {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {k : ℕ}
    {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} (hS : S.IsInvertible) {L : G →L[ℝ] H}
    (h : ∀ u, b (corner S u) = L (a u)) :
    ∃ R : G × (Fin 0 → ℝ) →L[ℝ] H × (Fin (0 + k) → ℝ), R.IsInvertible ∧ corner R = L := by
  have h1 : ∀ m, k = m →
      ∃ R : G × (Fin 0 → ℝ) →L[ℝ] H × (Fin m → ℝ), R.IsInvertible ∧ corner R = L := by
    rintro _ rfl
    refine ⟨_, isInvertible_carried (a := a) (b := b) hS, (corner_carried S).trans ?_⟩
    exact ContinuousLinearMap.ext fun v => (h _).trans (congrArg L (a.apply_symm_apply v))
  exact h1 _ (zero_add k).symm

/-- Signs of operators with conditions which are carried over by isomorphisms. -/
private theorem apply_eq_carried {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {k : ℕ}
    {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} {T : G × (Fin 0 → ℝ) →L[ℝ] H × (Fin k → ℝ)}
    (h : InstantonKnot.carried a b S = T) {ρ : BorderFunction E F} : ρ S = ρ.carried a b T := by
  subst h
  exact congrArg (fun S => ρ S) (carried_symm_carried S).symm

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- Evolution operators on paths are operators on pairs. -/
private theorem pairLp_symm_comp_evolution (c : ℝ →ᵇ D.ZeroTerm) :
    D.pairLp.symm.toContinuousLinearMap ∘L D.pairs.evolution slicePairSymbol c ∘L
      D.pairJets.toContinuousLinearMap = D.line c :=
  ContinuousLinearMap.ext fun K => D.pairLp.symm_apply_eq.2 (evolution_pairJets c K)

/-- Evolution operators with converging terms have their limits. -/
theorem evolution_mem_carriedClass {c : ℝ →ᵇ D.ZeroTerm} {β₀ β₁ : D.ZeroTerm}
    (h₀ : Tendsto c atBot (𝓝 β₀)) (h₁ : Tendsto c atTop (𝓝 β₁)) :
    D.pairs.evolution slicePairSymbol c ∈
      carriedClass D.pairJets D.pairLp (D.lines (-1) (by norm_num) β₁ β₀) := by
  have h2 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atBot atTop :=
    (tendsto_neg_atBot_atTop).congr fun t => (neg_one_mul t).symm
  have h3 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atTop atBot :=
    (tendsto_neg_atTop_atBot).congr fun t => (neg_one_mul t).symm
  have h4 : D.line c ∈ D.lines (-1) (by norm_num) β₁ β₀ := ⟨c, h₁.comp h2, h₀.comp h3, rfl⟩
  exact (congrArg (· ∈ D.lines (-1) (by norm_num) β₁ β₀) (pairLp_symm_comp_evolution c)).mpr h4

/-- Signs are constant along paths of invertible operators. -/
private theorem carried_withForms_eq {k : ℕ} {p p' : I → D.ZeroTerm} {C : I → ℝ →ᵇ D.ZeroTerm}
    {ℓ : I → D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ}
    (h : IsOperatorPath D.pairs slicePairSymbol p p' C ℓ)
    {K : I → D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    {ς : I → BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : OrientsMoving K (fun z => D.lines (-1) (by norm_num) (p' z) (p z)) ς) :
    (ς 0).carried D.pairJets D.pairLp (withForms (D.pairs.evolution slicePairSymbol (C 0)) (ℓ 0)) =
      (ς 1).carried D.pairJets D.pairLp
        (withForms (D.pairs.evolution slicePairSymbol (C 1)) (ℓ 1)) := by
  have h1 : Continuous fun z => D.pairs.evolution slicePairSymbol (C z) :=
    continuous_const.add ((D.pairs.sliceTerm.continuous.comp h.continuous_term).clm_comp
      continuous_const)
  exact hς.carried.eq_of_continuous (continuous_withForms h1 h.continuous_forms)
    (fun z => evolution_mem_carriedClass (h.tendsto_atBot z) (h.tendsto_atTop z)) h.isInvertible 0 1

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {x y : D.Monopole}
  {z : ℝ → MonopoleFloer.Field D.Slice} {t₀ : ℝ}
  {b b' P : I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)}
  {Q : I → ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {C : I → ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)}

/-- The linearised equation along a flow line as an evolution operator. -/
private theorem exists_line_eq (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    (hx : D.IsNondegenerate x.1) (hy : D.IsNondegenerate y.1)
    (hP : IsTrajectoryPath hT D.perturbation (fun t => blowUp D.frame (z t)) x.1 y.1 t₀ b b' P Q C)
    (hγ : ∀ t, IsSmoothField (blowUp D.frame (z t)).blowDown) :
    ∃ B₀ : ℝ →ᵇ D.ZeroTerm, (∀ t (v : SmoothSection D.pairs), B₀ t v = (D.hessian (hγ t) v -
      D.isParallelSymbol_slicePairSymbol.operator v : SmoothSection D.pairs)) ∧
        D.operator (D.pathEquiv (0, z)) = D.line B₀ := by
  obtain ⟨B₀, h⟩ := exists_hessianTerm hP hγ
  have h1 (t : ℝ) : (blowUp D.frame (z t)).blowDown = z t :=
    (hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame x.2.toIsMonopole
      y.2.toIsMonopole).2.2.2.2 t
  have h2 {w w' : MonopoleFloer.Field D.Slice} (hw : IsSmoothField w) (hw' : IsSmoothField w')
      (h : w = w') : D.hessian hw = D.hessian hw' := by subst h; rfl
  refine ⟨B₀, h, operator_pathEquiv_eq hx hy hz fun t v => ?_⟩
  rw [h, h2 _ (isSmoothField_slice hz.smooth t) (h1 t)]

variable {k : ℕ} {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
  {S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)}
  {f : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}

/-- The operator with conditions on paths. -/
private theorem carried_eq_withForms (hS : D.IsGivenAt z t₀ Λ S f) {B₀ : ℝ →ᵇ D.ZeroTerm}
    (h : D.operator (D.pathEquiv (0, z)) = D.line B₀) {ℓ : D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ J, ℓ J = Λ (D.pairs.slicePath J t₀)) :
    carried D.pairJets D.pairLp S = withForms (D.pairs.evolution slicePairSymbol B₀) ℓ := by
  have h1 (K : D.spinc.pairs.jets) : D.pairLp (S (K, 0)).1 =
      D.pairs.evolution slicePairSymbol B₀ (D.pairJets K) :=
    (congrArg D.pairLp (DFunLike.congr_fun (hS.corner_eq.trans h) K)).trans
      (evolution_pairJets B₀ K).symm
  have h2 (K : D.spinc.pairs.jets) : (S (K, 0)).2 = ℓ (D.pairJets K) :=
    (hS.snd_eq K).trans (hℓ _).symm
  exact carried_eq h1 h2

variable {γ : EReal → BlownUp D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- The terms of the linearised equation along a trajectory. -/
private theorem haveOperators_top (hγ : ∀ t : ℝ, γ t = blowUp D.frame (z t))
    (h : AreSwitchedTerms hT D.perturbation γ K N k' B) (t : ℝ)
    (v : FrameFields D.isLocalFrameOn SpinorPair) :
    extendedSection (deformedHessian D.isLocalFrameOn D.field D.perturbation 0
      (blowUp D.frame (z t)) (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v) ∧
      diagonal B ⊤ 0 t v = K t v := by
  refine ⟨hγ t ▸ h.haveOperators_zero t v, ?_⟩
  rw [diagonal_apply, h.isSquareTerm.apply_coe, EReal.coe_add_top, add_zero]
  have h1 : switchTime ⊤ = 0 := rfl
  rw [h1, zero_smul, add_zero]

/-- The operator on paths, for the number `0 + k` of conditions. -/
private theorem exists_isInvertible_corner_eq (hS : D.IsGivenAt z t₀ Λ S f)
    {B₀ : ℝ →ᵇ D.ZeroTerm} (h : D.operator (D.pathEquiv (0, z)) = D.line B₀) :
    ∃ R : D.pairs.cylinder.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin (0 + k) → ℝ),
      R.IsInvertible ∧ corner R = D.pairs.evolution slicePairSymbol B₀ :=
  exists_carried hS.isInvertible (a := D.pairJets) (b := D.pairLp) fun K =>
    (congrArg D.pairLp (DFunLike.congr_fun (hS.corner_eq.trans h) K)).trans
      (evolution_pairJets B₀ K).symm

/-- The path of operators from the linearised equation of pairs with conditions to the linearised
equation on the blow-up. -/
private theorem exists_isOperatorPath_top
    (hP : IsTrajectoryPath hT D.perturbation (fun t => blowUp D.frame (z t)) x.1 y.1 t₀ b b' P Q C)
    (hb : ∀ s, HasGap (freeOperator hn) 0 (b s)) (hb' : ∀ s, HasGap (freeOperator hn) 0 (b' s))
    {g δ : ℝ} (hg : HasGap (freeOperator hn) g (b 1)) (hg' : HasGap (freeOperator hn) g (b' 1))
    (hδ : 0 ≤ δ) (hδg : δ < g) (hγ : ∀ t : ℝ, γ t = blowUp D.frame (z t))
    (h : AreSwitchedTerms hT D.perturbation γ K N k' B)
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1
      (fun t => (blowUp D.frame (z t)).blowDown) t₀
        fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    (h2 : ∀ t, IsSmoothField (blowUp D.frame (z t)).blowDown) {B₀ : ℝ →ᵇ D.ZeroTerm}
    (hB₀ : ∀ t (v : SmoothSection D.pairs), B₀ t v = (D.hessian (h2 t) v -
      D.isParallelSymbol_slicePairSymbol.operator v : SmoothSection D.pairs))
    {R : D.pairs.cylinder.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin (0 + k) → ℝ)} (hR : R.IsInvertible)
    (hR' : corner R = D.pairs.evolution slicePairSymbol B₀) :
    ∃ (C : I → ℝ →ᵇ D.ZeroTerm) (ℓ : I → D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ),
      IsOperatorPath D.pairs slicePairSymbol (limitPath D.sectionEquiv b δ)
        (limitPath D.sectionEquiv b' δ) C ℓ ∧
      C 0 = B₀ ∧ C 1 = weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B ⊤ 0) ∧
      (∀ J, ℓ 0 J = Λ (D.pairs.slicePath J t₀)) ∧
      ∀ J (v w : FrameFields D.isLocalFrameOn SpinorPair), D.pairs.slicePath J t₀ =
        Real.exp (δ * t₀) • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) →
        extendedSection (spread D.frame (blowUp D.frame (z t₀)) (extendedSection.symm ⇑v)) = ⇑w →
          ℓ 1 J = Λ (D.sectionEquiv w : Completion (SmoothSection D.pairs)) :=
  exists_isOperatorPath hP hb hb' hg hg' hδ hδg h2 hB₀ (fun t v => (haveOperators_top hγ h t v).1)
    (fun t v => (haveOperators_top hγ h t v).2) hΛ hR hR'

/-- Solutions and the border after the weight `δ`. -/
private theorem exists_slowPaths {δ : ℝ} (hδ : 0 < δ)
    {P : ExtendedPath D.Slice → ExtendedPath D.Slice}
    (hP : P = pathOperator D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t))
      fun _ => 0) (hG : Gains (slowPaths D.Slice 0) (slowPaths D.Slice δ) P)
    (hS : D.IsGivenAt z t₀ Λ S f) :
    f.IsFraming P (slowPaths D.Slice δ) (slowPaths D.Slice δ) (evalForms D.Slice) ∧
      ∃ w : Fin k → slowPaths D.Slice δ, IsPositiveOn f (fun j => (w j : ExtendedPath D.Slice)) ∧
        (∀ j, P (w j) = 0) ∧ ∃ v : Fin k → FrameFields D.isLocalFrameOn SpinorPair,
          (∀ j, extendedSection (spread D.frame (blowUp D.frame (z t₀)) ((w j).1 t₀)) = ⇑(v j)) ∧
            0 < (Matrix.of fun i j =>
              Λ (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)) i).det := by
  subst hP
  obtain ⟨w, hw, hw0, v, hv, hdet⟩ := hS.exists_isPositiveOn
  exact ⟨hG.isFraming (slowPaths_le hδ.le) hS.isFraming fun j => (Fin.cast hS.m_eq j).elim0,
    fun j => ⟨w j, hG _ (hw0 j).1 ((hw0 j).2 ▸ zero_mem _)⟩, hw, fun j => (hw0 j).2, v, hv, hdet⟩

/-- The sign of a border after the weight `δ`. -/
private theorem isSigned_of_isInvertible {δ : ℝ} (hδ : 0 < δ) {C : ℝ →ᵇ D.ZeroTerm}
    {ℓ : D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ} {P : ExtendedPath D.Slice → ExtendedPath D.Slice}
    (hP : P = pathOperator D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t))
      fun _ => 0) {L : D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume}
    (hR : (D.slowSpaces hδ (hasRates_mul δ)).Realises P L)
    (hL : L = D.pairs.evolution slicePairSymbol C)
    (hG : Gains (slowPaths D.Slice 0) (slowPaths D.Slice δ) P) (hS : D.IsGivenAt z t₀ Λ S f)
    (hi : (withForms (D.pairs.evolution slicePairSymbol C) ℓ).IsInvertible)
    (hℓ : ∀ J (v w : FrameFields D.isLocalFrameOn SpinorPair), D.pairs.slicePath J t₀ =
      Real.exp (δ * t₀) • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) →
      extendedSection (spread D.frame (blowUp D.frame (z t₀)) (extendedSection.symm ⇑v)) = ⇑w →
        ℓ J = Λ (D.sectionEquiv w : Completion (SmoothSection D.pairs)))
    (ρ : BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)) :
    IsSigned hδ L ρ f (ρ (withForms (D.pairs.evolution slicePairSymbol C) ℓ)) := by
  subst hL
  obtain ⟨h1, w, hw, hw0, v, hv, hdet⟩ := exists_slowPaths hδ hP hG hS
  exact ⟨h1.2.1, hasSign_withForms hδ hR hℓ hi h1 hS.m_eq hw0 hw hv hdet ρ⟩

/-- The sign of a border after a weight, from the linearised equation of pairs. -/
private theorem isSigned_carried {δ : ℝ} (hδ : 0 < δ) {p p' : I → D.ZeroTerm}
    {C : I → ℝ →ᵇ D.ZeroTerm} {ℓ : I → D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ}
    (hp : IsOperatorPath D.pairs slicePairSymbol p p' C ℓ)
    (h0 : carried D.pairJets D.pairLp S =
      withForms (D.pairs.evolution slicePairSymbol (C 0)) (ℓ 0))
    {L : D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume}
    (h1 : ∀ ρ, IsSigned hδ L ρ f (ρ (withForms (D.pairs.evolution slicePairSymbol (C 1)) (ℓ 1))))
    {K₀ : I → D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    {ς : I → BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : OrientsMoving K₀ (fun s => D.lines (-1) (by norm_num) (p' s) (p s)) ς) :
    IsSigned hδ L ((ς 1).carried D.pairJets D.pairLp) f (ς 0 S) := by
  have h2 : ς 0 S = (ς 1).carried D.pairJets D.pairLp
      (withForms (D.pairs.evolution slicePairSymbol (C 1)) (ℓ 1)) :=
    (apply_eq_carried h0).trans (carried_withForms_eq hp hς)
  exact (congrArg (IsSigned hδ L _ f) h2).mpr (h1 _)

/-- The path of operators from the linearised equation of pairs. -/
private theorem exists_isOperatorPath_isGivenAt
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    (hx : D.IsNondegenerate x.1) (hy : D.IsNondegenerate y.1)
    (hP : IsTrajectoryPath hT D.perturbation (fun t => blowUp D.frame (z t)) x.1 y.1 t₀ b b' P Q C)
    (hb : ∀ s, HasGap (freeOperator hn) 0 (b s)) (hb' : ∀ s, HasGap (freeOperator hn) 0 (b' s))
    (hγ : ∀ t : ℝ, γ t = blowUp D.frame (z t))
    (h : AreSwitchedTerms hT D.perturbation γ K N k' B)
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
      fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    (hS : D.IsGivenAt z t₀ Λ S f) :
    ∀ ⦃g δ : ℝ⦄, HasGap (freeOperator hn) g (b 1) → HasGap (freeOperator hn) g (b' 1) →
      0 ≤ δ → δ < g → ∃ (C : I → ℝ →ᵇ D.ZeroTerm) (ℓ : I → D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ),
      IsOperatorPath D.pairs slicePairSymbol (limitPath D.sectionEquiv b δ)
        (limitPath D.sectionEquiv b' δ) C ℓ ∧
      carried D.pairJets D.pairLp S =
        withForms (D.pairs.evolution slicePairSymbol (C 0)) (ℓ 0) ∧
      C 1 = weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B ⊤ 0) ∧
      ∀ J (v w : FrameFields D.isLocalFrameOn SpinorPair), D.pairs.slicePath J t₀ =
        Real.exp (δ * t₀) • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) →
        extendedSection (spread D.frame (blowUp D.frame (z t₀)) (extendedSection.symm ⇑v)) = ⇑w →
          ℓ 1 J = Λ (D.sectionEquiv w : Completion (SmoothSection D.pairs)) := by
  have h0 (t : ℝ) : (blowUp D.frame (z t)).blowDown = z t :=
    (hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame x.2.toIsMonopole
      y.2.toIsMonopole).2.2.2.2 t
  have h1 (t) : IsSmoothField (blowUp D.frame (z t)).blowDown :=
    (h0 t).symm ▸ isSmoothField_slice hz.smooth t
  have h2 := exists_line_eq hz hx hy hP h1
  obtain ⟨B₀, hB₀, h2⟩ := h2
  have h3 := exists_isInvertible_corner_eq hS h2
  obtain ⟨R, hR, hR'⟩ := h3
  intro g δ hg hg' hδ hδg
  have h3 := exists_isOperatorPath_top hP hb hb' hg hg' hδ hδg hγ h
    (by simpa only [h0] using hΛ) h1 hB₀ hR hR'
  obtain ⟨C, ℓ, h3, h4, h5, h6, h7⟩ := h3
  exact ⟨C, ℓ, h3, (carried_eq_withForms hS h2 h6).trans (congrArg
    (fun B => withForms (D.pairs.evolution slicePairSymbol B) (ℓ 0)) h4.symm), h5, h7⟩

/-- **The sign of a border** given by conditions is the sign of the linearised equation with these
conditions, after a small weight. -/
theorem ArePointPaths.eventually_isSigned
    {b : D.Monopole → I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (hb : ArePointPaths hn b)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    (hx : D.IsNondegenerate x.1) (hy : D.IsNondegenerate y.1)
    (hP : IsTrajectoryPath hT D.perturbation (fun t => blowUp D.frame (z t)) x.1 y.1 t₀ (b x) (b y)
      P Q C) (hγ : ∀ t : ℝ, γ t = blowUp D.frame (z t))
    (h : AreSwitchedTerms hT D.perturbation γ K N k' B)
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
      fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    (hS : D.IsGivenAt z t₀ Λ S f) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ)
      {K₀ : I → D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
      {ς : I → BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)},
      OrientsMoving K₀ (fun s => D.lines (-1) (by norm_num) (movedTerm b δ s (.inl y))
        (movedTerm b δ s (.inl x))) ς →
        IsSigned hδ (D.cylinderOperator B δ ⊤ 0) ((ς 1).carried D.pairJets D.pairLp) f
          (ς 0 S) := by
  have h1 := exists_isOperatorPath_isGivenAt hz hx hy hP (hb.hasGap x) (hb.hasGap y) hγ h hΛ hS
  have h2 := (hb.hasGap x 1).exists_pos hT.toRegularOperator
  have h3 := (hb.hasGap y 1).exists_pos hT.toRegularOperator
  obtain ⟨g, hg, h2⟩ := h2
  obtain ⟨g', hg', h3⟩ := h3
  filter_upwards [Ioo_mem_nhdsGT (lt_min hg hg'), hb.eventually_staysInvertible hT x,
    hb.eventually_staysInvertible hT y, eventually_realises_cylinderOperator h.haveOperators_zero
      h.haveOperators_one h.isSquareTerm h.adjoint_apply, eventually_gains_switchedOperator
        h.haveOperators_zero h.haveOperators_one h.isSquareTerm h.adjoint_apply] with
    δ hδ hδx hδy h4 h5 hδ0 K₀ ς hς
  have h6 := h1 (h2.mono (min_le_left _ _)) (h3.mono (min_le_right _ _)) hδ0.le hδ.2
  obtain ⟨C', ℓ, h6, h7, h8, h9⟩ := h6
  refine isSigned_carried (K₀ := K₀) hδ0 h6 h7 (isSigned_of_isInvertible hδ0
    (switchedOperator_top_zero.trans (by simp only [hγ])) (h4 hδ0 ⊤ 0).2 ?_ (h5 ⊤ 0) hS
      (h6.isInvertible 1) h9) ?_
  · exact (cylinderOperator_eq _ _ _ _ _).trans (congrArg _ h8.symm)
  · simpa only [movedTerm_inl hδx, movedTerm_inl hδy] using hς

end FurtherProofs.MonopoleKnot.SliceDatum
