/-
The path of operators from the linearised equations of pairs to those of the blow-up.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeightPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PointPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowOperators

/-!
# Paths of operators from pairs to the blow-up

The linearised equations with gauge fixing along a flow line of pairs and those along the trajectory
of the blow-up above it, after a small exponential weight, are operators over the cylinder.  They
are connected by a path of invertible operators with conditions.  Its limits depend on the critical
points and on the weight only.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hessianTerm`: the term of order zero along a path
  of pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_evolution_limitPath`: the limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isOperatorPath`: the path of operators.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff BoundedContinuousFunction Quaternion RealInnerProductSpace
open scoped unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The points of every order of the scale of the free operator are sections. -/
theorem hasSmoothCore_of_isLocalFrameOn {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    (hT : SolvableOperator (freeOperator hn)) : HasSmoothCore hT := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact hasSmoothCore_freeOperator hu hu0 hn hT

namespace SliceDatum

variable {D : SliceDatum}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}

/-- This instance makes the search short. -/
local instance : NormedAddCommGroup (FrameFields D.isLocalFrameOn SpinorPair) := inferInstance

/-- This instance makes the search short. -/
local instance : InnerProductSpace ℝ (FrameFields D.isLocalFrameOn SpinorPair) := inferInstance

/-- The path starts at the extended Hessian. -/
private theorem weightedTerm_apply_coe {γ : ℝ → BlownUp D.Slice}
    (hγ : ∀ t, IsSmoothField (γ t).blowDown)
    {B : I → ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (h : ∀ t, IsPointPath hn D.perturbation (γ t) fun z => B z t) (t : ℝ)
    (s : SmoothSection D.pairs) : weightedTerm D.sectionEquiv (hasRates_mul 0) (B 0) t s =
      (D.hessian (hγ t) s - D.isParallelSymbol_slicePairSymbol.operator s :
        SmoothSection D.pairs) := by
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective s
  have h1 := (h t).apply_zero v
    (sliceOperator hn D.isTame.isSmoothMap (hγ t) v + freeOperator hn v) (by
      rw [add_sub_cancel_right, coe_sliceOperator])
  have h2 : D.hessian (hγ t) (D.sectionEquiv v) =
      D.sectionEquiv (sliceOperator hn D.isTame.isSmoothMap (hγ t) v) := congrArg (fun v =>
    D.sectionEquiv (sliceOperator _ _ (hγ t) v)) (D.sectionEquiv.symm_apply_apply v)
  rw [weightedTerm_hasRates_mul_zero h1, h2, map_add, sectionEquiv_freeOperator, sub_eq_add_neg]

variable {hT : SolvableOperator (freeOperator hn)} {γ : ℝ → BlownUp D.Slice}
  {x y : MonopoleFloer.Field D.Slice} {t₀ : ℝ}
  {b b' P : I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)}
  {K : I → ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : I → ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)}

/-- The extended Hessians along the pairs below a trajectory, up to the operator of Dirac type, are
a bounded term of order zero. -/
theorem exists_hessianTerm (h : IsTrajectoryPath hT D.perturbation γ x y t₀ b b' P K B)
    (hγ : ∀ t, IsSmoothField (γ t).blowDown) :
    ∃ B₀ : ℝ →ᵇ Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D.pairs),
      ∀ t (s : SmoothSection D.pairs), B₀ t s = (D.hessian (hγ t) s -
        D.isParallelSymbol_slicePairSymbol.operator s : SmoothSection D.pairs) :=
  ⟨_, weightedTerm_apply_coe hγ h.isPointPath⟩

private theorem neg_operator_sectionEquiv (v : FrameFields D.isLocalFrameOn SpinorPair) :
    (-D.isParallelSymbol_slicePairSymbol.operator) (D.sectionEquiv v) =
      D.sectionEquiv (freeOperator hn v) := by
  rw [sectionEquiv_freeOperator, LinearMap.neg_apply]

include hT in
/-- **The limits on the path** have invertible constant equations. -/
theorem isInvertible_evolution_limitPath (hb : ∀ z, HasGap (freeOperator hn) 0 (b z)) {g η : ℝ}
    (hg : HasGap (freeOperator hn) g (b 1)) (hη : 0 ≤ η) (hηg : η < g) (s : I) :
    (D.pairs.evolution slicePairSymbol
      (.const ℝ (limitPath D.sectionEquiv b η s))).IsInvertible :=
  InstantonKnot.isInvertible_evolution_limitPath D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol neg_operator_sectionEquiv hb hg hη hηg
      hT.toRegularOperator s

/-- The operators with conditions on the path. -/
private theorem isOperatorPath (hc : HasSmoothCore hT)
    (h : IsTrajectoryPath hT D.perturbation γ x y t₀ b b' P K B)
    (hb : ∀ z, HasGap (freeOperator hn) 0 (b z)) (hb' : ∀ z, HasGap (freeOperator hn) 0 (b' z))
    {g η : ℝ} (hg : HasGap (freeOperator hn) g (b 1)) (hg' : HasGap (freeOperator hn) g (b' 1))
    (hη : 0 ≤ η) (hηg : η < g) {k m : ℕ} {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y (fun t => (γ t).blowDown)
      t₀ fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    {R : D.pairs.cylinder.jets × (Fin m → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin (m + k) → ℝ)} (hR : R.IsInvertible)
    (hR' : corner R = D.pairs.evolution slicePairSymbol (termPath D.sectionEquiv B η 0)) :
    IsOperatorPath D.pairs slicePairSymbol (limitPath D.sectionEquiv b η)
      (limitPath D.sectionEquiv b' η) (termPath D.sectionEquiv B η)
      (formPath D.sectionEquiv P Λ t₀ η) :=
  isOperatorPath_weightedTerm D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol hc neg_operator_sectionEquiv hb hg hη hηg hb' hg'
      h.continuous_term h.isOrderZero h.tendsto_atBot h.tendsto_atTop hR hR' h.continuous_map
        fun z _ hr v hv hs h0 => h.eq_zero z hr v hv hs (Λ := Λ.toLinearMap ∘ₗ toCompletion ∘ₗ
          D.sectionEquiv.toLinearEquiv.toLinearMap) hΛ h0

/-- **From the linearised equations of pairs to those of the blow-up.** -/
theorem exists_isOperatorPath (h : IsTrajectoryPath hT D.perturbation γ x y t₀ b b' P K B)
    (hb : ∀ z, HasGap (freeOperator hn) 0 (b z)) (hb' : ∀ z, HasGap (freeOperator hn) 0 (b' z))
    {g η : ℝ} (hg : HasGap (freeOperator hn) g (b 1)) (hg' : HasGap (freeOperator hn) g (b' 1))
    (hη : 0 ≤ η) (hηg : η < g) (hγ : ∀ t, IsSmoothField (γ t).blowDown)
    {B₀ : ℝ →ᵇ Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D.pairs)}
    (hB₀ : ∀ t (s : SmoothSection D.pairs), B₀ t s =
      (D.hessian (hγ t) s - D.isParallelSymbol_slicePairSymbol.operator s : SmoothSection D.pairs))
    {K₁ : ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B₁ : ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hK₁ : ∀ t (v : FrameFields D.isLocalFrameOn SpinorPair), extendedSection (deformedHessian
      D.isLocalFrameOn D.field D.perturbation 0 (γ t) (extendedSection.symm ⇑v)) =
        ⇑(K₁ t v - freeOperator hn v))
    (hB₁ : ∀ t (v : FrameFields D.isLocalFrameOn SpinorPair), B₁ t v = K₁ t v) {k m : ℕ}
    {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y (fun t => (γ t).blowDown)
      t₀ fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    {R : D.pairs.cylinder.jets × (Fin m → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin (m + k) → ℝ)} (hR : R.IsInvertible)
    (hR' : corner R = D.pairs.evolution slicePairSymbol B₀) :
    ∃ (C : I → ℝ →ᵇ Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D.pairs))
      (ℓ : I → D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ),
      IsOperatorPath D.pairs slicePairSymbol (limitPath D.sectionEquiv b η)
        (limitPath D.sectionEquiv b' η) C ℓ ∧
      C 0 = B₀ ∧ C 1 = weightedTerm D.sectionEquiv (hasRates_mul η) B₁ ∧
      (∀ J, ℓ 0 J = Λ (D.pairs.slicePath J t₀)) ∧
      ∀ J (v w : FrameFields D.isLocalFrameOn SpinorPair), D.pairs.slicePath J t₀ =
        Real.exp (η * t₀) • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) →
        extendedSection (spread D.frame (γ t₀) (extendedSection.symm ⇑v)) = ⇑w →
          ℓ 1 J = Λ (D.sectionEquiv w : Completion (SmoothSection D.pairs)) := by
  have h0 : termPath D.sectionEquiv B η 0 = B₀ := (termPath_zero _ _ _).trans <|
    BoundedContinuousFunction.ext fun t => eq_of_forall_coe fun s =>
      (weightedTerm_apply_coe hγ h.isPointPath t s).trans (hB₀ t s).symm
  have h1 : B 1 = B₁ := BoundedContinuousFunction.ext fun t => eq_of_forall_coe fun v =>
    ((h.isPointPath t).apply_one v (K₁ t v) (by simpa [deformedHessian] using hK₁ t v)).trans
      (hB₁ t v).symm
  have hc := hasSmoothCore_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hT
  exact ⟨_, _, isOperatorPath hc h hb hb' hg hg' hη hηg hΛ hR (hR'.trans (by rw [h0])), h0,
    (termPath_one _ _ _).trans (by rw [h1]), formPath_zero _ _ _ _ h.map_zero,
    fun J v w hJ hw => formPath_one Λ (h.map_one v w hw) hJ⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
