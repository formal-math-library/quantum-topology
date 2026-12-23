/-
The operators that orient monopoles over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareCongr
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowSolutions

/-!
# Operators on slow paths

The slow paths of triples of a function, a one-form and a spinor are, after a small exponential
weight, square integrable sections over the cylinder.  The operators that orient monopoles are
realised there by operators on the sections of class `L²_1`.  These are Fredholm if the late limit
has no imaginary eigenvalue.  So the operators have framings.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.slowSpaces`: slow paths as square integrable sections.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isFredholm`,
  `FurtherProofs.MonopoleKnot.SliceDatum.exists_realises`: the operators over the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isFraming`: framings.
-/

open Asymptotics Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Limits

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {K₀ K₁ K₀' K₁' : End ℝ S} {K K' : ℝ → End ℝ S}

/-- **Converging terms** whose late limit has no eigenvalue of real part `δ`. -/
theorem IsConvergingTerm.exists_isGappedTerm (h : IsConvergingTerm hT K₀ K₁ K₀' K₁' K K') {δ : ℝ}
    (hgap : ∀ τ x y, IsWeakEigenvector (-T + K₁') δ τ x y → x = 0 ∧ y = 0) :
    ∃ B₀ B, IsGappedTerm hT δ B₀ K B ∧ (∀ v : S, B₀ v = K₀ v) ∧
      ∀ v : S, ContinuousLinearMap.adjoint B₀ v = K₀' v := by
  obtain ⟨B, B₀, B₁, hB, hB₀, hB₁, hK₀, hK₁, hK₁'⟩ := h.exists_isOrderZero
  obtain ⟨C, C₀, -, hC, hC₀, -, hKC, -⟩ := h.symm.exists_isOrderZero
  refine ⟨B₀, B, ⟨hB, hB₀, B₁, K₁, K₁', hB₁, hK₁, fun v => ext_inner_left ℝ fun x => ?_, hgap⟩, hK₀,
    fun v => ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_right, hK₁']
  · rw [← hKC]
    refine Completion.denseRange_coe.eq_of_inner_right ℝ fun w => ?_
    have h1 (x : Completion S) : Continuous fun A : Completion S →L[ℝ] Completion S => A x :=
      (ContinuousLinearMap.apply ℝ (Completion S) x).continuous
    rw [ContinuousLinearMap.adjoint_inner_right]
    refine tendsto_nhds_unique_of_eventuallyEq ((((h1 w).tendsto B₀).comp hB₀).inner
      tendsto_const_nhds) (tendsto_const_nhds.inner (((h1 v).tendsto C₀).comp hC₀))
        (.of_forall fun t => ?_)
    simp only [Function.comp_apply, hB.apply_coe, hC.apply_coe, Completion.inner_coe, h.inner_eq]

end Limits

/-- Paths which decay exponentially at both ends are square integrable. -/
private theorem memLp_of_isBigO {G : Type*} [NormedAddCommGroup G] {x : ℝ → G} (hx : Continuous x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h₀ : x =O[atBot] fun t => Real.exp (a * t))
    (h₁ : x =O[atTop] fun t => Real.exp (-b * t)) : MemLp x 2 volume := by
  have h (c t : ℝ) : Real.exp (c * t) ^ 2 = Real.exp (2 * c * t) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]
  refine (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).2
    ((hx.norm.pow 2).locallyIntegrable.integrable_of_isBigO_atBot_atTop (h₀.norm_left.pow 2)
      ⟨_, Iic_mem_atBot 0, ?_⟩ (h₁.norm_left.pow 2) ⟨_, Ioi_mem_atTop 0, ?_⟩)
  · simpa only [h] using integrableOn_exp_mul_Iic (by positivity) 0
  · simpa only [h] using integrableOn_exp_mul_Ioi (by linarith : 2 * -b < 0) 0

section Decay

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The sections of a slow path after a small weight are square integrable. -/
private theorem memLp_slowSections {δ η : ℝ} {φ : ℝ → ℝ} (v : slowPaths Y δ) (hη : 0 < η)
    (hφ : HasRates φ η δ) :
    Continuous (fun t => (slowSections he δ v t : Completion (FrameFields he SpinorPair))) ∧
      MemLp (fun t => Real.exp (φ t) •
        (slowSections he δ v t : Completion (FrameFields he SpinorPair))) 2 volume := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨hv, ⟨r, hr, C, hC⟩, h0⟩ := (mem_range_slowSections_iff e.isFrame δ).1 ⟨v, rfl⟩
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hc : Continuous fun t => (slowSections e.isFrame δ v t :
      Completion (FrameFields e.isFrame SpinorPair)) := by
    simpa only [hT.embed_zero] using (isJetScale_freeOperator hu hu0 hn hT).continuous_embed hv 0
  obtain ⟨p, hp⟩ := hφ.eventuallyEq_atBot
  obtain ⟨q, hq⟩ := hφ.eventuallyEq_atTop
  set V := √((frameVolume e.toFun).real univ)
  have hn (t a D m : ℝ) (h : ∀ y, ‖slowSections e.isFrame δ v t y‖ ≤ D * Real.exp a)
      {b : ℝ} (hb : φ t + a = b + m) :
      ‖Real.exp (φ t) • (slowSections e.isFrame δ v t :
        Completion (FrameFields e.isFrame SpinorPair))‖ ≤ V * |D| * Real.exp m * ‖Real.exp b‖ := by
    rw [norm_smul, Completion.norm_coe, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp,
      Real.abs_exp, mul_assoc, ← Real.exp_add, add_comm m, ← hb, Real.exp_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((norm_le_of_forall_norm_le (by positivity) fun y =>
      (h y).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos a).le)).trans_eq
        (mul_assoc _ _ _).symm) (Real.exp_pos _).le
  obtain ⟨D, hD⟩ := h0 (η / 2) (half_pos hη)
  refine ⟨hc, memLp_of_isBigO (hφ.contDiff.continuous.rexp.smul hc) (half_pos hη) (sub_pos.2 hr)
    (.of_bound (V * |D| * Real.exp p) ?_) (.of_bound (V * |C| * Real.exp q) ?_)⟩
  · filter_upwards [hp, eventually_le_atBot 0] with t ht h0
    exact hn t _ _ _ (hD t h0) (by rw [ht]; ring)
  · filter_upwards [hq, eventually_ge_atTop 0] with t ht h0
    exact hn t _ _ _ (hC t h0) (by rw [ht]; ring)

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] hu hu0 in
/-- Products of a section with a test function of the time are slow. -/
private theorem exists_slowSections_eq_smul (δ : ℝ) (w : FrameFields he SpinorPair) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) :
    ∃ v : slowPaths Y δ, slowSections he δ v = fun t => θ t • w := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn w.contMDiff.continuous.continuousOn
  have h (r : ℝ) : ∃ C : ℝ, ∀ t y, ‖(θ t • w) y‖ ≤ C * Real.exp (-r * t) := by
    obtain ⟨C, hC⟩ := (hθ.continuous.mul (by fun_prop : Continuous fun t => Real.exp (r * t))
      ).bounded_above_of_compact_support hs.mul_right
    refine ⟨C * M, fun t y => ?_⟩
    have h1 := mul_le_mul (hC t) (hM y (mem_univ y)) (norm_nonneg _) ((norm_nonneg _).trans (hC t))
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    refine le_trans (le_of_eq ?_) h1
    rw [FrameFields.coe_smul, Pi.smul_apply, Pi.mul_apply, norm_smul, norm_mul,
      Real.norm_eq_abs (Real.exp _), Real.abs_exp]
    ring
  exact (mem_range_slowSections_iff he δ).2 ⟨(hθ.contMDiff.comp contMDiff_fst).smul
    (w.contMDiff.comp contMDiff_snd), ⟨δ + 1, lt_add_one δ, (h _).choose, fun t _ =>
      (h _).choose_spec t⟩, fun ε _ => ⟨(h ε).choose, fun t _ => (h ε).choose_spec t⟩⟩

end Decay

/-- The symbol has the Clifford relations. -/
theorem slicePairSymbol_slicePairSymbol (i j : Fin 3) (p : SlicePair) :
    slicePairSymbol i (slicePairSymbol j p) + slicePairSymbol j (slicePairSymbol i p) =
      (if i = j then (-2 : ℝ) else 0) • p := by
  refine ext_inner_right ℝ fun q => ?_
  have h := isDiracSymbol_slicePairSymbol.inner_add_inner i j p q
  rw [inner_add_left, inner_slicePairSymbol i (slicePairSymbol j p),
    inner_slicePairSymbol j (slicePairSymbol i p), real_inner_smul_left]
  split_ifs at h ⊢ <;> linarith

namespace SliceDatum

variable {D : SliceDatum}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}

/-- This instance makes the search short. -/
local instance normedSections : NormedAddCommGroup (FrameFields D.isLocalFrameOn SpinorPair) :=
  inferInstance

/-- This instance makes the search short. -/
local instance innerSections : InnerProductSpace ℝ (FrameFields D.isLocalFrameOn SpinorPair) :=
  inferInstance

/-- The free operator is the one of Dirac type. -/
theorem sectionEquiv_freeOperator (v : FrameFields D.isLocalFrameOn SpinorPair) :
    D.sectionEquiv (freeOperator hn v) =
      -D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have hw := isSmoothExtended_symm v.contMDiff
  set w := extendedSection.symm ⇑v
  refine DFunLike.ext _ _ fun y => ?_
  have h2 : D.toSection (pairHessian D.isLocalFrameOn D.field D.perturbation 0 w) y =
      D.toSection (pairHessian D.isLocalFrameOn D.field 0 0 w) y +
        D.toSection (0, fieldDerivative D.perturbation ![w.2] 0) y := by
    rw [← Pi.add_apply, ← D.toSection_add]
    refine congrArg (D.toSection · y) (Prod.ext (add_zero _).symm ?_)
    simp only [pairHessian]
    rw [fieldDerivative_gradient_eq_add hn D.isTame.smooth h0 hw.2]
    exact add_right_comm _ _ _
  have h3 := (hessian_mk h0 hw y).symm.trans (hessian_eq h0 hw y)
  have h4 : D.toSection (0, 0) y = 0 := congrFun (map_zero (⟨⟨D.toSection, D.toSection_add⟩,
    D.toSection_smul⟩ : Extended D.Slice →ₗ[ℝ] D.Slice → SlicePair)) y
  rw [h2, h4, map_zero, map_zero, LinearMap.zero_apply, map_zero, zero_add] at h3
  have h5 : D.sectionEquiv (freeOperator hn v) =
      -D.sectionEquiv (sliceOperator hn isSmoothMap_zero h0 v) := map_neg D.sectionEquiv _
  have h6 : D.sectionEquiv (sliceOperator hn isSmoothMap_zero h0 v) y =
      D.toSection (pairHessian D.isLocalFrameOn D.field 0 0 w) y :=
    congrArg (D.toSection · y) (extendedSection.symm_apply_apply _)
  have h7 : D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) y =
      ∑ i, slicePair (pairSymbol i.succ (slicePair.symm (D.pairs.deriv i (D.toSection w) y))) :=
    D.isParallelSymbol_slicePairSymbol.operator_apply _ y
  rw [h5]
  exact congrArg Neg.neg (h6.trans ((add_right_cancel h3).trans h7.symm))

/-- **Slow paths are square integrable** over the cylinder after a small weight. -/
theorem isSquareSpace_slowSections {δ η : ℝ} {φ : ℝ → ℝ} (hη : 0 < η) (hφ : HasRates φ η δ) :
    IsSquareSpace (pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn δ)) φ where
  injective v w h := injective_slowSections D.isLocalFrameOn δ <| funext fun t =>
    D.sectionEquiv.injective (congrFun h t)
  continuous v := by
    simp only [coe_pathsCongr]
    exact (completionCongr D.sectionEquiv).continuous.comp (memLp_slowSections D.contMDiff_field
      D.field_ne_zero v hη hφ).1
  memLp v := by
    simp only [coe_pathsCongr, ← map_smul]
    exact (memLp_slowSections D.contMDiff_field D.field_ne_zero v hη hφ).2.continuousLinearMap_comp
      (completionCongr D.sectionEquiv).toContinuousLinearEquiv.toContinuousLinearMap
  exists_eq_smul {θ} hθ hs v := by
    obtain ⟨u, hu⟩ := exists_slowSections_eq_smul δ (D.sectionEquiv.symm v) hθ hs
    refine ⟨u, funext fun t => ?_⟩
    show D.sectionEquiv (slowSections D.isLocalFrameOn δ u t) = _
    rw [hu, map_smul, D.sectionEquiv.apply_symm_apply]

variable (D) in
/-- The slow paths as square integrable sections over the cylinder, after a small weight. -/
def slowSpaces {δ η : ℝ} {φ : ℝ → ℝ} (hη : 0 < η) (hφ : HasRates φ η δ) :
    WeakSpaces (slowPaths D.Slice δ) D.pairs.cylinder.jets
      (Lp SlicePair 2 D.metric.cylinder.volume) :=
  (isSquareSpace_slowSections hη hφ).weakSpaces hφ.contDiff

variable (hT : SolvableOperator (freeOperator hn))
  (B₀ : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))

/-- **The operators on slow paths are Fredholm** over the cylinder after a small weight, which only
depends on the early limit. -/
theorem exists_isFredholm {Q Q' : End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    (hQ : ∀ v : FrameFields D.isLocalFrameOn SpinorPair, B₀ v = Q v)
    (hQ' : ∀ v : FrameFields D.isLocalFrameOn SpinorPair,
      ContinuousLinearMap.adjoint B₀ v = Q' v) :
    ∃ η₀ > 0, ∀ δ K B, IsGappedTerm hT δ B₀ K B → ∀ η, 0 < η → η ≤ η₀ →
      ∀ {φ : ℝ → ℝ} (hφ : HasRates φ η δ), ContinuousLinearMap.IsFredholm
        (D.pairs.evolution slicePairSymbol (weightedTerm D.sectionEquiv hφ B)) := by
  obtain ⟨γ, hγ, h0⟩ := exists_isHyperbolic_sub_smul hT.toRegularOperator.neg hQ hQ'
  refine ⟨γ, hγ, fun δ K B h η hη hle _ hφ => ?_⟩
  obtain ⟨c, hc, h2⟩ := h0 η hη hle
  exact h.isFredholm_evolution D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol (fun v => (sectionEquiv_freeOperator v).symm) hc h2 hφ

/-- **The operators on slow paths are realised** over the cylinder after a small weight, which only
depends on the early limit. -/
theorem exists_realises : ∃ η₀ > 0, ∀ δ K B, IsGappedTerm hT δ B₀ K B → ∀ η (hη : 0 < η), η ≤ η₀ →
    ∀ {φ : ℝ → ℝ} (hφ : HasRates φ η δ) (P : ExtendedPath D.Slice → ExtendedPath D.Slice),
      (IsLinearMap ℝ fun v : slowPaths D.Slice δ => P v) →
      (∀ v w : slowPaths D.Slice δ, P v = w ↔ SolvesPath (freeOperator hn) K
        (slowSections D.isLocalFrameOn δ w) (slowSections D.isLocalFrameOn δ v)) →
      (D.slowSpaces hη hφ).Realises P
        (D.pairs.evolution slicePairSymbol (weightedTerm D.sectionEquiv hφ B)) := by
  obtain ⟨η₀, hη₀, h1⟩ := exists_slowSections_eq D.contMDiff_field D.field_ne_zero hT B₀
  refine ⟨η₀, hη₀, fun δ K B h η hη hle φ hφ P hlin hP => ?_⟩
  obtain ⟨B₁, Q, Q', hB₁, -, hQ', hgap⟩ := h.exists_tendsto_atTop
  refine (isSquareSpace_slowSections (D := D) hη hφ).realises_evolution hφ
    D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol slicePairSymbol_slicePairSymbol
      (fun v => (sectionEquiv_freeOperator v).symm) h.isOrderZero hlin hP fun f x hx => ?_
  exact h1 h.isOrderZero h.tendsto_atBot hB₁ (fun x v => by
    rw [← ContinuousLinearMap.adjoint_inner_right, hQ']) hgap hη hle f x
      (hφ.weightedBounded_le (hasRates_weightExponent η δ) hx)

omit B₀ in
variable {hT} in
/-- **Framings of the operators that orient monopoles** exist, if the late limit has no imaginary
eigenvalue. -/
theorem exists_isFraming {K₀ K₁ K₀' K₁' : End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {K K' : ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    (h : IsConvergingTerm hT K₀ K₁ K₀' K₁' K K')
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + K₁') 0 τ x y → x = 0 ∧ y = 0)
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {γ : ℝ → BlownUp D.Slice}
    {s : ℝ → ℝ} (hK : ∀ t (v : FrameFields D.isLocalFrameOn SpinorPair),
      extendedSection (deformedHessian D.isLocalFrameOn D.field q (s t) (γ t)
        (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v)) :
    ∃ b : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
      b.IsFraming (pathOperator D.isLocalFrameOn D.field q γ s) (weightedPaths D.Slice)
        (weightedPaths D.Slice) (evalForms D.Slice) := by
  obtain ⟨B₀, B, hB, hQ, hQ'⟩ := h.exists_isGappedTerm hgap
  obtain ⟨η₁, hη₁, h1⟩ := exists_isFredholm hT B₀ hQ hQ'
  obtain ⟨η₂, hη₂, h2⟩ := exists_realises hT B₀
  have hη := lt_min hη₁ hη₂
  have hφ := hasRates_weightExponent (min η₁ η₂) 0
  exact (h2 0 K B hB _ hη (min_le_right _ _) hφ _
    (isLinearMap_pathOperator D.contMDiff_field D.field_ne_zero hK)
      (pathOperator_eq_iff D.contMDiff_field D.field_ne_zero hK)).exists_isFraming
        (h1 0 K B hB _ hη (min_le_left _ _) hφ) (fun l hl => ⟨fun v w =>
          (isLinearMap_of_mem_evalForms hl).map_add v w, fun c v =>
            (isLinearMap_of_mem_evalForms hl).map_smul c v⟩) fun v _ hv => eq_zero_of_evalForms hv

end SliceDatum

end FurtherProofs.MonopoleKnot
