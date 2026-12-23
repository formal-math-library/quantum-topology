/-
Switched operators along paths of monopoles are complex linear early on.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SignedBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceLines

/-!
# Complex linear operators along a path

The operators that orient a path of points of the blow-up are complex linear early on.  So are the
operators over the cylinder which realise them after an exponential weight.

## Main results

* `FurtherProofs.MonopoleKnot.deformedHessian_one_extendedI`: the operators over the slice.
* `FurtherProofs.MonopoleKnot.SliceDatum.isComplexTerm_sliceTerms`: the terms after a weight.
-/

open Set Module UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Points

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hu : ∀ y, u y ≠ 0)

include hu

/-- The square of the complex structure of extended variations. -/
theorem extendedI_extendedI (w : Extended Y) : extendedI he u (extendedI he u w) = -w :=
  extendedSection.injective <| funext fun y => by
    rw [extendedSection_extendedI, extendedSection_extendedI,
      quarterTurn_quarterTurn (SeibergWitten.sum_sq_direction he u (hu y)), map_neg, Pi.neg_apply]

omit hu in
theorem isLinearMap_extendedI : IsLinearMap ℝ (extendedI he u) where
  map_add v w := extendedSection.injective <| funext fun y => by
    rw [map_add, Pi.add_apply, extendedSection_extendedI, extendedSection_extendedI,
      extendedSection_extendedI, map_add, Pi.add_apply, map_add]
  map_smul c v := extendedSection.injective <| funext fun y => by
    rw [map_smul, Pi.smul_apply, extendedSection_extendedI, extendedSection_extendedI, map_smul,
      Pi.smul_apply, map_smul]

omit hu in
/-- The complex structure acts on evaluations. -/
theorem neg_comp_extendedI_mem_evalForms {l : ExtendedPath Y → ℝ} (hl : l ∈ evalForms Y) :
    (fun v => -l fun t => extendedI he u (v t)) ∈ evalForms Y := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  refine ⟨p, 2 * w 0, ![-a / 2, w 2, -w 1], -(z * SeibergWitten.imQ (direction he u p.2)),
    funext fun v => ?_⟩
  have h1 (ψ m : ℍ[ℝ]) : ⟪z, ψ * m⟫ = ⟪z * star m, ψ⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, mul_assoc]
  have h2 (n : Fin 3 → ℝ) : star (SeibergWitten.imQ n) = -SeibergWitten.imQ n := by
    ext <;> simp [SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK]
  simp only [extendedI, SeibergWitten.spinorSMul_I, inner_neg_right, h1, h2, Fin.sum_univ_three]
  simp
  ring

/-- **The deformed operator** is complex linear for the parameter one. -/
theorem deformedHessian_one_extendedI [MeasurableSpace Y] [BorelSpace Y]
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {c : BlownUp Y} {w : Extended Y}
    (hw : deformedHessian he u q 0 c (-w) = -deformedHessian he u q 0 c w) :
    deformedHessian he u q 1 c (extendedI he u w) =
      extendedI he u (deformedHessian he u q 1 c w) := by
  have h0 (w) : deformedHessian he u q 0 c w = extendedHessian he u q c w := by
    simp [deformedHessian]
  rw [h0, h0] at hw
  refine extendedSection.injective (funext fun y => ?_)
  have h1 (w : Extended Y) : quarterTurn (direction he u y) (quarterTurn (direction he u y)
      (extendedSection w y)) = -extendedSection w y :=
    quarterTurn_quarterTurn (SeibergWitten.sum_sq_direction he u (hu y)) _
  rw [extendedSection_extendedI, deformedHessian, deformedHessian, extendedI_extendedI hu, hw]
  simp only [map_add, map_sub, map_smul, map_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.neg_apply, extendedSection_extendedI, h1]
  module

omit hu in
/-- The complex structure acts on slow paths. -/
theorem extendedI_mem_slowPaths (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {δ : ℝ}
    (hu : ∀ y, u y ≠ 0) {v : ExtendedPath Y} (hv : v ∈ slowPaths Y δ) :
    (fun t => extendedI he u (v t)) ∈ slowPaths Y δ := by
  have h1 (w : Extended Y) (y : Y) : |(extendedI he u w).1 y| + ‖(extendedI he u w).2.1 y‖ +
      ‖(extendedI he u w).2.2 y‖ ≤ 2 * (|w.1 y| + ‖w.2.1 y‖ + ‖w.2.2 y‖) := by
    have h2 (i : Fin 3) : |w.2.1 y i| ≤ ‖w.2.1 y‖ := norm_le_pi_norm (w.2.1 y) i
    have h3 : ‖(extendedI he u w).2.1 y‖ ≤ 2 * |w.1 y| + ‖w.2.1 y‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      match i with
      | 0 => exact (abs_mul (-2) (w.1 y)).trans_le (by simp)
      | 1 => exact (h2 2).trans (le_add_of_nonneg_left (by positivity))
      | 2 => exact (norm_neg _).trans_le ((h2 1).trans (le_add_of_nonneg_left (by positivity)))
    have h4 : ‖(extendedI he u w).2.2 y‖ = ‖w.2.2 y‖ := SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu y)) Complex.norm_I _
    have h5 : |(extendedI he u w).1 y| = |w.2.1 y 0| / 2 := by simp [extendedI, abs_div]
    rw [h4, h5]
    linarith [h2 0, norm_nonneg (w.2.1 y), norm_nonneg (w.2.2 y)]
  obtain ⟨hv1, hv2, ⟨r, hr, C, hC⟩, hv3⟩ := hv
  have h2 (i : Fin 3) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contMDiff.comp hv2.1
  refine ⟨(h2 0).div_const 2, ⟨contMDiff_pi_space.2 fun i => ?_, ?_⟩,
    ⟨r, hr, 2 * C, fun t ht y => ?_⟩, fun η hη => ?_⟩
  · match i with
    | 0 => exact contMDiff_const.mul hv1
    | 1 => exact h2 2
    | 2 => exact (h2 1).neg
  · refine (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hv2.2
      (SeibergWitten.imQCLM.contMDiff.comp (hn.comp contMDiff_snd))).neg.congr fun p => ?_
    exact SeibergWitten.spinorSMul_I _ _
  · exact (h1 _ _).trans ((mul_le_mul_of_nonneg_left (hC t ht y) two_pos.le).trans_eq
      (mul_assoc _ _ _).symm)
  · obtain ⟨C, hC⟩ := hv3 η hη
    exact ⟨2 * C, fun t ht y => (h1 _ _).trans ((mul_le_mul_of_nonneg_left (hC t ht y)
      two_pos.le).trans_eq (mul_assoc _ _ _).symm)⟩

omit hu in
/-- The operators of a path of points are odd. -/
private theorem HaveOperators.deformedHessian_neg [MeasurableSpace Y] [BorelSpace Y]
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {γ : EReal → BlownUp Y}
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {K : EReal → End ℝ (FrameFields he SpinorPair)} (h : HaveOperators q γ hn 0 K) (b : EReal)
    (v : FrameFields he SpinorPair) :
    deformedHessian he u q 0 (γ b) (-extendedSection.symm ⇑v) =
      -deformedHessian he u q 0 (γ b) (extendedSection.symm ⇑v) :=
  extendedSection.injective <| by
    have h1 := h b ((-1 : ℝ) • v)
    rw [FrameFields.coe_smul, map_smul, neg_one_smul, map_smul, map_smul, ← smul_sub,
      FrameFields.coe_smul, ← h, neg_one_smul] at h1
    rw [h1, map_neg]

/-- **Switched operators** are complex linear early on. -/
theorem HaveOperators.switchedOperator_extendedI [MeasurableSpace Y] [BorelSpace Y]
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {γ : EReal → BlownUp Y}
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {K : EReal → End ℝ (FrameFields he SpinorPair)} (h : HaveOperators q γ hn 0 K) (b : EReal)
    {δ : ℝ} {v : ExtendedPath Y} (hv : v ∈ slowPaths Y δ) :
    switchedOperator he u q γ ⊥ b (fun t => extendedI he u (v t)) =
      fun t => extendedI he u (switchedOperator he u q γ ⊥ b v t) := by
  refine funext fun t => extendedSection.injective (funext fun y => ?_)
  obtain ⟨g, h1⟩ : ∃ g, HasDerivAt (fun s => extendedSection (v s) y) g t :=
    ⟨_, FarTopology.InstantonClosed.hasDerivAt_timePartial
      (isSmoothFamily_slowSections (he := he) ⟨v, hv⟩) t y⟩
  have h2 : HasDerivAt (fun s => extendedSection (extendedI he u (v s)) y)
      (quarterTurn (direction he u y) g) t := by
    simp only [extendedSection_extendedI]
    exact (quarterTurn (direction he u y)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := h.deformedHessian_neg (t + b) (slowSections he δ ⟨v, hv⟩ t)
  rw [coe_slowSections, extendedSection.symm_apply_apply] at h3
  have h4 : switchTime (t + ⊥) = 1 := by rw [EReal.add_bot]; rfl
  rw [extendedSection_extendedI, switchedOperator, pathOperator, pathOperator, h4,
    deformedHessian_one_extendedI hu h3, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add,
    extendedSection_extendedI, extendedSection_extendedTimeDeriv h1,
    extendedSection_extendedTimeDeriv h2]

end Points

/-- An isometry detects complex linear operators. -/
private theorem isLinearTerm_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N] {n : ℕ}
    {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {Y : N → V →L[ℝ] V}
    (hY : IsComplexField F β Y) (h : IsParallelSymbol F F β)
    {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] (U : S ≃ₗᵢ[ℝ] SmoothSection F) {A : S → S}
    (hb : ∀ v, b (U v) + h.operator (U v) = U (A v))
    (hA : ∀ v w, U w = hY.sections (U v) → hY.sections (U (A v)) = U (A w)) :
    hY.IsLinearTerm h b := by
  intro v
  obtain ⟨v, rfl⟩ := U.surjective v
  obtain ⟨w, hw⟩ := U.surjective (hY.sections (U v))
  rw [← hw, hb, hb, hY.term_coe, hA v w hw]

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {γ : EReal → BlownUp D.Slice} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

theorem injective_toSection : Function.Injective D.toSection := fun w w' h => by
  have h1 (p : ℝ × D.Slice) := (D.slicePair_pathEquiv (fun _ => w.1) (fun _ => w.2) p).trans
    ((congrFun h p.2).trans (D.slicePair_pathEquiv (fun _ => w'.1) (fun _ => w'.2) p).symm)
  have h2 := D.pathEquiv.injective (funext fun p => slicePair.injective (h1 p))
  exact Prod.ext (congrFun (congrArg Prod.fst h2) 0) (congrFun (congrArg Prod.snd h2) 0)

/-- The complex structure of sections. -/
theorem sections_sectionEquiv {v w : FrameFields D.isLocalFrameOn SpinorPair}
    (h : ⇑w = extendedSection (extendedI D.isLocalFrameOn D.field (extendedSection.symm ⇑v))) :
    D.isComplexField.sections (D.sectionEquiv v) = D.sectionEquiv w := by
  refine DFunLike.ext _ _ fun y => ?_
  have h1 : D.sectionEquiv w y = D.toSection (extendedSection.symm ⇑w) y := rfl
  rw [h1, h, extendedSection.symm_apply_apply, toSection_extendedI]
  rfl

/-- The deformed operators on sections are complex linear for the parameter one. -/
private theorem sections_sub (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
    {v w : FrameFields D.isLocalFrameOn SpinorPair}
    (hw : D.sectionEquiv w = D.isComplexField.sections (D.sectionEquiv v)) (b : EReal) :
    D.isComplexField.sections (D.sectionEquiv (N b v - freeOperator hn v)) =
      D.sectionEquiv (N b w - freeOperator hn w) := by
  have h1 : extendedSection.symm ⇑w =
      extendedI D.isLocalFrameOn D.field (extendedSection.symm ⇑v) := by
    refine injective_toSection (funext fun y => ?_)
    exact (DFunLike.congr_fun hw y).trans (toSection_extendedI _ _).symm
  refine sections_sectionEquiv ?_
  rw [← h₁, ← h₁, h1, deformedHessian_one_extendedI D.field_ne_zero
    (h₀.deformedHessian_neg b v),
    extendedSection.symm_apply_apply]

/-- The operators over the slice after the weight. -/
private theorem sliceTerms_add (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
    (δ : ℝ) (b : EReal) (v : FrameFields D.isLocalFrameOn SpinorPair) :
    D.sliceTerms B δ (⊥, b) (D.sectionEquiv v) +
      (D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) :
        Completion (SmoothSection D.pairs)) =
          D.sectionEquiv (N b v - freeOperator hn v - δ • v) := by
  have h1 : B (⊥, b) v = N b v := by
    rw [h.apply_coe]
    simp [switchTime]
  have h2 : D.sliceTerms B δ (⊥, b) (D.sectionEquiv v) =
      (D.sectionEquiv (N b v) - δ • D.sectionEquiv v : SmoothSection D.pairs) :=
    weightedTerms_coe h1
  refine (congrArg (· + (D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) :
    Completion (SmoothSection D.pairs))) h2).trans ((Completion.coe_add _ _).symm.trans ?_)
  rw [map_sub, map_sub, map_smul, sectionEquiv_freeOperator, sub_neg_eq_add, sub_add_eq_add_sub]

/-- **The terms of switched operators** are complex linear early on. -/
theorem isComplexTerm_sliceTerms (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
    (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B) (δ : ℝ) (b : EReal) :
    D.IsComplexTerm (D.sliceTerms B δ (⊥, b)) :=
  isLinearTerm_of_isometry D.isComplexField D.isParallelSymbol_slicePairSymbol D.sectionEquiv
    (sliceTerms_add h δ b) fun v w hw => by
      rw [map_sub D.sectionEquiv (_ - _), map_smul, map_sub D.isComplexField.sections, map_smul,
        sections_sub h₀ h₁ hw, map_sub D.sectionEquiv (_ - _), map_smul, hw]

/-- The terms of the equation along a path, which is switched early on, are complex linear. -/
theorem isComplexTerm_weightedTerm (h₀ : HaveOperators q γ hn 0 K)
    (h₁ : HaveOperators q γ hn 1 N)
    (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B) (δ : ℝ) (b : EReal)
    (t : ℝ) :
    D.IsComplexTerm (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B ⊥ b) t) := by
  have h3 : weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B ⊥ b) t =
      D.sliceTerms B δ (t + ⊥, t + b) := DFunLike.congr_fun (weightedTerm_diagonal
        (Ψ := D.metric.earlyEnd) (F := D.pairs) (U := D.sectionEquiv) (B := B) δ ⊥ b) t
  rw [h3, EReal.add_bot]
  exact isComplexTerm_sliceTerms h₀ h₁ h δ (t + b)

end SliceDatum

end FurtherProofs.MonopoleKnot
