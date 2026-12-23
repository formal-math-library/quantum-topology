/-
Gauge transformations act on pairs of a form and a spinor of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SecondSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.BoundedSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SliceSolutions

/-!
# Slices at gauge transforms

A gauge transformation whose form is bounded with its derivative acts on the variations of
class `L²_2` of a pair of a one-form and a spinor.  It carries the equation with gauge fixing near a
pair to that near the transform, and slices at a solution to slices at the transform.

## Main definitions

* `FurtherProofs.MonopoleKnot.turnSecondJets S g`: the action on pairs of class `L²_2`.
* `FurtherProofs.MonopoleKnot.turnTargets S g`: the action on the values of the equation.

## Main results

* `FurtherProofs.MonopoleKnot.IsGaugeInvariant.isSecondSliceMap`: the slice map at a transform.
* `FurtherProofs.MonopoleKnot.IsGaugeInvariant.exists_isSecondSlice`: slices at transforms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory WithLp Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Conjugation

variable {X X₁ F F₁ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X₁]
  [NormedSpace ℝ X₁] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁]

/-- Small zeros, after isomorphisms. -/
private theorem eventually_conj {Ψ : X₁ → F₁} {p : X₁ → Prop} (h : ∀ᶠ y in 𝓝 0, Ψ y = 0 → p y)
    (A₁ : X₁ ≃L[ℝ] X₁) (B₁ : F₁ ≃L[ℝ] F₁) :
    ∀ᶠ y in 𝓝 0, (B₁ ∘ Ψ ∘ A₁.symm) y = 0 → Ψ (A₁.symm y) = 0 ∧ p (A₁.symm y) := by
  have h1 : Tendsto A₁.symm (𝓝 0) (𝓝 0) := A₁.symm.continuous.tendsto' 0 0 (map_zero _)
  exact (h1.eventually h).mono fun y hy h0 =>
    have h2 := B₁.injective (h0.trans (map_zero B₁).symm)
    ⟨h2, hy h2⟩

/-- The part of an operator on smoother vectors, after isomorphisms. -/
private theorem isPart_conj {Ψ : X₁ → F₁} (hΨ : ContDiff ℝ 1 Ψ) {i : X₁ →L[ℝ] X} {q : F₁ →L[ℝ] F}
    {L L' : X →L[ℝ] F} (h : IsPart i q (fderiv ℝ Ψ 0) L) {A₁ : X₁ ≃L[ℝ] X₁} {B₁ : F₁ ≃L[ℝ] F₁}
    {A : X ≃L[ℝ] X} {B : F ≃L[ℝ] F} (hA : ∀ x, i (A₁ x) = A (i x)) (hB : ∀ y, q (B₁ y) = B (q y))
    (hL : L' = B.toContinuousLinearMap ∘L L ∘L A.symm.toContinuousLinearMap) :
    IsPart i q (fderiv ℝ (B₁ ∘ Ψ ∘ A₁.symm) 0) L' := by
  subst hL
  have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ 0) (A₁.symm 0) := by
    rw [map_zero]
    exact (hΨ.differentiable one_ne_zero 0).hasFDerivAt
  rw [HasFDerivAt.fderiv (B₁.hasFDerivAt.comp 0 (h1.comp 0 A₁.symm.hasFDerivAt))]
  refine ⟨h.injective, h.injective_value, fun x => ?_, fun {x y} hx => ?_⟩
  · obtain ⟨x, rfl⟩ := A₁.surjective x
    simp [hA, hB, h.apply_eq]
  · obtain ⟨x, rfl⟩ := A.surjective x
    obtain ⟨y, rfl⟩ := B₁.surjective y
    have h1 : L x = q y := B.injective (by simpa [hB] using hx)
    obtain ⟨x₁, rfl⟩ := h.exists_eq h1
    exact ⟨A₁ x₁, hA x₁⟩

end Conjugation

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {P : Problem 𝒯 Λ Φ} {F' : MetricBundle T D} {K : Set (Λ × (M → V))} {z z' : Λ × (M → V)}
  {Ψ : Λ × 𝒯.bundle.secondJets → F'.jets × Φ}

/-- Isomorphisms carry slices to slices. -/
private theorem isSecondSlice_conj (h : P.IsSecondSlice F' K z Ψ)
    {A₁ : (Λ × 𝒯.bundle.secondJets) ≃L[ℝ] Λ × 𝒯.bundle.secondJets}
    {B₁ : (F'.jets × Φ) ≃L[ℝ] F'.jets × Φ} {A : (Λ × 𝒯.bundle.jets) ≃L[ℝ] Λ × 𝒯.bundle.jets}
    {B : (Lp D 2 T.volume × Φ) ≃L[ℝ] Lp D 2 T.volume × Φ}
    (hA : ∀ x, (ContinuousLinearMap.id ℝ Λ).prodMap 𝒯.bundle.toJet (A₁ x) =
      A ((ContinuousLinearMap.id ℝ Λ).prodMap 𝒯.bundle.toJet x))
    (hB : ∀ y, F'.jetValue.prodMap (ContinuousLinearMap.id ℝ Φ) (B₁ y) =
      B (F'.jetValue.prodMap (ContinuousLinearMap.id ℝ Φ) y))
    (hmap : P.IsSecondSliceMap F' z' (B₁ ∘ Ψ ∘ A₁.symm))
    (hz : P.IsLinearization z' (B.toContinuousLinearMap ∘L P.linearization z ∘L
      A.symm.toContinuousLinearMap))
    (hK : ∀ y, Ψ (A₁.symm y) = 0 → ∀ w, 𝒯.bundle.IsSecondJet (A₁.symm y).2.1 w →
      𝒯.bundle.IsBounded w → z + ((A₁.symm y).1, fun x => 𝒯.inclusion (w x)) ∈ K →
        ∃ w', 𝒯.bundle.IsSecondJet y.2.1 w' ∧ 𝒯.bundle.IsBounded w' ∧
          z' + (y.1, fun x => 𝒯.inclusion (w' x)) ∈ K ∧
            P.linearization (z' + (y.1, fun x => 𝒯.inclusion (w' x))) = B.toContinuousLinearMap ∘L
              P.linearization (z + ((A₁.symm y).1, fun x => 𝒯.inclusion (w x))) ∘L
                A.symm.toContinuousLinearMap) :
    P.IsSecondSlice F' K z' (B₁ ∘ Ψ ∘ A₁.symm) where
  toIsSecondSliceMap := hmap
  contDiff := B₁.contDiff.comp (h.contDiff.comp A₁.symm.contDiff)
  isLinearization := hz.linearization_eq ▸ hz
  isPart := isPart_conj h.contDiff h.isPart hA hB hz.linearization_eq
  eventually_exists := (eventually_conj h.eventually_exists A₁ B₁).mono fun y hy hy0 =>
    (hy hy0).2.elim fun w hw => (hK y (hy hy0).1 w hw.1 hw.2.1 hw.2.2).imp fun _ hw' =>
      ⟨hw'.1, hw'.2.1, hw'.2.2.1⟩
  eventually_linearization_mem N hN := by
    have h3 : Continuous fun L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ =>
        B.toContinuousLinearMap ∘L L ∘L A.symm.toContinuousLinearMap :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    have h4 := eventually_conj (h.eventually_linearization_mem _
      (h3.continuousAt.preimage_mem_nhds (hz.linearization_eq ▸ hN))) A₁ B₁
    exact ((eventually_conj h.eventually_exists A₁ B₁).and h4).mono fun y hy hy0 w₁ hw₁ =>
      (hy.1 hy0).2.elim fun w hw => (hK y (hy.1 hy0).1 w hw.1 hw.2.1 hw.2.2).elim fun w' hw' => by
        rw [hw₁.fst.section_eq hw'.1.fst, hw'.2.2.2]
        exact (hy.2 hy0).2 w hw.1

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

omit [FiniteDimensional ℝ E] in
private theorem turn_inv_turn (g : boundedGaugeGroup T) (u : M → PairSpace) :
    turn g⁻¹ (turn g u) = u := by
  refine (gauge_gauge (g⁻¹.2.1.mdifferentiable (by simp)) (g.2.1.mdifferentiable (by simp))
    (fun x => (g⁻¹.1 x).coe_ne_zero) (fun x => (g.1 x).coe_ne_zero) u).trans ?_
  have h : (fun x => (g⁻¹.1 x : ℂ) * (g.1 x : ℂ)) = fun _ => 1 := funext fun x => by
    rw [← Circle.coe_mul]
    exact congrArg _ (inv_mul_cancel (g.1 x))
  rw [h, gauge_one]

/-- The complex numbers act on the values of the equation. -/
private theorem isParallelPairing_targets (S : SpincBundle T) :
    IsParallelPairing (MetricBundle.trivial T ℂ) S.targets S.targets phasePair := by
  refine isParallelPairing_phasePair ⟨fun hk z p => ?_, fun hk i z p => ?_⟩
  · rw [phase_eq, map_add, map_smul, map_smul, S.isParallel_minus.turn hk, ← phase_eq]
    rfl
  · rw [phase_eq, map_add, map_smul, map_smul, S.isParallel_minus.form hk, ← phase_eq]
    simp

omit [FiniteDimensional ℝ E] in
private theorem isBounded_sub_one (g : boundedGaugeGroup T) :
    (MetricBundle.trivial T ℂ).IsBounded fun x => (g.1 x : ℂ) - 1 := by
  have h : (MetricBundle.trivial T ℂ).IsBounded fun _ => (1 : ℂ) := isBounded_coe (T := T) 1
  exact (isBounded_coe g).sub h

/-- The derivative of a gauge transformation is bounded with its derivative. -/
private theorem isBounded_gradient_sub_one (g : secondGaugeGroup T) :
    (MetricBundle.trivial T ℂ).forms.IsBounded
      ((MetricBundle.trivial T ℂ).gradient fun x => (g.1.1 x : ℂ) - 1) := by
  have hd : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (g.1.1 x : ℂ) := g.1.2.1.mdifferentiable (by simp)
  have h1 : IsParallel (MetricBundle.trivial T ℂ) (MetricBundle.trivial T ℂ)
      (LinearMap.mulLeft ℝ Complex.I) := ⟨fun _ _ => rfl, fun _ _ _ => (mul_zero _).symm⟩
  have h2 := (MetricBundle.trivial T ℂ).isParallelPairing_smul.flip.forms.isBounded
    (h1.isBounded (isBounded_coe g.1)) g.2
  rw [gradient_sub_one hd]
  exact (congrArg _ (funext (gradient_circle hd fun x => (g.1.1 x).norm_coe))).mpr h2

/-- Transforms of spinors which are bounded with two derivatives. -/
theorem isBounded_gradient_phase (g : secondGaugeGroup T) {φ : M → ℍ[ℝ]} (h : S.plus.IsBounded φ)
    (h' : S.plus.forms.IsBounded (S.plus.gradient φ)) :
    S.plus.forms.IsBounded (S.plus.gradient fun x => phase (g.1.1 x) (φ x)) := by
  have hB := S.isParallelPairing_phase
  have hg := isBounded_gradient_sub_one g
  rw [gradient_sub_one (g.1.2.1.mdifferentiable (by simp))] at hg
  exact (congrArg _ (funext fun x => hB.gradient ((isBounded_coe g.1).isSmooth.isDiffAt x)
    (h.isSmooth.isDiffAt x))).mpr ((hB.forms.isBounded (isBounded_coe g.1) h').add
      (hB.flip.forms.isBounded h hg))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (S) in
private def secondMap (g : secondGaugeGroup T) : S.pairs.secondJets →L[ℝ] S.pairs.secondJets :=
  .id ℝ _ + MetricBundle.pairSecondJets (isParallelPairing_phasePair S.isParallelPairing_phase)
    (isBounded_sub_one g.1) (isBounded_gradient_sub_one g)

private theorem isSecondJet_secondMap (g : secondGaugeGroup T) {J : S.pairs.secondJets}
    {w : M → PairSpace} (h : S.pairs.IsSecondJet J.1 w) :
    S.pairs.IsSecondJet (secondMap S g J).1 fun x => turnPair (g.1.1 x) (w x) := by
  have h1 := h.add (h.pairSecondJet (isParallelPairing_phasePair S.isParallelPairing_phase)
    (isBounded_sub_one g.1) (isBounded_gradient_sub_one g))
  simp only [add_phasePair] at h1
  exact h1

private theorem secondMap_secondMap (g g' : secondGaugeGroup T)
    (h : ∀ x p, turnPair (g.1.1 x) (turnPair (g'.1.1 x) p) = p) (J : S.pairs.secondJets) :
    secondMap S g (secondMap S g' J) = J := by
  refine MetricBundle.secondJets_induction (P := fun J => secondMap S g (secondMap S g' J) = J)
    (isClosed_eq ((secondMap S g).continuous.comp (secondMap S g').continuous) continuous_id)
      (fun J w _ hJ => ?_) J
  have h1 := isSecondJet_secondMap g (isSecondJet_secondMap g' hJ)
  simp only [h] at h1
  exact Subtype.ext (ofLp_injective 2 (Prod.ext (h1.fst.eq hJ.fst) (h1.snd.eq hJ.snd)))

variable (S) in
/-- The action of a gauge transformation on pairs of class `L²_2`. -/
def turnSecondJets (g : secondGaugeGroup T) : S.pairs.secondJets ≃L[ℝ] S.pairs.secondJets :=
  .equivOfInverse (secondMap S g) (secondMap S g⁻¹)
    (secondMap_secondMap g⁻¹ g fun _ _ => turnPair_inv_turnPair _ _)
    (secondMap_secondMap g g⁻¹ fun _ _ => turnPair_turnPair_inv _ _)

theorem isSecondJet_turnSecondJets (g : secondGaugeGroup T) {J : S.pairs.secondJets}
    {w : M → PairSpace} (h : S.pairs.IsSecondJet J.1 w) :
    S.pairs.IsSecondJet (turnSecondJets S g J).1 fun x => turnPair (g.1.1 x) (w x) :=
  isSecondJet_secondMap g h

theorem isSecondJet_turnSecondJets_symm (g : secondGaugeGroup T) {J : S.pairs.secondJets}
    {w : M → PairSpace} (h : S.pairs.IsSecondJet J.1 w) :
    S.pairs.IsSecondJet ((turnSecondJets S g).symm J).1 fun x => turnPair (g⁻¹.1.1 x) (w x) :=
  isSecondJet_secondMap g⁻¹ h

variable (S) in
private def targetMap (g : boundedGaugeGroup T) : S.targets.jets →L[ℝ] S.targets.jets :=
  .id ℝ _ + MetricBundle.pairJets (isParallelPairing_targets S) (isBounded_sub_one g)

private theorem isJet_targetMap (g : boundedGaugeGroup T) {J : S.targets.jets} {w : M → PairSpace}
    (h : S.targets.IsJet J.1 w) :
    S.targets.IsJet (targetMap S g J).1 fun x => turnPair (g.1 x) (w x) := by
  have h1 := h.add (h.pairJet (isParallelPairing_targets S) (isBounded_sub_one g))
  simp only [add_phasePair] at h1
  exact h1

private theorem targetMap_targetMap (g g' : boundedGaugeGroup T)
    (h : ∀ x p, turnPair (g.1 x) (turnPair (g'.1 x) p) = p) (J : S.targets.jets) :
    targetMap S g (targetMap S g' J) = J := by
  refine MetricBundle.jets_induction (P := fun J => targetMap S g (targetMap S g' J) = J)
    (isClosed_eq (by fun_prop) continuous_id) (fun J w _ hJ => ?_) J
  have h1 := isJet_targetMap g (isJet_targetMap g' hJ)
  simp only [h] at h1
  exact Subtype.ext (h1.eq hJ)

variable (S) in
/-- The action of a gauge transformation on the values of the equation of class `L²_1`. -/
def turnTargets (g : boundedGaugeGroup T) : S.targets.jets ≃L[ℝ] S.targets.jets :=
  .equivOfInverse (targetMap S g) (targetMap S g⁻¹)
    (targetMap_targetMap g⁻¹ g fun _ _ => turnPair_inv_turnPair _ _)
    (targetMap_targetMap g g⁻¹ fun _ _ => turnPair_turnPair_inv _ _)

theorem jetValue_turnTargets (g : boundedGaugeGroup T) (J : S.targets.jets) :
    S.targets.jetValue (turnTargets S g J) = turnLp g (S.targets.jetValue J) := by
  refine Lp.ext ?_
  have h1 : S.targets.jetValue (turnTargets S g J) = S.targets.jetValue J +
    S.targets.jetValue (MetricBundle.pairJets (isParallelPairing_targets S)
      (isBounded_sub_one g) J) := map_add _ _ _
  rw [h1]
  filter_upwards [coeFn_turnLp g (S.targets.jetValue J), Lp.coeFn_add (S.targets.jetValue J)
    (S.targets.jetValue (MetricBundle.pairJets (isParallelPairing_targets S)
      (isBounded_sub_one g) J)), MetricBundle.coeFn_jetValue_pairJets
        (isParallelPairing_targets S) (isBounded_sub_one g) J] with x h2 h3 h4
  rw [h2, h3, Pi.add_apply, h4, add_phasePair]
  rfl

variable [BoundarylessManifold I M] [T2Space M] {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem S.theory Λ Φ}

/-- The slice map at the transform of a variation. -/
private theorem IsGaugeInvariant.ae_sliceEquation_turn (hP : IsGaugeInvariant P) {l₀ : Λ}
    {u : M → PairSpace} (hu : S.theory.IsField u) (g : boundedGaugeGroup T)
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (h : P.IsSecondSliceMap S.targets (l₀, u) Ψ) (l : Λ) {J : S.pairs.secondJets}
    {w : M → PairSpace} (hJ : S.pairs.IsSecondJet J.1 w) :
    (∀ᵐ x ∂T.volume, S.targets.jetValue (turnTargets S g (Ψ (l, J)).1) x =
      P.sliceEquation (l₀ + l, turn g u) (0, fun y => turnPair (g.1 y) (w y)) x) ∧
        (Ψ (l, J)).2 = P.condition (l₀ + l) (turn g u + fun y => turnPair (g.1 y) (w y)) := by
  obtain ⟨h1, h2⟩ := h.apply_eq l hJ
  refine ⟨?_, h2.trans (condition_turn hP.isCondition hu g (l₀ + l) (J := S.pairs.toJet J)
    hJ.fst).symm⟩
  filter_upwards [h1, coeFn_turnLp g (S.targets.jetValue (Ψ (l, J)).1)] with x h5 h6
  rw [hP.sliceEquation_turn g hu.1 hJ.fst.isSmooth (l₀ + l) 0 x, jetValue_turnTargets, h6]
  exact congrArg _ h5

/-- **The slice map at a transform.** -/
theorem IsGaugeInvariant.isSecondSliceMap (hP : IsGaugeInvariant P) {l₀ : Λ} {u : M → PairSpace}
    (hu : S.theory.IsField u) (g : secondGaugeGroup T)
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (h : P.IsSecondSliceMap S.targets (l₀, u) Ψ) :
    P.IsSecondSliceMap S.targets (l₀, turn g.1 u) (Prod.map (turnTargets S g.1) id ∘ Ψ ∘
      Prod.map id (turnSecondJets S g).symm) where
  continuous := ((turnTargets S g.1).continuous.prodMap continuous_id).comp
    (h.continuous.comp (continuous_id.prodMap (turnSecondJets S g).symm.continuous))
  apply_eq l J w hJ := by
    have h1 := hP.ae_sliceEquation_turn hu g.1 h l (isSecondJet_turnSecondJets_symm g hJ)
    have h2 (x : M) : turnPair (g.1.1 x) (turnPair (g⁻¹.1.1 x) (w x)) = w x :=
      turnPair_turnPair_inv _ _
    simp only [h2] at h1
    exact h1

/-- The two actions agree. -/
private theorem toJet_turnSecondJets (g : secondGaugeGroup T) (J : S.pairs.secondJets) :
    S.pairs.toJet (turnSecondJets S g J) = turnJets S g.1 (S.pairs.toJet J) := by
  refine MetricBundle.secondJets_induction (P := fun J =>
    S.pairs.toJet (turnSecondJets S g J) = turnJets S g.1 (S.pairs.toJet J))
    (isClosed_eq (S.pairs.toJet.continuous.comp (turnSecondJets S g).continuous)
      ((turnJets S g.1).continuous.comp S.pairs.toJet.continuous)) (fun J w _ hJ => ?_) J
  exact Subtype.ext ((isSecondJet_turnSecondJets g hJ).fst.eq (isJet_turnJets g.1 hJ.fst))

variable (S Λ Φ) in
/-- The action of a gauge transformation on linearised problems. -/
private def turnLinear (g : boundedGaugeGroup T)
    (L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ) :
    Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ :=
  ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)).toContinuousLinearMap ∘L L ∘L
    ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr (turnJets S g)).symm.toContinuousLinearMap

/-- The linearised problem at a transform, also if there is none. -/
private theorem IsGaugeInvariant.linearization_turn (hP : IsGaugeInvariant P) {l : Λ}
    {u : M → PairSpace} (hu : S.theory.IsField u) (g : boundedGaugeGroup T) :
    P.linearization (l, turn g u) = turnLinear S Λ Φ g (P.linearization (l, u)) := by
  by_cases h : ∃ L, P.IsLinearization (l, u) L
  · obtain ⟨L, hL⟩ := h
    rw [hL.linearization_eq]
    exact (hP.isLinearization hu g hL).linearization_eq
  · have h' : ¬∃ L, P.IsLinearization (l, turn g u) L := fun ⟨L, hL⟩ => h ⟨_, by
      simpa only [turn_inv_turn] using hP.isLinearization (isField_turn g hu) g⁻¹ hL⟩
    rw [Problem.linearization, Problem.linearization, dif_neg h, dif_neg h']
    exact ContinuousLinearMap.ext fun x =>
      (map_zero ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ))).symm

/-- The transform of a small zero. -/
private theorem IsGaugeInvariant.mem_and_linearization_turn (hP : IsGaugeInvariant P)
    (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (hs : ∀ l v, S.pairs.IsSmooth v → S.targets.IsSmooth (P.term l v))
    {K : Set (Λ × (M → PairSpace))} [P.IsInvariant K] {l₀ : Λ} {u : M → PairSpace}
    (hu : S.theory.IsField u) (g : boundedGaugeGroup T)
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (h : P.IsSecondSliceMap S.targets (l₀, u) Ψ) {l : Λ} {J : S.pairs.secondJets}
    (h0 : Ψ (l, J) = 0) {w : M → PairSpace} (hw : S.pairs.IsSecondJet J.1 w)
    (hb : S.pairs.IsBounded w) (hK : (l₀ + l, u + w) ∈ K) :
    (l₀ + l, turn g u + fun x => turnPair (g.1 x) (w x)) ∈ K ∧
      P.linearization (l₀ + l, turn g u + fun x => turnPair (g.1 x) (w x)) =
        turnLinear S Λ Φ g (P.linearization (l₀ + l, u + w)) := by
  obtain ⟨C, hC⟩ := hb.exists_bound
  have h1 := (isSolution_of_eq_zero hterm hs (z := (l₀, u)) hu h h0 hw
    ⟨C, fun x => (hC x).1⟩).1
  rw [← turn_add]
  exact ⟨(Problem.IsInvariant.mem_solutions ⟨h1, hK⟩ (isField_turn g h1.isField)
    ⟨_, g.2.1, fun x => (g.1 x).norm_coe, rfl⟩).2, hP.linearization_turn h1.isField g⟩

/-- **Slices at transforms.** -/
theorem IsGaugeInvariant.exists_isSecondSlice (hP : IsGaugeInvariant P)
    (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (hs : ∀ l v, S.pairs.IsSmooth v → S.targets.IsSmooth (P.term l v))
    {K : Set (Λ × (M → PairSpace))} [P.IsInvariant K] {l₀ : Λ} {u : M → PairSpace}
    (hu : (l₀, u) ∈ P.solutions K) (g : secondGaugeGroup T)
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (h : P.IsSecondSlice S.targets K (l₀, u) Ψ) :
    ∃ Ψ', P.IsSecondSlice S.targets K (l₀, turn g.1 u) Ψ' := by
  have hL := hP.isLinearization hu.1.isField g.1 h.isLinearization
  refine ⟨_, isSecondSlice_conj h (A₁ := (ContinuousLinearEquiv.refl ℝ Λ).prodCongr
    (turnSecondJets S g)) (B₁ := (turnTargets S g.1).prodCongr (.refl ℝ Φ))
    (A := (ContinuousLinearEquiv.refl ℝ Λ).prodCongr (turnJets S g.1))
    (B := (turnLp g.1).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ))
    (fun x => Prod.ext rfl (toJet_turnSecondJets g x.2))
    (fun y => Prod.ext (jetValue_turnTargets g.1 y.1) rfl)
    (hP.isSecondSliceMap hu.1.isField g h.toIsSecondSliceMap) hL fun y hy w hw hb hK => ?_⟩
  have h1 := isSecondJet_turnSecondJets g (J := (turnSecondJets S g).symm y.2) hw
  have h2 := (turnSecondJets S g).apply_symm_apply y.2
  exact ⟨_, h2 ▸ h1, isBounded_turnPair g.1 hb, hP.mem_and_linearization_turn hterm hs
    hu.1.isField g.1 h.toIsSecondSliceMap hy hw hb hK⟩

end FurtherProofs.MonopoleKnot
