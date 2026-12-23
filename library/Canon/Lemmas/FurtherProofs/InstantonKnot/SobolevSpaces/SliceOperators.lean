/-
Operators over a cylinder which switch between operators on slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowEquations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoSwitches
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SplitOperators

/-!
# Operators which switch between operators on slices

An operator over a cylinder is the derivative in time and, at each time, an operator on the slice
which is near the Hessian.  It is one such operator late, another one early and a third one before
that.  If the two early ones are complex linear, the orientations of its determinant line do not
depend on the first one.  So an end of a trajectory is oriented by each complex linear operator with
the symbol of the Hessian, and all of them give the same orientations.

## Main definition

* `FurtherProofs.InstantonKnot.Official.IsSliceOperator`: operators on slices.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isSlidingFamily_twoSwitches`: the operators slide.
* `FurtherProofs.InstantonKnot.Official.existsUnique_equiv_detOrientation_endOperator`: the
  orientations of a connection.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open FarTopology.Excision.ParallelFrame (spinCLM)
open FarTopology.InstantonClosed.Cylinder (complexPart_apply)
open Set Module UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Generic

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T R₀ R₁ R₂ : End ℝ S}
  {K : ℝ → End ℝ S} {f f₀ f₁ f₂ p : ℝ → S} {t a b : ℝ}

/-- Two equations for one path at one time. -/
private theorem SolvesPath.add_eq_add {K' : ℝ → End ℝ S} (h : SolvesPath T K f p)
    (h' : SolvesPath T K' f₀ p) (t : ℝ) : f₀ t + K t (p t) = f t + K' t (p t) := by
  have h1 := Completion.coe_injective S ((h t).unique (h' t))
  linear_combination (norm := module) -h1

private theorem SolvesPath.eq_combination (h : SolvesPath T K f p)
    (h₀ : SolvesPath T (fun _ => R₀) f₀ p) (h₁ : SolvesPath T (fun _ => R₁) f₁ p)
    (h₂ : SolvesPath T (fun _ => R₂) f₂ p)
    (hK : K t = b • ((1 - a) • R₀ + a • R₁) + (1 - b) • R₂) :
    b • ((1 - a) • f₀ t + a • f₁ t) + (1 - b) • f₂ t = f t := by
  have e₀ := h.add_eq_add h₀ t
  have e₁ := h.add_eq_add h₁ t
  have e₂ := h.add_eq_add h₂ t
  rw [hK] at e₀ e₁ e₂
  simp only [LinearMap.add_apply, LinearMap.smul_apply] at e₀ e₁ e₂
  linear_combination (norm := module) (b * (1 - a)) • e₀ + (b * a) • e₁ + (1 - b) • e₂

end Generic

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

section

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The values of a section over the cylinder. -/
private theorem symm_sectionPath (v : weightedSubmodule (P := P)) (t : ℝ) :
    ((pairEquiv g ho hA hB).symm (sectionPath g ho hA hB v t)).1 = v.1 t :=
  congrArg Subtype.val ((pairEquiv g ho hA hB).symm_apply_apply (atTime P t v))

private theorem exists_isDirac : ∃ b c,
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac
      (finBasis ℝ (EuclideanSpace ℝ (Fin 3))) (referenceOperator (I := I) g ho hA hB) b c :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1
  ⟨_, _, isDirac_neg h⟩

/-- The operator `E` on sections over the cylinder is the derivative in time and an operator on the
slices which differs from the Hessian by a term of order zero with an adjoint. -/
def IsSliceOperator (E : FramePairPath A → FramePairPath A) : Prop :=
  ∃ (hT : SolvableOperator (referenceOperator (I := I) g ho hA hB))
    (R R' : End ℝ (SmoothPair (I := I) g ho hA hB)), IsBoundedTerm hT R ∧
      (∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) ∧ IsPathOperator (referenceOperator (I := I) g ho hA hB)
        (fun _ => R) (sectionPath (I := I) g ho hA hB) E

end

variable {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
    Completion (SmoothPair (I := I) g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}
  {E₀ E₁ E₂ : FramePairPath A → FramePairPath A}

/-- The operators at infinite times have constant terms. -/
theorem IsSlidingFamily.isSliceOperator (h : IsSlidingFamily (I := I) g ho hA hB K D) {p : EReal}
    (hp : ∀ t : ℝ, (t : EReal) + p = p) : IsSliceOperator (I := I) g ho hA hB (D p p) := by
  obtain ⟨hT, k, k', h1, h2, h3⟩ := h
  have h4 := h1.isOrderZero p p
  have h5 := h3 p p
  simp only [hp] at h4 h5
  refine ⟨hT, k p p, k' p p, h4.isBoundedTerm, fun u v => ?_, h5⟩
  have h6 : (k p p u : Completion (SmoothPair (I := I) g ho hA hB)) = K (p, p) u := by
    simpa [diagonal_apply, hp] using ((h1.isOrderZero p p).apply_coe 0 u).symm
  rw [← Completion.inner_coe, h6, ← ContinuousLinearMap.adjoint_inner_right, h2,
    Completion.inner_coe]

/-- **Operators with two switches** slide. -/
theorem exists_isSlidingFamily_twoSwitches (h₀ : IsSliceOperator (I := I) g ho hA hB E₀)
    (h₁ : IsSliceOperator (I := I) g ho hA hB E₁) (h₂ : IsSliceOperator (I := I) g ho hA hB E₂)
    {F : (ℝ → ℝ) → (ℝ → ℝ) → FramePairPath A → FramePairPath A} (hF : ∀ s χ u t, F s χ u t =
      (1 - s t) • E₂ u t + s t • ((1 - χ t) • E₀ u t + χ t • E₁ u t)) :
    ∃ K, IsSlidingFamily (I := I) g ho hA hB K fun p q =>
      F (fun t => switchTime (t + q)) fun t => switchTime (t + p) := by
  obtain ⟨hT, R₀, R₀', b₀, a₀, e₀⟩ := h₀
  obtain ⟨_, R₁, R₁', b₁, a₁, e₁⟩ := h₁
  obtain ⟨_, R₂, R₂', b₂, a₂, e₂⟩ := h₂
  obtain ⟨_, _, h₀⟩ := exists_isDirac (I := I) g ho hA hB
  obtain ⟨K, hK⟩ := exists_isSlidingTerm_twoSwitches b₀ b₁ b₂ isSwitch_switchTime
  refine ⟨K, hT, _, fun p q => switchTime q • ((1 - switchTime p) • R₀' + switchTime p • R₁') +
    (1 - switchTime q) • R₂', hK, hK.adjoint_apply fun p q u v => ?_,
      fun p q u w hs => funext fun t => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, a₀, a₁, a₂]
  · have h1 {R E} (b : IsBoundedTerm hT R) (e : IsPathOperator
        (referenceOperator (I := I) g ho hA hB) (fun _ => R) (sectionPath (I := I) g ho hA hB) E) :
        ∃ w, SolvesPath (referenceOperator (I := I) g ho hA hB) (fun _ => R)
          (sectionPath g ho hA hB w) (sectionPath g ho hA hB u) ∧ E u = w := by
      obtain ⟨_, h2⟩ := b.exists_isSlidingTerm
      obtain ⟨w, hw⟩ := (isSlowSpace_sectionPath hT).exists_solvesPath
        (hasSmoothCore_of_isDirac h₀) (h2.isOrderZero 0 0) u
      exact ⟨w, hw, e u w hw⟩
    obtain ⟨w₀, s₀, h₀⟩ := h1 b₀ e₀
    obtain ⟨w₁, s₁, h₁⟩ := h1 b₁ e₁
    obtain ⟨w₂, s₂, h₂⟩ := h1 b₂ e₂
    have h3 := hs.eq_combination s₀ s₁ s₂ (t := t) rfl
    have h4 := congrArg (fun v => ((pairEquiv g ho hA hB).symm v).1) h3
    simp only [map_add, map_smul] at h4
    refine (hF _ _ _ t).trans ?_
    rw [add_comm, h₀, h₁, h₂]
    simpa [symm_sectionPath] using h4

section Constant

variable (ho hA) (ξ : UnitField g) {w : Set M} (π : InstantonWeb.Perturbation A univ w)
  (L : SpinLift P (univ \ (∅ ∪ w))) (hB)

/-- The linearised equation of a constant path and its complex version are slice operators. -/
theorem isSliceOperator_pathOperator : IsSliceOperator (I := I) g ho hA hB
      (pathOperator ξ π L (fun _ => B) fun _ => 0) ∧ IsSliceOperator (I := I) g ho hA hB
        (pathOperator ξ π L (fun _ => B) fun _ => 1) := by
  obtain ⟨K, h⟩ := exists_isSlidingFamily ho hA ξ π L hB
  have h0 := h.isSliceOperator EReal.coe_add_top
  have h1 := h.isSliceOperator fun t => EReal.add_bot _
  simp only [switchedOperator, EReal.coe_add_top, EReal.add_bot] at h0 h1
  exact ⟨h0, h1⟩

/-- Slice operators commute with the complex structure if their terms do so. -/
theorem apply_pairI {hT : SolvableOperator (referenceOperator (I := I) g ho hA hB)}
    {R : End ℝ (SmoothPair (I := I) g ho hA hB)} (hR : IsBoundedTerm hT R)
    {E : FramePairPath A → FramePairPath A} (hE : IsPathOperator
      (referenceOperator (I := I) g ho hA hB) (fun _ => R) (sectionPath (I := I) g ho hA hB) E)
    (hJ : ∀ v, (R - referenceOperator (I := I) g ho hA hB) (fieldEnd ho hA ξ hB v) =
      fieldEnd ho hA ξ hB ((R - referenceOperator (I := I) g ho hA hB) v)) {u : FramePairPath A}
    (hu : u ∈ weightedSections P) : E (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (E u t) := by
  obtain ⟨_, _, h1⟩ := exists_isDirac (I := I) g ho hA hB
  obtain ⟨_, h2⟩ := hR.exists_isSlidingTerm
  have h3 := h2.isOrderZero 0 0
  have h4 := isBoundedTerm_fieldEnd ho hA ξ hB h1
  have h5 := hasSmoothCore_of_isDirac h1
  have h6 := isSlowSpace_sectionPath (I := I) (g := g) (ho := ho) (hA := hA) (hB := hB) hT
  have h7 (v : weightedSubmodule (P := P)) := h6.apply_comm h5 h3 hE h4
    (J := fun u t => ξ.pairI (u t)) (fun _ v => ?_) (fun u v huv => ?_) v
  · exact h7 ⟨u, hu⟩
  · have h8 := hJ v
    simp only [LinearMap.sub_apply, map_sub] at h8 ⊢
    linear_combination (norm := module) -h8
  · refine funext fun t => (congrArg ξ.pairI (symm_sectionPath g ho hA hB u t).symm).trans ?_
    rw [← symm_fieldEnd, ← symm_sectionPath g ho hA hB v, huv]

include ho hA hB in
/-- The complex version of the linearised equation commutes with the complex structure. -/
theorem pathOperator_one_pairI {u : FramePairPath A} (hu : u ∈ weightedSections P) :
    pathOperator ξ π L (fun _ => B) (fun _ => 1) (fun t => ξ.pairI (u t)) =
      fun t => ξ.pairI (pathOperator ξ π L (fun _ => B) (fun _ => 1) u t) := by
  obtain ⟨S, hS⟩ := exists_isTermOf (I := I) g ho hA π L hB
  have hZ := (quaternionBundle (I := I) g ho hA hB).isConnection_zero
  obtain ⟨_, _, h₀⟩ := QuaternionBundle.exists_isDirac_hessian hZ.1
  have hT := isDirac_neg h₀
  have hQ := (SliceTerm.isBoundedTerm_hessianTerm (S := S) hZ hZ).of_isDirac h₀ hT
  have hJ := isBoundedTerm_fieldEnd ho hA ξ hB hT
  obtain ⟨_, h1⟩ := hQ.exists_isSlidingTerm
  obtain ⟨_, h2, -⟩ := exists_isSlidingTerm_switchedTerm (Q := fun _ => S.hessianTerm hZ)
    (b := .const _ hQ.extension) (fun _ => hQ.extension_coe) ⟨_, h1.isOrderZero 0 0⟩ hQ hQ hJ
    (isBoundedTerm_neg_hessian ho hA ξ hB hT) isSwitch_switchTime
  have h3 := h2.isOrderZero ⊥ 0
  simp only [EReal.add_bot] at h3
  have h4 : toForm (I := I) g ho hA (B - B) = 0 := by
    rw [sub_self]
    exact funext fun p => PiLp.ext fun j => (toForm_apply ho hA _ p j).trans
      (Finset.sum_eq_zero fun μ _ => (congrArg _ (map_zero spinCLM)).trans (smul_zero _))
  have h5 := isPathOperator_const ho hA ξ π L hB hS hZ h4 hT fun _ => 1
  have h6 := apply_pairI ho hA hB ξ h3.isBoundedTerm h5 (u := u)
  refine h6 (fun v => ?_) hu
  have hJJ := fieldEnd_fieldEnd (I := I) ho hA ξ hB
  have h5 : switchTime ⊥ = 1 := rfl
  simp only [h5, switchedTerm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    complexPart_apply, map_sub, map_add, map_smul, map_neg, hJJ]
  module

/-- **Operators on slices** give slice operators over the cylinder. -/
theorem isPathOperator_of_slices {C : FramePair A → FramePair A}
    {R : End ℝ (SmoothPair (I := I) g ho hA hB)} (hC : ∀ v : SmoothPair (I := I) g ho hA hB,
      restrictPair (C ((pairEquiv g ho hA hB).symm v).1) =
        ((pairEquiv g ho hA hB).symm ((R - referenceOperator (I := I) g ho hA hB) v)).1)
    {E : FramePairPath A → FramePairPath A}
    (hE : ∀ u ∈ weightedSections P, ∀ t, E u t = restrictPair (timeDeriv u t + C (u t))) :
    IsPathOperator (referenceOperator (I := I) g ho hA hB) (fun _ => R)
      (sectionPath (I := I) g ho hA hB) E := fun u v hs => funext fun t => by
  obtain ⟨_, _, h⟩ := exists_isDirac (I := I) g ho hA hB
  obtain ⟨i, hi⟩ := ((isPathSpace_weightedSections g ho hA hB h).mem_range_iff _).1 ⟨u, rfl⟩
  have h1 := restrictPair_timeDeriv ho hA hB (u := u.1) (fun s => u.2.1 s) (t := t)
    fun x => hasDerivAt_apply h (hi ⟨1, mem_Ioi.2 one_pos⟩) (hs t) x
  have h2 := hC (sectionPath g ho hA hB u t)
  rw [symm_sectionPath] at h2
  rw [hE u u.2, isLinearMap_restrictPair.map_add, h1, h2, ← Submodule.coe_add, ← map_add,
    ← symm_sectionPath g ho hA hB v]
  congr 3
  rw [LinearMap.sub_apply]
  abel

end Constant

omit [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The interpolation between the linearised equation and its complex version is linear. -/
private theorem add_smul_pathOperator (ξ : UnitField g) {w : Set M}
    (π : InstantonWeb.Perturbation A univ w) (L : SpinLift P (univ \ (∅ ∪ w)))
    (C : ℝ → FrameOneForm A) (s : ℝ → ℝ) (u : FramePairPath A) (t : ℝ) :
    (1 - s t) • pathOperator ξ π L C (fun _ => 0) u t +
      s t • pathOperator ξ π L C (fun _ => 1) u t = pathOperator ξ π L C s u t := by
  simp only [pathOperator, ← isLinearMap_restrictPair.map_smul, ← isLinearMap_restrictPair.map_add,
    deformedHessian]
  congr 1
  module

section Switches

variable (ξ : UnitField g) {w : Set M} (π : InstantonWeb.Perturbation A univ w)
  (L : SpinLift P (univ \ (∅ ∪ w))) {E : FramePairPath A → FramePairPath A}
  (hE : IsSliceOperator (I := I) g ho hA hB E)
  (hE' : ∀ u ∈ weightedSections P, E (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (E u t))
  {F : (ℝ → ℝ) → (ℝ → ℝ) → FramePairPath A → FramePairPath A} (hF : ∀ s χ u t, F s χ u t =
    (1 - s t) • pathOperator ξ π L (fun _ => B) (fun _ => 0) u t +
      s t • ((1 - χ t) • pathOperator ξ π L (fun _ => B) (fun _ => 1) u t + χ t • E u t))

include hE hE' hF

/-- The operators slide, and the early one is complex linear. -/
private theorem exists_isSlidingFamily_switch : ∃ K, IsSlidingFamily (I := I) g ho hA hB K
    (fun p q => F (fun t => switchTime (t + q)) fun t => switchTime (t + p)) ∧
      ∀ u ∈ weightedSections P,
        F (fun t => switchTime (t + ⊥)) (fun t => switchTime (t + 0)) (fun t => ξ.pairI (u t)) =
          fun t => ξ.pairI (F (fun t => switchTime (t + ⊥)) (fun t => switchTime (t + 0)) u t) := by
  obtain ⟨h₂, h₀⟩ := isSliceOperator_pathOperator ho hA hB ξ π L
  refine (exists_isSlidingFamily_twoSwitches h₀ hE h₂ hF).imp fun K h => ⟨h, fun u hu => ?_⟩
  refine funext fun t => (hF _ _ _ t).trans (Eq.trans ?_ (congrArg ξ.pairI (hF _ _ _ t)).symm)
  have h1 : ξ.pairI 0 = 0 := by simpa using pairI_add_smul ξ 0 0 1
  have h2 (c : ℝ) (v : FramePair A) : ξ.pairI (c • v) = c • ξ.pairI v := by
    simpa [h1] using pairI_add_smul ξ 0 v c
  have h3 : switchTime (t + ⊥) = 1 := congrArg switchTime (EReal.add_bot _)
  simp only [h3, sub_self, zero_smul, one_smul, zero_add, hE' u hu,
    pathOperator_one_pairI ho hA hB ξ π L hu, pairI_add_smul, h2]

variable [Nonempty M]

/-- **The early operator** has complex framings. -/
theorem exists_isComplexFraming_switch :
    ∃ c, IsComplexFraming P (F (fun _ => 1) fun t => Real.smoothTransition (-t))
      (fun u t => ξ.pairI (u t)) c := by
  obtain ⟨K, h, hI⟩ := exists_isSlidingFamily_switch ξ π L hE hE' hF
  have h1 := h.exists_isComplexFraming ξ hI
  simp only [EReal.add_bot, add_zero] at h1
  exact h1

/-- **The orientations of a connection** do not depend on the complex linear operator.  The operator
`F s χ` is the linearised equation of the constant path where `s` is zero, and where `s` is one it
is its complex version or the complex linear operator `E`, as `χ` is zero or one. -/
theorem existsUnique_equiv_detOrientation_endOperator :
    ∃! e : DetOrientation P (endOperator ξ π L B) ≃
        DetOrientation P (F (fun t => Real.smoothTransition (-t)) fun _ => 1),
      ∀ o b b' c, o.IsGivenBy b →
        IsFraming P (F (fun t => Real.smoothTransition (-t)) fun _ => 1) b' →
        IsComplexFraming P (F (fun _ => 1) fun t => Real.smoothTransition (-t))
          (fun u t => ξ.pairI (u t)) c →
        ((e o).IsGivenBy b' ↔ IsTransportSign P
          (fun T r => F (fun t => Real.smoothTransition (-t))
            fun t => Real.smoothTransition (1 - t - r * (T + 1)))
          (fun _ => b') (fun T => (c.transport (shift (-T)) (shift T)).append b) 1) := by
  obtain ⟨K, h, hI⟩ := exists_isSlidingFamily_switch ξ π L hE hE' hF
  let D (p q : EReal) := F (fun t => switchTime (t + q)) fun t => switchTime (t + p)
  have hs (t r : ℝ) : switchTime (t + r) = Real.smoothTransition (-(t + r)) := by
    rw [← EReal.coe_add]
    rfl
  have e₀ : D ⊤ 0 = endOperator ξ π L B := by
    refine funext fun u => funext fun t => (hF _ _ _ t).trans ?_
    simp only [EReal.coe_add_top, add_zero]
    change _ + _ • ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _) = _
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact add_smul_pathOperator ξ π L _ (fun t => Real.smoothTransition (-t)) u t
  have e₁ : D 0 ⊥ = F (fun _ => 1) fun t => Real.smoothTransition (-t) := by
    simp only [D, add_zero, EReal.add_bot]
    rfl
  have e₂ : D (-1 : ℝ) 0 = F (fun t => Real.smoothTransition (-t)) fun _ => 1 := by
    refine funext fun u => funext fun t => (hF _ _ _ t).trans ((hF _ _ _ t).trans ?_).symm
    simp only [add_zero, hs]
    change (1 - Real.smoothTransition (-t)) • _ + Real.smoothTransition (-t) • _ =
      (1 - Real.smoothTransition (-t)) • _ + Real.smoothTransition (-t) • _
    rcases le_or_gt 0 t with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht), zero_smul, zero_smul]
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -(t + -1))]
  have e₃ (T r : ℝ) : D (-1 + r * (T - -1) : ℝ) (0 : ℝ) = F (fun t => Real.smoothTransition (-t))
      fun t => Real.smoothTransition (1 - t - r * (T + 1)) := by
    simp only [D, hs]
    refine congrArg₂ F (funext fun t => ?_) (funext fun t => ?_) <;> congr 1 <;> ring
  have h : IsSlidingFamily (I := I) g ho hA hB K D := h
  have key := h.existsUnique_equiv_detOrientation ξ hI (-1)
  simp only [e₃] at key
  rw [← e₀, ← e₁, ← e₂]
  exact key

end Switches

end Official

end FurtherProofs.InstantonKnot
