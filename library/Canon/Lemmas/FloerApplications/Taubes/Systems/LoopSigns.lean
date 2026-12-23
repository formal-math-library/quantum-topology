/-
Coherent signs of the linear equations on the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming
import Canon.Lemmas.FloerApplications.Taubes.Systems.LineSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineDegrees
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Coherent signs on the cylinder

The operators `∂/∂s + i ∂/∂t + a` on the cylinder, whose terms tend to nondegenerate loops, have
coherent signs, which are the complex ones for complex linear limits.

## Main results

* `FarFloer.Taubes.isGlueing_loopOperators`: operators on the cylinder are glued from two others.
* `FarFloer.Taubes.exists_areLoopSigns`: **the signs exist**.
-/

open Complex EmbeddedContact Filter FurtherProofs.InstantonKnot Set
open MetricFrame.End (laterPieces)
open FurtherProofs.PropertyP (IsAlmostComplex)
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

private theorem mulI_comp_mulI : mulI ∘L mulI = -.id ℝ ℂ :=
  ContinuousLinearMap.ext fun z => by simp [mulI, ← mul_assoc]

theorem jetsI_comp_jetsI : jetsI circleMetric.cylinder ∘L jetsI circleMetric.cylinder =
    -.id ℝ CylinderSobolev :=
  comp_self_of_jetValue mulI_comp_mulI jetValue_jetsI

theorem squareI_comp_squareI :
    squareI circleMetric.cylinder ∘L squareI circleMetric.cylinder = -.id ℝ CylinderSquare :=
  compLpL_comp_self mulI_comp_mulI

/-- The operator of a constant path of loops. -/
theorem cylinderLine_const_eq {A : ℝ → ℂ →L[ℝ] ℂ} (hA : Ends.IsSymmetricLoop A) :
    cylinderLine (.const ℝ (loopTerm A)) = periodicMap fun p => A p.2 := by
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_ends (a := fun p => A p.2) (R := 0)
    (hA.contDiff.continuous.comp continuous_snd) (fun _ => hA.periodic) (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  exact (periodicMap_eq_cylinderLine (hA.contDiff.continuous.comp continuous_snd)
    (fun _ => hA.contDiff) (fun _ => hA.periodic) hC fun _ => rfl).symm

/-- The operators over the cylinder do not depend on the end. -/
private theorem lineOperator_circleEnd (s : ℤˣ) (b : ℝ →ᵇ CircleTerm) :
    circleBundle.lineOperator (Ψ := circleEnd s) (.trivial circleMetric.cylinder ℂ)
      ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ) b = cylinderLine b := rfl

private theorem isInvertible_const (s : ℤˣ) (A : Loop) :
    (circleBundle.lineOperator (Ψ := circleEnd s) (.trivial circleMetric.cylinder ℂ)
      ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ)
        (.const ℝ (loopTerm A.1) : ℝ →ᵇ CircleTerm)).IsInvertible := by
  rw [lineOperator_circleEnd]
  exact exists_loopTerm.choose_spec.2.2 A.1 A.2.1 A.2.2

private theorem const_comp_jetsI (s : ℤˣ) {A : Loop} (hA : ∀ t z, A.1 t (I * z) = I * A.1 t z) :
    circleBundle.lineOperator (Ψ := circleEnd s) (.trivial circleMetric.cylinder ℂ)
      ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ)
        (.const ℝ (loopTerm A.1) : ℝ →ᵇ CircleTerm) ∘L jetsI circleMetric.cylinder =
      squareI circleMetric.cylinder ∘L circleBundle.lineOperator (Ψ := circleEnd s)
        (.trivial circleMetric.cylinder ℂ) ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ)
          (.const ℝ (loopTerm A.1) : ℝ →ᵇ CircleTerm) := by
  have h := (lineOperator_circleEnd s _).trans (cylinderLine_const_eq A.2.1)
  have h1 := periodicMap_comp_jetsI fun p => hA p.2
  exact ContinuousLinearMap.ext fun J => (DFunLike.congr_fun h _).trans
    ((DFunLike.congr_fun h1 J).trans (congrArg (squareI _) (DFunLike.congr_fun h J).symm))

/-- There are complex linear nondegenerate loops. -/
theorem exists_complexLoop : ∃ A : Loop, ∀ t z, A.1 t (I * z) = I * A.1 t z := by
  refine ⟨⟨fun _ => ((Real.pi : ℝ) : ℂ) • .id ℝ ℂ, ⟨contDiff_const, fun _ => rfl, fun t v w => ?_⟩,
    isNondegeneratePotential_const fun n hn => ?_⟩, fun t z => ?_⟩
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← Complex.real_smul,
      real_inner_smul_left, real_inner_smul_right]
  · have h : Real.pi * (2 * n - 1) = 0 := by linear_combination -hn
    have h1 : ((2 * n - 1 : ℤ) : ℝ) = 0 := by
      push_cast
      exact (mul_eq_zero.1 h).resolve_left Real.pi_ne_zero
    have h2 := Int.cast_eq_zero.1 h1
    omega
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

/-- **Operators on the cylinder** are glued from two others. -/
theorem isGlueing_loopOperators (a : ℝ) (A B C : Loop) :
    IsGlueing atTop (laterPieces (Ψ := circleEnd (-1)) ℂ
      (fun c => (circleMetric.isIdentification_translate c).trivial) a) (loopOperators A C)
        (loopOperators A B) (loopOperators B C) :=
  MetricBundle.isGlueing_lineOperators (Ψ := circleEnd (-1))
    (fun c => (circleMetric.isIdentification_translate c).trivial) (isInvertible_const (-1)) a A B C

/-- Operators with complex linear limits are almost complex linear. -/
theorem isAlmostComplex_of_mem_loopOperators {A B : Loop}
    (hA : ∀ t z, A.1 t (I * z) = I * A.1 t z) (hB : ∀ t z, B.1 t (I * z) = I * B.1 t z)
    {K : CylinderSobolev →L[ℝ] CylinderSquare} (hK : K ∈ loopOperators A B) :
    IsAlmostComplex (jetsI circleMetric.cylinder) (squareI circleMetric.cylinder) K :=
  MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := circleEnd (-1))
    (fun c => (circleMetric.isIdentification_translate c).trivial) (Y := fun _ => mulI)
    (Y' := fun _ => mulI) (MetricBundle.coeFn_jetValue_mapJets
      (isParallel_mulI circleMetric.cylinder)) (fun f => mulI.coeFn_compLpL f) jetsI_comp_jetsI
    squareI_comp_squareI (const_comp_jetsI (-1) hA) (const_comp_jetsI (-1) hB) hK

private theorem exists_degree : ∃ d : Loop → ZMod 2,
    (∀ A B, HasParity (loopOperators A B) (d A + d B)) ∧
      ∀ A : Loop, (∀ t z, A.1 t (I * z) = I * A.1 t z) → d A = 0 := by
  obtain ⟨c, hc⟩ := exists_complexLoop
  let _ : TopologicalSpace Loop := ⊥
  have _ : DiscreteTopology Loop := ⟨rfl⟩
  have h : Continuous fun A : Loop => loopTerm A.1 := continuous_of_discreteTopology
  have h1 := MetricBundle.exists_degree (Ψ := circleEnd (-1)) (F := circleBundle)
    (F' := .trivial circleMetric.cylinder ℂ) (γ := ![.id ℝ ℂ, mulI]) (L := .id ℝ ℂ)
    (L' := .id ℝ ℂ) (A := jetsI circleMetric.cylinder) (A' := squareI circleMetric.cylinder)
    (fun c => (circleMetric.isIdentification_translate c).trivial) (Y := fun _ => mulI)
    (Y' := fun _ => mulI) (MetricBundle.coeFn_jetValue_mapJets
      (isParallel_mulI circleMetric.cylinder)) (fun f => mulI.coeFn_compLpL f) jetsI_comp_jetsI
    squareI_comp_squareI h
    (isInvertible_const (-1)) (const_comp_jetsI (-1) hc)
  exact h1.imp fun d hd => ⟨hd.2.1, fun A hA => hd.2.2 A (const_comp_jetsI (-1) hA)⟩

/-- The trivial group acts on the operators over a cylinder. -/
private theorem isLineAction_one {ι 𝓛 E F : Type*} {l : Filter ι} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} :
    IsLineAction (Γ := (⊥ : Subgroup (Equiv.Perm 𝓛))) l Y 𝒟 1 1 where
  isCarried _ := .of_forall fun _ => .of_forall fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩
  mem g s t T hT := by
    rw [Subsingleton.elim g 1]
    exact hT

set_option maxHeartbeats 400000 in
private theorem exists_isNormalLine :
    ∃ σ : Loop → Loop → BorderFunction CylinderSobolev CylinderSquare,
      IsNormalLine (Γ := (⊥ : Subgroup (Equiv.Perm Loop))) atTop
        (fun a : Ioi (0 : ℝ) => laterPieces (Ψ := circleEnd (-1)) ℂ
          (fun c => (circleMetric.isIdentification_translate c).trivial) a) loopOperators 1 1
        {A | ∀ t z, A.1 t (I * z) = I * A.1 t z}
        (fun _ _ => complexSigns (jetsI circleMetric.cylinder) (squareI circleMetric.cylinder))
        σ := by
  refine MetricBundle.exists_isNormalLine (Ψ := circleEnd (-1)) (F := circleBundle)
    (F' := .trivial circleMetric.cylinder ℂ) (γ := ![.id ℝ ℂ, mulI]) (L := .id ℝ ℂ)
    (L' := .id ℝ ℂ) (A := jetsI circleMetric.cylinder) (A' := squareI circleMetric.cylinder)
    (fun c => (circleMetric.isIdentification_translate c).trivial) (Y := fun _ => mulI)
    (Y' := fun _ => mulI) (MetricBundle.coeFn_jetValue_mapJets
      (isParallel_mulI circleMetric.cylinder)) (fun f => mulI.coeFn_compLpL f) jetsI_comp_jetsI
    squareI_comp_squareI (β := fun A : Loop => loopTerm A.1) (isInvertible_const (-1))
    isLineAction_one exists_complexLoop (fun g A hA => ?_) (fun _ hA => const_comp_jetsI (-1) hA)
    (fun _ _ => rfl) (fun _ _ => rfl) fun A _ g _ => ⟨rfl, rfl, fun A => ?_⟩
  · rwa [Subsingleton.elim g 1]
  · rw [Subsingleton.elim g 1, one_smul]

/-- **Coherent signs** on the cylinder exist. -/
theorem exists_areLoopSigns : ∃ σ₀ d, AreLoopSigns σ₀ d := by
  classical
  obtain ⟨c, -⟩ := exists_complexLoop
  obtain ⟨d, hd, hd'⟩ := exists_degree
  obtain ⟨σ, hσ⟩ := exists_isNormalLine
  let r (A : ℝ → ℂ →L[ℝ] ℂ) : Loop :=
    if h : Ends.IsSymmetricLoop A ∧ IsNondegeneratePotential A then ⟨A, h⟩ else c
  have hr (A : Loop) : r A.1 = A := dif_pos A.2
  refine ⟨fun A B => σ (r A) (r B), fun A => d (r A), ?_, fun A B => ?_, fun A hA => ?_⟩
  · simpa only [hr] using hσ
  · simpa only [hr] using hd A B
  · simpa only [hr] using hd' A hA

end FarFloer.Taubes
