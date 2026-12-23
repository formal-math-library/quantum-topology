/-
The extended Hessian of the perturbed Chern-Simons-Dirac functional is a solvable operator.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Operator
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.SeibergWitten.Linearization

/-!
# Solvability of the extended Hessian

On a closed framed three-manifold the extended Hessian of the unperturbed functional is a symmetric
system of Dirac type, and the derivative of a tame perturbation is symmetric and bounded in all
Sobolev norms.  So the extended Hessian at a smooth pair is a solvable operator on the smooth
sections, for every tame perturbation.

## Main definition

* `FurtherProofs.MonopoleKnot.perturbationOperator`: the derivative of the perturbation.

## Main results

* `FurtherProofs.MonopoleKnot.coe_sliceOperator_zero`: the unperturbed operator.
* `FurtherProofs.MonopoleKnot.solvableOperator_sliceOperator`: solvability.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed
open SeibergWitten (imQ direction linearizationSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y}

section Dirac

variable (u x) in
/-- The term of order zero of the extended Hessian of the unperturbed functional. -/
def sliceTerm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (y : Y) :
    SpinorPair →L[ℝ] SpinorPair :=
  tripleValue ∘L LinearMap.toContinuousLinearMap (SeibergWitten.linearizationAt he u y
    ((2 : ℝ) • x.2 y) (x.1 y) ∘ₗ LinearMap.inl ℝ _ _) ∘L valueTriple

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
/-- The term of order zero is smooth. -/
theorem contMDiff_sliceTerm (hx : IsSmoothField x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (sliceTerm u x he) := by
  refine contMDiff_clm_of_apply fun v => ?_
  have h1 := SeibergWitten.contMDiff_linearizationSymbol_zero he ⟨hu, hu0⟩ (valueTriple v, 0)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun y => ((2 : ℝ) • x.2 y, x.1 y) :=
    (((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2).prodMk_space hx.1
  have h3 := ((SeibergWitten.contMDiff_linearizationCross_direction he ⟨hu, hu0⟩).clm_apply
    h2).clm_apply (contMDiff_const (c := valueTriple v))
  exact (tripleValue.contMDiff.comp (h1.add h3)).congr fun y => congrArg tripleValue
    (SeibergWitten.linearizationSymbol_eq_add_cross he u y _ _ _)

/-- **The unperturbed extended Hessian is a system of Dirac type.** -/
theorem coe_sliceOperator_zero (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hx : IsSmoothField x) (v : FrameFields he SpinorPair) :
    ⇑(sliceOperator hn isSmoothMap_zero hx v) =
      systemApply sliceSymbol (sliceTerm u x he) e ⇑v := by
  funext y
  have h1 : ∀ t d, linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y) (t, d) =
      linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y) (0, d) +
        linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y) (t, 0) := fun t d => by
    rw [← SeibergWitten.linearizationSymbol_add]
    simp
  rw [coe_sliceOperator, extendedSection_pairHessian hn hx v.contMDiff, h1, map_add,
    tripleValue_linearizationSymbol]
  rfl

end Dirac

/-- The derivative of a smooth map at the pair `x` as an operator on the smooth sections. -/
def perturbationOperator (hq : IsSmoothMap q) (hx : IsSmoothField x) :
    Module.End ℝ (FrameFields he SpinorPair) where
  toFun v := .mk he (extendedSection (0, fieldDerivative q ![(extendedSection.symm v).2] x))
    (contMDiff_extendedSection ⟨contMDiff_const,
      isSmoothField_fieldDerivative hq hx (isSmoothExtended_symm v.contMDiff).2⟩)
  map_add' v w := FrameFields.ext' (by
    rw [FrameFields.coe_mk, FrameFields.coe_add, FrameFields.coe_add, map_add, Prod.snd_add,
      hq.fieldDerivative_add hx (isSmoothExtended_symm v.contMDiff).2
        (isSmoothExtended_symm w.contMDiff).2, FrameFields.coe_mk, FrameFields.coe_mk, ← map_add]
    exact congrArg extendedSection (Prod.ext (add_zero _).symm rfl))
  map_smul' c v := FrameFields.ext' (by
    rw [FrameFields.coe_mk, FrameFields.coe_smul, map_smul, Prod.smul_snd,
      hq.fieldDerivative_smul hx (isSmoothExtended_symm v.contMDiff).2, RingHom.id_apply,
      FrameFields.coe_smul, FrameFields.coe_mk, ← map_smul]
    exact congrArg extendedSection (Prod.ext (smul_zero _).symm rfl))

/-- The extended Hessian is that of the unperturbed functional plus the derivative of the
perturbation. -/
theorem sliceOperator_eq_add (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsSmoothMap q) (hx : IsSmoothField x) : sliceOperator hn hq hx =
      sliceOperator hn isSmoothMap_zero hx + perturbationOperator hq hx := by
  refine LinearMap.ext fun v => FrameFields.ext' ?_
  have hv := (isSmoothExtended_symm v.contMDiff).2
  rw [LinearMap.add_apply, FrameFields.coe_add, coe_sliceOperator, coe_sliceOperator,
    show ⇑(perturbationOperator (he := he) hq hx v) =
      extendedSection (0, fieldDerivative q ![(extendedSection.symm v).2] x) from rfl, ← map_add]
  refine congrArg _ (Prod.ext (add_zero _).symm ?_)
  show fieldDerivative (gradient he u q) ![(extendedSection.symm v).2] x + orbitDirection he u x _ =
    fieldDerivative (gradient he u fun _ => 0) ![(extendedSection.symm v).2] x +
      orbitDirection he u x _ + fieldDerivative q ![(extendedSection.symm v).2] x
  rw [fieldDerivative_gradient_eq_add hn hq hx hv]
  abel

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]


variable (he) in
include he in
/-- The jet norms of a variation as a section. -/
theorem exists_jetNorm_extendedSection_le (j : ℕ) :
    ∃ C : ℝ, ∀ h : MonopoleFloer.Field Y, IsSmoothField h →
      jetNorm e j (extendedSection (0, h)) ≤ C * fieldNorm e j h := by
  set A : ℍ[ℝ] →L[ℝ] SpinorPair :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
      ContinuousLinearMap.inr ℝ ℍ[ℝ] ℍ[ℝ] with hA
  set B : Fin 3 → ℝ →L[ℝ] SpinorPair := fun i => ContinuousLinearMap.toSpanSingleton ℝ
    (WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (Pi.single i 1), (0 : ℍ[ℝ]))) with hB
  obtain ⟨C₀, hC₀, h0⟩ := exists_jetNorm_clm_le he j (Z := fun _ => A) contMDiff_const
  have h1 := fun i => exists_jetNorm_clm_le he j (Z := fun _ : Y => B i) contMDiff_const
  choose C hC h1 using h1
  refine ⟨(C₀ + ∑ i, C i) * 2 ^ j, fun h hh => ?_⟩
  obtain ⟨h2, h3⟩ := jetNorm_component_le he hh j
  have e1 : extendedSection (0, h) = (fun y => A (h.2 y)) + ∑ i, fun y => B i (h.1 y i) := by
    funext y
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · simp [extendedSection_apply, hA, hB, Fin.sum_univ_three]
      ext <;> simp [SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
        SeibergWitten.imQ_imK, mul_comm]
    · simp [extendedSection_apply, hA, hB, Fin.sum_univ_three]
  have s1 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => A (h.2 y) := A.contMDiff.comp hh.2
  have s2 : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => B i (h.1 y i) := fun i =>
    (B i).contMDiff.comp (contMDiff_pi_space.1 hh.1 i)
  have s3 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (∑ i, fun y => B i (h.1 y i)) := by
    simpa [Finset.sum_fn] using contMDiff_finsetSum (t := Finset.univ) fun i _ => s2 i
  rw [e1]
  refine (jetNorm_add_le he j s1 s3).trans ((add_le_add ((h0 _ hh.2).trans
    (mul_le_mul_of_nonneg_left h2 hC₀)) ((jetNorm_sum_le he j _ s2).trans (Finset.sum_le_sum
      fun i _ => (h1 i _ (contMDiff_pi_space.1 hh.1 i)).trans
        (mul_le_mul_of_nonneg_left (h3 i) (hC i))))).trans_eq ?_)
  rw [← Finset.sum_mul]
  ring

variable (he) in
include he in
/-- The norms of the variation of a section. -/
theorem exists_fieldNorm_symm_le (j : ℕ) :
    ∃ C : ℝ, ∀ v : Y → SpinorPair, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v →
      fieldNorm e j (extendedSection.symm v).2 ≤ C * jetNorm e j v := by
  set B : Fin 3 → SpinorPair →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i ∘L
    ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ) ∘L
      valueTriple with hB
  obtain ⟨C₀, hC₀, h0⟩ := exists_jetNorm_clm_le he j (Z := fun _ : Y => WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ])
    contMDiff_const
  have h1 := fun i => exists_jetNorm_clm_le he j (Z := fun _ : Y => B i) contMDiff_const
  choose C hC h1 using h1
  refine ⟨(j + 1) * (C₀ + ∑ i, C i), fun v hv => ?_⟩
  refine (fieldNorm_le_jetNorm he (isSmoothExtended_symm hv).2 j).trans ?_
  rw [mul_assoc, add_mul C₀, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h0 v hv) (Finset.sum_le_sum fun i _ => h1 i v hv))
    (by positivity)

variable (hq : IsSmoothMap q) (hx : IsSmoothField x)

/-- The derivative of a gradient is a symmetric operator. -/
theorem isSymmetric_perturbationOperator {L : MonopoleFloer.Field Y → ℝ}
    (hL : IsGradientOf e L q) : (perturbationOperator (he := he) hq hx).IsSymmetric := fun v w => by
  have hv := (isSmoothExtended_symm v.contMDiff).2
  have hw := (isSmoothExtended_symm w.contMDiff).2
  have h1 : ∀ a b : FrameFields he SpinorPair, ⟪perturbationOperator hq hx a, b⟫ =
      fieldInner e (fieldDerivative q ![(extendedSection.symm a).2] x)
        (extendedSection.symm b).2 := fun a b => by
    rw [FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 := inner_extendedSection (0, fieldDerivative q ![(extendedSection.symm a).2] x)
      (extendedSection.symm b) y
    rw [LinearEquiv.apply_symm_apply] at h2
    refine h2.trans ?_
    simp
  exact (h1 v w).trans ((hL.fieldInner_fieldDerivative he hq hx hv hw).trans
    ((h1 w v).symm.trans (real_inner_comm _ _)))

variable [T2Space Y] (ht : IsTame he u q)

include ht

/-- **The derivative of a tame perturbation** is bounded in all jet norms. -/
theorem exists_jetNorm_perturbationOperator_le (j : ℕ) :
    ∃ C : ℝ, ∀ v : FrameFields he SpinorPair,
      jetNorm e j ⇑(perturbationOperator hq hx v) ≤ C * jetNorm e j ⇑v := by
  obtain ⟨A, hA⟩ := exists_jetNorm_extendedSection_le he j
  obtain ⟨B, hB⟩ := exists_fieldNorm_fieldDerivative_le ht hx j
  obtain ⟨C, hC⟩ := exists_fieldNorm_symm_le he j
  refine ⟨|A| * (|B| * C), fun v => ?_⟩
  have hv := (isSmoothExtended_symm v.contMDiff).2
  have h0 : ∀ h, 0 ≤ fieldNorm e j h := fun h => Real.sqrt_nonneg _
  refine (hA _ (isSmoothField_fieldDerivative hq hx hv)).trans ?_
  rw [mul_assoc, mul_assoc]
  refine (mul_le_mul_of_nonneg_right (le_abs_self A) (h0 _)).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg A))
  exact (hB _ hv).trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (h0 _)).trans
    (mul_le_mul_of_nonneg_left (hC _ v.contMDiff) (abs_nonneg B)))

/-- **The extended Hessian is solvable**, for every tame perturbation. -/
theorem solvableOperator_sliceOperator
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    SpectralFlow.SolvableOperator (sliceOperator hn hq hx) := by
  obtain ⟨L, -, hL⟩ := ht.exists_gradient
  have hσ := isCliffordSystem_sliceSymbol
  rw [sliceOperator_eq_add]
  refine solvableOperator_add_of_jetBounded hσ.skew hσ.clifford (contMDiff_sliceTerm hu hu0 hx)
    (coe_sliceOperator_zero hn hx) (isSymmetric_sliceOperator hn isSmoothMap_zero hx
      (isGradientOf_chernSimonsDirac he u hu hu0))
    (isSymmetric_perturbationOperator hq hx hL) ?_ (k := 0)
    fun j _ => exists_jetNorm_perturbationOperator_le hq hx ht j
  obtain ⟨C, hC⟩ := exists_jetNorm_perturbationOperator_le hq hx ht 0
  exact ⟨C, fun v => by
    rw [FrameFields.norm_eq, FrameFields.norm_eq]
    exact hC v⟩

end FurtherProofs.MonopoleKnot
