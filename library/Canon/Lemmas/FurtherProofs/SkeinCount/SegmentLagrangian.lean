/-
Lagrangian immersions for the forms between that of the cotangent bundle and that of the conifold.
-/
import Canon.Lemmas.Geometry.Conifold.LagrangianSubspace
import Canon.Lemmas.Geometry.Conifold.StandardForm

/-!
# Lagrangian immersions along a segment of forms

The conifold transition pulls a Kähler form of the resolved conifold back to `ω₀ + β`, where `ω₀` is
the canonical form of `T^*S³`.  For `0 ≤ u ≤ 1` an immersion of `ℝ × ℂ` on which `ω₀ + u β` vanishes
is Lagrangian, as this form is the pullback of a Kähler form or `ω₀` itself.

* `SkeinCount.isLagrangianImmersion_segment`
-/

open scoped ContDiff

noncomputable section

namespace SkeinCount

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
  ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- A positive multiple of a Kähler form of the resolved conifold plus a multiple of the form of the
cone. -/
theorem isKahlerForm_coneForm_add (hη : IsKahlerForm η) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsKahlerForm fun x => a • coneForm + b • η x := by
  refine ⟨contDiff_const.add (hη.1.const_smul b), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hη.2 x hx
  refine ⟨fun u hu v hv w hw => ?_, fun u hu v hv => ?_, fun v hv hv0 => ?_⟩
  · have h : extDeriv (fun x => a • coneForm + b • η x) x = b • extDeriv η x := by
      rw [extDeriv, fderiv_const_add]
      exact extDeriv_smul b η
    rw [h, ContinuousAlternatingMap.smul_apply, h1 u hu v hv w hw, smul_zero]
  · have hc : coneForm ![complexStructure x u, complexStructure x v] = coneForm ![u, v] := by
      simp [coneForm_apply, complexStructure, Fin.sum_univ_two]
      ring
    simp [hc, h2 u hu v hv]
  · have hc : 0 ≤ coneForm ![v, complexStructure x v] := by
      have h : coneForm ![v, complexStructure x v] =
          (1 / 2) * ∑ i, ∑ j, Complex.normSq (v.2 i j) := by
        simp [coneForm_apply, complexStructure, Fin.sum_univ_two, Complex.normSq_apply]
      rw [h]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Complex.normSq_nonneg _)
    simpa using add_pos_of_nonneg_of_pos (mul_nonneg ha hc) (mul_pos hb (h3 v hv hv0))

/-- **Isotropic immersions are Lagrangian** for the forms `ω₀ + u β`, `0 ≤ u ≤ 1`. -/
theorem isLagrangianImmersion_segment (hη : IsKahlerForm η) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hc : ContDiff ℝ ∞ i)
    (hm : ∀ x, i x ∈ cotangentSphere ∧ (i x).2 ≠ 0) (hinj : ∀ x, Function.Injective (fderiv ℝ i x))
    (hiso : ∀ x a b, (canonicalForm + u • conifoldDiscrepancy η) (i x)
      ![fderiv ℝ i x a, fderiv ℝ i x b] = 0) :
    IsLagrangianImmersion cotangentSphereTangent (canonicalForm + u • conifoldDiscrepancy η) i := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp only [zero_smul, add_zero] at hiso ⊢
    exact isLagrangianImmersion_cotangentSphere hc (fun x => (hm x).1) hinj hiso
  have hT : ∀ x a, fderiv ℝ i x a ∈ cotangentSphereTangent (i x) := fun x =>
    fderiv_mem_cotangentSphereTangent (hc.differentiable (by simp) x)
      (Filter.Eventually.of_forall fun y => (hm y).1)
  -- on tangent vectors the form is a pullback
  have hval : ∀ x, ∀ a ∈ cotangentSphereTangent (i x), ∀ b ∈ cotangentSphereTangent (i x),
      (canonicalForm + u • conifoldDiscrepancy η) (i x) ![a, b] =
        ((1 - u) • coneForm + u • η (conifoldMap (i x)))
          ![fderiv ℝ conifoldMap (i x) a, fderiv ℝ conifoldMap (i x) b] := fun x a ha b hb => by
    have h1 := conifoldDiscrepancy_tangent η (hm x).1 (hm x).2 ha hb
    have h2 := coneForm_conifoldMap (i x) a b (hm x).1 (hm x).2 ha hb
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, h1, h2]
    ring
  have hd : ∀ x, DifferentiableAt ℝ conifoldMap (i x) := fun x =>
    (contDiffAt_conifoldMap (hm x).1 (hm x).2).differentiableAt (by simp)
  have hcomp : ∀ x, fderiv ℝ (fun x => conifoldMap (i x)) x =
      (fderiv ℝ conifoldMap (i x)).comp (fderiv ℝ i x) := fun x =>
    fderiv_comp x (hd x) (hc.differentiable (by simp) x)
  have hL := isLagrangianImmersion_resolvedConifold
    (isKahlerForm_coneForm_add hη (sub_nonneg.2 hu.2) hu0) (i := fun x => conifoldMap (i x))
    (contDiff_iff_contDiffAt.2 fun x =>
      (contDiffAt_conifoldMap (hm x).1 (hm x).2).comp x hc.contDiffAt)
    (fun x => (conifoldMap_mem (hm x).1 (hm x).2).1) (fun x => by
      rw [hcomp]
      exact fun a b hab => hinj x (injOn_fderiv_conifoldMap (hm x).1 (hm x).2 (hT x a) (hT x b)
        hab))
    fun x a b => by
      rw [hcomp, ← hiso x a b, hval x _ (hT x a) _ (hT x b)]
      rfl
  refine ⟨hc, fun x => ⟨hinj x, fun w => ⟨fun ⟨hw, h⟩ => ?_, ?_⟩⟩⟩
  · have hw' := ((hL.2 x).2 (fderiv ℝ conifoldMap (i x) w)).1
      ⟨fderiv_conifoldMap_mem (hm x).1 (hm x).2 hw, fun a => by
        rw [hcomp, ← h a, hval x _ (hT x a) _ hw]
        rfl⟩
    obtain ⟨a, ha⟩ := hw'
    rw [hcomp] at ha
    exact ⟨a, injOn_fderiv_conifoldMap (hm x).1 (hm x).2 (hT x a) hw ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨hT x b, fun a => hiso x a b⟩

end SkeinCount
