/-
The group of smooth functions without zeros on an open set.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Sets.Opens

/-!
# Smooth functions without zeros

The smooth complex functions without zeros on an open set of a real vector space form a topological
group for the uniform convergence of the functions and their derivatives on compact sets.

## Main definitions

* `FurtherTheory.Faithful.smoothUnitGroup`: the group.
* `FurtherTheory.Faithful.smoothUnitGroup.eval`: the functions.

## Main results

* `FurtherTheory.Faithful.smoothUnitGroup.continuous_mk`: continuous families of smooth functions.
* `FurtherTheory.Faithful.smoothUnitGroup.continuousOn_eval`,
  `FurtherTheory.Faithful.smoothUnitGroup.continuousOn_fderiv_eval`: their values and derivatives.
-/

open Set TopologicalSpace
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The smooth functions without zeros on `U`, with their logarithmic derivatives. -/
def smoothUnitGroup (U : Opens T) : Subgroup (C(U, ℂˣ) × Multiplicative C(U, T →L[ℝ] ℂ)) where
  carrier := {x | ∃ F : T → ℂ, ContDiffOn ℝ ∞ F U ∧ ∀ z : U, (x.1 z : ℂ) = F z ∧
    x.2.toAdd z = (F z)⁻¹ • fderiv ℝ F z}
  one_mem' := ⟨1, contDiffOn_const, fun z => ⟨rfl, by
    change (0 : T →L[ℝ] ℂ) = _
    simp⟩⟩
  mul_mem' := by
    rintro x y ⟨F, hF, hx⟩ ⟨G, hG, hy⟩
    refine ⟨F * G, hF.mul hG, fun z => ⟨?_, ?_⟩⟩
    · change (x.1 z * y.1 z : ℂ) = _
      rw [(hx z).1, (hy z).1, Pi.mul_apply]
    · change x.2.toAdd z + y.2.toAdd z = _
      have h1 := (hF.contDiffAt (U.isOpen.mem_nhds z.2)).differentiableAt (by simp)
      have h2 := (hG.contDiffAt (U.isOpen.mem_nhds z.2)).differentiableAt (by simp)
      have h3 : F z ≠ 0 := (hx z).1 ▸ Units.ne_zero _
      have h4 : G z ≠ 0 := (hy z).1 ▸ Units.ne_zero _
      rw [(hx z).2, (hy z).2, fderiv_mul h1 h2, Pi.mul_apply]
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      field_simp
      exact add_comm _ _
  inv_mem' := by
    rintro x ⟨F, hF, hx⟩
    have h3 : ∀ z ∈ U, F z ≠ 0 := fun z hz => (hx ⟨z, hz⟩).1 ▸ Units.ne_zero _
    refine ⟨fun z => (F z)⁻¹, hF.inv h3, fun z => ⟨?_, ?_⟩⟩
    · change ((x.1 z)⁻¹ : ℂˣ).1 = (F z)⁻¹
      rw [Units.val_inv_eq_inv_val, (hx z).1]
    · change -x.2.toAdd z = _
      have h1 := (hF.contDiffAt (U.isOpen.mem_nhds z.2)).differentiableAt (by simp)
      have h2 : fderiv ℝ (fun z => (F z)⁻¹) z = _ :=
        ((hasFDerivAt_inv' (𝕜 := ℝ) (h3 z z.2)).comp (z : T) h1.hasFDerivAt).fderiv
      rw [(hx z).2, h2]
      ext v
      have := h3 z z.2
      simp only [neg_apply, smul_apply, smul_eq_mul, inv_inv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mulLeftRight_apply]
      field_simp

namespace smoothUnitGroup

variable {U : Opens T}

instance : T2Space (smoothUnitGroup U) :=
  have : T2Space (Multiplicative C(U, T →L[ℝ] ℂ)) := inferInstanceAs (T2Space C(U, T →L[ℝ] ℂ))
  inferInstanceAs (T2Space (Subtype _))

/-- The smooth function of an element of the group. -/
def eval (a : smoothUnitGroup U) (z : T) : ℂ :=
  open Classical in if h : z ∈ U then (a.1.1 ⟨z, h⟩ : ℂ) else 1

theorem eval_of_mem (a : smoothUnitGroup U) (z : U) : eval a z = a.1.1 z := dif_pos z.2

theorem eval_ne_zero (a : smoothUnitGroup U) (z : T) : eval a z ≠ 0 := by
  rw [eval]
  split_ifs
  exacts [Units.ne_zero _, one_ne_zero]

theorem eval_div (a b : smoothUnitGroup U) (z : T) : eval (a / b) z = eval a z / eval b z := by
  by_cases h : z ∈ U
  · rw [eval_of_mem _ ⟨z, h⟩, eval_of_mem _ ⟨z, h⟩, eval_of_mem _ ⟨z, h⟩,
      ← Units.val_div_eq_div_val]
    rfl
  · simp [eval, h]

theorem contDiffOn_eval (a : smoothUnitGroup U) : ContDiffOn ℝ ∞ (eval a) U := by
  obtain ⟨F, hF, ha⟩ := a.2
  exact hF.congr fun z hz => (eval_of_mem a ⟨z, hz⟩).trans (ha _).1

theorem fderiv_eval (a : smoothUnitGroup U) (z : U) :
    fderiv ℝ (eval a) z = eval a z • a.1.2.toAdd z := by
  obtain ⟨F, hF, ha⟩ := a.2
  have h1 : eval a =ᶠ[nhds (z : T)] F := by
    filter_upwards [U.isOpen.mem_nhds z.2] with y hy
    exact (eval_of_mem a ⟨y, hy⟩).trans (ha _).1
  have h2 : F z ≠ 0 := (ha z).1 ▸ Units.ne_zero _
  rw [h1.fderiv_eq, (ha z).2, h1.self_of_nhds, smul_smul, mul_inv_cancel₀ h2, one_smul]

theorem ext {a b : smoothUnitGroup U} (h : ∀ z ∈ U, eval a z = eval b z) : a = b := by
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun z => Units.ext ?_)
    (Multiplicative.toAdd.injective (ContinuousMap.ext fun z => ?_)))
  · rw [← eval_of_mem, h z z.2, eval_of_mem]
  · have h1 : eval a =ᶠ[nhds (z : T)] eval b := Filter.eventually_of_mem (U.isOpen.mem_nhds z.2) h
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_eval, fderiv_eval, h z z.2] at h2
    exact smul_right_injective (T →L[ℝ] ℂ) (eval_ne_zero b (z : T)) h2

/-- A smooth function without zeros as an element of the group. -/
def mk (F : T → ℂ) (hF : ContDiffOn ℝ ∞ F U) (h0 : ∀ z ∈ U, F z ≠ 0) : smoothUnitGroup U :=
  have hc : Continuous fun z : U => F z := continuousOn_iff_continuous_domRestrict.1 hF.continuousOn
  ⟨⟨⟨fun z => Units.mk0 (F z) (h0 z z.2), Units.continuous_iff.2 ⟨hc, hc.inv₀ fun z => h0 z z.2⟩⟩,
    Multiplicative.ofAdd ⟨fun z => (F z)⁻¹ • fderiv ℝ F z, (hc.inv₀ fun z => h0 z z.2).smul
      (continuousOn_iff_continuous_domRestrict.1
        (hF.continuousOn_fderiv_of_isOpen U.isOpen (by simp)))⟩⟩, F, hF, fun z => ⟨rfl, rfl⟩⟩

theorem eval_mk {F : T → ℂ} (hF : ContDiffOn ℝ ∞ F U) (h0 : ∀ z ∈ U, F z ≠ 0) {z : T} (hz : z ∈ U) :
    eval (mk F hF h0) z = F z := eval_of_mem _ ⟨z, hz⟩

variable {X : Type*} [TopologicalSpace X]

/-- A family of smooth functions is continuous when their values and derivatives are. -/
theorem continuous_mk {F : X → T → ℂ} (hF : ∀ x, ContDiffOn ℝ ∞ (F x) U)
    (h0 : ∀ x, ∀ z ∈ U, F x z ≠ 0) (hc : Continuous fun y : X × U => F y.1 y.2)
    (hd : Continuous fun y : X × U => fderiv ℝ (F y.1) y.2) :
    Continuous fun x => mk (F x) (hF x) (h0 x) := by
  have hinv : Continuous fun y : X × U => (F y.1 y.2)⁻¹ := hc.inv₀ fun y => h0 y.1 y.2 y.2.2
  refine (Continuous.prodMk ?_ ?_).subtype_mk _
  · exact ContinuousMap.continuous_of_continuous_uncurry _ (Units.continuous_iff.2 ⟨hc, hinv⟩)
  · exact continuous_ofAdd.comp
      (ContinuousMap.continuous_of_continuous_uncurry _ (hinv.smul hd))

variable [FiniteDimensional ℝ T] {G : X → smoothUnitGroup U} {V : Set X}

/-- The values of a continuous family of smooth functions are continuous. -/
theorem continuousOn_eval (hG : ContinuousOn G V) :
    ContinuousOn (fun y : T × X => eval (G y.2) y.1) ((U : Set T) ×ˢ V) := by
  have := FiniteDimensional.proper ℝ T
  have := U.isOpen.locallyCompactSpace
  have h1 : Continuous fun y : (U : Set T) ×ˢ V => G y.1.2 :=
    hG.comp_continuous (continuous_snd.comp continuous_subtype_val) fun y => y.2.2
  have h2 : Continuous fun y : (U : Set T) ×ˢ V => (⟨y.1.1, y.2.1⟩ : U) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  refine continuousOn_iff_continuous_domRestrict.2 ((Units.continuous_val.comp
    ((continuous_fst.comp (continuous_subtype_val.comp h1)).eval h2)).congr fun y => ?_)
  exact (eval_of_mem _ ⟨y.1.1, y.2.1⟩).symm

/-- The derivatives of a continuous family of smooth functions are continuous. -/
theorem continuousOn_fderiv_eval (hG : ContinuousOn G V) :
    ContinuousOn (fun y : T × X => fderiv ℝ (eval (G y.2)) y.1) ((U : Set T) ×ˢ V) := by
  have := FiniteDimensional.proper ℝ T
  have := U.isOpen.locallyCompactSpace
  have h1 : Continuous fun y : (U : Set T) ×ˢ V => G y.1.2 :=
    hG.comp_continuous (continuous_snd.comp continuous_subtype_val) fun y => y.2.2
  have h2 : Continuous fun y : (U : Set T) ×ˢ V => (⟨y.1.1, y.2.1⟩ : U) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  refine continuousOn_iff_continuous_domRestrict.2
    (((continuousOn_iff_continuous_domRestrict.1 (continuousOn_eval hG)).smul
      ((continuous_toAdd.comp (continuous_snd.comp
        (continuous_subtype_val.comp h1))).eval h2)).congr fun y => ?_)
  exact (fderiv_eval _ ⟨y.1.1, y.2.1⟩).symm

end smoothUnitGroup

end FurtherTheory.Faithful

end
