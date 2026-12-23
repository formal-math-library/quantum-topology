/-
The kernel of a two-form on a three-manifold, as a smooth field.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.ContactPair
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Frame
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Common directions

On a closed three-manifold let `η` be a two-form whose products with two one-forms are positive.
Then the kernel of `η` is a line at each point, both one-forms have the same sign there, and there
is a smooth field in the kernel on which they are positive.  In a frame the field is given by the
values of `η`, and such fields are added up with a partition of unity.

## Main definition

* `FurtherProofs.TautFoliation.kernelVector f η`: the vector dual to a two-form on space.

## Main results

* `FurtherProofs.TautFoliation.exists_field_of_isPositiveAt`: the field.
* `FurtherProofs.TautFoliation.IsContactPair.exists_field`: the field of a contact pair.
-/

open Set Module Bundle
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt frame exists_positive_basis
  eventually_exists_positive_frame)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

section Linear

variable (f : Fin 3 → Space3) (η : Space3 [⋀^Fin 2]→L[ℝ] ℝ)

/-- A one-form as a linear function. -/
def oneSlot (a : Space3 [⋀^Fin 1]→L[ℝ] ℝ) : Space3 →ₗ[ℝ] ℝ := a.toMultilinearMap.toLinearMap 0 0

theorem oneSlot_apply (a : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (u : Space3) : oneSlot a u = a ![u] := by
  refine congrArg a (funext fun i => ?_)
  fin_cases i
  rfl

/-- The value of a two-form as a linear function of the second vector. -/
def secondSlot (u : Space3) : Space3 →ₗ[ℝ] ℝ := η.toMultilinearMap.toLinearMap ![u, 0] 1

theorem secondSlot_apply (u w : Space3) : secondSlot η u w = η ![u, w] := by
  refine congrArg η (funext fun i => ?_)
  fin_cases i <;> rfl

theorem twoForm_swap (u w : Space3) : η ![u, w] = -η ![w, u] := by
  have h := η.toAlternatingMap.map_swap ![w, u] (i := 0) (j := 1) (by decide)
  have h' : ![w, u] ∘ Equiv.swap (0 : Fin 2) 1 = ![u, w] := by
    ext i : 1
    fin_cases i <;> rfl
  rwa [h'] at h

/-- The vector in the kernel of a two-form on space which is dual to it for a given frame. -/
def kernelVector : (Space3 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Space3 :=
  (ContinuousAlternatingMap.apply ℝ Space3 ℝ ![f 1, f 2]).smulRight (f 0) +
  (ContinuousAlternatingMap.apply ℝ Space3 ℝ ![f 2, f 0]).smulRight (f 1) +
  (ContinuousAlternatingMap.apply ℝ Space3 ℝ ![f 0, f 1]).smulRight (f 2)

theorem kernelVector_apply : kernelVector f η =
    η ![f 1, f 2] • f 0 + η ![f 2, f 0] • f 1 + η ![f 0, f 1] • f 2 := rfl

variable {f}

/-- The kernel vector is in the kernel. -/
theorem apply_kernelVector (hf : Submodule.span ℝ (range f) = ⊤) (w : Space3) :
    η ![kernelVector f η, w] = 0 := by
  have h₀ (u) : η ![u, u] = 0 := by linarith [twoForm_swap η u u]
  have h (i : Fin 3) : secondSlot η (kernelVector f η) (f i) = 0 := by
    rw [secondSlot_apply, twoForm_swap, ← secondSlot_apply, kernelVector_apply, map_add, map_add,
      map_smul, map_smul, map_smul, secondSlot_apply, secondSlot_apply, secondSlot_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h₀, smul_eq_mul]
    · rw [twoForm_swap η (f 0) (f 2)]
      ring
    · rw [twoForm_swap η (f 1) (f 0)]
      ring
    · rw [twoForm_swap η (f 2) (f 1)]
      ring
  rw [← secondSlot_apply]
  exact LinearMap.congr_fun (LinearMap.ext_on (g := 0) hf (by
    rintro _ ⟨i, rfl⟩
    exact h i)) w

theorem convex_setOf_common (a a' : Space3 [⋀^Fin 1]→L[ℝ] ℝ) :
    Convex ℝ {v : Space3 | (∀ w, η ![v, w] = 0) ∧ 0 < a ![v] ∧ 0 < a' ![v]} := by
  have h : {v : Space3 | (∀ w, η ![v, w] = 0) ∧ 0 < a ![v] ∧ 0 < a' ![v]} =
      (⋂ w, secondSlot η w ⁻¹' {0}) ∩ (oneSlot a ⁻¹' Ioi 0 ∩ oneSlot a' ⁻¹' Ioi 0) := by
    ext v
    simp [secondSlot_apply, oneSlot_apply, twoForm_swap η v]
  rw [h]
  exact (convex_iInter fun w => (convex_singleton 0).linear_preimage _).inter
    (((convex_Ioi 0).linear_preimage _).inter ((convex_Ioi 0).linear_preimage _))

/-- The value of a one-form on the kernel vector. -/
theorem wedgeOneAt_eq (a : Space3 [⋀^Fin 1]→L[ℝ] ℝ) :
    Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a η f = a ![kernelVector f η] := by
  have h₀ : Fin.removeNth 0 f = ![f 1, f 2] := by
    ext i : 1
    fin_cases i <;> rfl
  have h₁ : Fin.removeNth 1 f = ![f 0, f 2] := by
    ext i : 1
    fin_cases i <;> rfl
  have h₂ : Fin.removeNth 2 f = ![f 0, f 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [Manifold.wedgeOneAt_apply, Fin.sum_univ_three, h₀, h₁, h₂, twoForm_swap η (f 0) (f 2),
    kernelVector_apply]
  simp only [← oneSlot_apply, map_add, map_smul, smul_eq_mul]
  simp
  ring

variable {η}

/-- Two vectors in the kernel of a two-form are proportional if it is not zero. -/
theorem eq_smul_of_wedgeOneAt_ne_zero {a : Space3 [⋀^Fin 1]→L[ℝ] ℝ}
    (h : Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a η ≠ 0) {u v : Space3}
    (hu : ∀ w, η ![u, w] = 0) (hv : ∀ w, η ![v, w] = 0) (ha : a ![v] ≠ 0) :
    u = (a ![u] / a ![v]) • v := by
  by_contra huv
  let z := u - (a ![u] / a ![v]) • v
  have hz (w) : η ![z, w] = 0 := by
    rw [twoForm_swap, ← secondSlot_apply, map_sub, map_smul, secondSlot_apply, secondSlot_apply,
      twoForm_swap, twoForm_swap η w, hu, hv]
    simp
  have hz' : a ![z] = 0 := by
    rw [← oneSlot_apply, map_sub, map_smul, oneSlot_apply, oneSlot_apply, smul_eq_mul,
      div_mul_cancel₀ _ ha, sub_self]
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (M := Space3)
    (by simp) (sub_ne_zero.2 huv)
  obtain ⟨x, hx⟩ := exists_pos_apply h hw
  have h₁ := ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two
    (ContinuousLinearMap.mul ℝ ℝ) a η z x w
  rw [hz, hz, hz'] at h₁
  exact hx.ne' (h₁.trans (by simp))

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]

/-- A smooth field in a chart is a smooth field on the manifold. -/
theorem contMDiffOn_tangentCoordChange {x₀ : M} {v : Space3 → Space3}
    (hv : ContDiffOn ℝ ∞ v (extChartAt (𝓡 3) x₀).target) :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, tangentCoordChange (𝓡 3) x₀ y y
      (v (extChartAt (𝓡 3) x₀ y))⟩ : TangentBundle (𝓡 3) M)) (extChartAt (𝓡 3) x₀).source := by
  have h₀ : (extChartAt (𝓡 3) x₀).source =
      (trivializationAt Space3 (TangentSpace (𝓡 3)) x₀).baseSet := by
    simp
  refine ((trivializationAt Space3 (TangentSpace (𝓡 3)) x₀).contMDiffOn_section_iff
    (isOpen_extChartAt_source x₀) h₀.subset).2 ?_
  have h₁ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀) (extChartAt (𝓡 3) x₀).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  refine (hv.contMDiffOn.comp h₁ fun _ => (extChartAt (𝓡 3) x₀).map_source).congr fun y hy => ?_
  change tangentCoordChange (𝓡 3) y x₀ y (tangentCoordChange (𝓡 3) x₀ y y _) = _
  rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩, tangentCoordChange_self hy]
  rfl

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {β α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A two-form whose products with two one-forms are positive has a smooth field in its kernel on
which both one-forms are positive. -/
theorem exists_field_of_isPositiveAt {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (h : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) x)
    (h' : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α' η) x) :
    ∃ X : M → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
        ∀ x, (∀ w, η x ![X x, w] = 0) ∧ 0 < α x ![X x] ∧ 0 < α' x ![X x] := by
  let t (x : M) : Set (TangentSpace (𝓡 3) x) :=
    {v | (∀ w, η x ![v, w] = 0) ∧ 0 < α x ![v] ∧ 0 < α' x ![v]}
  have ht (x : M) : Convex ℝ (t x) := convex_setOf_common (η x) (α x) (α' x)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (TangentSpace (𝓡 3))
    (n := ⊤) t ht fun x₀ => by
      let φ := extChartAt (𝓡 3) x₀
      obtain ⟨b, hb⟩ := exists_positive_basis o x₀
      let f : Fin 3 → Space3 := frame b
      have hf : Submodule.span ℝ (range f) = ⊤ := by
        rw [show range f = range b from (finCongr _).surjective.range_comp b]
        exact b.span_eq
      let W := Manifold.formInChartB (𝓡 3) x₀ η
      have hW : ContDiffOn ℝ ∞ W φ.target := hη x₀
      refine ⟨_, Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)
        (eventually_exists_positive_frame x₀ hb), _, (contMDiffOn_tangentCoordChange (x₀ := x₀)
          ((kernelVector f).contDiff.comp_contDiffOn hW)).mono inter_subset_left, ?_⟩
      rintro y ⟨hy, c, hc, hcf⟩
      have h₀ : φ.symm (φ y) = y := φ.left_inv hy
      have key {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
          (hα : IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) y) :
          0 < α y ![tangentCoordChange (𝓡 3) x₀ y y (kernelVector f (W (φ y)))] := by
        have h₁ := wedgeOneAt_eq (f := f) (W (φ y)) (Manifold.formInChartB (𝓡 3) x₀ α (φ y))
        rw [← Manifold.formInChart_wedgeOne, Manifold.formInChart_apply,
          Manifold.formInChart_apply, h₀] at h₁
        refine ((hα c hc).trans_eq (congrArg _ (funext hcf))).trans_eq (h₁.trans ?_)
        refine congrArg (α y) (funext fun i => ?_)
        fin_cases i
        rfl
      refine ⟨fun w => ?_, key (h y), key (h' y)⟩
      have h₁ := apply_kernelVector (W (φ y)) hf (tangentCoordChange (𝓡 3) y x₀ y w)
      rw [Manifold.formInChart_apply, h₀] at h₁
      refine (congrArg (η y) (funext fun i => ?_)).trans h₁
      fin_cases i
      · rfl
      · exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩,
          mem_extChartAt_source y⟩).trans (tangentCoordChange_self (mem_extChartAt_source y))).symm
  exact ⟨s, s.contMDiff, hs⟩

/-- **The common direction** of a contact pair: a smooth field in the kernel of the exact form on
which both one-forms are positive. -/
theorem IsContactPair.exists_field (h : IsContactPair o β α α') :
    ∃ X : M → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
        ∀ x, (∀ w, Manifold.extDeriv (𝓡 3) β x ![X x, w] = 0) ∧ 0 < α x ![X x] ∧
          0 < α' x ![X x] :=
  exists_field_of_isPositiveAt h.isSmoothForm.extDeriv h.isPositiveAt h.isPositiveAt_neg

end FurtherProofs.TautFoliation
