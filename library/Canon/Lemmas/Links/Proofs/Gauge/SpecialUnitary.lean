import Canon.Lemmas.FurtherTheory.Faithful.Locus.SmoothLog
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# The special unitary group as a Lie group

The group `SU(n)` is a submanifold of the space of complex matrices, with the exponential map of its
Lie algebra as a parametrisation near the unit. So it is a Lie group modelled on the space of skew
Hermitian matrices of trace zero, a map into it is smooth exactly when it is smooth as a map into
the matrices, and the differential of the inclusion at the unit is the inclusion of the Lie algebra.

## Main definitions

* `Published.Links.SpecialUnitary.chartedSpace`: the charts.

## Main results

* `Published.Links.SpecialUnitary.lieGroup`: the structure of a Lie group.
* `Published.Links.SpecialUnitary.contMDiff_iff`: the smooth maps into the group.
* `Published.Links.SpecialUnitary.mfderiv_coe_one`: the differential of the inclusion at the unit.
-/

open Filter Topology Matrix Set
open FurtherTheory.Faithful
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Published.Links.SpecialUnitary

variable {n : ℕ}

/-- Slice data of `SU(n)` at the unit, with the exponential map as parametrisation. -/
theorem exists_slice_one (n : ℕ) :
    ∃ d : Manifold.SliceAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (suAlgebra n)
      (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) 1,
      d.proj 1 = 0 ∧ ∀ v, d.param v = (suExp v).1 := by
  obtain ⟨log, h1, h2, h3, h4⟩ := exists_suLog n
  obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1 h2
  have h3' : ∀ᶠ A in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ),
      A ∈ specialUnitaryGroup (Fin n) ℂ → (suExp (log A)).1 = A := by
    have h := h3
    rw [nhds_subtype_eq_comap, eventually_comap] at h
    filter_upwards [h] with A hA hm
    exact congrArg Subtype.val (hA ⟨A, hm⟩ rfl)
  obtain ⟨U, hU, hUo, h1U⟩ := eventually_nhds_iff.1 (h3'.and h4)
  have hc : ContinuousOn log U := fun A hA => (hU A hA).2.continuousAt.continuousWithinAt
  refine ⟨{
    U := U ∩ log ⁻¹' V
    V := V ∩ (fun v => (suExp v).1) ⁻¹' U
    proj := log
    param := fun v => (suExp v).1
    isOpen_U := hc.isOpen_inter_preimage hUo hVo
    isOpen_V := hVo.inter (hUo.preimage contDiff_suExp.continuous)
    mem_U := ⟨h1U, by rw [mem_preimage, h1]; exact h0V⟩
    contMDiffOn_proj := fun A hA => (hU A hA.1).2.contMDiffAt.contMDiffWithinAt
    contMDiffOn_param := contDiff_suExp.contMDiff.contMDiffOn
    proj_param := fun v hv =>
      ⟨⟨(suExp v).2, hv.2, by rw [mem_preimage, hV v hv.1]; exact hv.1⟩, hV v hv.1⟩
    param_proj := fun A hA => by
      have h := (hU A hA.2.1).1 hA.1
      exact ⟨⟨hA.2.2, by rw [mem_preimage, h]; exact hA.2.1⟩, h⟩ }, h1, fun _ => rfl⟩

/-- A translate of slice data at the unit is slice data at another element of the group. -/
def translate (d : Manifold.SliceAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (suAlgebra n)
    (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) 1)
    (p : specialUnitaryGroup (Fin n) ℂ) :
    Manifold.SliceAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (suAlgebra n)
      (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) p where
  U := (fun A => (p⁻¹).1 * A) ⁻¹' d.U
  V := d.V
  proj A := d.proj ((p⁻¹).1 * A)
  param v := p.1 * d.param v
  isOpen_U := d.isOpen_U.preimage (continuous_const_mul _)
  isOpen_V := d.isOpen_V
  mem_U := by
    have h : (p⁻¹).1 * p.1 = 1 := congrArg Subtype.val (inv_mul_cancel p)
    rw [mem_preimage, h]
    exact d.mem_U
  contMDiffOn_proj := d.contMDiffOn_proj.comp
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun _ hA => hA
  contMDiffOn_param := (contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
    d.contMDiffOn_param
  proj_param v hv := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := d.proj_param v hv
    have h : (p⁻¹).1 * (p.1 * d.param v) = d.param v := by
      rw [← mul_assoc, show (p⁻¹).1 * p.1 = 1 from congrArg Subtype.val (inv_mul_cancel p), one_mul]
    exact ⟨⟨mul_mem p.2 h1, by rw [mem_preimage, h]; exact h2⟩, by rw [h]; exact h3⟩
  param_proj A hA := by
    obtain ⟨h1, h2⟩ := d.param_proj _ ⟨mul_mem (p⁻¹).2 hA.1, hA.2⟩
    refine ⟨h1, ?_⟩
    rw [h2, ← mul_assoc, show p.1 * (p⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel p),
      one_mul]

/-- Slice data of `SU(n)` at every element. -/
def slice (n : ℕ) (p : specialUnitaryGroup (Fin n) ℂ) :
    Manifold.SliceAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (suAlgebra n)
      (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) p :=
  translate (exists_slice_one n).choose p

/-- The charts of `SU(n)`, with values in its Lie algebra: the translates of a logarithm. -/
@[instance_reducible]
def chartedSpace (n : ℕ) : ChartedSpace (suAlgebra n) (specialUnitaryGroup (Fin n) ℂ) :=
  Manifold.sliceChartedSpace (slice n)

attribute [local instance] chartedSpace

/-- The inclusion of `SU(n)` in the matrices is smooth. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℝ, suAlgebra n) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
    (fun A : specialUnitaryGroup (Fin n) ℂ => A.1) :=
  Manifold.contMDiff_slice_val (slice n)

/-- A map into `SU(n)` is smooth exactly when it is smooth as a map into the matrices. -/
theorem contMDiff_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → specialUnitaryGroup (Fin n) ℂ} :
    ContMDiff J 𝓘(ℝ, suAlgebra n) ∞ f ↔
      ContMDiff J 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ fun x => (f x).1 :=
  ⟨fun h => contMDiff_coe.comp h, fun h => Manifold.contMDiff_slice_of_comp_val (slice n) h⟩

/-- **The special unitary group is a Lie group**, modelled on its Lie algebra. -/
theorem lieGroup (n : ℕ) : LieGroup 𝓘(ℝ, suAlgebra n) ∞ (specialUnitaryGroup (Fin n) ℂ) where
  toIsManifold := Manifold.isManifold_slice (slice n)
  contMDiff_mul := contMDiff_iff.2 (by
    have h : ContDiff ℝ ∞ fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ =>
        p.1 * p.2 := contDiff_fst.mul contDiff_snd
    exact h.contMDiff.comp ((contMDiff_coe.comp contMDiff_fst).prodMk_space
      (contMDiff_coe.comp contMDiff_snd)))
  contMDiff_inv := contMDiff_iff.2 (by
    have h : ContDiff ℝ ∞ (star : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
      (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ).contDiff
    exact h.contMDiff.comp contMDiff_coe)

/-- **The Lie algebra of the special unitary group**: the differential of the inclusion in the
matrices at the unit is the inclusion of the skew Hermitian matrices of trace zero. -/
theorem mfderiv_coe_one (X : suAlgebra n) :
    (mfderiv 𝓘(ℝ, suAlgebra n) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
      (fun A : specialUnitaryGroup (Fin n) ℂ => A.1) 1 :
        suAlgebra n →L[ℝ] Matrix (Fin n) (Fin n) ℂ) X = X.1 := by
  obtain ⟨hp, hs⟩ := (exists_slice_one n).choose_spec
  set d := (exists_slice_one n).choose
  have h1 : extChartAt 𝓘(ℝ, suAlgebra n) (1 : specialUnitaryGroup (Fin n) ℂ) 1 = 0 := by
    show d.proj ((1⁻¹ : specialUnitaryGroup (Fin n) ℂ).1 * 1) = 0
    rw [inv_one, OneMemClass.coe_one, mul_one, hp]
  have h0 : (0 : suAlgebra n) ∈ d.V := hp ▸ (d.param_proj 1 ⟨one_mem _, d.mem_U⟩).1
  have hw : (fun v => (((slice n 1).chart.symm v : specialUnitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)) =ᶠ[𝓝 0] fun v => (suExp v).1 := by
    filter_upwards [d.isOpen_V.mem_nhds h0] with v hv
    rw [(slice n 1).val_chart_symm hv]
    show (1 : specialUnitaryGroup (Fin n) ℂ).1 * d.param v = _
    rw [OneMemClass.coe_one, one_mul, hs]
  have hm := (contMDiff_coe (n := n) 1).mdifferentiableAt (by simp)
  rw [hm.mfderiv, h1, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact congrArg (fun T : suAlgebra n →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T X)
    ((hasFDerivAt_suExp.congr_of_eventuallyEq hw).fderiv)

end Published.Links.SpecialUnitary
