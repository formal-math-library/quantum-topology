/-
One-forms which are carried from one orbifold to another.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.NaturalForms
import Canon.Lemmas.FurtherProofs.Orbifold.Join.DualTurn

/-!
# One-forms on a part of an orbifold

A part of an orbifold of dimension three is a part of another one.  Then one-forms on the first one
are carried to the second one, with the same length over a given compact set, and cut off.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsPositive.exists_forms`
-/

open Set Filter
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {x : X}

/-- The quaternion with the imaginary part `v`. -/
private def ofForm : (PiLp 2 fun _ : Fin 3 => ℝ) →ₗ[ℝ] ℍ[ℝ] where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' _ _ := Quaternion.ext _ _ (add_zero 0).symm rfl rfl rfl
  map_smul' c _ := Quaternion.ext _ _ (mul_zero c).symm rfl rfl rfl

/-- The imaginary part of a quaternion. -/
private def asForm : ℍ[ℝ] →ₗ[ℝ] PiLp 2 fun _ : Fin 3 => ℝ where
  toFun p := WithLp.toLp 2 ![p.imI, p.imJ, p.imK]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

private theorem isSmoothAt_ofForm {w : X → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : (MetricBundle.trivial T ℝ).forms.IsSmoothAt w x) :
    T.formAlgebra.IsSmoothAt (fun y => ofForm (w y)) x := by
  refine (ofForm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp _
    hw).congr_of_eventuallyEq (.of_forall fun y => (T.turn_formAlgebra _ y _).trans ?_)
  have h (i : Fin 3) : (MetricBundle.trivial T ℝ).forms.cover.read (T.cover.index (lift x))
      (w ∘ proj) y i = ∑ j, T.cover.turn (T.cover.index (lift x)) y i j • w (proj y) j := rfl
  exact Quaternion.ext _ _ rfl ((h 0).trans (Fin.sum_univ_three _)).symm
    ((h 1).trans (Fin.sum_univ_three _)).symm ((h 2).trans (Fin.sum_univ_three _)).symm

private theorem isSmoothAt_asForm {f : X → ℍ[ℝ]} (hf : T.formAlgebra.IsSmoothAt f x) :
    (MetricBundle.trivial T ℝ).forms.IsSmoothAt (fun y => asForm (f y)) x := by
  refine (asForm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp _
    hf).congr_of_eventuallyEq (.of_forall fun y => ?_)
  have h (i : Fin 3) : (MetricBundle.trivial T ℝ).forms.cover.read (T.cover.index (lift x))
      ((fun y => asForm (f y)) ∘ proj) y i =
        ∑ j, T.cover.turn (T.cover.index (lift x)) y i j • asForm (f (proj y)) j := rfl
  have h1 := T.turn_formAlgebra (T.cover.index (lift x)) y (f (proj y))
  ext i
  rw [h]
  show _ = asForm (T.formAlgebra.cover.turn (T.cover.index (lift x)) y (f (proj y))) i
  rw [h1]
  fin_cases i <;> simp [asForm, Fin.sum_univ_three]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 3}
  {j : OpenPartialHomeomorph X' X}

/-- **One-forms are carried** along maps which keep the orientation, and cut off. -/
theorem IsPositive.exists_forms [I.Boundaryless] [I'.Boundaryless] [T2Space X]
    (h : T'.IsPositive T j) {K : Set X'} (hK : IsCompact K) (hKj : K ⊆ j.source)
    {w : X' → PiLp 2 fun _ : Fin 3 => ℝ} (hw : (MetricBundle.trivial T' ℝ).forms.IsSmooth w) :
    ∃ v : X → PiLp 2 fun _ : Fin 3 => ℝ, (MetricBundle.trivial T ℝ).forms.IsSmooth v ∧
      (∀ x ∈ K, v (j x) = 0 → w x = 0) ∧ ∀ y ∉ j.target, v y = 0 := by
  obtain ⟨U, hU, hU', -⟩ := h.exists_isCovered_formAlgebra
  have h1 : j '' K ⊆ j.target := image_subset_iff.2 fun x hx => j.map_source (hKj hx)
  obtain ⟨φ, hφ, h2, h3, -⟩ := exists_isSmoothFunction_zero_one_nhds I j.open_target.isClosed_compl
    (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed
    (disjoint_compl_left_iff_subset.2 h1)
  have h4 {y : X} (hy : y ∈ j.target) :
      T.formAlgebra.IsSmoothAt (fun y => U (j.symm y) (ofForm (w (j.symm y)))) y := by
    have h5 := hU'.symm.isFibreMap.isSmoothAt hy (isSmoothAt_ofForm (hw.isSmoothAt (j.symm y)))
    simpa using h5
  refine ⟨fun y => φ y • asForm (U (j.symm y) (ofForm (w (j.symm y)))),
    MetricBundle.isSmooth_iff.2 fun y => ?_, fun x hx hx0 => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ j.target
    · exact .smul (hφ.isSmoothFunctionAt y) (isSmoothAt_asForm (h4 hy))
    · refine ((MetricBundle.trivial T ℝ).forms.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h2 y hy] with z hz
      rw [hz, zero_smul]
      rfl
  · have h5 : φ (j x) = 1 := h3.self_of_nhdsSet _ (mem_image_of_mem j hx)
    have h6 : U x 1 = 1 := mul_right_cancel₀ ((map_ne_zero_iff _ (U x).injective).2 one_ne_zero)
      (by rw [← hU, one_mul, one_mul])
    simp only [h5, one_smul, j.left_inv (hKj hx)] at hx0
    set p := U x (ofForm (w x)) with hp
    have h7 (i) : asForm p i = 0 := congrArg (fun v => v i) hx0
    have h8 : p = p.re • (1 : ℍ[ℝ]) :=
      Quaternion.ext _ _ (by simp) ((h7 0).trans (by simp)) ((h7 1).trans (by simp))
        ((h7 2).trans (by simp))
    have h9 : ofForm (w x) = p.re • (1 : ℍ[ℝ]) :=
      (U x).injective (by rw [map_smul, h6, ← hp, ← h8])
    ext i
    fin_cases i
    exacts [(congrArg QuaternionAlgebra.imI h9).trans (by simp),
      (congrArg QuaternionAlgebra.imJ h9).trans (by simp),
      (congrArg QuaternionAlgebra.imK h9).trans (by simp)]
  · exact (congrArg (· • _) (h2.self_of_nhdsSet y hy)).trans (zero_smul ℝ _)

end FurtherProofs.Orbifold.MetricFrame

end
