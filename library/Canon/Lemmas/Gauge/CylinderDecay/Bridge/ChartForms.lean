/-
Differential forms on a three-manifold read in coordinates with values in `ℝ³`.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Frame
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Forms in coordinates

A coordinate system is an open partial homeomorphism of the manifold into coordinate three-space
that is smooth in both directions.  The pull-back of a form along its inverse is the form in these
coordinates.

## Main definitions and results

* `Gauge.CylinderDecay.coordOneForm`: the components of a one-form in coordinates.
* `Gauge.CylinderDecay.IsSmoothSystem.coordOneForm_eq_sum`: the change of coordinates.
* `Gauge.CylinderDecay.IsSmoothSystem.contDiffOn_pullback_family`: smoothness in coordinates.
* `Gauge.CylinderDecay.IsSmoothSystem.pullback_extDeriv`: the exterior derivative in coordinates.
-/

open scoped Manifold ContDiff Topology
open Filter Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.CylinderDecay

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A form read in the coordinates: its pull-back along the parametrisation. -/
def coordForm {k : ℕ} (ψ : OpenPartialHomeomorph M Coord)
    (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin k]→L[ℝ] V) (x : Coord) :
    Coord [⋀^Fin k]→L[ℝ] V :=
  Manifold.pullback 𝓘(ℝ, Coord) (𝓡 3) ψ.symm η x

/-- The component in the direction `i` of a one-form in coordinates. -/
def coordOneForm (ψ : OpenPartialHomeomorph M Coord)
    (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] V) (i : Fin 3) (x : Coord) : V :=
  coordForm ψ η x ![Pi.single i 1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form in coordinates at given vectors. -/
theorem coordForm_apply {k : ℕ} (ψ : OpenPartialHomeomorph M Coord)
    (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin k]→L[ℝ] V) (x : Coord) (v : Fin k → Coord) :
    coordForm ψ η x v =
      η (ψ.symm x) fun j => mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x (v j) :=
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A component in coordinates is the value of the form on the coordinate frame. -/
theorem coordOneForm_apply (ψ : OpenPartialHomeomorph M Coord)
    (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] V) (i : Fin 3) (x : Coord) :
    coordOneForm ψ η i x = η (ψ.symm x) ![coordFrame ψ x i] := by
  rw [coordOneForm, coordForm_apply]
  congr 1
  funext j
  fin_cases j
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form in coordinates at one vector is the form at its image. -/
theorem coordForm_apply_one (ψ : OpenPartialHomeomorph M Coord)
    (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] V) (x v : Coord) :
    coordForm ψ η x ![v] = η (ψ.symm x) ![mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x v] := by
  rw [coordForm_apply]
  congr 1
  funext j
  fin_cases j
  rfl

/-- A one-form on a normed space is linear in its vector. -/
theorem oneForm_apply_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (T : E [⋀^Fin 1]→L[ℝ] V) (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    T ![∑ j ∈ s, c j • v j] = ∑ j ∈ s, c j • T ![v j] := by
  have h : ∀ u, T ![u] = (ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)).symm T u :=
    fun u => by
      rw [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
      congr 1
      funext j
      fin_cases j
      rfl
  simp only [h, map_sum, map_smul]

/-- A vector is the sum of its components times the standard vectors. -/
theorem coord_eq_sum_smul_single (u : Coord) : u = ∑ i, u i • Pi.single i (1 : ℝ) := by
  ext k
  simp [Pi.single_apply]

/-- The chain rule for partial derivatives of vector functions. -/
theorem pd_comp_eq_sum {h : Coord → V} {f : Coord → Coord} {x : Coord}
    (hh : DifferentiableAt ℝ h (f x)) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pd i (fun y => h (f y)) x = ∑ j, jac f x i j • pd j h (f x) := by
  rw [pd, show (fun y => h (f y)) = h ∘ f from rfl, fderiv_comp x hh hf,
    ContinuousLinearMap.comp_apply]
  conv_lhs => rw [coord_eq_sum_smul_single (fderiv ℝ f x (Pi.single i 1))]
  simp only [map_sum, map_smul, jac, Matrix.of_apply, pd]

namespace IsSmoothSystem

variable {ψ ψ' : OpenPartialHomeomorph M Coord} (hψ : IsSmoothSystem ψ)
include hψ

omit [IsManifold (𝓡 3) ∞ M] in
/-- The parametrisation is smooth at the points of the image. -/
theorem contMDiffAt_symm {x : Coord} (hx : x ∈ ψ.target) :
    ContMDiffAt 𝓘(ℝ, Coord) (𝓡 3) ∞ ψ.symm x :=
  hψ.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds hx)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the inverse undoes that of the coordinates. -/
theorem mfderiv_symm_mfderiv {p : M} (hp : p ∈ ψ.source) (v : TangentSpace (𝓡 3) p) :
    mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm (ψ p) (mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v) = v := by
  have h1 := mfderiv_comp p (hψ.mdifferentiableAt_symm (ψ.map_source hp)) (hψ.mdifferentiableAt hp)
  have h2 : ψ.symm ∘ ψ =ᶠ[𝓝 p] id :=
    Filter.eventuallyEq_of_mem (ψ.open_source.mem_nhds hp) fun q hq => ψ.left_inv hq
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  exact (ContinuousLinearMap.ext_iff.1 h1 v).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- A one-form is the sum of its components with the differentials of the coordinates. -/
theorem apply_eq_sum_coordOneForm (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] V) {p : M}
    (hp : p ∈ ψ.source) (v : TangentSpace (𝓡 3) p) :
    η p ![v] = ∑ i, (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v) i •
      coordOneForm ψ η i (ψ p) := by
  set u : Coord := mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v with hu
  refine Eq.trans ?_ (oneForm_apply_sum (coordForm ψ η (ψ p)) Finset.univ u
    fun i => Pi.single i 1)
  rw [← coord_eq_sum_smul_single, coordForm_apply_one, hu]
  have h := ψ.left_inv hp
  have hv := hψ.mfderiv_symm_mfderiv hp v
  congr! 3 <;> first | exact h.symm | exact hv.symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The change of coordinates is smooth. -/
theorem contDiffOn_change (hψ' : IsSmoothSystem ψ') :
    ContDiffOn ℝ ∞ (fun y => ψ' (ψ.symm y)) (ψ.target ∩ ψ.symm ⁻¹' ψ'.source) :=
  contMDiffOn_iff_contDiffOn.1
    (hψ'.contMDiffOn.comp (hψ.contMDiffOn_symm.mono inter_subset_left) inter_subset_right)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a function in coordinates is its differential on the coordinate vectors. -/
theorem pd_comp_symm {f : M → V} {x : Coord} (hx : x ∈ ψ.target)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (ψ.symm x)) (i : Fin 3) :
    pd i (fun y => f (ψ.symm y)) x = NormedSpace.fromTangentSpace (f (ψ.symm x))
      (mfderiv (𝓡 3) 𝓘(ℝ, V) f (ψ.symm x)
        (mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x (Pi.single i 1))) := by
  have h := mfderiv_comp x hf (hψ.mdifferentiableAt_symm hx)
  rw [mfderiv_eq_fderiv] at h
  exact ContinuousLinearMap.ext_iff.1 h (Pi.single i 1)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The change of coordinates of the components of a one-form. -/
theorem coordOneForm_eq_sum (hψ' : IsSmoothSystem ψ')
    (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] V) {x : Coord} (hx : x ∈ ψ.target)
    (hx' : ψ.symm x ∈ ψ'.source) (i : Fin 3) :
    coordOneForm ψ η i x = ∑ j, jac (fun y => ψ' (ψ.symm y)) x i j •
      coordOneForm ψ' η j (ψ' (ψ.symm x)) := by
  have hd := mfderiv_comp x (hψ'.mdifferentiableAt hx') (hψ.mdifferentiableAt_symm hx)
  rw [mfderiv_eq_fderiv] at hd
  rw [coordOneForm, coordForm_apply_one, hψ'.apply_eq_sum_coordOneForm η hx']
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact (congrFun (ContinuousLinearMap.ext_iff.1 hd (Pi.single i 1)) j).symm

/-- Near a point the form in coordinates is the pull-back of the form in the chart at the point. -/
theorem eventually_coordForm_eq {k : ℕ} {x₀ : Coord} (hx₀ : x₀ ∈ ψ.target) :
    ∀ᶠ y in 𝓝 x₀, y ∈ ψ.target ∧
      extChartAt (𝓡 3) (ψ.symm x₀) (ψ.symm y) ∈ (extChartAt (𝓡 3) (ψ.symm x₀)).target ∧
      (extChartAt (𝓡 3) (ψ.symm x₀)).symm (extChartAt (𝓡 3) (ψ.symm x₀) (ψ.symm y)) = ψ.symm y ∧
      ∀ η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin k]→L[ℝ] V, coordForm ψ η y =
        (Manifold.formInChartB (𝓡 3) (ψ.symm x₀) η
          (extChartAt (𝓡 3) (ψ.symm x₀) (ψ.symm y))).compContinuousLinearMap
          (fderiv ℝ (fun z => extChartAt (𝓡 3) (ψ.symm x₀) (ψ.symm z)) y) := by
  set p := ψ.symm x₀ with hp
  have hsrc : ∀ᶠ y in 𝓝 x₀, ψ.symm y ∈ (extChartAt (𝓡 3) p).source :=
    (hψ.contMDiffAt_symm hx₀).continuousAt.eventually
      ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  filter_upwards [hsrc, ψ.open_target.mem_nhds hx₀] with y hy hyt
  have hl := (extChartAt (𝓡 3) p).left_inv hy
  refine ⟨hyt, (extChartAt (𝓡 3) p).map_source hy, hl, fun η => ?_⟩
  have hyc : ψ.symm y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source := by
    rwa [← extChartAt_source (I := 𝓡 3)]
  have hd := mfderiv_comp y (mdifferentiableAt_extChartAt (I := 𝓡 3) hyc)
    (hψ.mdifferentiableAt_symm hyt)
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hyc, mfderiv_eq_fderiv] at hd
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, Manifold.formInChart_apply, hl,
    coordForm_apply]
  refine congrArg (fun w => η (ψ.symm y) w) (funext fun j => ?_)
  refine Eq.trans ?_ (congrArg (tangentCoordChange (𝓡 3) p (ψ.symm y) (ψ.symm y))
    (ContinuousLinearMap.ext_iff.1 hd (v j)).symm)
  exact ((tangentCoordChange_comp (I := 𝓡 3) ⟨⟨mem_extChartAt_source _, hy⟩,
    mem_extChartAt_source _⟩).trans (tangentCoordChange_self (I := 𝓡 3)
      (mem_extChartAt_source _))).symm

/-- A family of forms that is jointly smooth in every chart is jointly smooth in coordinates. -/
theorem contDiffOn_pullback_family {k : ℕ} {U : Set M} (hU : IsOpen U) {S : Set X}
    {η : X → (p : M) → TangentSpace (𝓡 3) p [⋀^Fin k]→L[ℝ] V}
    (hη : ∀ p₀ : M, ContDiffOn ℝ ∞
      (fun q : X × EuclideanSpace ℝ (Fin 3) => Manifold.formInChartB (𝓡 3) p₀ (η q.1) q.2)
      (S ×ˢ ((extChartAt (𝓡 3) p₀).target ∩ (extChartAt (𝓡 3) p₀).symm ⁻¹' U))) :
    ContDiffOn ℝ ∞ (fun q : X × Coord => coordForm ψ (η q.1) q.2)
      (S ×ˢ (ψ.target ∩ ψ.symm ⁻¹' U)) := by
  rintro ⟨s₀, x₀⟩ ⟨hs₀, hx₀, hx₀U⟩
  set p := ψ.symm x₀ with hp
  set φ : Coord → EuclideanSpace ℝ (Fin 3) :=
    fun y => extChartAt (𝓡 3) p (ψ.symm y) with hφ
  have hev := hψ.eventually_coordForm_eq (V := V) (k := k) hx₀
  obtain ⟨W, hW', hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hev
    ((hψ.contMDiffAt_symm hx₀).continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀U)))
  have hW := fun y (hy : y ∈ W) => (hW' hy).1
  have hφW : ContDiffOn ℝ ∞ φ W := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    refine (contMDiffOn_extChartAt (I := 𝓡 3) (x := p)).comp
      (hψ.contMDiffOn_symm.mono fun y hy => (hW _ hy).1) fun y hy => ?_
    have h1 := (extChartAt (𝓡 3) p).map_target (hW _ hy).2.1
    rw [(hW _ hy).2.2.1, extChartAt_source] at h1
    exact h1
  have h1 : ContDiffOn ℝ ∞
      (fun q : X × Coord => Manifold.formInChartB (𝓡 3) p (η q.1) (φ q.2)) (S ×ˢ W) :=
    (hη p).comp (contDiffOn_fst.prodMk (hφW.comp contDiffOn_snd fun q hq => hq.2))
      fun q hq => ⟨hq.1, (hW _ hq.2).2.1, by
        show (extChartAt (𝓡 3) p).symm (φ q.2) ∈ U
        rw [(hW _ hq.2).2.2.1]
        exact (hW' hq.2).2⟩
  have h2 : ContDiffOn ℝ ∞ (fun q : X × Coord => fderiv ℝ φ q.2) (S ×ˢ W) :=
    (hφW.fderiv_of_isOpen hWo (by simp)).comp contDiffOn_snd fun q hq => hq.2
  have h3 : ContDiffOn ℝ ∞ (fun q : X × Coord => coordForm ψ (η q.1) q.2) (S ×ˢ W) :=
    (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn (h1.prodMk h2)).congr
      fun q hq => (hW _ hq.2).2.2.2 (η q.1)
  exact (h3 (s₀, x₀) ⟨hs₀, hxW⟩).mono_of_mem_nhdsWithin (inter_mem
    (mem_of_superset self_mem_nhdsWithin fun q hq => hq.1)
    (nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW))))

variable {U : Set M} {η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] V}

/-- A form smooth on an open set is smooth in the coordinates. -/
theorem contDiffOn_coordForm {k : ℕ} (hU : IsOpen U)
    {η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin k]→L[ℝ] V}
    (hη : ∀ p₀ : M, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) p₀ η)
      ((extChartAt (𝓡 3) p₀).target ∩ (extChartAt (𝓡 3) p₀).symm ⁻¹' U)) :
    ContDiffOn ℝ ∞ (coordForm ψ η) (ψ.target ∩ ψ.symm ⁻¹' U) := by
  have h := hψ.contDiffOn_pullback_family (X := ℝ) (S := univ) (η := fun _ => η) hU
    fun p₀ => (hη p₀).comp contDiffOn_snd fun q hq => hq.2
  exact h.comp (contDiffOn_const (c := (0 : ℝ)) |>.prodMk contDiffOn_id) fun y hy => ⟨trivial, hy⟩

/-- The exterior derivative in coordinates. -/
theorem coordForm_extDeriv {k : ℕ} (hU : IsOpen U)
    {η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin k]→L[ℝ] V}
    (hη : ∀ p₀ : M, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) p₀ η)
      ((extChartAt (𝓡 3) p₀).target ∩ (extChartAt (𝓡 3) p₀).symm ⁻¹' U))
    {x : Coord} (hx : x ∈ ψ.target) (hxU : ψ.symm x ∈ U) :
    coordForm ψ (Manifold.extDeriv (𝓡 3) η) x = extDeriv (coordForm ψ η) x := by
  have hsm : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, Coord) (𝓡 3) ∞ ψ.symm y :=
    Filter.eventually_of_mem (ψ.open_target.mem_nhds hx) fun y hy => hψ.contMDiffAt_symm hy
  set p := ψ.symm x with hp
  have hd : DifferentiableWithinAt ℝ (Manifold.formInChartB (𝓡 3) p η) (range (𝓡 3))
      (extChartAt (𝓡 3) p p) := by
    have hmem : extChartAt (𝓡 3) p p ∈
        (extChartAt (𝓡 3) p).target ∩ (extChartAt (𝓡 3) p).symm ⁻¹' U :=
      ⟨mem_extChartAt_target p, by simpa using hxU⟩
    refine (((hη p) _ hmem).mono_of_mem_nhdsWithin ?_).differentiableWithinAt (by simp)
    exact inter_mem (extChartAt_target_mem_nhdsWithin p) (nhdsWithin_le_nhds
      ((continuousAt_extChartAt_symm p).preimage_mem_nhds (hU.mem_nhds (by simpa using hmem.2))))
  have h := Manifold.extDeriv_pullback_apply hsm hd
  exact (h.symm.trans (congrFun (Manifold.extDeriv_self (coordForm ψ η)) x) :)

end IsSmoothSystem

end Gauge.CylinderDecay

end
