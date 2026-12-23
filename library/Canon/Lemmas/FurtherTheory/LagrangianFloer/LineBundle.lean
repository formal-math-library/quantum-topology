/-
Continuity of families of maps between the fibres of two line bundles.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.VectorBundle.Hom

/-!
# Families of maps between the fibres of two line bundles

Such a family is continuous when it is so on one nowhere zero family of vectors.
-/

open Bundle Topology Filter

namespace FurtherTheory.LagrangianFloer

variable {B W : Type*} [TopologicalSpace B] [TopologicalSpace W] {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul ℂ (E₂ x)]

/-- A family of maps between the lines of two bundles is continuous if it is so on a nonzero
family of vectors. -/
theorem continuousAt_hom_of_apply {b : W → B} {ψ : ∀ w, E₁ (b w) →L[ℂ] E₂ (b w)}
    {v : ∀ w, E₁ (b w)} {w₀ : W} (hv : ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (v w)) w₀)
    (h0 : v w₀ ≠ 0) (hψ : ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (ψ w (v w))) w₀) :
    ContinuousAt (fun w => TotalSpace.mk' (ℂ →L[ℂ] ℂ) (E := fun x => E₁ x →L[ℂ] E₂ x)
      (b w) (ψ w)) w₀ := by
  rw [FiberBundle.continuousAt_totalSpace] at hv hψ
  refine (continuousAt_hom_bundle (RingHom.id ℂ) _).2 ⟨hv.1, ?_⟩
  have h₁ : ∀ᶠ w in 𝓝 w₀, b w ∈ (trivializationAt ℂ E₁ (b w₀)).baseSet :=
    hv.1 ((trivializationAt ℂ E₁ (b w₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (b w₀)))
  have h₂ : ∀ᶠ w in 𝓝 w₀, b w ∈ (trivializationAt ℂ E₂ (b w₀)).baseSet :=
    hv.1 ((trivializationAt ℂ E₂ (b w₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (b w₀)))
  have h₀ : (trivializationAt ℂ E₁ (b w₀) ⟨b w₀, v w₀⟩).2 ≠ 0 := fun h => h0 <|
    ((trivializationAt ℂ E₁ (b w₀)).continuousLinearEquivAt ℂ (b w₀)
      (FiberBundle.mem_baseSet_trivializationAt' (b w₀))).map_eq_zero_iff.1 h
  have hc : ContinuousAt (fun w => ((trivializationAt ℂ E₂ (b w₀) ⟨b w, ψ w (v w)⟩).2 /
      (trivializationAt ℂ E₁ (b w₀) ⟨b w, v w⟩).2) • ContinuousLinearMap.id ℂ ℂ) w₀ :=
    (hψ.2.div hv.2 h₀).smul continuousAt_const
  refine hc.congr ?_
  filter_upwards [h₁, h₂, hv.2.eventually_ne h₀] with w hw₁ hw₂ hw
  refine ContinuousLinearMap.ext_ring ?_
  rw [ContinuousLinearMap.inCoordinates_eq hw₁ hw₂]
  let e₁ := (trivializationAt ℂ E₁ (b w₀)).continuousLinearEquivAt ℂ (b w) hw₁
  let e₂ := (trivializationAt ℂ E₂ (b w₀)).continuousLinearEquivAt ℂ (b w) hw₂
  show (e₂ (ψ w (v w)) / e₁ (v w)) • (1 : ℂ) = e₂ (ψ w (e₁.symm 1))
  have h : v w = e₁ (v w) • e₁.symm 1 := e₁.injective (by simp)
  have hw' : e₁ (v w) ≠ 0 := hw
  have h' : e₂ (ψ w (v w)) = e₁ (v w) * e₂ (ψ w (e₁.symm 1)) := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, ← h]
  rw [h', smul_eq_mul, mul_one, mul_div_cancel_left₀ _ hw']

omit [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul ℂ (E₂ x)]

variable (E₁) in
/-- The quotient of two vectors of a line. -/
noncomputable def lineRatio {x : B} (u v : E₁ x) : ℂ :=
  (trivializationAt ℂ E₁ x ⟨x, u⟩).2 / (trivializationAt ℂ E₁ x ⟨x, v⟩).2

/-- The quotient of a multiple by a vector. -/
theorem lineRatio_smul {x : B} (c : ℂ) {v : E₁ x} (hv : v ≠ 0) : lineRatio E₁ (c • v) v = c := by
  let e := (trivializationAt ℂ E₁ x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  have h : e v ≠ 0 := fun h => hv (e.map_eq_zero_iff.1 h)
  show e (c • v) / e v = c
  rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ h]

/-- A vector is its quotient by a nonzero one times the latter. -/
theorem lineRatio_smul_self {x : B} (u : E₁ x) {v : E₁ x} (hv : v ≠ 0) :
    lineRatio E₁ u v • v = u := by
  let e := (trivializationAt ℂ E₁ x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  have h : e v ≠ 0 := fun h => hv (e.map_eq_zero_iff.1 h)
  refine e.injective ?_
  show e ((e u / e v) • v) = e u
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]

/-- The quotient of two continuous families of vectors is continuous. -/
theorem continuousAt_lineRatio {b : W → B} {u v : ∀ w, E₁ (b w)} {w₀ : W}
    (hu : ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (u w)) w₀)
    (hv : ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (v w)) w₀) (h0 : v w₀ ≠ 0) :
    ContinuousAt (fun w => lineRatio E₁ (u w) (v w)) w₀ := by
  rw [FiberBundle.continuousAt_totalSpace] at hu hv
  have h₁ : ∀ᶠ w in 𝓝 w₀, b w ∈ (trivializationAt ℂ E₁ (b w₀)).baseSet :=
    hv.1 ((trivializationAt ℂ E₁ (b w₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (b w₀)))
  have h₀ : (trivializationAt ℂ E₁ (b w₀) ⟨b w₀, v w₀⟩).2 ≠ 0 := fun h => h0 <|
    ((trivializationAt ℂ E₁ (b w₀)).continuousLinearEquivAt ℂ (b w₀)
      (FiberBundle.mem_baseSet_trivializationAt' (b w₀))).map_eq_zero_iff.1 h
  refine (hu.2.div hv.2 h₀).congr ?_
  filter_upwards [h₁, hv.2.eventually_ne h₀] with w hw₁ hw
  let e := (trivializationAt ℂ E₁ (b w₀)).continuousLinearEquivAt ℂ (b w) hw₁
  have hw' : e (v w) ≠ 0 := hw
  have hv' : v w ≠ 0 := fun h => hw' (by rw [h, map_zero])
  show e (u w) / e (v w) = _
  rw [div_eq_iff hw', ← smul_eq_mul, ← map_smul, lineRatio_smul_self _ hv']

variable (E₁) in
/-- A line bundle has a continuous section without zeros near every point. -/
theorem exists_section (x₀ : B) : ∃ (s : ∀ x, E₁ x) (U : Set B), IsOpen U ∧ x₀ ∈ U ∧
    ∀ x ∈ U, s x ≠ 0 ∧ ContinuousAt (fun x => TotalSpace.mk' ℂ x (s x)) x := by
  let e := trivializationAt ℂ E₁ x₀
  refine ⟨fun x => e.symm x 1, e.baseSet, e.open_baseSet,
    FiberBundle.mem_baseSet_trivializationAt' x₀, fun x hx => ⟨fun h => ?_, ?_⟩⟩
  · have h' : (e.continuousLinearEquivAt ℂ x hx).symm 1 = 0 := h
    exact one_ne_zero ((e.continuousLinearEquivAt ℂ x hx).symm.map_eq_zero_iff.1 h')
  · exact (e.continuousOn_symm.comp (t := e.baseSet ×ˢ Set.univ)
      (f := fun x => (x, (1 : ℂ))) (by fun_prop)
      fun x hx => ⟨hx, trivial⟩).continuousAt (e.open_baseSet.mem_nhds hx)

/-- A continuous multiple of a continuous family of vectors is continuous. -/
theorem continuousAt_line_smul {b : W → B} {t : W → ℂ} {v : ∀ w, E₁ (b w)} {w₀ : W}
    (ht : ContinuousAt t w₀) (hv : ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (v w)) w₀) :
    ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (t w • v w)) w₀ := by
  rw [FiberBundle.continuousAt_totalSpace] at hv ⊢
  have h₁ : ∀ᶠ w in 𝓝 w₀, b w ∈ (trivializationAt ℂ E₁ (b w₀)).baseSet :=
    hv.1 ((trivializationAt ℂ E₁ (b w₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (b w₀)))
  refine ⟨hv.1, (ht.smul hv.2).congr ?_⟩
  filter_upwards [h₁] with w hw
  exact (((trivializationAt ℂ E₁ (b w₀)).continuousLinearEquivAt ℂ (b w) hw).map_smul
    (t w) (v w)).symm

variable (E₁ E₂) in
/-- The map between two lines which sends a given nonzero vector to a given vector. -/
noncomputable def lineHom {x : B} (u : E₁ x) (v : E₂ x) : E₁ x →L[ℂ] E₂ x :=
  let e₁ := (trivializationAt ℂ E₁ x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  let e₂ := (trivializationAt ℂ E₂ x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  (e₂.symm : ℂ →L[ℂ] E₂ x) ∘L ((e₂ v / e₁ u) • ContinuousLinearMap.id ℂ ℂ) ∘L (e₁ : E₁ x →L[ℂ] ℂ)

/-- The defining property of the map. -/
theorem lineHom_apply {x : B} {u : E₁ x} (hu : u ≠ 0) (v : E₂ x) : lineHom E₁ E₂ u v u = v := by
  let e₁ := (trivializationAt ℂ E₁ x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  let e₂ := (trivializationAt ℂ E₂ x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  have h : e₁ u ≠ 0 := fun h => hu (e₁.map_eq_zero_iff.1 h)
  show e₂.symm ((e₂ v / e₁ u) • e₁ u) = v
  rw [smul_eq_mul, div_mul_cancel₀ _ h, e₂.symm_apply_apply]

omit [TopologicalSpace (TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] in
/-- A map between two lines is determined by its value on a nonzero vector. -/
theorem hom_ext_of_ne_zero {x : B} {u : E₁ x} (hu : u ≠ 0) {φ ψ : E₁ x →L[ℂ] E₂ x}
    (h : φ u = ψ u) : φ = ψ := by
  ext w
  rw [← lineRatio_smul_self w hu, map_smul, map_smul, h]

end FurtherTheory.LagrangianFloer
