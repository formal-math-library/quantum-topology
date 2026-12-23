/-
The torus acts on the cohomology of the tangent bundle of a toric threefold, pulled back to curves.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.GromovWitten.FixedMaps.CurveAction
import Canon.Lemmas.GromovWitten.FixedMaps.LineAction
import Canon.Lemmas.GromovWitten.ToricSpace.TangentSections
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The torus on the cohomology of the pulled back tangent bundle

The torus of the toric threefold `X` of a triangulation acts on the chart of a triangle `σ` with the
weights `torusWeight u σ`, where `u` is a point of its Lie algebra.  So `u` gives the vector field
`∑ w i x i ∂/∂x i` on `X`.  A map `f` of a nodal curve `C` to `X` is fixed by the torus when a field
`ξ` on `C`, which is zero at the nodes, lifts this field.  Then the torus acts on the sections of
`f^*TX`, and on the regular differentials with values in `f^*T^*X`.

## Main definitions

* `GromovWitten.ToricTriangulation.torusField`: the vector field on `X`.
* `GromovWitten.ToricTriangulation.IsTorusField`: the field `ξ` lifts that of `X`.
* `GromovWitten.ToricTriangulation.tangentSectionAction`: the torus on `H⁰(C, f^*TX)`.
* `GromovWitten.ToricTriangulation.tangentPoleAction`,
  `GromovWitten.ToricTriangulation.tangentFormAction`: the torus on the differentials.
* `GromovWitten.ToricTriangulation.tangentObstructionAction`: the torus on `H¹(C, f^*TX)`.

## Main result

* `GromovWitten.ToricTriangulation.changeOfFrame_torusField`: the changes of charts respect the
  field.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten.ToricTriangulation

/-- The Lie derivative of a vector field along a curve, in two coordinates: the change of
coordinates `T` carries the linear vector field `A` to the linear vector field `B`. -/
theorem exists_hasDerivAt_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {T : E → F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    {p V : ℂ → E} {p' V' : E} {z c : ℂ} (hT : ContDiffAt ℂ ω T (p z))
    (h : ∀ᶠ x in 𝓝 (p z), fderiv ℂ T x (A x) = B (T x)) (hp : HasDerivAt p p' z)
    (hV : HasDerivAt V V' z) (hc : c • p' = A (p z)) :
    ∃ D, HasDerivAt (fun w => fderiv ℂ T (p w) (V w)) D z ∧ c • D =
      B (fderiv ℂ T (p z) (V z)) - fderiv ℂ T (p z) (A (V z)) + fderiv ℂ T (p z) (c • V') := by
  have hT' : HasFDerivAt (fderiv ℂ T) (fderiv ℂ (fderiv ℂ T) (p z)) (p z) :=
    ((hT.fderiv_right (m := 1) le_top).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := hT'.clm_apply A.hasFDerivAt
  have h2 := B.hasFDerivAt.comp _ (hT.differentiableAt (by simp)).hasFDerivAt
  have h3 := DFunLike.congr_fun
    ((h1.congr_of_eventuallyEq (h.mono fun x hx => hx.symm)).unique h2) (V z)
  refine ⟨_, (hT'.comp_hasDerivAt z hp).clm_apply hV, ?_⟩
  have h5 := hT.isSymmSndFDerivAt_of_omega (A (p z)) (V z)
  have h6 : c • fderiv ℂ (fderiv ℂ T) (p z) p' (V z) =
      fderiv ℂ (fderiv ℂ T) (p z) (A (p z)) (V z) := by
    rw [← hc, map_smul]
    rfl
  rw [smul_add, h6, h5, map_smul]
  exact congrArg (· + _) (eq_sub_of_add_eq' h3)

variable {X : ToricTriangulation}

/-- The coordinates of a vector in the basis of the rays of a triangle. -/
theorem sum_mul_torusWeight {K : Type*} [CommRing K] (u : Fin 3 → K) (σ : Fin X.numTriangles)
    (a b c : ℤ) : ∑ j, ((a * (X.vertex σ j).1 + b * (X.vertex σ j).2 + c : ℤ) : K) *
      X.torusWeight u σ (j + 1) = a * u 0 + b * u 1 + c * u 2 := by
  have h := congrArg (Int.cast (R := K)) (X.det_eq_one σ)
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at h
  push_cast at h
  simp only [Fin.sum_univ_three, torusWeight, Matrix.det_fin_three, Fin.isValue, Fin.reduceAdd,
    zero_add, Matrix.of_apply, Matrix.cons_val]
  push_cast
  linear_combination (a * u 0 + b * u 1 + c * u 2) * h

/-- The weights of the torus in the charts of two triangles. -/
theorem torusWeight_eq_sum {K : Type*} [CommRing K] (u : Fin 3 → K) (σ τ : Fin X.numTriangles)
    (i : Fin 3) : X.torusWeight u τ (i + 1) =
      ∑ j, (X.bary τ i (X.vertex σ j) : K) * X.torusWeight u σ (j + 1) := by
  have h1 (q : ℤ × ℤ) : X.bary τ i q =
      ((X.vertex τ (i + 1)).2 - (X.vertex τ (i + 2)).2) * q.1 +
        ((X.vertex τ (i + 2)).1 - (X.vertex τ (i + 1)).1) * q.2 +
        planeDet (X.vertex τ (i + 1)) (X.vertex τ (i + 2)) := by
    simp only [bary, planeDet, Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [h1, sum_mul_torusWeight]
  have h2 : ∀ i : Fin 3, i + 1 + 1 = i + 2 := by decide
  simp only [torusWeight, h2, Matrix.det_fin_three, planeDet, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val]
  push_cast
  ring

variable (X) in
/-- The **vector field of the torus** with the parameters `u`, in the chart of a triangle. -/
def torusField (u : Fin 3 → ℂ) (σ : Fin X.numTriangles) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  .pi fun i => X.torusWeight u σ (i + 1) • .proj i

@[simp]
theorem torusField_apply (u : Fin 3 → ℂ) (σ : Fin X.numTriangles) (p : Fin 3 → ℂ) (i : Fin 3) :
    X.torusField u σ p i = X.torusWeight u σ (i + 1) * p i :=
  rfl

/-- A change of charts is analytic. -/
theorem contDiffAt_chart_chartMap {σ τ : Fin X.numTriangles} {x : X.ComplexPoints}
    (hσ : x ∈ (chart σ).source) (hτ : x ∈ (chart τ).source) :
    ContDiffAt ℂ ω (chart τ ∘ X.chartMap σ) (chart σ x) := by
  have h1 : (chart σ).target ∩ (chart σ).symm ⁻¹' (chart τ).source ∈ 𝓝 (chart σ x) :=
    ((chart σ).isOpen_inter_preimage_symm (chart τ).open_source).mem_nhds
      ⟨(chart σ).map_source hσ, by rwa [mem_preimage, (chart σ).left_inv hσ]⟩
  refine ((contDiffOn_chart_chartMap σ τ).mono fun p hp => ?_).contDiffAt h1
  have h2 : X.chartMap σ p ∈ (chart τ).source := hp.2
  rw [chart_source] at h2
  exact chartMap_mem_piece.1 h2

/-- The changes of charts respect the field of the torus. -/
theorem changeOfFrame_torusField (u : Fin 3 → ℂ) {σ τ : Fin X.numTriangles} {x : X.ComplexPoints}
    (hσ : x ∈ (chart σ).source) (hτ : x ∈ (chart τ).source) :
    changeOfFrame σ τ x (X.torusField u σ (chart σ x)) = X.torusField u τ (chart τ x) := by
  set p := chart σ x
  have hx : X.chartMap σ p = x := (chart σ).left_inv hσ
  have hp : ∀ j, X.vertex σ j ∉ range (X.vertex τ) → p j ≠ 0 := by
    rw [chart_source, ← hx] at hτ
    exact chartMap_mem_piece.1 hτ
  let g (t : ℂ) (j : Fin 3) : ℂ := Complex.exp (t * X.torusWeight u σ (j + 1)) * p j
  have hg0 : g 0 = p := by simp [g]
  have hg : HasDerivAt g (X.torusField u σ p) 0 := hasDerivAt_pi.2 fun j => by
    simpa [mul_comm] using (((hasDerivAt_id (0 : ℂ)).mul_const
      (X.torusWeight u σ (j + 1))).cexp.mul_const (p j))
  have h1 := (hg0 ▸ (contDiffAt_chart_chartMap hσ hτ).differentiableAt (by simp) :
    DifferentiableAt ℂ (chart τ ∘ X.chartMap σ) (g 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  have h2 : (chart τ ∘ X.chartMap σ) ∘ g =
      fun t i => Complex.exp (t * X.torusWeight u τ (i + 1)) * chart τ x i := by
    funext t i
    have h3 : ∀ j, X.vertex σ j ∉ range (X.vertex τ) → g t j ≠ 0 := fun j hj =>
      mul_ne_zero (Complex.exp_ne_zero _) (hp j hj)
    simp only [Function.comp_apply]
    rw [chart_chartMap_apply h3, ← hx, chart_chartMap_apply hp]
    simp only [g, mul_zpow, Finset.prod_mul_distrib, ← Complex.exp_int_mul, ← Complex.exp_sum]
    rw [torusWeight_eq_sum u σ τ i, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : HasDerivAt (fun (t : ℂ) i => Complex.exp (t * X.torusWeight u τ (i + 1)) * chart τ x i)
      (X.torusField u τ (chart τ x)) 0 := hasDerivAt_pi.2 fun i => by
    simpa [mul_comm] using (((hasDerivAt_id (0 : ℂ)).mul_const
      (X.torusWeight u τ (i + 1))).cexp.mul_const (chart τ x i))
  rw [h2, hg0] at h1
  exact h1.unique h4

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y}
  {f : Y → X.ComplexPoints} {u : Fin 3 → ℂ} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- The vector field `ξ` on a nodal curve **lifts the field of the torus** with the parameters `u`
along the map `f` of the curve.  It is zero at the nodes. -/
structure IsTorusField (node : κ → Y × Y) (f : Y → X.ComplexPoints) (u : Fin 3 → ℂ)
    (ξ : atlas ℂ Y → ℂ → ℂ) : Prop where
  mem_vectorFields : ξ ∈ vectorFields Y
  eq_zero : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∈ branches node → ξ e z = 0
  fieldDerivative_eq : ∀ σ i y, f y ∈ (chart σ).source →
    fieldDerivative ξ (fun y => chart σ (f y) i) y =
      X.torusWeight u σ (i + 1) * chart σ (f y) i

variable [RiemannSurface Y]

omit [ChartedSpace ℂ Y] [RiemannSurface Y] in
/-- The set where a frame is defined is open. -/
theorem eventually_mem_source (hf : Continuous f) {σ : Fin X.numTriangles} {y : Y}
    (hy : f y ∈ (chart σ).source) : ∀ᶠ x in 𝓝 y, f x ∈ (chart σ).source :=
  ((chart σ).open_source.preimage hf).mem_nhds hy

omit [RiemannSurface Y] in
/-- The coordinates of a holomorphic map are holomorphic. -/
theorem mdifferentiableAt_chart_comp (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    {σ : Fin X.numTriangles} {y : Y} (hy : f y ∈ (chart σ).source) (i : Fin 3) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => chart σ (f y) i) y :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).mdifferentiableAt.comp (f y)
    (mdifferentiableAt_chart (by rwa [← chart_source]))).comp y (hf y)

/-- The torus on vectors in two frames. -/
theorem torusField_sub_fieldDerivative (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hξ : IsTorusField node f u ξ) {σ τ : Fin X.numTriangles} {v w : Fin 3 → Y → ℂ} {y : Y}
    (hσ : f y ∈ (chart σ).source) (hτ : f y ∈ (chart τ).source)
    (hv : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v i) y)
    (h : ∀ᶠ x in 𝓝 y, (w · x) = changeOfFrame σ τ (f x) (v · x)) :
    X.torusField u τ (w · y) - (fun i => fieldDerivative ξ (w i) y) =
      changeOfFrame σ τ (f y) (X.torusField u σ (v · y) - fun i => fieldDerivative ξ (v i) y) := by
  set e : atlas ℂ Y := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
  have hs : y ∈ e.1.source := mem_chart_source ℂ y
  have hy : e.1.symm (e.1 y) = y := e.1.left_inv hs
  have hσ' : f (e.1.symm (e.1 y)) ∈ (chart σ).source := by rwa [hy]
  have hτ' : f (e.1.symm (e.1 y)) ∈ (chart τ).source := by rwa [hy]
  have hp : HasDerivAt (fun w i => chart σ (f (e.1.symm w)) i) _ (e.1 y) := hasDerivAt_pi.2 fun i =>
    (differentiableAt_comp_symm (mdifferentiableAt_chart_comp hf hσ i) e hs).hasDerivAt
  have hV : HasDerivAt (fun w i => v i (e.1.symm w)) _ (e.1 y) := hasDerivAt_pi.2 fun i =>
    (differentiableAt_comp_symm (hv i) e hs).hasDerivAt
  obtain ⟨D, hD, h1⟩ := exists_hasDerivAt_fderiv_apply (A := X.torusField u σ)
    (B := X.torusField u τ) (c := ξ e (e.1 y)) (contDiffAt_chart_chartMap hσ' hτ') (by
      filter_upwards [((chart σ).isOpen_inter_preimage_symm (chart τ).open_source).mem_nhds
        ⟨(chart σ).map_source hσ', by rwa [mem_preimage, (chart σ).left_inv hσ']⟩] with x hx
      have h2 := changeOfFrame_torusField u ((chart σ).map_target hx.1) hx.2
      rwa [changeOfFrame, (chart σ).right_inv hx.1] at h2) hp hV (funext fun i => by
        rw [torusField_apply, hy, ← hξ.fieldDerivative_eq σ i y hσ]
        rfl)
  have h2 (i) : fieldDerivative ξ (w i) y = (ξ e (e.1 y) • D) i := by
    refine congrArg (ξ e (e.1 y) * ·) (((hasDerivAt_pi.1 hD i).congr_of_eventuallyEq ?_).deriv)
    filter_upwards [(e.1.continuousAt_symm (e.1.map_source hs)).eventually
      (p := fun x => (w · x) = changeOfFrame σ τ (f x) (v · x)) (by rwa [hy])] with z hz
    exact congrFun hz i
  have h3 := h.self_of_nhds
  rw [funext h2, h1, h3, map_sub]
  simp only [hy]
  rw [sub_add_eq_sub_sub]
  exact congrArg (· - _) (sub_sub_cancel _ _)

/-- The image of a section under the torus is a section. -/
theorem tangentSectionAction_mem (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hξ : IsTorusField node f u ξ) {v : Fin X.numTriangles → Fin 3 → Y → ℂ}
    (hv : v ∈ tangentSections node f) :
    (fun σ i => {y | f y ∈ (chart σ).source}.indicator fun y =>
      X.torusWeight u σ (i + 1) * v σ i y - fieldDerivative ξ (v σ i) y) ∈
        tangentSections node f := by
  set w : Fin X.numTriangles → Fin 3 → Y → ℂ := fun σ i =>
    {y | f y ∈ (chart σ).source}.indicator fun y =>
      X.torusWeight u σ (i + 1) * v σ i y - fieldDerivative ξ (v σ i) y
  have hw {σ i y} (hy : f y ∈ (chart σ).source) :
      w σ i y = X.torusWeight u σ (i + 1) * v σ i y - fieldDerivative ξ (v σ i) y :=
    indicator_of_mem (s := {y | f y ∈ (chart σ).source}) hy _
  have hw' {σ i y} (hy : f y ∉ (chart σ).source) : w σ i y = 0 :=
    indicator_of_notMem (s := {y | f y ∈ (chart σ).source}) hy _
  refine ⟨fun σ i y => ⟨fun hy => ?_, hw'⟩, fun σ τ y hσ hτ => ?_, fun σ i k => ?_⟩
  · have h := eventually_mem_source hf.continuous hy
    exact ((((hv.1 σ i y).1 hy).const_smul (X.torusWeight u σ (i + 1))).sub
      (mdifferentiableAt_fieldDerivative hξ.mem_vectorFields (h.mono fun x hx =>
        (hv.1 σ i x).1 hx))).congr_of_eventuallyEq (h.mono fun x hx => hw hx)
  · have h := torusField_sub_fieldDerivative hf hξ hσ hτ (fun i => (hv.1 σ i y).1 hσ) (w := v τ) <|
      ((eventually_mem_source hf.continuous hσ).and
        (eventually_mem_source hf.continuous hτ)).mono fun x hx => hv.2.1 σ τ x hx.1 hx.2
    exact (funext fun i => hw hτ).trans (h.trans (congrArg _ (funext fun i => (hw hσ).symm)))
  · have h (y : Y) (hy : y ∈ branches node) : w σ i y = X.torusWeight u σ (i + 1) * v σ i y := by
      by_cases hσ : f y ∈ (chart σ).source
      · have h0 := hξ.eq_zero ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (chartAt ℂ y y)
          (mem_chart_target ℂ y) (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])
        rw [hw hσ, fieldDerivative, h0, zero_mul, sub_zero]
      · rw [hw' hσ, (hv.1 σ i y).2 hσ, mul_zero]
    rw [h _ (Or.inl ⟨k, rfl⟩), h _ (Or.inr ⟨k, rfl⟩), hv.2.2]

/-- The **torus on `H⁰(C, f^*TX)`**. -/
def tangentSectionAction (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hξ : IsTorusField node f u ξ) : Module.End ℂ (tangentSections node f) where
  toFun v := ⟨_, tangentSectionAction_mem hf hξ v.2⟩
  map_add' v w := Subtype.ext <| funext₂ fun σ i => funext fun y => by
    by_cases hy : f y ∈ (chart σ).source
    · have h : y ∈ {y | f y ∈ (chart σ).source} := hy
      simp only [Submodule.coe_add, Pi.add_apply, indicator_of_mem h, mul_add,
        fieldDerivative_add ξ ((v.2.1 σ i y).1 hy) ((w.2.1 σ i y).1 hy)]
      ring
    · have h : y ∉ {y | f y ∈ (chart σ).source} := hy
      simp only [Submodule.coe_add, Pi.add_apply, indicator_of_notMem h, add_zero]
  map_smul' c v := Subtype.ext <| funext₂ fun σ i => funext fun y => by
    by_cases hy : f y ∈ (chart σ).source
    · have h : y ∈ {y | f y ∈ (chart σ).source} := hy
      simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_mem h, smul_eq_mul,
        fieldDerivative_smul, RingHom.id_apply]
      ring
    · have h : y ∉ {y | f y ∈ (chart σ).source} := hy
      simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_notMem h, smul_zero]

/-- The image of a section under the torus, where the frame is defined. -/
theorem tangentSectionAction_apply (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hξ : IsTorusField node f u ξ) (v : tangentSections node f) {σ : Fin X.numTriangles} (i : Fin 3)
    {y : Y} (hy : f y ∈ (chart σ).source) :
    (tangentSectionAction hf hξ v : Fin X.numTriangles → Fin 3 → Y → ℂ) σ i y =
      X.torusWeight u σ (i + 1) * (v : Fin X.numTriangles → Fin 3 → Y → ℂ) σ i y -
        fieldDerivative ξ ((v : Fin X.numTriangles → Fin 3 → Y → ℂ) σ i) y :=
  indicator_of_mem (s := {y | f y ∈ (chart σ).source}) hy fun y =>
    X.torusWeight u σ (i + 1) * (v : Fin X.numTriangles → Fin 3 → Y → ℂ) σ i y -
      fieldDerivative ξ ((v : Fin X.numTriangles → Fin 3 → Y → ℂ) σ i) y

/-! ### Differentials -/

omit [RiemannSurface Y] in
/-- The change of frames along a map is holomorphic. -/
theorem mdifferentiableAt_changeOfFrame (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    {σ τ : Fin X.numTriangles} {y : Y} (hσ : f y ∈ (chart σ).source) (hτ : f y ∈ (chart τ).source)
    (w : Fin 3 → ℂ) (i : Fin 3) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => changeOfFrame σ τ (f x) w i) y := by
  have h1 : DifferentiableAt ℂ (fun p => fderiv ℂ (chart τ ∘ X.chartMap σ) p w i)
      (chart σ (f y)) :=
    differentiableAt_pi.1 ((((contDiffAt_chart_chartMap hσ hτ).fderiv_right (m := 1)
      le_top).differentiableAt (by norm_num)).clm_apply (differentiableAt_const w)) i
  exact h1.mdifferentiableAt.comp y
    ((mdifferentiableAt_chart (by rwa [← chart_source])).comp y (hf y))

/-- The Lie derivative of a differential that is holomorphic on an open set. -/
theorem indicator_lieDerivative_mem_formsOn {U : Set Y} (hU : IsOpen U) (hξ : ξ ∈ vectorFields Y)
    {θ : atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ formsOn U) (c : ℂ) :
    (fun e => (e.1.target ∩ e.1.symm ⁻¹' U).indicator fun z =>
      c * θ e z - lieDerivative 1 ξ θ e z) ∈ formsOn U := by
  have hO (e : atlas ℂ Y) := e.1.isOpen_inter_preimage_symm hU
  have hd {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' U) : AnalyticAt ℂ (θ e) z :=
    (hθ e e).1.analyticAt ((hO e).mem_nhds hz)
  refine fun e e' => ⟨fun z hz => ?_, fun z hz => indicator_of_notMem hz _, fun z hz => ?_⟩
  · have hξe : AnalyticAt ℂ (ξ e) z := (hξ e e).1.analyticAt (e.1.open_target.mem_nhds hz.1)
    refine (((hd hz).differentiableAt.const_mul c).sub ((hξe.mul (hd hz).deriv).differentiableAt.add
      ((hξe.deriv.differentiableAt.const_mul ((1 : ℤ) : ℂ)).mul
        (hd hz).differentiableAt))).congr_of_eventuallyEq ?_ |>.differentiableWithinAt
    filter_upwards [(hO e).mem_nhds hz] with w hw using indicator_of_mem hw _
  · have hT := symm_transition e e' hz
    by_cases hS : e'.1.symm z ∈ U
    · have h1 : (e'.1.symm.trans e.1) z ∈ e.1.target ∩ e.1.symm ⁻¹' U :=
        ⟨e.1.map_source hz.2, show e.1.symm _ ∈ _ from hT ▸ hS⟩
      have h2 := lieDerivative_transition (k := 1) hξ hz (hd h1).differentiableAt (by
        filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
        rw [zpow_one]
        exact (hθ e e').2.2 w hw)
      beta_reduce
      rw [indicator_of_mem (show z ∈ e'.1.target ∩ e'.1.symm ⁻¹' U from ⟨hz.1, hS⟩),
        indicator_of_mem h1, h2, zpow_one, (hθ e e').2.2 z hz]
      ring
    · beta_reduce
      rw [indicator_of_notMem fun h => hS h.2, indicator_of_notMem fun h => hS (hT ▸ h.2), zero_mul]

/-- The image of a differential with simple poles under the torus. Its residues are multiplied by
the weights. -/
theorem tangentPoleAction_mem {S : Set Y} (hS : S.Finite)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hξ : IsTorusField node f u ξ)
    (h0 : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∈ S → ξ e z = 0)
    {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ tangentPoleForms S f) :
    (fun σ i e => (e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)).indicator
      fun z => -X.torusWeight u σ (i + 1) * θ σ i e z - lieDerivative 1 ξ (θ σ i) e z) ∈
        tangentPoleForms S f ∧
    ∀ σ i, ∀ p ∈ S, f p ∈ (chart σ).source → ∀ r, HasSimpleResidue (θ σ i) p r →
      HasSimpleResidue (fun e => (e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)).indicator
        fun z => -X.torusWeight u σ (i + 1) * θ σ i e z - lieDerivative 1 ξ (θ σ i) e z) p
          (-X.torusWeight u σ (i + 1) * r) := by
  have hO (σ : Fin X.numTriangles) : IsOpen (f ⁻¹' (chart σ).source \ S) :=
    ((chart σ).open_source.preimage hf.continuous).sdiff hS.isClosed
  set η : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ := fun σ i e =>
    (e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)).indicator fun z =>
      -X.torusWeight u σ (i + 1) * θ σ i e z - lieDerivative 1 ξ (θ σ i) e z
  have hη {σ i e z} (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)) :
      η σ i e z = -X.torusWeight u σ (i + 1) * θ σ i e z - lieDerivative 1 ξ (θ σ i) e z :=
    indicator_of_mem hz _
  have hη' {σ i} {e : atlas ℂ Y} {z}
      (hz : z ∉ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)) : η σ i e z = 0 :=
    indicator_of_notMem hz _
  have hres (σ i) (p) (hp : p ∈ S) (hσ : f p ∈ (chart σ).source) (r)
      (hr : HasSimpleResidue (θ σ i) p r) :
      HasSimpleResidue (η σ i) p (-X.torusWeight u σ (i + 1) * r) := by
    set e : atlas ℂ Y := ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
    have hs : p ∈ e.1.source := mem_chart_source ℂ p
    have hev : ∀ᶠ z in 𝓝[≠] e.1 p,
        z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S) := by
      filter_upwards [eventually_symm_notMem hS p, nhdsWithin_le_nhds
        ((e.1.continuousAt_symm (e.1.map_source hs)).eventually
          (p := fun x => f x ∈ (chart σ).source) (by
            rw [e.1.left_inv hs]; exact eventually_mem_source hf.continuous hσ))] with z hz hzσ
      exact ⟨hz.1, hzσ, hz.2⟩
    have h1 := (hr.smul (-X.torusWeight u σ (i + 1))).add ((hr.lieDerivative (k := 1) (v := ξ)
      (hev.mono fun z hz => (hθ.1 σ i e e).1.differentiableAt
        ((e.1.isOpen_inter_preimage_symm (hO σ)).mem_nhds hz))
      ((hξ.mem_vectorFields e e).1.analyticAt (e.1.open_target.mem_nhds (e.1.map_source hs)))
      (h0 e _ (e.1.map_source hs) (by rwa [e.1.left_inv hs]))).smul (-1))
    rw [Int.cast_one, sub_self, zero_mul, zero_mul, mul_zero, add_zero] at h1
    refine Filter.Tendsto.congr' (hev.mono fun z hz => ?_) h1
    change _ = (z - e.1 p) * η σ i e z
    rw [hη hz]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨fun σ i => indicator_lieDerivative_mem_formsOn (hO σ) hξ.mem_vectorFields (hθ.1 σ i) _,
    fun σ τ e z hz hσ hτ w => ?_, fun σ i x hx hσ => ?_⟩, hres⟩
  · by_cases hb : e.1.symm z ∈ S
    · simp only [hη' (σ := σ) fun h => h.2.2 hb, hη' (σ := τ) fun h => h.2.2 hb, zero_mul]
    have hzσ : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S) :=
      ⟨hz, hσ, hb⟩
    have hzτ : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart τ).source \ S) :=
      ⟨hz, hτ, hb⟩
    have hd {σ i} (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)) :
        HasDerivAt (θ σ i e) (deriv (θ σ i e) z) z :=
      ((hθ.1 σ i e e).1.differentiableAt
        ((e.1.isOpen_inter_preimage_symm (hO σ)).mem_nhds hz)).hasDerivAt
    -- the derivative of the change of frames
    set g : Fin 3 → Y → ℂ := fun i x => changeOfFrame σ τ (f x) w i
    have hg (i) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g i) (e.1.symm z) :=
      mdifferentiableAt_changeOfFrame hf hσ hτ w i
    have hg' (i) : HasDerivAt (fun x => g i (e.1.symm x)) (deriv (g i ∘ e.1.symm) z) z := by
      have h := (differentiableAt_comp_symm (hg i) e (e.1.map_target hz)).hasDerivAt
      rwa [e.1.right_inv hz] at h
    have h1 := torusField_sub_fieldDerivative hf hξ hσ hτ (v := fun i _ => w i) (w := g)
      (fun i => mdifferentiableAt_const) (.of_forall fun x => rfl)
    have h2 (i) : ξ e z * deriv (g i ∘ e.1.symm) z = X.torusWeight u τ (i + 1) * g i (e.1.symm z) -
        changeOfFrame σ τ (f (e.1.symm z)) (X.torusField u σ w) i := by
      have h3 := congrFun h1 i
      have h4 : (fun i => fieldDerivative ξ (fun _ : Y => w i) (e.1.symm z)) = 0 :=
        funext fun i => by simp [fieldDerivative, Function.comp_def]
      rw [h4, sub_zero, Pi.sub_apply, torusField_apply,
        fieldDerivative_eq hξ.mem_vectorFields (hg i) e (e.1.map_target hz), e.1.right_inv hz] at h3
      rw [← h3]
      ring
    have h3 := hθ.2.1 σ τ e z hz hσ hτ w
    have h4 := hθ.2.1 σ τ e z hz hσ hτ (X.torusField u σ w)
    have h5 : ∑ i, deriv (θ σ i e) z * w i = ∑ i, (deriv (θ τ i e) z * g i (e.1.symm z) +
        θ τ i e z * deriv (g i ∘ e.1.symm) z) := by
      refine (HasDerivAt.fun_sum fun i _ => (hd hzσ).mul_const (w i)).unique
        ((HasDerivAt.fun_sum fun i _ => (hd hzτ).fun_mul (hg' i)).congr_of_eventuallyEq ?_)
      filter_upwards [(e.1.isOpen_inter_preimage_symm (hO σ)).mem_nhds hzσ,
        (e.1.isOpen_inter_preimage_symm (hO τ)).mem_nhds hzτ] with x hxσ hxτ
      exact hθ.2.1 σ τ e x hxσ.1 hxσ.2.1 hxτ.2.1 w
    have h6 (i) : changeOfFrame σ τ (f (e.1.symm z)) w i = g i (e.1.symm z) := rfl
    simp only [hη hzσ, hη hzτ, lieDerivative, Int.cast_one, Fin.sum_univ_three, h6,
      torusField_apply] at h3 h4 h5 ⊢
    linear_combination -h4 - ξ e z * h5 - deriv (ξ e) z * h3 - θ τ 0 e z * h2 0 -
      θ τ 1 e z * h2 1 - θ τ 2 e z * h2 2
  · obtain ⟨r, hr⟩ := hθ.2.2 σ i x hx hσ
    exact ⟨_, hres σ i x hx hσ r hr⟩

/-- The **torus on the differentials with values in `f^*T^*X`** and simple poles in a set `S` that
it fixes. -/
def tangentPoleAction {S : Set Y} (hS : S.Finite) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hξ : IsTorusField node f u ξ)
    (h0 : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∈ S → ξ e z = 0) :
    Module.End ℂ (tangentPoleForms S f) where
  toFun θ := ⟨_, (tangentPoleAction_mem hS hf hξ h0 θ.2).1⟩
  map_add' θ η := Subtype.ext <| funext₂ fun σ i => funext₂ fun e z => by
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)
    · have hd (ζ : tangentPoleForms S f) : DifferentiableAt ℂ (ζ.1 σ i e) z :=
        (ζ.2.1 σ i e e).1.differentiableAt ((e.1.isOpen_inter_preimage_symm
          (((chart σ).open_source.preimage hf.continuous).sdiff hS.isClosed)).mem_nhds hz)
      simp only [Submodule.coe_add, Pi.add_apply, indicator_of_mem hz,
        lieDerivative_add (.inr ⟨hd θ, hd η⟩)]
      ring
    · simp only [Submodule.coe_add, Pi.add_apply, indicator_of_notMem hz, add_zero]
  map_smul' c θ := Subtype.ext <| funext₂ fun σ i => funext₂ fun e z => by
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)
    · simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_mem hz, lieDerivative_smul,
        smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_notMem hz, smul_zero]

/-- The image of a differential with poles under the torus, where its coefficients are
holomorphic. -/
theorem tangentPoleAction_apply {S : Set Y} (hS : S.Finite)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hξ : IsTorusField node f u ξ)
    (h0 : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∈ S → ξ e z = 0) (θ : tangentPoleForms S f)
    {σ : Fin X.numTriangles} (i : Fin 3) {e : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)) :
    (tangentPoleAction hS hf hξ h0 θ).1 σ i e z =
      -X.torusWeight u σ (i + 1) * θ.1 σ i e z - lieDerivative 1 ξ (θ.1 σ i) e z :=
  indicator_of_mem hz fun z => -X.torusWeight u σ (i + 1) * θ.1 σ i e z -
    lieDerivative 1 ξ (θ.1 σ i) e z

/-- The torus multiplies the residues by the weights. -/
theorem hasSimpleResidue_tangentPoleAction {S : Set Y} (hS : S.Finite)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hξ : IsTorusField node f u ξ)
    (h0 : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∈ S → ξ e z = 0) (θ : tangentPoleForms S f)
    {σ : Fin X.numTriangles} {i : Fin 3} {p : Y} (hp : p ∈ S) (hσ : f p ∈ (chart σ).source) {r : ℂ}
    (hr : HasSimpleResidue (θ.1 σ i) p r) :
    HasSimpleResidue ((tangentPoleAction hS hf hξ h0 θ).1 σ i) p
      (-X.torusWeight u σ (i + 1) * r) :=
  (tangentPoleAction_mem hS hf hξ h0 θ.2).2 σ i p hp hσ r hr

/-- The image of a differential under the torus is a differential. -/
theorem tangentFormAction_mem [Finite κ] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (node k).1 = f (node k).2) (hξ : IsTorusField node f u ξ)
    {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ tangentForms node f) :
    (fun σ i e => (e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ branches node)).indicator
      fun z => -X.torusWeight u σ (i + 1) * θ σ i e z - lieDerivative 1 ξ (θ σ i) e z) ∈
        tangentForms node f := by
  obtain ⟨h1, h2⟩ := tangentPoleAction_mem ((finite_range _).union (finite_range _)) hf hξ
    hξ.eq_zero hθ.1
  refine ⟨h1, fun σ i k hσ => ?_⟩
  obtain ⟨r, h3, h4⟩ := hθ.2 σ i k hσ
  refine ⟨-X.torusWeight u σ (i + 1) * r, h2 σ i _ (.inl ⟨k, rfl⟩) hσ r h3, ?_⟩
  rw [← mul_neg]
  exact h2 σ i _ (.inr ⟨k, rfl⟩) (hn k ▸ hσ) _ h4

omit [RiemannSurface Y] in
/-- The regular differentials have simple poles at the branches of the nodes. -/
theorem tangentForms_le : tangentForms node f ≤ tangentPoleForms (branches node) f :=
  fun _ h => h.1

/-- The **torus on the regular differentials with values in `f^*T^*X`**. -/
def tangentFormAction [Finite κ] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (node k).1 = f (node k).2) (hξ : IsTorusField node f u ξ) :
    Module.End ℂ (tangentForms node f) :=
  (Submodule.subtype _ ∘ₗ tangentPoleAction ((finite_range _).union (finite_range _)) hf hξ
    hξ.eq_zero ∘ₗ Submodule.inclusion tangentForms_le).codRestrict _
      fun θ => tangentFormAction_mem hf hn hξ θ.2

/-- The image of a differential under the torus, where its coefficients are holomorphic. -/
theorem tangentFormAction_apply [Finite κ] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (node k).1 = f (node k).2) (hξ : IsTorusField node f u ξ)
    (θ : tangentForms node f) {σ : Fin X.numTriangles} (i : Fin 3) {e : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ branches node)) :
    (tangentFormAction hf hn hξ θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) σ i e z =
      -X.torusWeight u σ (i + 1) *
          (θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) σ i e z -
        lieDerivative 1 ξ ((θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) σ i) e z :=
  indicator_of_mem hz fun z => -X.torusWeight u σ (i + 1) *
      (θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) σ i e z -
    lieDerivative 1 ξ ((θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) σ i) e z

/-- The **torus on `H¹(C, f^*TX)`**, the dual of the space of the regular differentials with values
in `f^*T^*X`. -/
def tangentObstructionAction [Finite κ] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (node k).1 = f (node k).2) (hξ : IsTorusField node f u ξ) :
    Module.End ℂ (Module.Dual ℂ (tangentForms node f)) :=
  -(tangentFormAction hf hn hξ).dualMap

end GromovWitten.ToricTriangulation
