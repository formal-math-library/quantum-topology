/-
Connections and adjoint forms moved by an automorphism of the bundle.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherNotions.NahmPole.Automorphism

/-!
# Automorphisms acting on connections

An automorphism `h` of a bundle moves a connection `A` to `h⁻¹ A h + h⁻¹ dh` and an adjoint one-form
`η` to `h⁻¹ η h`.

## Main definitions

* `FurtherNotions.NahmPole.gauged`: the value `k α f + k df`.
* `FurtherNotions.NahmPole.movedConnection`: the moved connection.
* `FurtherNotions.NahmPole.movedAdjointForm`: the moved adjoint one-form.
-/

open Set Filter Gauge
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The Leibniz rule for the differentials of functions with values in an algebra. -/
theorem mvfderiv_mul_apply {p q : M → 𝔸} {x : M} (hp : MDifferentiableAt I 𝓘(ℝ, 𝔸) p x)
    (hq : MDifferentiableAt I 𝓘(ℝ, 𝔸) q x) (v : TangentSpace I x) :
    mvfderiv I (fun y => p y * q y) x v = p x * mvfderiv I q x v + mvfderiv I p x v * q x :=
  DFunLike.congr_fun (hp.hasMFDerivAt.mul' hq.hasMFDerivAt).mfderiv v

/-- The value `k α f + k df` at a point of a connection form with the value `α` in the gauge `f`
with inverse `k`. -/
def gauged (f : M → 𝔸) (k : 𝔸) (x : M) (v : TangentSpace I x) (α : 𝔸) : 𝔸 :=
  k * α * f x + k * mvfderiv I f x v

/-- A gauge followed by another is their product. -/
theorem gauged_gauged {f g : M → 𝔸} {k l : 𝔸} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x) (hk : k * f x = 1) (v : TangentSpace I x) (α : 𝔸) :
    gauged g l x v (gauged f k x v α) = gauged (fun y => f y * g y) (l * k) x v α := by
  have h : l * k * (f x * mvfderiv I g x v) = l * mvfderiv I g x v := by
    rw [mul_assoc, ← mul_assoc k, hk, one_mul]
  simp only [gauged, mvfderiv_mul_apply hf hg, mul_add, h]
  noncomm_ring

/-- Gauges equal near a point give the same form there. -/
theorem gauged_congr {f g : M → 𝔸} {k : 𝔸} {x : M} (h : f =ᶠ[𝓝 x] g) (v : TangentSpace I x)
    (α : 𝔸) : gauged f k x v α = gauged g k x v α := by
  have h1 : mvfderiv I f x v = mvfderiv I g x v :=
    DFunLike.congr_fun (h.mfderiv_eq (I := I) (I' := 𝓘(ℝ, 𝔸))) v
  rw [gauged, gauged, h1, h.eq_of_nhds]

variable [IsManifold I ∞ M]

/-- The differential of a smooth function is a smooth one-form. -/
theorem contDiffWithinAt_formInChartB_differential {f : M → 𝔸} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ f y) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x fun x =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) 𝔸 (0 : Fin 1)
        (show TangentSpace I x →L[ℝ] 𝔸 from mfderiv I 𝓘(ℝ, 𝔸) f x)) (range I)
      (extChartAt I x x) := by
  let η : (y : 𝔸) → TangentSpace 𝓘(ℝ, 𝔸) y [⋀^Fin 1]→L[ℝ] 𝔸 := fun y =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, 𝔸) y) 𝔸 (0 : Fin 1)
      (ContinuousLinearMap.id ℝ 𝔸)
  refine Manifold.contDiffWithinAt_formInChart_pullback hf (η := η) ?_
  rw [Manifold.formInChart_modelSpace (I := 𝓘(ℝ, 𝔸)) (f x) η]
  exact contDiffWithinAt_const (c := ContinuousAlternatingMap.ofSubsingleton ℝ 𝔸 𝔸 (0 : Fin 1)
    (ContinuousLinearMap.id ℝ 𝔸))

/-- Smooth linear images of smooth one-forms are smooth. -/
theorem contDiffWithinAt_formInChartB_comp {L : M → 𝔸 →L[ℝ] 𝔸} {x : M}
    {η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] 𝔸}
    (hL : ContMDiffAt I 𝓘(ℝ, 𝔸 →L[ℝ] 𝔸) ∞ L x)
    (hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x η) (range I) (extChartAt I x x)) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (V := 𝔸) (k := 1) I x fun y =>
      (L y).compContinuousAlternatingMap (η y)) (range I) (extChartAt I x x) :=
  (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E 𝔸 𝔸 (Fin 1)).contDiff
    (n := ∞)).comp_contDiffWithinAt (contMDiffAt_iff.1 hL).2).clm_apply hη

variable {G : Submonoid 𝔸} {Q : MatrixBundle.{w} I M G}

/-- A form smooth over a member of the cover is smooth in the chart at each of its points. -/
theorem contDiffWithinAt_of_chartDomain {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸} {i : Q.ι}
    (hη : ∀ x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ η) (Q.chartDomain i x₀)) {x : M}
    (hx : x ∈ Q.baseSet i) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x η) (range I) (extChartAt I x x) := by
  have hx' : (extChartAt I x).symm (extChartAt I x x) ∈ Q.baseSet i := by rwa [extChartAt_to_inv]
  refine (hη x _ ⟨mem_extChartAt_target x, hx'⟩).mono_of_mem_nhdsWithin
    (inter_mem (extChartAt_target_mem_nhdsWithin x) ?_)
  exact nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
    ((Q.isOpen_baseSet i).mem_nhds hx'))

/-- The derivatives at `1` of curves in `G` lie in the span of its Lie algebra, which is the Lie
algebra itself. -/
structure HasCurves (G : Submonoid 𝔸) : Prop where
  span : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), X ∈ lieAlgebra G
  deriv : ∀ (γ : ℝ → 𝔸) (X : 𝔸), HasDerivAt γ X 0 → γ 0 = 1 → (∀ᶠ s in 𝓝 0, γ s ∈ G) →
    X ∈ Submodule.span ℝ (lieAlgebra G)

omit [IsManifold I ∞ M] in
/-- For a function `f` with values in the group the form `f⁻¹ df` has values in the Lie algebra. -/
theorem inverse_mul_mfderiv_mem [BoundarylessManifold I M]
    (hG : HasCurves G) {f : M → 𝔸} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x) (hmem : ∀ᶠ y in 𝓝 x, f y ∈ G)
    (hu : IsUnit (f x)) (hi : Ring.inverse (f x) ∈ G) (v : TangentSpace I x) :
    Ring.inverse (f x) * (show 𝔸 from mfderiv I 𝓘(ℝ, 𝔸) f x v) ∈
      Submodule.span ℝ (lieAlgebra G) := by
  have hint : range I ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  let L : E →L[ℝ] 𝔸 := mfderiv I 𝓘(ℝ, 𝔸) f x
  let v' : E := v
  set z := extChartAt I x x with hz
  have hd : HasFDerivAt (f ∘ (extChartAt I x).symm) L z := hf.hasMFDerivAt.2.hasFDerivAt hint
  have hl : HasDerivAt (fun s : ℝ => z + s • v') v' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add z
  have hx : (extChartAt I x).symm (z + (0 : ℝ) • v') = x := by simp [hz]
  refine hG.deriv (fun s => Ring.inverse (f x) * (f ∘ (extChartAt I x).symm) (z + s • v')) _
    ((hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).const_mul _) ?_ ?_
  · simp only [Function.comp_apply, hx, Ring.inverse_mul_cancel _ hu]
  have hc : ContinuousAt (fun s : ℝ => (extChartAt I x).symm (z + s • v')) 0 :=
    (continuousAt_extChartAt_symm x).comp_of_eq hl.continuousAt (by simp [hz])
  filter_upwards [hc.preimage_mem_nhds (by rw [hx]; exact hmem)] with s hs
  exact mul_mem hi hs

/-- The value of the pull-back of a connection under an automorphism. -/
theorem pullbackForm_apply (h : Q.IsomorphismOn Q univ) (A : Q.Connection) (i : Q.ι) (x : M)
    (v : TangentSpace I x) : h.pullbackForm A i i x ![v] =
      gauged (h.toFun i i) (Ring.inverse (h.toFun i i x)) x v (A.form i x ![v]) := by
  have hv : ![v] = fun _ : Fin 1 => v := funext fun k => by rw [Subsingleton.elim k 0]; rfl
  rw [gauged, hv, mul_assoc]
  rfl

open scoped Classical in
/-- The local form of the connection moved by an automorphism of the bundle. -/
def movedForm (h : Q.IsomorphismOn Q univ) (A : Q.Connection) (i : Q.ι) (x : M) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 :=
  if x ∈ Q.baseSet i then h.pullbackForm A i i x else 0

open scoped Classical in
/-- The local form of the adjoint one-form moved by an automorphism of the bundle. -/
def movedAdjoint (h : Q.IsomorphismOn Q univ) (η : Q.adjointForms 1) (i : Q.ι) (x : M) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 :=
  if x ∈ Q.baseSet i then
    ((ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse (h.toFun i i x))).comp
      ((ContinuousLinearMap.mul ℝ 𝔸).flip (h.toFun i i x))).compContinuousAlternatingMap (η.1 i x)
  else 0

/-- The value of a moved form. -/
theorem movedForm_apply (h : Q.IsomorphismOn Q univ) (A : Q.Connection) {i : Q.ι} {x : M}
    (hx : x ∈ Q.baseSet i) (v : TangentSpace I x) :
    movedForm h A i x ![v] =
      gauged (h.toFun i i) (Ring.inverse (h.toFun i i x)) x v (A.form i x ![v]) := by
  rw [movedForm, if_pos hx, pullbackForm_apply]

/-- The moved forms obey the rule of change. -/
theorem movedForm_compatible (h : Q.IsomorphismOn Q univ) (A : Q.Connection) (i j : Q.ι) {x : M}
    (hx : x ∈ Q.baseSet i ∩ Q.baseSet j) (v : TangentSpace I x) :
    movedForm h A j x ![v] =
      gauged (Q.transition i j) (Q.transition j i x) x v (movedForm h A i x ![v]) := by
  have hn : Q.baseSet i ∩ Q.baseSet j ∈ 𝓝 x :=
    ((Q.isOpen_baseSet i).inter (Q.isOpen_baseSet j)).mem_nhds hx
  have hd : ∀ a, x ∈ Q.baseSet a → MDifferentiableAt I 𝓘(ℝ, 𝔸) (h.toFun a a) x := fun a ha =>
    ((h.smoothOn a a).contMDiffAt
      (by simpa using (Q.isOpen_baseSet a).mem_nhds ha)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) (Q.transition i j) x :=
    ((Q.contMDiffOn_transition i j).contMDiffAt hn).mdifferentiableAt (by simp)
  have hA : A.form j x ![v] = gauged (Q.transition i j) (Q.transition j i x) x v
      (A.form i x ![v]) := A.compatible i j x hx v
  rw [movedForm_apply h A hx.2, movedForm_apply h A hx.1, hA,
    gauged_gauged hg (hd j hx.2) (transition_inverse j i hx.symm),
    gauged_gauged (hd i hx.1) hg (Ring.inverse_mul_cancel _ (h.isUnit i i x (by simpa using hx.1))),
    gauged_congr (mem_of_superset hn fun y hy => (transition_mul_toFun h i j hy).1),
    (transition_mul_toFun h i j hx).2]

variable [CompleteSpace 𝔸]

section Smooth

variable (h : Q.IsomorphismOn Q univ) (i : Q.ι) {x : M}

/-- The multiplications by the values of an automorphism and of its inverse are smooth. -/
theorem contMDiffAt_conj (hx : x ∈ Q.baseSet i) :
    ContMDiffAt I 𝓘(ℝ, 𝔸 →L[ℝ] 𝔸) ∞
        (fun y => ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse (h.toFun i i y))) x ∧
      ContMDiffAt I 𝓘(ℝ, 𝔸 →L[ℝ] 𝔸) ∞
        (fun y => (ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse (h.toFun i i y))).comp
          ((ContinuousLinearMap.mul ℝ 𝔸).flip (h.toFun i i y))) x := by
  obtain ⟨h1, h2⟩ := contMDiffAt_toFun h hx
  have h3 := (ContinuousLinearMap.mul ℝ 𝔸).contDiff.contMDiff.contMDiffAt.comp x h2
  exact ⟨h3, h3.clm_comp
    ((ContinuousLinearMap.mul ℝ 𝔸).flip.contDiff.contMDiff.contMDiffAt.comp x h1)⟩

/-- The moved forms are smooth. -/
theorem contDiffOn_movedForm (A : Q.Connection) (x₀ : M) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ (movedForm h A i)) (Q.chartDomain i x₀) := by
  intro z hz
  refine (Manifold.contDiffWithinAt_formInChart x₀ hz.1 ?_).mono
    fun w hw => extChartAt_target_subset_range x₀ hw.1
  set x := (extChartAt I x₀).symm z
  have hx : x ∈ Q.baseSet i := hz.2
  have hn := (Q.isOpen_baseSet i).mem_nhds hx
  have hA := contDiffWithinAt_of_chartDomain (A.smoothOn i) hx
  have h1 := contDiffWithinAt_formInChartB_comp (contMDiffAt_conj h i hx).2 hA
  have h2 := contDiffWithinAt_formInChartB_comp (contMDiffAt_conj h i hx).1
    (contDiffWithinAt_formInChartB_differential
      (mem_of_superset hn fun y hy => (contMDiffAt_toFun h hy).1))
  have h3 := h1.add h2
  have he := Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
    (η := movedForm h A i) (η' := h.pullbackForm A i i) (by
      rw [extChartAt_to_inv]
      exact mem_of_superset hn fun y hy => if_pos hy)
  exact h3.congr_of_eventuallyEq he (he.self_of_nhdsWithin (mem_range_self _))

/-- The moved adjoint forms are smooth. -/
theorem contDiffOn_movedAdjoint (η : Q.adjointForms 1) (x₀ : M) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ (movedAdjoint h η i)) (Q.chartDomain i x₀) := by
  intro z hz
  refine (Manifold.contDiffWithinAt_formInChart x₀ hz.1 ?_).mono
    fun w hw => extChartAt_target_subset_range x₀ hw.1
  set x := (extChartAt I x₀).symm z
  have hx : x ∈ Q.baseSet i := hz.2
  have h1 := contDiffWithinAt_formInChartB_comp (contMDiffAt_conj h i hx).2
    (contDiffWithinAt_of_chartDomain (η.2.1 i) hx)
  have he := Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
    (η := movedAdjoint h η i) (η' := fun y =>
      ((ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse (h.toFun i i y))).comp
        ((ContinuousLinearMap.mul ℝ 𝔸).flip (h.toFun i i y))).compContinuousAlternatingMap
          (η.1 i y)) (by
      rw [extChartAt_to_inv]
      exact mem_of_superset ((Q.isOpen_baseSet i).mem_nhds hx) fun y hy => if_pos hy)
  exact h1.congr_of_eventuallyEq he (he.self_of_nhdsWithin (mem_range_self _))

end Smooth

/-- The connection moved by an automorphism of the bundle. -/
def movedConnection [BoundarylessManifold I M] (hG : HasCurves G) (h : Q.IsomorphismOn Q univ)
    (A : Q.Connection) : Q.Connection where
  form := movedForm h A
  smoothOn i x₀ := contDiffOn_movedForm h i A x₀
  mem_lieAlgebra i x hx v := by
    have hv : v = ![v 0] := funext fun k => by rw [Subsingleton.elim k 0]; rfl
    have hn := (Q.isOpen_baseSet i).mem_nhds hx
    have hx' : x ∈ Q.baseSet i ∩ Q.baseSet i ∩ univ := by simpa using hx
    rw [hv, movedForm_apply h A hx]
    exact hG.span _ (add_mem
      (conj_toFun_mem h hx (Submodule.subset_span (A.mem_lieAlgebra i x hx _)))
      (inverse_mul_mfderiv_mem hG (((contMDiffAt_toFun h hx).1).mdifferentiableAt (by simp))
        (mem_of_superset hn fun y hy => h.mem i i y (by simpa using hy)) (h.isUnit i i x hx')
        (h.inverse_mem i i x hx') _))
  form_eq_zero i x hx := if_neg hx
  compatible i j x hx v := movedForm_compatible h A i j hx v

/-- The adjoint one-form moved by an automorphism of the bundle. -/
def movedAdjointForm (h : Q.IsomorphismOn Q univ) (η : Q.adjointForms 1) : Q.adjointForms 1 :=
  ⟨movedAdjoint h η, fun i => contDiffOn_movedAdjoint h i η, fun i x v => by
    by_cases hx : x ∈ Q.baseSet i
    · rw [movedAdjoint, if_pos hx]
      simpa [mul_assoc] using conj_toFun_mem h hx (η.2.2.1 i x v)
    · rw [movedAdjoint, if_neg hx]
      exact zero_mem _, fun i x hx => if_neg hx, fun i j x hx v => by
    obtain ⟨h1, h2⟩ := transition_mul_toFun h i j hx
    rw [movedAdjoint, movedAdjoint, if_pos hx.1, if_pos hx.2]
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply]
    rw [η.2.2.2.2 i j x hx v, mul_assoc _ (Q.transition i j x), h1, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, h2]
    simp only [mul_assoc]⟩

end FurtherNotions.NahmPole

end
