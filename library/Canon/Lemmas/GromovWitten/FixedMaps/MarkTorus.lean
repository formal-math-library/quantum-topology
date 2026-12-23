/-
Differentials with poles at marked points on which the torus acts by a weight.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyFormAction
import Canon.Lemmas.GromovWitten.FixedMaps.MarkParts

/-!
# The torus on the parts of a differential with poles at marked points

The torus leaves the curves at the vertices of a fixed stable map alone, and it moves the covers.
So it multiplies a differential by the weight of the fibre over `0` if this is a multiple of
`dz / z` on every cover and zero on the curves over `∞`.

## Main results

* `GromovWitten.FixedMaps.AssembledMap.pullForm_curve_markAction`: the torus on a curve.
* `GromovWitten.FixedMaps.AssembledMap.pullForm_cover_markAction`: the torus on a cover.
* `GromovWitten.FixedMaps.AssembledMap.markAction_eq_smul`: the differentials.
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.AssembledMap

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  (A : AssembledMap Γ m) {l : ℤ} (t w : ℂ)
  (θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map))

/-- **The torus on the curve of a vertex** acts by the weight of the frame. -/
theorem pullForm_curve_markAction {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    {x : (A.part v).carrier} (hx : x ∉ range (specialPoint (A.part v))) :
    pullForm (A.curve v) ((A.markAction t w l θ).1 v.isRight) ⟨_, chart_mem_atlas ℂ x⟩
        (chartAt ℂ x x) =
      frameWeight t w l v.isRight * pullForm (A.curve v) (θ.1 v.isRight) ⟨_, chart_mem_atlas ℂ x⟩
        (chartAt ℂ x x) := by
  obtain ⟨h1, h2, h3⟩ := A.isAssembly.curve v hv
  set E : atlas ℂ (A.part v).carrier := ⟨_, chart_mem_atlas ℂ x⟩
  have hEx : E.1.symm (chartAt ℂ x x) = x := E.1.left_inv (mem_chart_source ℂ x)
  refine (pullForm_congr (θ' := frameWeight t w l v.isRight • θ.1 v.isRight)
    fun E' hE' => ?_).trans (congrFun (congrFun (map_smul (pullForm (A.curve v)) _ _) E) _)
  rw [hEx] at hE' ⊢
  have h4 : A.torusField t E' =ᶠ[𝓝 (E'.1 (A.curve v x))] fun _ => 0 := by
    filter_upwards [(E'.1.continuousAt_symm (E'.1.map_source hE')).preimage_mem_nhds
      (h2.isOpen_range.mem_nhds (by rw [E'.1.left_inv hE']; exact ⟨_, rfl⟩))] with w hw
    obtain ⟨y, hy⟩ := hw
    exact (A.isRotation t).eq_zero E' w fun k ⟨z, hz⟩ =>
      A.isAssembly.curve_ne_cover hv y k z (hy.trans hz.symm)
  refine (markAction_apply A.map.mdifferentiable A.map.toFun_node (finite_range _)
    (A.isTorusField t) (A.torusField_mem t) w θ ⟨E'.1.map_source hE', ?_⟩).trans ?_
  · rw [mem_preimage, E'.1.left_inv hE']
    exact not_or.2 ⟨A.curve_notMem_poles hv hx, (h3 _).trans_ne (endPoint_ne_framePole _)⟩
  · rw [lieDerivative, h4.deriv_eq, h4.self_of_nhds, deriv_const, zero_mul, mul_zero, zero_mul,
      add_zero, sub_zero]
    rfl

/-- **The torus on a cover** of degree `d` acts by the field `(t / d) z ∂/∂z`. -/
theorem pullForm_cover_markAction (k : Fin e) {F : ℂ → ℂ}
    (hF : ∀ z ≠ 0, pullForm (A.cover k) (θ.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z = F z)
    {z : ℂ} (hz : z ≠ 0) :
    pullForm (A.cover k) ((A.markAction t w l θ).1 false) ⟨chartZero, chartZero_mem_atlas⟩ z =
      w * F z - t / (Γ.degree k : ℕ) * (z * deriv F z + F z) := by
  obtain ⟨h1, h2, h3⟩ := A.isAssembly.cover k
  set J : ℂ → A.map.curve.carrier := A.cover k ∘ chartZero.symm
  have hp (η : atlas ℂ A.map.curve.carrier → ℂ → ℂ) (z : ℂ) :
      pullForm (A.cover k) η ⟨chartZero, chartZero_mem_atlas⟩ z = tensorAlong 1 J η z := by
    rw [pullForm_apply]
    exact indicator_of_mem (by rw [chartZero_target]; trivial) _
  have hξJ : tensorAlong (-1) J (A.torusField t) = fun z => t / (Γ.degree k : ℕ) * z :=
    funext fun z => by
      have h := congrFun (congrFun ((A.isTorusField t).tensorMap_cover h1 h2 A.map.mdifferentiable
        (Γ.degree_pos k).ne' h3) ⟨chartZero, chartZero_mem_atlas⟩) z
      rw [sphereField_zero, zero_add, zero_mul, add_zero] at h
      refine Eq.trans ?_ h
      refine (indicator_of_mem (s := _ ∩ _) ⟨by rw [chartZero_target]; trivial, ?_⟩ _).symm
      simp
  have hJ : ∀ w ∈ univ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w := fun w _ => (h1 _).comp w
    (mdifferentiableAt_atlas_symm chartZero_mem_atlas (by rw [chartZero_target]; trivial))
  have hJz : J z ∉ branches A.map.curve.node ∪ discMarks A.map := by
    rintro (h | h)
    · obtain ⟨s, hs⟩ := A.isAssembly.exists_eq_endPoint h
      cases s
      exacts [hz (OnePoint.coe_injective hs), OnePoint.coe_ne_infty z hs]
    · exact hz (OnePoint.coe_injective (A.eq_zero_of_cover_mem_discMarks h))
  have hJp : A.map.toFun (J z) ≠ framePole false :=
    (h3 z).trans_ne (OnePoint.coe_ne_infty _)
  set E : atlas ℂ A.map.curve.carrier := ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩
  have hE : J z ∈ E.1.source := mem_chart_source ℂ (J z)
  have hEz : E.1.symm (E.1 (J z)) = J z := E.1.left_inv hE
  have h4 := tensorAlong_lieDerivative (k := 1) (z := z) (A.isTorusField t).mem_vectorFields
    (.of_forall (isTensorAt_of_mem_formsOn (θ.2.1 false))) (.of_forall fun w => hJ w trivial)
    (deriv_chart_comp_ne_zero (e := E) isOpen_univ trivial hJ (fun w _ w' _ hw =>
      OnePoint.coe_injective (h2.injective hw)) hE)
    (analyticAt_of_mem_markForms A.map.mdifferentiable.continuous (finite_range _) θ.2
      (E.1.map_source hE) (by rwa [hEz]) (by rwa [hEz])).differentiableAt
  have h5 : tensorAlong 1 J (θ.1 false) =ᶠ[𝓝 z] F :=
    (eventually_ne_nhds hz).mono fun z hz => (hp _ z).symm.trans (hF z hz)
  rw [hξJ, h5.deriv_eq, h5.self_of_nhds] at h4
  have h6 : tensorAlong 1 J ((A.markAction t w l θ).1 false) z =
      w * tensorAlong 1 J (θ.1 false) z -
        tensorAlong 1 J (lieDerivative 1 (A.torusField t) (θ.1 false)) z :=
    (congrArg (· * _) (markAction_apply A.map.mdifferentiable A.map.toFun_node (finite_range _)
      (A.isTorusField t) (A.torusField_mem t) w θ ⟨E.1.map_source hE, by
        rw [mem_preimage, hEz]; exact not_or.2 ⟨hJz, hJp⟩⟩)).trans (by
          rw [sub_mul, mul_assoc]
          rfl)
  rw [hp, h6, h4, h5.self_of_nhds]
  simp only [deriv_const_mul_id']
  push_cast
  ring

/-- **The torus multiplies a differential by the weight of the fibre over `0`** if this is a
multiple of `dz / z` on every cover and zero on the curves over `∞`. -/
theorem markAction_eq_smul (c : Fin e → ℂ)
    (hc : ∀ k, ∀ z ≠ 0, pullForm (A.cover k) (θ.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z =
      c k / z)
    (h0 : ∀ v, ¬ IsPoint Γ m v → v.isRight → ∀ x ∉ range (specialPoint (A.part v)),
      pullForm (A.curve v) (θ.1 v.isRight) ⟨_, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) = 0) :
    A.markAction t w l θ = w • θ := by
  have hs {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (i : X → A.map.curve.carrier)
      (b : Bool) (E : atlas ℂ X) (z : ℂ) :
      pullForm i ((w • θ : markForms _ _ _ _).1 b) E z = w * pullForm i (θ.1 b) E z :=
    congrFun (congrFun (map_smul (pullForm i) w (θ.1 b)) E) z
  refine markForms_ext (fun v hv x hx => ?_) fun k z hz => ?_
  · rw [A.pullForm_curve_markAction t w θ hv hx, hs]
    cases hv' : v.isRight
    · rfl
    · rw [← hv', h0 v hv hv' x hx, mul_zero, mul_zero]
  · rw [A.pullForm_cover_markAction t w θ k (hc k) hz, hs, hc k z hz]
    have h1 : deriv (fun z : ℂ => c k / z) z = -c k / z ^ 2 := by
      simp only [div_eq_mul_inv]
      rw [deriv_const_mul_field, deriv_inv]
      ring
    rw [h1]
    field_simp
    ring

end GromovWitten.FixedMaps.AssembledMap
