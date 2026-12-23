/-
A reflection of the three-sphere that carries the standard diagram to itself reversing the
surface.
-/
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram

/-!
# The standard diagram under a reflection

The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, -x₁, x₂, x₃)` of the three-sphere keeps the two solid
tori, the two circles and the basepoint of the standard diagram.  On the torus it is
`(u, v) ↦ (u⁻¹, v)`, in the coordinate `x + i y` of the angles `z ↦ -conj z`, which is not
holomorphic.

## Main results

* `FloerTheory.ReflectedTorus.exists_reflected_diagram`.
* `FloerTheory.ReflectedTorus.exists_exchanged_diagram`: in genus zero it exchanges the balls.
-/

open scoped Manifold ContDiff Real InnerProductSpace
open Set Metric HeegaardFloer FloerAnalysis TorusSphereMaps

noncomputable section

namespace FloerTheory.ReflectedTorus

/-- The reflection in the hyperplane `x₁ = 0`. -/
def reflectOne : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨{ toFun := fun x => !₂[x 0, -x 1, x 2, x 3]
       map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
       map_smul' := fun r x => by ext i; fin_cases i <;> simp },
      fun x => by
        show ‖!₂[x 0, -x 1, x 2, x 3]‖ = ‖x‖
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩ rfl

/-- The coordinates of a reflected point. -/
theorem reflectOne_apply (x : EuclideanSpace ℝ (Fin 4)) :
    reflectOne x = !₂[x 0, -x 1, x 2, x 3] := rfl

/-- The reflection of the torus. -/
def reflectTorus : AngleTorus ≃ₜ AngleTorus where
  toFun q := AngleTorus.mk q.1⁻¹ q.2
  invFun q := AngleTorus.mk q.1⁻¹ q.2
  left_inv q := Prod.ext (inv_inv q.1) rfl
  right_inv q := Prod.ext (inv_inv q.1) rfl
  continuous_toFun := AngleTorus.continuous_mk AngleTorus.continuous_fst.inv
    AngleTorus.continuous_snd
  continuous_invFun := AngleTorus.continuous_mk AngleTorus.continuous_fst.inv
    AngleTorus.continuous_snd

/-- The reflection of the torus is not holomorphic. -/
theorem not_mdifferentiable_reflectTorus : ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) reflectTorus := by
  intro h
  set p := AngleTorus.mk 1 1 with hp
  have hfix : reflectTorus p = p := Prod.ext inv_one rfl
  have hd := ((mdifferentiableAt_iff _ _).1 (h p)).2
  simp only [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ, writtenInExtChartAt,
    extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, hfix] at hd
  change DifferentiableAt ℂ (fun z => chartAt ℂ p (reflectTorus ((chartAt ℂ p).symm z)))
    (chartAt ℂ p p) at hd
  have h0 : chartAt ℂ p p = 0 := by
    rw [hp, AngleTorus.chartAt_mk_apply]
    simp
  rw [h0] at hd
  have hsrc : AngleTorus.proj 0 ∈ (chartAt ℂ p).source := by
    rw [show AngleTorus.proj 0 = p by simp [AngleTorus.proj, hp, Circle.exp_zero]]
    exact mem_chart_source ℂ p
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj p 0 hsrc
  have hconj : DifferentiableAt ℂ (fun z : ℂ => -(starRingEnd ℂ) z + c) 0 := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [((Complex.continuous_conj.neg).tendsto' (0 : ℂ) 0 (by simp)).eventually hc]
      with z hz
    have hsymm : (chartAt ℂ p).symm z = AngleTorus.proj z := by
      show (AngleTorus.chart p).symm z = _
      rw [AngleTorus.chart_symm_apply, hp]
      simp [AngleTorus.mk, AngleTorus.proj]
      rfl
    show _ = chartAt ℂ p (reflectTorus ((chartAt ℂ p).symm z))
    rw [hsymm, show reflectTorus (AngleTorus.proj z) = AngleTorus.proj (-(starRingEnd ℂ) z) by
      refine Prod.ext ?_ ?_
      · show (Circle.exp z.re)⁻¹ = Circle.exp (-(starRingEnd ℂ) z).re
        simp [Circle.exp_neg]
      · show Circle.exp z.im = Circle.exp (-(starRingEnd ℂ) z).im
        simp]
    exact hz.symm
  have hstar : DifferentiableAt ℂ (fun z : ℂ => (starRingEnd ℂ) z) 0 := by
    simpa using ((hconj.sub_const c).neg)
  have hL := (hstar.hasFDerivAt.restrictScalars ℝ).unique
    Complex.conjCLE.hasFDerivAt
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hL
  have hI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) hL
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I] at h1 hI
  rw [show (Complex.I : ℂ) = Complex.I • (1 : ℂ) by simp, map_smul, h1] at hI
  norm_num [Complex.ext_iff] at hI

/-- A diffeomorphism of the three-sphere and a diagram which it carries to itself, with a map of
the surface that is not holomorphic. -/
theorem exists_reflected_diagram :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3))
      (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : D.Surface ≃ₜ D.Surface),
      d '' D.lowerBody = D.lowerBody ∧ d '' D.upperBody = D.upperBody ∧
      D.inclusion ∘ h = d ∘ D.inclusion ∧
      (Set.range fun i => d '' Set.range (D.inclusion ∘ D.lower i)) =
        (Set.range fun i => Set.range (D.inclusion ∘ D.lower i)) ∧
      (Set.range fun i => d '' Set.range (D.inclusion ∘ D.upper i)) =
        (Set.range fun i => Set.range (D.inclusion ∘ D.upper i)) ∧
      h D.basepoint = D.basepoint ∧ ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
  obtain ⟨ι, z, hι, hz⟩ := CliffordData.exists_isComplexHeegaardDiagram_coordinates
  have h₁ : (fun _ => AngleTorus.mk 1 1) ∈ awayFromCircles := by
    refine ⟨?_, ?_⟩ <;>
    · show -(1 / 2) < ((1 : Circle) : ℂ).re
      norm_num
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  let d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv reflectOne
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  have he : ∀ q, d (ι q) = ι (reflectTorus q) := fun q => by
    refine Subtype.ext ?_
    show reflectOne (ι (AngleTorus.mk q.1 q.2)).1 = (ι (AngleTorus.mk q.1⁻¹ q.2)).1
    rw [hι, hι, reflectOne_apply]
    ext i
    fin_cases i <;> simp [neg_div]
  have hmem : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (d x).1 0 ^ 2 + (d x).1 1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 ∧
      (d x).1 2 ^ 2 + (d x).1 3 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := fun x => by
    show (reflectOne x.1) 0 ^ 2 + (reflectOne x.1) 1 ^ 2 = _ ∧
      (reflectOne x.1) 2 ^ 2 + (reflectOne x.1) 3 ^ 2 = _
    simp [reflectOne_apply]
  have hrange : ∀ (γ : Circle → AngleTorus), reflectTorus '' range γ = range γ →
      d '' range (ι ∘ γ) = range (ι ∘ γ) := fun γ hγ => by
    rw [range_comp, image_image]
    conv_rhs => rw [← hγ, image_image]
    exact image_congr fun q _ => he q
  refine ⟨diagramAt hz _ h₁, d, reflectTorus, ?_, ?_, funext fun q => (he q).symm, ?_, ?_,
    Prod.ext inv_one rfl, not_mdifferentiable_reflectTorus⟩
  · refine image_eq_of_forall_mem_iff d.toEquiv fun x => ?_
    show (d x).1 0 ^ 2 + (d x).1 1 ^ 2 ≤ (d x).1 2 ^ 2 + (d x).1 3 ^ 2 ↔ _
    rw [(hmem x).1, (hmem x).2]
    rfl
  · refine image_eq_of_forall_mem_iff d.toEquiv fun x => ?_
    show (d x).1 2 ^ 2 + (d x).1 3 ^ 2 ≤ (d x).1 0 ^ 2 + (d x).1 1 ^ 2 ↔ _
    rw [(hmem x).1, (hmem x).2]
    rfl
  all_goals refine congrArg Set.range (funext fun (i : Fin 1) => hrange _ ?_)
  · show reflectTorus '' range (lowerCircle i) = range (lowerCircle i)
    rw [← range_comp]
    exact (inv_surjective (G := Circle)).range_comp (lowerCircle i)
  · show reflectTorus '' range (upperCircle i) = range (upperCircle i)
    rw [← range_comp]
    refine congrArg range (funext fun u => Prod.ext ?_ rfl)
    show (Circle.exp π)⁻¹ = Circle.exp π
    exact Circle.ext (by simp)

/-- The reflection fixes the equator of the diagram of genus zero and exchanges the two balls. -/
theorem exists_exchanged_diagram :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3))
      (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      D.genus = 0 ∧ (∀ q, d (D.inclusion q) = D.inclusion q) ∧
      d '' D.lowerBody = D.upperBody ∧ ∃ x ∈ D.lowerBody, d x ∉ D.lowerBody := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  let d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv reflectOne
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  have hd : ∀ x, (d x).1 1 = -x.1 1 := fun x => by
    show (reflectOne x.1) 1 = _
    simp [reflectOne_apply]
  have hin : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ⟪x.1, EuclideanSpace.single (1 : Fin 4) (1 : ℝ)⟫_ℝ = x.1 1 := fun x => by
    simp [EuclideanSpace.inner_single_right]
  refine ⟨SphereDiagram.analyticDiagram, d, rfl, fun q => Subtype.ext ?_, ?_,
    ⟨EuclideanSpace.single 1 1, by simp⟩, ?_, ?_⟩
  · have hq : SphereDiagram.embed q ∈ Manifold3.UnknotDiagram.lower ∩
        Manifold3.UnknotDiagram.upper :=
      SphereDiagram.analyticDiagram.isDiagram.complexStructure.range_eq ▸ mem_range_self q
    have h0 : (SphereDiagram.embed q).1 1 = 0 :=
      le_antisymm ((hin _).symm.trans_le hq.2) (hq.1.trans_eq (hin _))
    show reflectOne (SphereDiagram.embed q).1 = (SphereDiagram.embed q).1
    rw [reflectOne_apply]
    ext i
    fin_cases i <;> simp [h0]
  · ext y
    obtain ⟨x, rfl⟩ := d.toEquiv.surjective y
    refine (Function.Injective.mem_set_image (f := ⇑d.toEquiv) d.toEquiv.injective).trans ?_
    show 0 ≤ ⟪x.1, _⟫_ℝ ↔ ⟪(d x).1, _⟫_ℝ ≤ 0
    rw [hin, hin, hd, neg_nonpos]
  · show (0 : ℝ) ≤ ⟪_, _⟫_ℝ
    simp
  · show ¬ (0 : ℝ) ≤ ⟪_, _⟫_ℝ
    rw [hin, hd]
    simp

end FloerTheory.ReflectedTorus

end
