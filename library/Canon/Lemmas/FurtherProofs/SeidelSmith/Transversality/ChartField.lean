/-
Fields of endomorphisms supported in a chart.
-/
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FormStock

/-!
# Fields of endomorphisms supported in a chart

A smooth function with values in the endomorphisms of the model space and with compact support in a
chart is a smooth field of endomorphisms of the tangent spaces.  For a smooth form `Ω` and two
vectors `a`, `b` the endomorphisms `Ω a · b + Ω b · a`, cut off in the chart, are antisymmetric for
`Ω`, so they are directions in which compatible paths can be moved.

## Main definitions and results

* `SeidelSmith.chartField x₀ A`: the field given by `A` in the chart at `x₀`.
* `SeidelSmith.contDiffOn_coefficients_chartField`: it is smooth.
* `SeidelSmith.symmetricField Ω x₀ a b`: the antisymmetric endomorphisms.
* `SeidelSmith.IsSmoothForm.isFormDirection`: their cut off fields are directions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.GLUB (flatPath flatDeriv)
open FloerAnalysis.PathSpace (chartDomain)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The coordinates of a function with values in the endomorphisms of the model space. -/
def endomorphismCoord (A : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (k : Fin (Module.finrank ℝ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))) (p : ℝ × (Fin d → ℂ)) : ℝ :=
  (Module.finBasis ℝ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).coord k (A p)

/-- The field of endomorphisms that is `A` in the chart at `x₀` and zero outside it. -/
def chartField (x₀ : X) (A : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun s x =>
  (∑ k, flatPath (chartEndomorphism x₀ (endomorphismCoord A k) (Module.finBasis ℝ _ k)) s x :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))

variable {x₀ x : X} {A : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The field is zero outside the support of `A` in the chart. -/
theorem flatPath_chartField_eq_zero {s : ℝ} (h : x ∈ (chartAt (Fin d → ℂ) x₀).source →
    A (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) = 0) : flatPath (chartField x₀ A) s x = 0 := by
  have hk : ∀ k, flatPath (chartEndomorphism x₀ (endomorphismCoord A k) (Module.finBasis ℝ _ k)) s
      x = 0 := fun k => chartEndomorphism_eq_zero fun hx => by
    show (Module.finBasis ℝ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).coord k (A (s, _)) = 0
    rw [h hx, map_zero]
  show (∑ k, flatPath (chartEndomorphism x₀ (endomorphismCoord A k) (Module.finBasis ℝ _ k)) s x :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 0
  exact Finset.sum_eq_zero fun k _ => hk k

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The coefficients of the field are sums of those of its coordinates. -/
theorem coefficients_chartField (x₁ : X) {p : ℝ × (Fin d → ℂ)}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target) :
    coefficients (chartField x₀ A) x₁ p = ∑ k, coefficients
      (chartEndomorphism x₀ (endomorphismCoord A k) (Module.finBasis ℝ _ k)) x₁ p := by
  obtain ⟨u, -, hu⟩ := exists_unit_coefficients x₁ hp
  simp only [hu, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

/-- In its own chart the field has the coefficients `A`. -/
theorem coefficients_chartField_self {p : ℝ × (Fin d → ℂ)}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    coefficients (chartField x₀ A) x₀ p = A p := by
  rw [coefficients_chartField x₀ hp]
  simp only [coefficients_chartEndomorphism_self hp]
  exact (Module.finBasis ℝ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).sum_repr _

/-- A smooth function with compact support in a chart is a smooth field in all charts. -/
theorem contDiffOn_coefficients_chartField [T2Space X] (hA : ContDiff ℝ ∞ A)
    (hc : HasCompactSupport A)
    (hs : tsupport A ⊆ univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) (x₁ : X) :
    ContDiffOn ℝ ∞ (coefficients (chartField x₀ A) x₁) (chartDomain (Fin d → ℂ) x₁) :=
  (ContDiffOn.sum (s := Finset.univ) fun k _ => contDiffOn_coefficients_chartEndomorphism
    ((LinearMap.toContinuousLinearMap ((Module.finBasis ℝ
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).coord k)).contDiff.comp hA) (hc.comp_left (map_zero _))
    ((tsupport_comp_subset (map_zero _) A).trans hs) _ x₁).congr
      fun _ hp => coefficients_chartField x₁ hp.2

/-- The values of a field and of a form at a point of a chart, in coordinates. -/
theorem exists_unit_of_mem_source (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ)
    (hx : x ∈ (chartAt (Fin d → ℂ) x₀).source) :
    ∃ u : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ,
      (∀ v w, Ω x v w = formInChart Ω x₀ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) (u.1 v) (u.1 w)) ∧
      ∀ (Y : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) s v, u.1 (flatPath Y s x v) =
        coefficients Y x₀ (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) (u.1 v) := by
  have hx' : x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source := by rwa [extChartAt_source]
  have hxp := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).left_inv hx'
  have h := fun s : ℝ => exists_unit_coefficients x₀ (p := (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x))
    ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_source hx')
  obtain ⟨u, hu, -⟩ := h 0
  have hinv : ∀ v, u⁻¹.1 (u.1 v) = v := fun v => DFunLike.congr_fun u.inv_mul v
  refine ⟨u, fun v w => ?_, fun Y s v => ?_⟩
  · rw [formInChart, hxp, hu, ContinuousLinearMap.bilinearComp_apply, hinv, hinv]
  · obtain ⟨u', hu', hY⟩ := h s
    obtain rfl : u = u' := inv_injective (Units.ext (hu.symm.trans hu'))
    rw [hY, hxp]
    exact congrArg (fun w => u.1 (flatPath Y s x w)) (hinv v).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The endomorphisms `Ω a · b + Ω b · a` in the chart at `x₀`. -/
def symmetricField (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (x₀ : X) (a b : Fin d → ℂ)
    (p : ℝ × (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (formInChart Ω x₀ p.2 a).smulRight b + (formInChart Ω x₀ p.2 b).smulRight a

variable {Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} {U : Set X}

/-- The endomorphisms `Ω a · b + Ω b · a` depend smoothly on the point. -/
theorem IsSmoothForm.contDiffOn_symmetricField (hΩ : IsSmoothForm Ω) (a b : Fin d → ℂ) :
    ContDiffOn ℝ ∞ (symmetricField Ω x₀ a b)
      (univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := by
  have h : ∀ a b : Fin d → ℂ, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin d → ℂ) =>
      (formInChart Ω x₀ p.2 a).smulRight b) (univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :=
    fun a b => ((((hΩ.contDiffOn x₀).comp contDiff_snd.contDiffOn fun p hp => hp.2).clm_apply
      contDiffOn_const).smulRight contDiffOn_const)
  exact (h a b).add (h b a)

/-- The cut off endomorphisms `Ω a · b + Ω b · a` are smooth. -/
theorem IsSmoothForm.contDiff_cutOff (hΩ : IsSmoothForm Ω) {f : ℝ × (Fin d → ℂ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hts : tsupport f ⊆ univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
    (a b : Fin d → ℂ) : ContDiff ℝ ∞ fun p => f p • symmetricField Ω x₀ a b p :=
  contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport f
    · exact hf.contDiffAt.smul ((hΩ.contDiffOn_symmetricField a b).contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds (hts hp)))
    · refine (contDiffAt_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
      rw [hq]
      exact zero_smul ℝ (symmetricField Ω x₀ a b q)

/-- The endomorphisms `Ω a · b + Ω b · a` are antisymmetric. -/
theorem IsSmoothForm.symmetricField_antisymm (hΩ : IsSmoothForm Ω) (a b : Fin d → ℂ)
    (p : ℝ × (Fin d → ℂ)) (v w : Fin d → ℂ) :
    formInChart Ω x₀ p.2 (symmetricField Ω x₀ a b p v) w =
      -formInChart Ω x₀ p.2 v (symmetricField Ω x₀ a b p w) := by
  have h : ∀ v w, formInChart Ω x₀ p.2 v w = -formInChart Ω x₀ p.2 w v := fun v w => by
    simp only [formInChart, ContinuousLinearMap.bilinearComp_apply]
    exact hΩ.skew _ _ _
  simp only [symmetricField, add_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    smul_apply, smul_eq_mul, h v]
  ring

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The cut off endomorphisms `Ω a · b + Ω b · a` are directions for compatible paths. -/
theorem IsSmoothForm.isFormDirection [T2Space X] (hΩ : IsSmoothForm Ω) {c : ℝ × (Fin d → ℂ)}
    (f : ContDiffBump c) (hf : closedBall c f.rOut ⊆
      univ ×ˢ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target ∩
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm ⁻¹' U)) (a b : Fin d → ℂ) :
    IsFormDirection Ω U (chartField x₀ fun p => f p • symmetricField Ω x₀ a b p) := by
  have hts : tsupport (f : ℝ × (Fin d → ℂ) → ℝ) ⊆ univ ×ˢ
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := by
    rw [f.tsupport_eq]
    exact hf.trans (prod_mono Subset.rfl inter_subset_left)
  refine ⟨?_, fun s x v w => ?_, fun s x hx => flatPath_chartField_eq_zero fun hxs => ?_⟩
  · have h1 := hΩ.contDiff_cutOff f.contDiff hts a b
    have hsub : Function.support (fun p => f p • symmetricField Ω x₀ a b p) ⊆
        Function.support f := fun p hp h0 => hp (by
      show f p • symmetricField Ω x₀ a b p = 0
      rw [h0]
      exact zero_smul ℝ (symmetricField Ω x₀ a b p))
    exact contDiffOn_coefficients_chartField h1 (f.hasCompactSupport.mono hsub)
      ((closure_mono hsub).trans hts)
  · by_cases hx : x ∈ (chartAt (Fin d → ℂ) x₀).source
    · obtain ⟨u, hu, huY⟩ := exists_unit_of_mem_source Ω hx
      have hp : (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x).2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target :=
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_source (by rwa [extChartAt_source])
      have h := hΩ.symmetricField_antisymm (x₀ := x₀) a b (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x)
        (u.1 v) (u.1 w)
      rw [hu, hu, huY, huY, coefficients_chartField_self hp]
      simp only [smul_apply, map_smul, smul_eq_mul, h, mul_neg]
    · rw [flatPath_chartField_eq_zero fun h => absurd h hx]
      simp
  · have hp : (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) ∉ closedBall c f.rOut := fun h => hx (by
      have := (hf h).2.2
      rwa [mem_preimage, (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).left_inv (by rwa [extChartAt_source])]
        at this)
    have h0 : f (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) = 0 :=
      image_eq_zero_of_notMem_tsupport (f.tsupport_eq ▸ hp)
    rw [h0]
    exact zero_smul ℝ (symmetricField Ω x₀ a b _)

end SeidelSmith
