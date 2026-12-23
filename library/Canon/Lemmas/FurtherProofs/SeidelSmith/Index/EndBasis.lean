/-
Complex bases for two transverse subspaces that are isotropic for a taming form.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Angles
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Complex bases at common points

Where two subsets are straight in one chart and isotropic for a form that tames the complex
structure, their tangent spaces have a common complex basis with angles.

## Main results

* `SeidelSmith.StripIndex.exists_angles_of_form`: the linear algebra.
* `SeidelSmith.IsStraightPair.exists_isEndBasis`: the bases.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Module HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace SeidelSmith.StripIndex

variable {d : ℕ} {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}

/-- A taming form is the imaginary part of an inner product. -/
theorem exists_innerProductSpace (h : IsTamingForm β) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (S : E ≃ₗ[ℂ] (Fin d → ℂ)), ∀ v w, β (S v) (S w) = (⟪v, w⟫_ℂ).im := by
  have hI : ∀ v w : Fin d → ℂ, β (Complex.I • v) w = -β v (Complex.I • w) := fun v w => by
    rw [← h.map_smul_I v, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]
  have h0 : ∀ v : Fin d → ℂ, β v v = 0 := fun v => by linarith [h.skew v v]
  let core : InnerProductSpace.Core ℂ (Fin d → ℂ) :=
    { inner := fun v w => (β v (Complex.I • w) : ℂ) + β v w * Complex.I
      conj_inner_symm := fun v w => by
        rw [h.skew w (Complex.I • v), hI, h.skew w v]
        simp
      re_inner_nonneg := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        · simpa using (h.pos v hv).le
      add_left := fun v w u => by
        simp only [map_add, add_apply]
        push_cast
        ring
      smul_left := fun v w c => by
        have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
          conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
          rfl
        have hII : Complex.I • Complex.I • w = -w := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        refine Complex.ext ?_ ?_ <;> simp [hc, hI, hII]
      definite := fun v hv => by
        by_contra hne
        have h1 := congrArg Complex.re hv
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
          add_zero, Complex.zero_re] at h1
        exact (h.pos v hne).ne' h1 }
  exact ⟨Fin d → ℂ, core.toNormedAddCommGroup, InnerProductSpace.ofCore core.toCore,
    LinearEquiv.refl ℂ (Fin d → ℂ), fun v w => by
      show β v w = ((β v (Complex.I • w) : ℂ) + β v w * Complex.I).im
      simp⟩

/-- **Common bases.** Two transverse subspaces of half the dimension that are isotropic for a taming
form have a common complex basis with angles: one is its real span, the other is the span of its
vectors turned by these angles. -/
theorem exists_angles_of_form (h : IsTamingForm β) {f₀ f₁ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ)}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (h₀ : ∀ v w, β (f₀ v) (f₀ w) = 0) (h₁ : ∀ v w, β (f₁ v) (f₁ w) = 0)
    (hd : ∀ v w, f₀ v = f₁ w → v = 0) :
    ∃ (e : Fin d → Fin d → ℂ) (α : Fin d → ℝ), LinearIndependent ℂ e ∧
      (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧
      ∀ j, e j ∈ range f₀ ∧ (Circle.exp (Real.pi * α j) : ℂ) • e j ∈ range f₁ := by
  obtain ⟨E, _, _, S, hS⟩ := exists_innerProductSpace h
  have hr : ∀ (r : ℝ) (v : Fin d → ℂ), S.symm (r • v) = r • S.symm v := fun r v => by
    rw [← algebraMap_smul ℂ r v, map_smul, algebraMap_smul]
  let Sr : (Fin d → ℂ) →ₗ[ℝ] E := ⟨⟨S.symm, map_add S.symm⟩, hr⟩
  have hSr : Function.Injective Sr := S.symm.injective
  have : FiniteDimensional ℂ E := S.symm.finiteDimensional
  have hrank : finrank ℂ E = d := by rw [S.finrank_eq]; simp
  have hΛ : ∀ f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ), Function.Injective f →
      finrank ℝ (LinearMap.range (Sr ∘ₗ f)) = d := fun f hf => by
    rw [LinearMap.finrank_range_of_inj (f := Sr ∘ₗ f) (hSr.comp hf)]
    simp
  have hiso : ∀ f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ), (∀ v w, β (f v) (f w) = 0) →
      ∀ v ∈ LinearMap.range (Sr ∘ₗ f), ∀ w ∈ LinearMap.range (Sr ∘ₗ f), (⟪v, w⟫_ℂ).im = 0 := by
    rintro f hf _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [← hS]
    exact (congrArg₂ (fun a b => β a b) (S.apply_symm_apply _) (S.apply_symm_apply _)).trans
      (hf v w)
  have hdisj : LinearMap.range (Sr ∘ₗ f₀) ⊓ LinearMap.range (Sr ∘ₗ f₁) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨⟨v, rfl⟩, w, hw⟩
    rw [hd v w (hSr hw.symm), map_zero]
  obtain ⟨e, α, he, -, hα, he₀, he₁⟩ := FurtherTheory.SymplecticKhovanov.exists_angles
    (T := (⊤ : Submodule ℂ E)) (by simpa using hrank) (fun _ _ => trivial) (fun _ _ => trivial)
    (hΛ f₀ hf₀) (hΛ f₁ hf₁) (hiso f₀ h₀) (hiso f₁ h₁) hdisj
  have hS' : ∀ (f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ)) (v : E), v ∈ LinearMap.range (Sr ∘ₗ f) →
      S v ∈ range f := by
    rintro f _ ⟨v, rfl⟩
    exact ⟨v, (S.apply_symm_apply (f v)).symm⟩
  refine ⟨fun j => S (e j), α, he.linearIndependent.map' S.toLinearMap S.ker, hα, fun j =>
    ⟨hS' f₀ _ (he₀ ▸ Submodule.subset_span (mem_range_self j)), ?_⟩⟩
  rw [← map_smul]
  exact hS' f₁ _ (he₁ ▸ Submodule.subset_span (mem_range_self j))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {z : X}

/-- A complex basis that spans tangent vectors of one subset over the real numbers and, turned by
generic angles, tangent vectors of the other. -/
theorem isEndBasis_of_basis {e : Fin d → Fin d → ℂ} {θ : Fin d → ℝ} (he : LinearIndependent ℂ e)
    (hθ : IsGeneric θ) {P₀ P₁ : Submodule ℝ (Fin d → ℂ)} (h₀ : ∀ j, e j ∈ P₀)
    (h₁ : ∀ j, Complex.exp (θ j * Complex.I) • e j ∈ P₁) (hP₀ : ∀ v ∈ P₀, v ∈ tangentVectors Tβ z)
    (hP₁ : ∀ v ∈ P₁, v ∈ tangentVectors Tα z) :
    IsEndBasis Tα Tβ z (ofMatrix (Matrix.of fun i j => e j i)) θ := by
  have hsum : ∀ v : Fin d → ℂ, ofMatrix (Matrix.of fun i j => e j i) v = ∑ j, v j • e j :=
    fun v => funext fun i => by
      simp [ofMatrix_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hre : ∀ v ∈ realVectors d, ∀ j (w : Fin d → ℂ), v j • w = (v j).re • w := fun v hv j w => by
    conv_lhs => rw [← Complex.re_add_im (v j), hv j]
    simp
  refine ⟨isUnit_ofMatrix ?_, commute_ofMatrix _, hθ, fun v hv => hP₀ _ ?_, fun v hv => hP₁ _ ?_⟩
  · have h : IsUnit (Matrix.of fun i j => e j i) :=
      Matrix.linearIndependent_cols_iff_isUnit.1 he
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
  · rw [hsum]
    refine P₀.sum_mem fun j _ => ?_
    rw [hre v hv]
    exact P₀.smul_mem _ (h₀ j)
  · rw [hsum]
    refine P₁.sum_mem fun j _ => ?_
    rw [show TR.endRotation θ 1 v j • e j = v j • (Complex.exp (θ j * Complex.I) • e j) by
      rw [TR.endRotation_apply, smul_smul, mul_comm]; simp, hre v hv]
    exact P₁.smul_mem _ (h₁ j)

end SeidelSmith.StripIndex

namespace SeidelSmith.IsStraightPair

open StripIndex

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Complex bases at common points** of two straight subsets that are isotropic for a tamed
path. -/
theorem exists_isEndBasis (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) {z : X}
    (hz : z ∈ Tα ∩ Tβ) :
    ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ), IsEndBasis Tα Tβ z B θ := by
  obtain ⟨c, hc, hzc, h0, hcT⟩ := hT.exists_chart z hz
  obtain ⟨β, hβ, -, hα, hβ'⟩ := hJ.2 z
  obtain ⟨hmem, -, -, -⟩ := chartChange_centre (d := d) hzc h0
  obtain ⟨hs, hs'⟩ := contDiffOn_chartChange hc z
  set D := fderiv ℝ (chartChange z c) 0 with hD
  have hDinj : Function.Injective D := fun v w h => by
    rw [← TorusChart.fderiv_symm_apply_fderiv hs hs' hmem v, ← hD, h, hD,
      TorusChart.fderiv_symm_apply_fderiv hs hs' hmem w]
  let R : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ) :=
    LinearMap.pi fun k => Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj k
  let M : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) := Complex.I • LinearMap.id
  have hR : Function.Injective R := fun v w h => funext fun k =>
    Complex.ofReal_injective (congrFun h k)
  have hM : Function.Injective M := fun v w h => smul_right_injective _ Complex.I_ne_zero h
  have h₁ : ∀ v, D (R v) ∈ tangentVectors Tα z := fun v =>
    fderiv_chartChange_mem_tangentVectors hc hzc h0
      (fun z hz => (hcT z hz).1.trans TorusChart.coordIm_eq_zero_iff.symm)
      (TorusChart.coordIm_eq_zero_iff.2 fun k => by simp [R])
  have h₀ : ∀ v, D (M (R v)) ∈ tangentVectors Tβ z := fun v =>
    fderiv_chartChange_mem_tangentVectors hc hzc h0
      (fun z hz => (hcT z hz).2.trans (TorusChart.coordRe_eq_zero_iff.trans
        (by simp [realVectors, Complex.mul_im])).symm)
      (TorusChart.coordRe_eq_zero_iff.2 fun k => by simp [R, M])
  obtain ⟨e, α, he, hα01, heα⟩ := exists_angles_of_form hβ
    (f₀ := D.toLinearMap ∘ₗ M ∘ₗ R) (f₁ := D.toLinearMap ∘ₗ R)
    (hDinj.comp (hM.comp hR)) (hDinj.comp hR)
    (fun v w => hβ' hz.2 _ (h₀ v) _ (h₀ w)) (fun v w => hα hz.1 _ (h₁ v) _ (h₁ w))
    fun v w h => funext fun k => by
      have h := congrArg Complex.im (congrFun (hDinj h) k)
      simpa [R, M] using h
  refine ⟨_, fun j => Real.pi * α j, isEndBasis_of_basis he (fun j n h => ?_)
    (P₀ := LinearMap.range (D.toLinearMap ∘ₗ M ∘ₗ R)) (P₁ := LinearMap.range (D.toLinearMap ∘ₗ R))
    (fun j => (heα j).1) (fun j => ?_) ?_ ?_⟩
  · have h1 : α j = n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have h2 := hα01 j
    rw [h1] at h2
    exact absurd (Int.cast_pos.1 h2.1) (by have := h2.2; norm_cast at this; omega)
  · simpa using (heα j).2
  · rintro _ ⟨v, rfl⟩
    exact h₀ v
  · rintro _ ⟨v, rfl⟩
    exact h₁ v

end SeidelSmith.IsStraightPair
