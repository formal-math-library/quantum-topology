import Canon.Lemmas.Links.Proofs.HodgeTheory.AlternatingCoefficients
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerHodgeStar

/-!
# The star operator of a scalar product on `ℂ^d`

A scalar product on the real vector space `ℂ^d` has a star operator on alternating forms. In the
signs of the standard Kähler form it is the standard star, applied to the pullback along the inverse
matrix of the scalar product.

## Main definitions and results

* `metricStar G`: the star operator of the scalar product with the matrix `G`.
* `hodgeSign_mul_top_mul_metricStar`: the product of a form and the star of another one is their
  scalar product times the volume form.
* `pullback_metricStar`: linear maps which keep the orientation respect star operators.
* `contDiff_metricStar`: the star operators of a smooth field of scalar products are smooth.
-/

open HodgeRiemann Module
open scoped ContDiff Matrix

noncomputable section

namespace Published.Links.SquareIntegrableForm

variable {d e k : ℕ}

/-- Contraction is adjoint to the product with a covector. -/
theorem sum_coordForm_mul (a : Coord d) (f u : Form d) :
    ∑ S, (Form.coordForm a * f) S * u S = ∑ S, f S * Form.contract a u S := by
  have h1 : ∀ S, (Form.coordForm a * f) S =
      if a ∈ S then (Coord.placeSign a S : ℝ) * f (S.erase a) else 0 := fun S => by
    rw [Form.coordForm_mul_eq_wedgeOne]
    exact if_congr Iff.rfl (zsmul_eq_mul _ _) rfl
  have h2 : ∀ S, Form.contract a u S =
      if a ∈ S then 0 else (Coord.placeSign a S : ℝ) * u (insert a S) := fun S =>
    if_congr Iff.rfl rfl (zsmul_eq_mul _ _)
  simp only [h1, h2, mul_ite, ite_mul, zero_mul, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_bij' (fun S _ => S.erase a) (fun S _ => insert a S) (by simp) (by simp)
    (fun S hS => Finset.insert_erase (by simpa using hS))
    (fun S hS => Finset.erase_insert (by simpa using hS)) fun S hS => ?_
  have ha : a ∈ S := by simpa using hS
  rw [Finset.insert_erase ha, Coord.placeSign_erase ha, if_neg (lt_irrefl a), one_mul]
  ring

/-- Pullbacks along adjoint maps are adjoint. -/
theorem sum_pullback_mul (L L' : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))
    (h : ∀ a b, Form.coordFun b (L' (Form.coordVec a)) = Form.coordFun a (L (Form.coordVec b)))
    (f u : Form d) :
    ∑ S, Form.pullback L f S * u S = ∑ S, f S * Form.pullback L' u S := by
  let G : Form d →ₗ[ℝ] Form d →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun f u => ∑ S, f S * u S)
    (fun f g u => by simp [Form.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r f u => by simp [Form.smul_apply, Finset.mul_sum, mul_assoc])
    (fun f u v => by simp [Form.add_apply, mul_add, Finset.sum_add_distrib])
    fun r f u => by simp [Form.smul_apply, Finset.mul_sum, mul_left_comm]
  have hG : ∀ f u, G f u = ∑ S, f S * u S := fun f u => rfl
  have key : G ∘ₗ (Form.pullback L).toLinearMap =
      LinearMap.lcomp ℝ ℝ (Form.pullback L').toLinearMap ∘ₗ G := by
    refine Form.linearMap_ext (LinearMap.ext fun u => ?_) fun c f hf => LinearMap.ext fun u => ?_
    · have h1 : ∀ v : Form d, G 1 v = v ∅ := fun v => by
        rw [hG, Finset.sum_eq_single ∅]
        · rw [← Form.monomial_empty, Form.monomial_apply, if_pos rfl, one_mul]
        · intro S _ hS
          rw [← Form.monomial_empty, Form.monomial_apply, if_neg hS, zero_mul]
        · simp
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, LinearMap.comp_apply,
        LinearMap.lcomp_apply, h1, h1]
      exact (Form.pullback_apply_empty L' u).symm
    · have hf' : ∀ v, G (Form.pullback L f) v = G f (Form.pullback L' v) :=
        fun v => LinearMap.congr_fun hf v
      have hc : ∀ (a : Coord d) (g v : Form d), G (Form.coordForm a * g) v =
        G g (Form.contract a v) := sum_coordForm_mul
      change G (Form.pullback L (Form.coordForm c * f)) u =
        G (Form.coordForm c * f) (Form.pullback L' u)
      rw [hc, Form.contract_pullback, map_mul, Form.pullback_coordForm, Finset.sum_mul]
      simp only [map_sum, LinearMap.sum_apply, smul_mul_assoc, map_smul, LinearMap.smul_apply, hc,
        hf', h]
  exact LinearMap.congr_fun (LinearMap.congr_fun key f) u

/-- Two forms with the same products of top degree are equal. -/
theorem eq_of_top_mul {u v : Form d}
    (h : ∀ k, ∀ f ∈ Form.gr d k, Form.top d (f * u) = Form.top d (f * v)) : u = v := by
  refine Form.ext fun S => ?_
  have ht : ∀ w : Form d, Form.top d (Form.monomial Sᶜ * w) =
      ((∏ a ∈ Sᶜ, Coord.placeSign a S : ℤ) : ℝ) * w S := fun w => by
    rw [Form.top_mul, Finset.sum_eq_single Sᶜ]
    · rw [Form.monomial_apply, if_pos rfl, one_mul, compl_compl]
    · intro T _ hT
      rw [Form.monomial_apply, if_neg hT, zero_mul]
    · simp
  have h1 := h _ _ (Form.monomial_mem_gr Sᶜ)
  rw [ht, ht] at h1
  refine mul_left_cancel₀ (Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => ?_)) h1
  exact left_ne_zero_of_mul_eq_one (Coord.placeSign_mul_self a S)

theorem coordFun_eq_repr (a : Coord d) (v : Fin d → ℂ) :
    Form.coordFun a v = (coordBasis d).repr v a :=
  rfl

/-- The matrix of a linear map in the real coordinates. -/
theorem coordMatrix_eq (L : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) :
    Form.coordMatrix L = LinearMap.toMatrix (coordBasis d) (coordBasis e) L := by
  ext b a
  rw [LinearMap.toMatrix_apply, coordBasis_apply, ← coordFun_eq_repr]
  rfl

/-- The star operator of the metric with the matrix `G`, with the sign of the degree. -/
def metricStar (G : Matrix (Coord d) (Coord d) ℝ) : Form d →ₗ[ℝ] Form d :=
  √G.det • (Form.stdStar d ∘ₗ
    (Form.pullback (Matrix.toLin (coordBasis d) (coordBasis d) G⁻¹)).toLinearMap)

theorem metricStar_one (f : Form d) : metricStar 1 f = Form.stdStar d f := by
  change √(1 : Matrix (Coord d) (Coord d) ℝ).det •
    Form.stdStar d (Form.pullback (Matrix.toLin (coordBasis d) (coordBasis d) 1⁻¹) f) = _
  rw [inv_one, Matrix.toLin_one, Form.pullback_id, Matrix.det_one, Real.sqrt_one, one_smul]
  rfl

/-- The product of a form and the star of another one is their scalar product times the density of
the volume form. The scalar product is computed in the orthonormal basis with the matrix `A`. -/
theorem hodgeSign_mul_top_mul_metricStar {G : Matrix (Coord d) (Coord d) ℝ}
    {A : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)}
    (hA : (Form.coordMatrix A)ᵀ * G * Form.coordMatrix A = 1) {f : Form d} (hf : f ∈ Form.gr d k)
    (u : Form d) : hodgeSign k * Form.top d (f * metricStar G u) =
      √G.det * ∑ S, Form.pullback A f S * Form.pullback A u S := by
  set P := Matrix.toLin (coordBasis d) (coordBasis d) G⁻¹
  set A' := Matrix.toLin (coordBasis d) (coordBasis d) (Form.coordMatrix A)ᵀ
  have hP : P = A ∘ₗ A' := by
    refine (LinearMap.toMatrix (coordBasis d) (coordBasis d)).injective ?_
    rw [LinearMap.toMatrix_comp (coordBasis d) (coordBasis d) (coordBasis d),
      LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin, ← coordMatrix_eq]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.mul_assoc, mul_eq_one_comm, hA]
  have h1 : metricStar G u = √G.det • Form.stdStar d (Form.pullback P u) := rfl
  rw [h1, mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm, Form.top_mul_stdStar hf, hP,
    Form.pullback_comp]
  refine congrArg _ (sum_pullback_mul A A' (fun a b => ?_) f (Form.pullback A u)).symm
  have h2 := congrFun (congrFun (coordMatrix_eq A') b) a
  rw [LinearMap.toMatrix_toLin] at h2
  exact h2

theorem metricStar_mem_gr (G : Matrix (Coord d) (Coord d) ℝ) {f : Form d} (hf : f ∈ Form.gr d k) :
    metricStar G f ∈ Form.gr d (2 * d - k) :=
  Submodule.smul_mem _ _ (Form.stdStar_mem_gr (Form.pullback_mem_gr _ hf))

/-- **The star operator is natural** under linear maps which keep the orientation. -/
theorem pullback_metricStar {G : Matrix (Coord d) (Coord d) ℝ} {A T : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)}
    (hA : (Form.coordMatrix A)ᵀ * G * Form.coordMatrix A = 1) (hT : 0 < LinearMap.det T)
    (u : Form d) : Form.pullback T (metricStar G u) =
      metricStar ((Form.coordMatrix T)ᵀ * G * Form.coordMatrix T) (Form.pullback T u) := by
  set T' : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) := (T.equivOfDetNeZero hT.ne').symm.toLinearMap
  have h1 : T ∘ₗ T' = LinearMap.id := (T.equivOfDetNeZero hT.ne').comp_symm
  have h2 : T' ∘ₗ T = LinearMap.id := (T.equivOfDetNeZero hT.ne').symm_comp
  refine eq_of_top_mul fun k f hf => ?_
  obtain ⟨f, hf', rfl⟩ : ∃ f' ∈ Form.gr d k, Form.pullback T f' = f :=
    ⟨Form.pullback T' f, Form.pullback_mem_gr T' hf, by
      rw [← AlgHom.comp_apply, ← Form.pullback_comp, h2, Form.pullback_id, AlgHom.id_apply]⟩
  refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hodgeSign_mul_self k)) ?_
  have hA' : (Form.coordMatrix (T' ∘ₗ A))ᵀ * ((Form.coordMatrix T)ᵀ * G * Form.coordMatrix T) *
      Form.coordMatrix (T' ∘ₗ A) = 1 := by
    have h3 : Form.coordMatrix T * Form.coordMatrix (T' ∘ₗ A) = Form.coordMatrix A := by
      rw [← Form.coordMatrix_comp, ← LinearMap.comp_assoc, h1, LinearMap.id_comp]
    rw [← hA, ← h3, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hp : ∀ g : Form d, Form.pullback (T' ∘ₗ A) (Form.pullback T g) = Form.pullback A g :=
    fun g => by
      rw [← AlgHom.comp_apply, ← Form.pullback_comp, ← LinearMap.comp_assoc, h1, LinearMap.id_comp]
  rw [hodgeSign_mul_top_mul_metricStar hA' hf, ← map_mul, Form.top_pullback, mul_left_comm,
    hodgeSign_mul_top_mul_metricStar hA hf', hp, hp, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, coordMatrix_eq, LinearMap.det_toMatrix, mul_comm _ G.det, mul_assoc,
    Real.sqrt_mul' _ (mul_self_nonneg _), Real.sqrt_mul_self hT.le]
  ring

/-- The pullback of a smooth field of forms along a smooth field of linear maps is smooth. -/
theorem contDiff_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)}
    (hL : ∀ a b, ContDiff ℝ ∞ fun z => Form.coordFun b (L z (Form.coordVec a))) {u : E → Form d}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun z => Form.pullback (L z) (u z) := by
  have hm : ∀ S, ContDiff ℝ ∞ fun z => Form.pullback (L z) (Form.monomial S) := fun S => by
    induction S using Finset.induction_on_min with
    | empty =>
      simp only [Form.monomial_empty, map_one]
      exact contDiff_const
    | insert a S ha ih =>
      have h : ∀ z, Form.pullback (L z) (Form.monomial (insert a S)) =
          (∑ b, Form.coordFun a (L z (Form.coordVec b)) • Form.coordForm b) *
            Form.pullback (L z) (Form.monomial S) := fun z => by
        rw [← Form.coordForm_mul_monomial ha, map_mul, Form.pullback_coordForm]
      simp only [h]
      exact ((Form.mulCLM d).contDiff.comp (ContDiff.sum fun b _ =>
        (hL b a).smul contDiff_const)).clm_apply ih
  have h : ∀ z, Form.pullback (L z) (u z) = ∑ S, u z S • Form.pullback (L z) (Form.monomial S) :=
    fun z => by
      conv_lhs => rw [← Form.sum_smul_monomial (u z), map_sum]
      simp only [map_smul]
  simp only [h]
  exact ContDiff.sum fun S _ => ((Form.coeffCLM S).contDiff.comp hu).smul (hm S)

theorem contDiff_metricStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix (Coord d) (Coord d) ℝ} (hG : ∀ a b, ContDiff ℝ ∞ fun z => G z a b)
    (hpos : ∀ z, 0 < (G z).det) {u : E → Form d} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun z => metricStar (G z) (u z) := by
  have hdet : ContDiff ℝ ∞ fun z => (G z).det := Form.contDiff_det hG
  have hinv : ∀ a b, ContDiff ℝ ∞ fun z => (G z)⁻¹ a b := fun a b => by
    have hadj : ContDiff ℝ ∞ fun z => (G z).adjugate a b := by
      simp only [Matrix.adjugate_apply]
      refine Form.contDiff_det fun i j => ?_
      simp only [Matrix.updateRow_apply]
      split_ifs
      exacts [contDiff_const, hG i j]
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (hdet.inv fun z => (hpos z).ne').mul hadj
  refine (hdet.sqrt fun z => (hpos z).ne').smul (Form.contDiff_linearMap_apply (Form.stdStar d)
    (contDiff_pullback (fun a b => ?_) hu))
  refine (congrArg (ContDiff ℝ ∞) (funext fun z => ?_)).mpr (hinv b a)
  have h := congrFun (congrFun (coordMatrix_eq
    (Matrix.toLin (coordBasis d) (coordBasis d) (G z)⁻¹)) b) a
  rwa [LinearMap.toMatrix_toLin] at h

end Published.Links.SquareIntegrableForm
