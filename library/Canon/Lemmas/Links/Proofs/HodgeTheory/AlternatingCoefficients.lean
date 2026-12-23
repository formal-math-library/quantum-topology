import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.StandardStar

/-!
# The coefficients of alternating forms on `ℂ^d`

An element of `HodgeRiemann.Form d` is the family of the coefficients of a real alternating form of
mixed degree on `ℂ^d`, in the products of the coordinate covectors. This file compares these
families with continuous alternating maps.

## Main definitions and results

* `forms`: the alternating maps of all degrees with given coefficients.
* `coeff k`: the coefficients of an alternating map of degree `k`.
* `pullback_coeff`: pullbacks agree.
* `sum_coeff_mul_coeff`: the sum of the products of the coefficients of two maps, as a sum over the
  values on all tuples of coordinate vectors.
-/

open HodgeRiemann Module

noncomputable section

namespace Published.Links.SquareIntegrableForm

variable {d e : ℕ}

/-- The basis of the coordinate vectors of `ℂ^d`. -/
def coordBasis (d : ℕ) : Basis (Coord d) ℝ (Fin d → ℂ) := Basis.ofEquivFun (Form.coordEquiv d)

theorem coordBasis_apply (a : Coord d) : coordBasis d a = Form.coordVec a := by
  refine (Form.coordEquiv d).injective (funext fun b => ?_)
  simp [coordBasis, Form.coordEquiv, Form.coordFun_coordVec, Pi.single_apply]

/-- The covector with given coordinates. -/
def covectorEquiv (d : ℕ) : (Coord d → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin d → ℂ) :=
  (Pi.basisFun ℝ (Coord d)).equiv (coordBasis d).dualBasis (Equiv.refl _)

theorem covectorEquiv_apply (x : Coord d → ℝ) (v : Fin d → ℂ) :
    covectorEquiv d x v = ∑ a, x a * Form.coordFun a v := by
  have h : covectorEquiv d x = ∑ a, x a • covectorEquiv d (Pi.single a 1) := by
    conv_lhs => rw [← (Pi.basisFun ℝ (Coord d)).sum_repr x]
    simp
  have h' : ∀ a, covectorEquiv d (Pi.single a 1) v = Form.coordFun a v := fun a => by
    rw [← Pi.basisFun_apply, covectorEquiv, Basis.equiv_apply, Basis.dualBasis_apply]
    rfl
  simp [h, h']

theorem dualWBasis_covectorEquiv :
    ExteriorAlgebra.dualWBasis (covectorEquiv d) (coordBasis d) = Pi.basisFun ℝ (Coord d) := by
  refine Basis.eq_of_apply_eq fun a => ?_
  simp [ExteriorAlgebra.dualWBasis, covectorEquiv]

/-- The alternating forms of all degrees with the coefficients `f`. -/
def forms (d : ℕ) : Form d ≃ₗ[ℝ] (q : ℕ) → (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ :=
  (Form.exteriorEquiv d).symm ≪≫ₗ
    ExteriorAlgebra.formsEquiv (covectorEquiv d) (coordBasis d)

theorem apply_eq (f : Form d) {S : Finset (Coord d)} {q : ℕ} (h : S.card = q) :
    f S = forms d f q (Form.coordVec ∘ S.orderEmbOfFin h) := by
  subst h
  obtain ⟨η, rfl⟩ := (forms d).symm.surjective f
  rw [LinearEquiv.apply_symm_apply]
  change Form.exteriorEquiv d (ExteriorAlgebra.ofForms (covectorEquiv d) (coordBasis d) η) S = _
  have hb : Form.coordVec = ⇑(coordBasis d) := funext fun a => (coordBasis_apply a).symm
  rw [ExteriorAlgebra.ofForms, map_sum, Form.sum_apply, Finset.sum_eq_single S]
  · rw [map_smul, dualWBasis_covectorEquiv, Form.exteriorEquiv_basis, Form.smul_apply,
      Form.monomial_apply, if_pos rfl, mul_one, hb]
    rfl
  · intro T _ hT
    rw [map_smul, dualWBasis_covectorEquiv, Form.exteriorEquiv_basis, Form.smul_apply,
      Form.monomial_apply, if_neg hT.symm, mul_zero]
  · simp

/-- The forms of an element of the exterior algebra are natural in linear maps. -/
theorem toForms_map {E E' W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] (e : W ≃ₗ[ℝ] Module.Dual ℝ E)
    (e' : W' ≃ₗ[ℝ] Module.Dual ℝ E') (φ : W' →ₗ[ℝ] W) (T : E →L[ℝ] E')
    (h : ∀ a v, e (φ a) v = e' a (T v)) (w : ExteriorAlgebra ℝ W') :
    ∀ (q : ℕ) (v : Fin q → E), ExteriorAlgebra.toForms e (ExteriorAlgebra.map φ w) q v =
      ExteriorAlgebra.toForms e' w q (T ∘ v) := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    intro q v
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul]
    cases q with
    | zero => simp [ExteriorAlgebra.toForms_one_zero]
    | succ q => simp [ExteriorAlgebra.toForms_one_succ]
  | add a a' ha ha' =>
    intro q v
    simp [ha q v, ha' q v]
  | ι_mul a m ha =>
    intro q v
    rw [map_mul]
    change ExteriorAlgebra.toForms e (ExteriorAlgebra.map φ (ExteriorAlgebra.ι ℝ m) * _) q v = _
    rw [ExteriorAlgebra.map_apply_ι]
    cases q with
    | zero =>
      exact (congrArg (fun f => f v) (ExteriorAlgebra.toForms_ι_mul_zero e _ _)).trans
        (congrArg (fun f => f (T ∘ v)) (ExteriorAlgebra.toForms_ι_mul_zero e' m a)).symm
    | succ q =>
      refine (ExteriorAlgebra.toForms_ι_mul_apply e _ _ v).trans
        (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (ExteriorAlgebra.toForms_ι_mul_apply e' m a (T ∘ v)).symm)
      rw [ha q, h]
      rfl

/-- The pullback of coefficients is that of the alternating forms. -/
theorem forms_pullback (L : (Fin d → ℂ) →L[ℝ] (Fin e → ℂ)) (f : Form e) (q : ℕ) :
    forms d (Form.pullback L.toLinearMap f) q = (forms e f q).compContinuousLinearMap L := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : (Form.exteriorEquiv d).symm (Form.pullback L.toLinearMap f) =
      ExteriorAlgebra.map (Form.dualMap L.toLinearMap) ((Form.exteriorEquiv e).symm f) :=
    (Form.exteriorEquiv d).symm_apply_apply _
  change ExteriorAlgebra.toForms (covectorEquiv d)
    ((Form.exteriorEquiv d).symm (Form.pullback L.toLinearMap f)) q v = _
  rw [h]
  refine toForms_map (covectorEquiv d) (covectorEquiv e) _ L (fun a v => ?_) _ q v
  rw [covectorEquiv_apply, covectorEquiv_apply]
  exact Form.sum_dualMap_mul L.toLinearMap a v

variable {k : ℕ}

/-- The coefficients of an alternating form of degree `k`. -/
def coeff (k : ℕ) : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] Form d :=
  (forms d).symm.toLinearMap ∘ₗ
    LinearMap.single ℝ (fun q : ℕ => (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ) k

theorem forms_coeff (A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) : forms d (coeff k A) = Pi.single k A :=
  (forms d).apply_symm_apply _

theorem coeff_apply (A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) {S : Finset (Coord d)} (h : S.card = k) :
    coeff k A S = A (Form.coordVec ∘ S.orderEmbOfFin h) := by
  rw [apply_eq (coeff k A) h, forms_coeff, Pi.single_eq_same]

theorem coeff_mem_gr (A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) : coeff k A ∈ Form.gr d k := by
  intro S hS
  rw [apply_eq (coeff k A) rfl, forms_coeff, Pi.single_eq_of_ne hS]
  rfl

theorem coeff_forms {f : Form d} (hf : f ∈ Form.gr d k) : coeff k (forms d f k) = f := by
  refine Form.ext fun S => ?_
  by_cases h : S.card = k
  · rw [coeff_apply _ h, ← apply_eq f h]
  · rw [hf S h, coeff_mem_gr _ S h]

theorem pullback_coeff (L : (Fin d → ℂ) →L[ℝ] (Fin e → ℂ)) (A : (Fin e → ℂ) [⋀^Fin k]→L[ℝ] ℝ) :
    Form.pullback L.toLinearMap (coeff k A) = coeff k (A.compContinuousLinearMap L) := by
  refine (forms d).injective (funext fun q => ?_)
  rw [forms_pullback, forms_coeff, forms_coeff]
  rcases eq_or_ne q k with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    rfl

/-- The sum over all tuples of a symmetric function which vanishes where two indices agree. -/
theorem sum_tuples {I : Type*} [Fintype I] [LinearOrder I] (F : (Fin k → I) → ℝ)
    (h0 : ∀ f, ¬ Function.Injective f → F f = 0)
    (hs : ∀ f (π : Equiv.Perm (Fin k)), F (f ∘ π) = F f) :
    ∑ f, F f = k.factorial * ∑ S : {S : Finset I // S.card = k}, F (S.1.orderEmbOfFin S.2) := by
  let G : {S : Finset I // S.card = k} × Equiv.Perm (Fin k) → Fin k → I :=
    fun p => p.1.1.orderEmbOfFin p.1.2 ∘ p.2
  have hrange : ∀ p, Set.range (G p) = p.1.1 := fun p => by
    rw [Set.range_comp, p.2.surjective.range_eq, Set.image_univ, Finset.range_orderEmbOfFin]
  have hG : Function.Injective G := by
    rintro ⟨⟨S, hS⟩, π⟩ ⟨⟨T, hT⟩, ρ⟩ h
    obtain rfl : S = T := Finset.coe_injective ((hrange _).symm.trans ((congrArg _ h).trans
      (hrange _)))
    have : π = ρ := Equiv.ext fun i => (S.orderEmbOfFin hS).injective (congrFun h i)
    rw [this]
  have h := Fintype.sum_of_injective G hG (fun p => F (p.1.1.orderEmbOfFin p.1.2)) F
    (fun f hf => h0 f fun hi => hf ?_) fun p => (hs _ p.2).symm
  · rw [← h, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine (Finset.sum_const (F (S.1.orderEmbOfFin S.2))).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · have hc : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    have hr : ∀ i, f i ∈ Set.range ((Finset.univ.image f).orderEmbOfFin hc) := fun i => by
      rw [Finset.range_orderEmbOfFin]
      simp
    choose π hπ using hr
    exact ⟨⟨⟨_, hc⟩, Equiv.ofBijective π (Finite.injective_iff_bijective.1 fun i j hij => hi (by
      rw [← hπ i, ← hπ j, hij]))⟩, funext hπ⟩

/-- The sum of the products of the coefficients as a sum over all tuples of coordinates. -/
theorem sum_coeff_mul_coeff (A B : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) :
    ∑ S, coeff k A S * coeff k B S = (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Coord d,
      A (Form.coordVec ∘ f) * B (Form.coordVec ∘ f) := by
  rw [sum_tuples _ (fun f hf => ?_) fun f π => ?_,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]
  · rw [← Finset.sum_subset (Finset.filter_subset (fun S => S.card = k) Finset.univ)
      fun S _ hS => ?_, Finset.sum_subtype (p := fun S => S.card = k) _ (by simp)]
    · exact Finset.sum_congr rfl fun S _ => by rw [coeff_apply _ S.2, coeff_apply _ S.2]
    · rw [coeff_mem_gr A S fun h => hS (by simp [h]), zero_mul]
  · have h : A (Form.coordVec ∘ f) = 0 :=
      A.toAlternatingMap.map_eq_zero_of_not_injective _ fun h => hf h.of_comp
    rw [h, zero_mul]
  · have h : ∀ C : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ, C (Form.coordVec ∘ f ∘ π) =
        ((Equiv.Perm.sign π : ℤ) : ℝ) * C (Form.coordVec ∘ f) := fun C =>
      (C.toAlternatingMap.map_perm (Form.coordVec ∘ f) π).trans
        ((Units.smul_def _ _).trans (zsmul_eq_mul _ _))
    have hs : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [h, h]
    linear_combination (A (Form.coordVec ∘ f) * B (Form.coordVec ∘ f)) * hs

end Published.Links.SquareIntegrableForm
