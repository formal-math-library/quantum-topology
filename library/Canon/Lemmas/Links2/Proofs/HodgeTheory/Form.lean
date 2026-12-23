/-
Forms in real coordinates on `ℂ^d` are alternating forms.
-/
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Calculus
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Forms given by coefficients as alternating forms

`HodgeRiemann.Form d` is the algebra of forms at a point of `ℂ^d`, given by their coefficients at
the sets of real coordinates.  It is the space of families of alternating forms on `ℂ^d`, one in
each degree.  Under this identification degrees, pullbacks and the exterior derivative of fields of
forms are those of Mathlib.

## Main definitions

* `Published2.Links.HodgeTheory.formsEquiv`: the identification.

## Main results

* `formsEquiv_pullback`: pullback along a real linear map.
* `formsEquiv_extD`: the exterior derivative.
-/

open HodgeRiemann Module

noncomputable section

namespace Published2.Links.HodgeTheory

variable {d e : ℕ}

/-- The vectors of the real coordinates form a basis of `ℂ^d`. -/
def coordBasis (d : ℕ) : Basis (Coord d) ℝ (Fin d → ℂ) :=
  Basis.ofEquivFun (Form.coordEquiv d)

theorem coordBasis_apply (a : Coord d) : coordBasis d a = Form.coordVec a := by
  classical
  rw [coordBasis, Basis.coe_ofEquivFun]
  show ∑ b, (Pi.single a (1 : ℝ) : Coord d → ℝ) b • Form.coordVec b = _
  simp [Pi.single_apply]

theorem coordBasis_repr (v : Fin d → ℂ) (a : Coord d) :
    (coordBasis d).repr v a = Form.coordFun a v :=
  rfl

/-- Covectors in real coordinates as the dual space. -/
def dualEquiv (d : ℕ) : (Coord d → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin d → ℂ) :=
  (coordBasis d).dualBasis.equivFun.symm

theorem dualEquiv_apply (m : Coord d → ℝ) (v : Fin d → ℂ) :
    dualEquiv d m v = ∑ a, m a * Form.coordFun a v := by
  simp [dualEquiv, Basis.equivFun_symm_apply, coordBasis_repr]

theorem dualEquiv_single (a : Coord d) (v : Fin d → ℂ) :
    dualEquiv d (Pi.single a 1) v = Form.coordFun a v := by
  simp [dualEquiv_apply, Pi.single_apply]

/-- **The forms in real coordinates are the families of alternating forms**, one in each degree. -/
def formsEquiv (d : ℕ) : Form d ≃ₗ[ℝ] (q : ℕ) → (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ :=
  (Form.exteriorEquiv d).symm.trans (ExteriorAlgebra.formsEquiv (dualEquiv d) (coordBasis d))

theorem formsEquiv_apply (f : Form d) :
    formsEquiv d f = ExteriorAlgebra.toForms (dualEquiv d) ((Form.exteriorEquiv d).symm f) :=
  rfl

/-- The value of a form on the vectors of an increasing tuple of coordinates is its coefficient at
the set of these coordinates. -/
theorem formsEquiv_coordVec (f : Form d) {q : ℕ} (t : Set.powersetCard (Coord d) q) :
    formsEquiv d f q (Form.coordVec ∘ Set.powersetCard.ofFinEmbEquiv.symm t) =
      f (t : Finset (Coord d)) := by
  have hb : (Form.coordVec : Coord d → Fin d → ℂ) = coordBasis d :=
    funext fun a => (coordBasis_apply a).symm
  have hw : ExteriorAlgebra.dualWBasis (dualEquiv d) (coordBasis d) = Pi.basisFun ℝ (Coord d) := by
    refine Basis.eq_of_apply_eq fun a => (dualEquiv d).injective (LinearMap.ext fun v => ?_)
    rw [Pi.basisFun_apply, dualEquiv_single]
    simp [ExteriorAlgebra.dualWBasis, coordBasis_repr]
  conv_lhs => rw [← Form.sum_smul_monomial f]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, formsEquiv_apply, Form.exteriorEquiv_symm_monomial, ← hw,
    hb, ExteriorAlgebra.toForms_basis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact (Finset.sum_eq_single _ (fun x _ hx => if_neg hx)
    fun h => absurd (Finset.mem_univ _) h).trans (if_pos rfl)

/-- **The forms of degree `k` in coordinates are those whose alternating forms in all other degrees
vanish.** -/
theorem mem_gr_iff_formsEquiv {k : ℕ} {f : Form d} :
    f ∈ Form.gr d k ↔ ∀ q, q ≠ k → formsEquiv d f q = 0 := by
  refine ⟨fun hf q hq => ?_, fun h s hs => ?_⟩
  · refine ExteriorAlgebra.ext_increasing (coordBasis d) fun t => ?_
    rw [show (coordBasis d : Coord d → Fin d → ℂ) = Form.coordVec from funext coordBasis_apply,
      formsEquiv_coordVec]
    exact hf _ (by rwa [Set.powersetCard.card_eq t])
  · rw [← formsEquiv_coordVec f (⟨s, rfl⟩ : Set.powersetCard (Coord d) s.card), h _ hs]
    rfl

/-- The forms of degree `k` in coordinates are the alternating forms of degree `k`. -/
def gradedEquiv (d k : ℕ) : Form.gr d k ≃ₗ[ℝ] (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ where
  toFun f := formsEquiv d f k
  map_add' f g := by rw [Submodule.coe_add, map_add]; rfl
  map_smul' r f := by rw [Submodule.coe_smul, map_smul]; rfl
  invFun w := ⟨(formsEquiv d).symm (Pi.single k w), mem_gr_iff_formsEquiv.2 fun q hq => by
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hq]⟩
  left_inv f := Subtype.ext <| (formsEquiv d).symm_apply_eq.2 <| funext fun q => by
    by_cases hq : q = k
    · subst hq
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, mem_gr_iff_formsEquiv.1 f.2 q hq]
  right_inv w := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]

theorem gradedEquiv_apply {k : ℕ} (f : Form.gr d k) : gradedEquiv d k f = formsEquiv d f k :=
  rfl

theorem formsEquiv_gradedEquiv_symm {k : ℕ} (w : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) :
    formsEquiv d ((gradedEquiv d k).symm w) k = w :=
  (gradedEquiv d k).apply_symm_apply w

/-- Multiplication by the differential of a coordinate on the left is the wedge product with it. -/
theorem formsEquiv_coordForm_mul (a : Coord d) (f : Form d) {q : ℕ} (v : Fin (q + 1) → Fin d → ℂ) :
    formsEquiv d (Form.coordForm a * f) (q + 1) v =
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * Form.coordFun a (v i) *
        formsEquiv d f q (i.removeNth v) := by
  have h : (Form.exteriorEquiv d).symm (Form.coordForm a) =
      ExteriorAlgebra.ι ℝ (Pi.single a 1) := by
    rw [Form.coordForm_eq]
    exact (Form.exteriorAlgEquiv d).symm_apply_apply _
  rw [formsEquiv_apply, Form.symm_mul, h, ExteriorAlgebra.toForms_ι_mul_apply]
  simp only [dualEquiv_single]
  rfl

/-- **Pullback of forms along a real linear map is composition with the map.** -/
theorem formsEquiv_pullback (g : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (f : Form e) (q : ℕ)
    (v : Fin q → Fin d → ℂ) :
    formsEquiv d (Form.pullback g f) q v = formsEquiv e f q (g ∘ v) := by
  obtain ⟨x, rfl⟩ := (Form.exteriorAlgEquiv e).surjective f
  rw [Form.pullback_exteriorAlgEquiv]
  have h1 : ∀ {l : ℕ} (y : ExteriorAlgebra ℝ (Coord l → ℝ)),
      formsEquiv l (Form.exteriorAlgEquiv l y) = ExteriorAlgebra.toForms (dualEquiv l) y := fun y =>
    congrArg (ExteriorAlgebra.toForms _) ((Form.exteriorEquiv _).symm_apply_apply y)
  rw [h1, h1]
  induction x using CliffordAlgebra.left_induction generalizing q with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul]
    cases q with
    | zero => simp [ExteriorAlgebra.toForms_one_zero]
    | succ q => simp [ExteriorAlgebra.toForms_one_succ]
  | add a a' ha ha' => simp [ha q v, ha' q v]
  | ι_mul a m ha =>
    rw [map_mul]
    rw [show ExteriorAlgebra.map (Form.dualMap g) (CliffordAlgebra.ι _ m) =
      ExteriorAlgebra.ι ℝ (Form.dualMap g m) from ExteriorAlgebra.map_apply_ι _ m]
    cases q with
    | zero =>
      rw [ExteriorAlgebra.toForms_ι_mul_zero]
      exact (congrArg (fun w : (Fin e → ℂ) [⋀^Fin 0]→L[ℝ] ℝ => w (g ∘ v))
        (ExteriorAlgebra.toForms_ι_mul_zero (dualEquiv e) m a)).symm
    | succ q =>
      rw [ExteriorAlgebra.toForms_ι_mul_apply]
      refine Eq.trans ?_ (ExteriorAlgebra.toForms_ι_mul_apply (dualEquiv e) m a _).symm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha q, dualEquiv_apply, Form.sum_dualMap_mul, dualEquiv_apply]
      rfl

/-- **The exterior derivative of a field of forms in coordinates is the exterior derivative of
Mathlib.** -/
theorem formsEquiv_extD {F : (Fin d → ℂ) → Form d} {z : Fin d → ℂ} (hF : DifferentiableAt ℝ F z)
    (q : ℕ) :
    formsEquiv d (Form.extD F z) (q + 1) = extDeriv (fun w => formsEquiv d (F w) q) z := by
  let L : Form d →L[ℝ] (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.proj q ∘ₗ (formsEquiv d).toLinearMap)
  have hL : fderiv ℝ (fun w => formsEquiv d (F w) q) z = L.comp (fderiv ℝ F z) :=
    (L.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  ext v
  rw [extDeriv, hL, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Form.extD, map_sum,
    Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  simp only [formsEquiv_coordForm_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Form.sum_coordFun (v i)]
  simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc]
  simp [L]

end Published2.Links.HodgeTheory
