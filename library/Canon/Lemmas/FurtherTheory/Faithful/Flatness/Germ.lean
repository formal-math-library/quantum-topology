/-
The germs of functions on a family of Kähler manifolds.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Curvature
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Germ
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The germs of functions on a family of Kähler manifolds

On a vector space `E` with a one-form `θ` let `J t`, for `t` in another vector space `T`, be complex
structures with holomorphic coordinates `ζ t`, for which `-dθ` is nondegenerate and of type
`(1, 1)`.  The germs of complex functions on `T × E` with the derivatives along `E` are a ring with
derivations of the kind studied before.

## Main definitions

* `FurtherTheory.Faithful.IsKaehlerFamilyAt`: such a family near a point;
* `FurtherTheory.Faithful.IsKaehlerFamilyAt.kaehlerFrame`: the germs.
-/

open Filter Matrix
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two-form `-dθ` of a one-form `θ` on a vector space. -/
def curvatureOf (θ : E → E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ θ x).flip - fderiv ℝ θ x

theorem curvatureOf_apply (θ : E → E →L[ℝ] ℝ) (x v w : E) :
    curvatureOf θ x v w = fderiv ℝ θ x w v - fderiv ℝ θ x v w := rfl

/-- The two-form in a basis. -/
theorem curvatureOf_eq_sum {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ E) (θ : E → E →L[ℝ] ℝ)
    (x v w : E) : curvatureOf θ x v w =
      ∑ k, (∑ j, b.coord j v * curvatureOf θ x (b j) (b k)) * b.coord k w := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The covariant derivative `df + q f θ` of a function along the second variable. -/
def fibreCov (θ : E → E →L[ℝ] ℝ) (q : ℂ) (f : T × E → ℂ) (p : T × E) : E →L[ℝ] ℂ :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ T E) +
    (f p * q) • Complex.ofRealCLM.comp (θ p.2)

theorem fibreCov_apply (θ : E → E →L[ℝ] ℝ) (q : ℂ) (f : T × E → ℂ) (p : T × E) (v : E) :
    fibreCov θ q f p v = fderiv ℝ f p (0, v) + q * (θ p.2 v : ℂ) * f p := by
  have h : fibreCov θ q f p v = fderiv ℝ f p (0, v) + f p * q * (θ p.2 v : ℂ) := rfl
  rw [h]
  ring

/-- Near `p₀` the complex structures `J`, depending on a parameter, have holomorphic coordinates
`ζ`, and the two-form `-dθ` is nondegenerate and of type `(1, 1)`. -/
structure IsKaehlerFamilyAt (θ : E → E →L[ℝ] ℝ) (J : T × E → E →L[ℝ] E) (ζ : T × E → ι → ℂ)
    (p₀ : T × E) : Prop where
  contDiffAt_form : ContDiffAt ℝ ∞ θ p₀.2
  nondegenerate : ∀ v, (∀ w, curvatureOf θ p₀.2 v w = 0) → v = 0
  compatible : ∀ᶠ p in 𝓝 p₀, ∀ v w, curvatureOf θ p.2 (J p v) (J p w) = curvatureOf θ p.2 v w
  contDiffAt_coord : ContDiffAt ℝ ∞ ζ p₀
  bijective : Function.Bijective fun v => fderiv ℝ ζ p₀ (0, v)
  holomorphic : ∀ᶠ p in 𝓝 p₀, ∀ v, fderiv ℝ ζ p (0, J p v) = Complex.I • fderiv ℝ ζ p (0, v)

namespace smoothGerm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

/-- The sum of the germs of finitely many functions. -/
theorem sum_mk {κ : Type*} (s : Finset κ) {f : κ → V → ℂ} (hf : ∀ k, ContDiffAt ℝ ∞ (f k) x) :
    ∑ k ∈ s, mk (f k) (hf k) =
      mk (fun y => ∑ k ∈ s, f k y) (ContDiffAt.sum fun k _ => hf k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ih]
    refine Subtype.ext (Germ.coe_eq.2 (.of_forall fun y => ?_))
    beta_reduce
    rw [Finset.sum_insert hk]

/-- The germ of a real function. -/
def ofReal (f : V → ℝ) (hf : ContDiffAt ℝ ∞ f x) : smoothGerm x :=
  mk (fun y => (f y : ℂ)) (Complex.ofRealCLM.contDiff.contDiffAt.comp x hf)

theorem ofReal_mul {f g : V → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ofReal f hf * ofReal g hg = ofReal (fun y => f y * g y) (hf.mul hg) :=
  Subtype.ext (Germ.coe_eq.2 (.of_forall fun _ => (Complex.ofReal_mul _ _).symm))

theorem sum_ofReal {κ : Type*} (s : Finset κ) {f : κ → V → ℝ} (hf : ∀ k, ContDiffAt ℝ ∞ (f k) x) :
    ∑ k ∈ s, ofReal (f k) (hf k) =
      ofReal (fun y => ∑ k ∈ s, f k y) (ContDiffAt.sum fun k _ => hf k) :=
  (sum_mk s _).trans (Subtype.ext (Germ.coe_eq.2 (.of_forall fun _ =>
    (Complex.ofReal_sum _ _).symm)))

theorem deriv_ofReal {f : V → ℝ} (hf : ContDiffAt ℝ ∞ f x) (v : V) :
    deriv v (ofReal f hf) = ofReal (fun y => fderiv ℝ f y v)
      ((hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const) := by
  refine (deriv_mk _ v).trans (mk_eq_mk.2 ?_)
  have h2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt (by simp)
  filter_upwards [h2] with y hy
  exact congrArg (fun L : V →L[ℝ] ℂ => L v)
    (Complex.ofRealCLM.hasFDerivAt.comp y hy.hasFDerivAt).fderiv

theorem contDiffAt_conj {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => conj (f y)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

/-- The germ of the conjugate function. -/
def star (f : V → ℂ) (hf : ContDiffAt ℝ ∞ f x) : smoothGerm x :=
  mk (fun y => conj (f y)) (contDiffAt_conj hf)

theorem deriv_star {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f x) (v : V) :
    deriv v (star f hf) = star (fun y => fderiv ℝ f y v) (contDiffAt_fderiv_apply hf v) := by
  refine (deriv_mk _ v).trans (mk_eq_mk.2 ?_)
  filter_upwards [eventually_differentiableAt hf] with y hy
  exact congrArg (fun L : V →L[ℝ] ℂ => L v)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y hy.hasFDerivAt).fderiv

end smoothGerm

namespace IsKaehlerFamilyAt

variable {θ : E → E →L[ℝ] ℝ} {J : T × E → E →L[ℝ] E} {ζ : T × E → ι → ℂ} {p₀ : T × E}
  (h : IsKaehlerFamilyAt θ J ζ p₀) (b : Module.Basis (ι ⊕ ι) ℝ E)

omit [DecidableEq ι] in
include h in
theorem contDiffAt_form_comp (v : E) : ContDiffAt ℝ ∞ (fun p : T × E => θ p.2 v) p₀ :=
  (h.contDiffAt_form.comp p₀ contDiffAt_snd).clm_apply contDiffAt_const

/-- The germs of the coefficients of the one-form. -/
def formGerm (j : ι ⊕ ι) : smoothGerm p₀ :=
  smoothGerm.ofReal _ (h.contDiffAt_form_comp (b j))

omit [DecidableEq ι] in
include h in
theorem contDiffAt_curvatureOf (v w : E) :
    ContDiffAt ℝ ∞ (fun p : T × E => curvatureOf θ p.2 v w) p₀ := by
  have h1 : ContDiffAt ℝ ∞ (fun p : T × E => fderiv ℝ θ p.2) p₀ :=
    (h.contDiffAt_form.fderiv_right (m := ∞) le_rfl).comp p₀ contDiffAt_snd
  exact ((h1.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    ((h1.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

omit [DecidableEq ι] in
/-- The coefficients of the two-form are the derivatives of those of the one-form. -/
theorem deriv_formGerm_sub (j k : ι ⊕ ι) :
    smoothGerm.deriv (0, b k) (h.formGerm b j) - smoothGerm.deriv (0, b j) (h.formGerm b k) =
      smoothGerm.ofReal _ (h.contDiffAt_curvatureOf (b j) (b k)) := by
  rw [formGerm, formGerm, smoothGerm.deriv_ofReal, smoothGerm.deriv_ofReal]
  refine Subtype.ext (Germ.coe_eq.2 ?_)
  have h2 : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ θ p.2 :=
    continuousAt_snd.eventually (((h.contDiffAt_form.of_le (m := 1) (by simp)).eventually
      (by simp)).mono fun _ h => h.differentiableAt (by simp))
  filter_upwards [h2] with p hp
  have h3 : ∀ v w : E, fderiv ℝ (fun p : T × E => θ p.2 v) p (0, w) = fderiv ℝ θ p.2 w v :=
    fun v w => by
      have h4 : HasFDerivAt (fun p : T × E => θ p.2 v)
          (((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ θ p.2)).comp
            (ContinuousLinearMap.snd ℝ T E)) p :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
          (hp.hasFDerivAt.comp p hasFDerivAt_snd)
      rw [h4.fderiv]
      rfl
  simp only [h3, curvatureOf_apply, Complex.ofReal_sub]

/-- The coefficients of the two-form. -/
def twoForm : Matrix (ι ⊕ ι) (ι ⊕ ι) (smoothGerm p₀) :=
  Matrix.of fun j k => smoothGerm.ofReal _ (h.contDiffAt_curvatureOf (b j) (b k))

omit [DecidableEq ι] in
theorem twoForm_apply (j k : ι ⊕ ι) : h.twoForm b j k =
    smoothGerm.deriv (0, b k) (h.formGerm b j) - smoothGerm.deriv (0, b j) (h.formGerm b k) :=
  (h.deriv_formGerm_sub b j k).symm

theorem isUnit_det_twoForm : IsUnit (h.twoForm b).det := by
  refine smoothGerm.isUnit_of_value_ne_zero ?_
  rw [AlgHom.map_det]
  intro h0
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.of fun j k => curvatureOf θ p₀.2 (b j) (b k)
  have h1 : (smoothGerm.value p₀).mapMatrix (h.twoForm b) = Complex.ofRealHom.mapMatrix M := rfl
  rw [h1, ← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hv (b.equivFun.symm.injective ((h.nondegenerate _ fun w => ?_).trans (map_zero _).symm))
  have h2 : ∀ k, ∑ j, v j * curvatureOf θ p₀.2 (b j) (b k) = 0 := congrFun hv0
  rw [curvatureOf_eq_sum b]
  simp only [Module.Basis.coord_equivFun_symm, h2, zero_mul, Finset.sum_const_zero]

/-- The two-form in the frame `b`. -/
def symplecticFrame : SymplecticFrame ℂ (smoothGerm p₀) (ι ⊕ ι) where
  d j := smoothGerm.deriv (0, b j)
  pot := h.formGerm b
  inv := (h.twoForm b)⁻¹
  d_comm _ _ _ := smoothGerm.deriv_comm _ _ _
  mul_inv := (congrArg (· * (h.twoForm b)⁻¹) (Matrix.ext fun j k =>
    (h.twoForm_apply b j k).symm)).trans (Matrix.mul_nonsing_inv _ (h.isUnit_det_twoForm b))

theorem symplecticFrame_form : (h.symplecticFrame b).form = h.twoForm b :=
  Matrix.ext fun j k => (h.twoForm_apply b j k).symm

omit [DecidableEq ι] in
include h in
theorem contDiffAt_coord_apply (a : ι) : ContDiffAt ℝ ∞ (fun p => ζ p a) p₀ :=
  contDiffAt_pi.1 h.contDiffAt_coord a

/-- The germs of the coordinates. -/
def coord (a : ι) : smoothGerm p₀ :=
  smoothGerm.mk _ (h.contDiffAt_coord_apply a)

/-- The germs of the conjugate coordinates. -/
def coordBar (a : ι) : smoothGerm p₀ :=
  smoothGerm.star _ (h.contDiffAt_coord_apply a)

/-- The derivatives of the coordinates. -/
def jacobian : Matrix (ι ⊕ ι) (ι ⊕ ι) (smoothGerm p₀) :=
  Matrix.of fun j q => smoothGerm.deriv (0, b j) (Sum.elim h.coord h.coordBar q)

omit [DecidableEq ι] in
include h in
theorem fderiv_coord_apply (a : ι) (v : E) :
    fderiv ℝ (fun p => ζ p a) p₀ (0, v) = fderiv ℝ ζ p₀ (0, v) a := by
  rw [fderiv_pi fun a => (h.contDiffAt_coord_apply a).differentiableAt (by simp)]
  rfl

theorem isUnit_det_jacobian : IsUnit (h.jacobian b).det := by
  refine smoothGerm.isUnit_of_value_ne_zero ?_
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let dζ : E →L[ℝ] ι → ℂ := (fderiv ℝ ζ p₀).comp (ContinuousLinearMap.inr ℝ T E)
  let L : E →ₗ[ℝ] ℂ := ∑ a, ((LinearMap.mulLeft ℝ (c (Sum.inl a))).comp
      ((LinearMap.proj a).comp dζ.toLinearMap) + (LinearMap.mulLeft ℝ (c (Sum.inr a))).comp
        (Complex.conjAe.toLinearMap.comp ((LinearMap.proj a).comp dζ.toLinearMap)))
  have hLv : ∀ v, L v = ∑ a, (c (Sum.inl a) * dζ v a + c (Sum.inr a) * conj (dζ v a)) := fun v => by
    simp [L, LinearMap.sum_apply]
  have hL : L = 0 := b.ext fun j => by
    have h1 := congrFun hc0 j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h1
    rw [LinearMap.zero_apply, hLv]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h1
    have h2 : (smoothGerm.value p₀).mapMatrix (h.jacobian b) j (Sum.inl a) = dζ (b j) a :=
      h.fderiv_coord_apply a (b j)
    have h3 : (smoothGerm.value p₀).mapMatrix (h.jacobian b) j (Sum.inr a) = conj (dζ (b j) a) :=
      (congrArg (smoothGerm.value p₀)
        (smoothGerm.deriv_star (h.contDiffAt_coord_apply a) (0, b j))).trans (congrArg conj h2)
    rw [h2, h3, mul_comm, mul_comm (c (Sum.inr a))]
  refine hc (funext fun q => ?_)
  have h1 : ∀ a (r : ℂ), c (Sum.inl a) * r + c (Sum.inr a) * conj r = 0 := fun a r => by
    obtain ⟨v, hv⟩ := h.bijective.2 (Pi.single a r)
    have h2 : dζ v = Pi.single a r := hv
    have h3 := hLv v
    rw [hL, LinearMap.zero_apply, h2] at h3
    rw [h3]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  have h2 : ∀ a, c (Sum.inl a) = 0 ∧ c (Sum.inr a) = 0 := fun a => by
    have h3 := h1 a 1
    have h4 := h1 a Complex.I
    rw [map_one, mul_one, mul_one] at h3
    rw [Complex.conj_I, mul_neg, ← sub_eq_add_neg, ← sub_mul] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_right Complex.I_ne_zero
    exact ⟨by linear_combination (h3 + h5) / 2, by linear_combination (h3 - h5) / 2⟩
  cases q with
  | inl a => exact (h2 a).1
  | inr a => exact (h2 a).2

variable [FiniteDimensional ℝ E]

omit [DecidableEq ι] in
include h in
/-- The complex structures depend smoothly on the parameter and the point. -/
theorem contDiffAt_complexStructure : ContDiffAt ℝ ∞ J p₀ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A : T × E → E →L[ℝ] ι → ℂ := fun p =>
    (fderiv ℝ ζ p).comp (ContinuousLinearMap.inr ℝ T E)
  have hA : ContDiffAt ℝ ∞ A p₀ :=
    (h.contDiffAt_coord.fderiv_right (m := ∞) le_rfl).clm_comp contDiffAt_const
  let e : E ≃L[ℝ] ι → ℂ :=
    (LinearEquiv.ofBijective (A p₀).toLinearMap h.bijective).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] ι → ℂ) = A p₀ := ContinuousLinearMap.ext fun _ => rfl
  have h1 : ContDiffAt ℝ ∞ (fun p => (A p).inverse) p₀ :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) p₀ (he ▸ contDiffAt_map_inverse e) hA
  refine (h1.clm_comp (hA.const_smul Complex.I)).congr_of_eventuallyEq ?_
  filter_upwards [h.holomorphic, hA.continuousAt.eventually (he ▸ e.nhds)] with p hp hpe
  obtain ⟨e', he'⟩ := hpe
  ext v
  have h2 : A p (J p v) = Complex.I • A p v := hp v
  rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, ← h2, ← he',
    ContinuousLinearMap.inverse_equiv]
  exact (e'.symm_apply_apply _).symm

omit [DecidableEq ι] in
include h in
theorem contDiffAt_complexStructure_apply (j k : ι ⊕ ι) :
    ContDiffAt ℝ ∞ (fun p => b.coord k (J p (b j))) p₀ :=
  (b.coord k).toContinuousLinearMap.contDiff.contDiffAt.comp p₀
    (h.contDiffAt_complexStructure.clm_apply contDiffAt_const)

/-- The matrix of the complex structures. -/
def complexStructure : Matrix (ι ⊕ ι) (ι ⊕ ι) (smoothGerm p₀) :=
  Matrix.of fun j k => smoothGerm.ofReal _ (h.contDiffAt_complexStructure_apply b j k)

/-- The complex structures preserve the two-form. -/
theorem complexStructure_mul : h.complexStructure b * (h.symplecticFrame b).form *
    (h.complexStructure b)ᵀ = (h.symplecticFrame b).form := by
  rw [symplecticFrame_form]
  ext j m
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, complexStructure, twoForm, Matrix.of_apply,
    smoothGerm.ofReal_mul, smoothGerm.sum_ofReal]
  refine Subtype.ext (Germ.coe_eq.2 ?_)
  filter_upwards [h.compatible] with p hp
  rw [← curvatureOf_eq_sum, hp]

omit [DecidableEq ι] in
/-- The complex structures act on the differential of a function with complex linear or complex
antilinear differential as a scalar. -/
theorem sum_complexStructure_mul {f : T × E → ℂ} (hf : ContDiffAt ℝ ∞ f p₀) {r : ℂ}
    (hr : ∀ᶠ p in 𝓝 p₀, ∀ v, fderiv ℝ f p (0, J p v) = r * fderiv ℝ f p (0, v)) (j : ι ⊕ ι) :
    ∑ k, h.complexStructure b j k * smoothGerm.deriv (0, b k) (smoothGerm.mk f hf) =
      r • smoothGerm.deriv (0, b j) (smoothGerm.mk f hf) := by
  refine (smoothGerm.sum_mk (x := p₀) Finset.univ (f := fun k p =>
    (b.coord k (J p (b j)) : ℂ) * fderiv ℝ f p (0, b k)) fun k =>
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p₀
        (h.contDiffAt_complexStructure_apply b j k)).mul
          (smoothGerm.contDiffAt_fderiv_apply hf _)).trans (Subtype.ext (Germ.coe_eq.2 ?_))
  filter_upwards [hr] with p hp
  refine Eq.trans ?_ (hp (b j))
  conv_rhs => rw [← b.sum_repr (J p (b j))]
  have h1 : ∀ c : ι ⊕ ι → ℝ, ((0 : T), ∑ k, c k • b k) = ∑ k, c k • ((0 : T), b k) := fun c => by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun k _ => ((fderiv ℝ f p).map_smul _ _).symm

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
include h in
theorem eventually_fderiv_coord (a : ι) : ∀ᶠ p in 𝓝 p₀, ∀ v,
    fderiv ℝ (fun p => ζ p a) p (0, J p v) = Complex.I * fderiv ℝ (fun p => ζ p a) p (0, v) := by
  have h1 : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ ζ p :=
    ((h.contDiffAt_coord.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt (by simp)
  filter_upwards [h.holomorphic, h1] with p hp hd v
  have h2 : ∀ v, fderiv ℝ (fun p => ζ p a) p v = fderiv ℝ ζ p v a := fun v => by
    rw [fderiv_pi fun a => differentiableAt_pi.1 hd a]
    rfl
  rw [h2, h2, hp, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
include h in
theorem eventually_fderiv_coordBar (a : ι) : ∀ᶠ p in 𝓝 p₀, ∀ v,
    fderiv ℝ (fun p => conj (ζ p a)) p (0, J p v) =
      -Complex.I * fderiv ℝ (fun p => conj (ζ p a)) p (0, v) := by
  filter_upwards [h.eventually_fderiv_coord a,
    smoothGerm.eventually_differentiableAt (h.contDiffAt_coord_apply a)] with p hp hd v
  have h2 : ∀ v, fderiv ℝ (fun p => conj (ζ p a)) p v = conj (fderiv ℝ (fun p => ζ p a) p v) :=
    fun v => congrArg (fun L : T × E →L[ℝ] ℂ => L v)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  rw [h2, h2, hp, map_mul, Complex.conj_I]

/-- The germs of the functions of a family of Kähler manifolds. -/
def kaehlerFrame : KaehlerFrame ℂ (smoothGerm p₀) (ι ⊕ ι) ι where
  toSymplecticFrame := h.symplecticFrame b
  z := h.coord
  zbar := h.coordBar
  dual := (h.jacobian b)⁻¹
  dual_mul := Matrix.nonsing_inv_mul _ (h.isUnit_det_jacobian b)
  mul_dual := Matrix.mul_nonsing_inv _ (h.isUnit_det_jacobian b)
  poisson_z a a' := (h.symplecticFrame b).poisson_eq_zero (h.complexStructure_mul b)
    Complex.I_mul_I (h.sum_complexStructure_mul b _ (h.eventually_fderiv_coord a))
      (h.sum_complexStructure_mul b _ (h.eventually_fderiv_coord a'))
  poisson_zbar a a' := (h.symplecticFrame b).poisson_eq_zero (h.complexStructure_mul b)
    (r := -Complex.I) (s := -Complex.I) (by simp)
      (h.sum_complexStructure_mul b (smoothGerm.contDiffAt_conj (h.contDiffAt_coord_apply a))
        (h.eventually_fderiv_coordBar a))
      (h.sum_complexStructure_mul b (smoothGerm.contDiffAt_conj (h.contDiffAt_coord_apply a'))
        (h.eventually_fderiv_coordBar a'))

/-- The germs of the functions of a family of Kähler manifolds, with the connection form `q θ` and
the logarithm `φ` of a density. -/
def hitchinFrame (q : ℂ) (φ : smoothGerm p₀) : HitchinFrame (smoothGerm p₀) (ι ⊕ ι) ι where
  toKaehlerFrame := h.kaehlerFrame b
  J := h.complexStructure b
  q := q
  φ := φ
  J_z a j := h.sum_complexStructure_mul b (h.contDiffAt_coord_apply a)
    (h.eventually_fderiv_coord a) j
  J_zbar a j := h.sum_complexStructure_mul b
    (smoothGerm.contDiffAt_conj (h.contDiffAt_coord_apply a)) (h.eventually_fderiv_coordBar a) j

/-- The covariant derivative of the germ of a function. -/
theorem isGermOf_cov {q : ℂ} {φ γ : smoothGerm p₀} {f : T × E → ℂ} (hf : smoothGerm.IsGermOf γ f)
    (j : ι ⊕ ι) : smoothGerm.IsGermOf ((h.hitchinFrame b q φ).cov j γ) fun p =>
      fibreCov θ q f p (b j) := by
  have h1 : smoothGerm.IsGermOf (h.formGerm b j) fun p => (θ p.2 (b j) : ℂ) := rfl
  exact ((hf.deriv (0, b j)).add ((h1.smul q).mul hf)).congr
    (.of_forall fun p => (fibreCov_apply θ q f p (b j)).symm)

end IsKaehlerFamilyAt

end FurtherTheory.Faithful
