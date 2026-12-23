/-
The germs of the values of Hitchin's operator.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Germ

/-!
# The germs of the values of Hitchin's operator

On a vector space with a family of Kähler structures Hitchin's operator can be written with the
Hamiltonian vector fields of any functions whose differentials span the cotangent spaces.

## Main result

* `FurtherTheory.Faithful.IsKaehlerFamilyAt.isGermOf_hitchin`.
-/

open Filter Matrix
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

open smoothGerm

variable {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  {θ : E → E →L[ℝ] ℝ} {J : T × E → E →L[ℝ] E} {ζ : T × E → ι → ℂ} {p₀ : T × E}
  (h : IsKaehlerFamilyAt θ J ζ p₀) (b : Module.Basis (ι ⊕ ι) ℝ E) {q : ℂ} {φ : T × E → ℂ}
  {Φ : smoothGerm p₀} (hφ : IsGermOf Φ φ)

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
/-- The values of a real linear map on a vector. -/
theorem apply_eq_sum_coord (L : E →L[ℝ] ℂ) (v : E) : L v = ∑ j, (b.coord j v : ℂ) * L (b j) := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, Complex.real_smul, Module.Basis.coord_apply]

variable {H : α → E → ℝ} {X : α → E → E} {β : α → T × E → ℂ} {f : T × E → ℂ} {F : smoothGerm p₀}
  {v : T}
  (hH : ∀ a, ContDiffAt ℝ ∞ (H a) p₀.2) (hX : ∀ a, ContDiffAt ℝ ∞ (X a) p₀.2)
  (hXH : ∀ᶠ x in 𝓝 p₀.2, ∀ a w, curvatureOf θ x (X a x) w = fderiv ℝ (H a) x w)
  (hβ : ∀ a, ContDiffAt ℝ ∞ (β a) p₀) (hf : IsGermOf F f)
  (hβf : ∀ᶠ p in 𝓝 p₀, ∀ w, ∑ a, (fderiv ℝ (H a) p.2 w : ℂ) * β a p =
    2⁻¹ * (fibreCov θ q f p (fderiv ℝ J p (v, 0) w) -
      Complex.I * fibreCov θ q f p (J p (fderiv ℝ J p (v, 0) w))))

omit [FiniteDimensional ℝ E] in
/-- The derivative of the germ of a real function of the second variable. -/
theorem isGermOf_deriv_ofReal {H : E → ℝ} (hH : ContDiffAt ℝ ∞ H p₀.2) (w : E) {γ : smoothGerm p₀}
    (hγ : IsGermOf γ fun p => (H p.2 : ℂ)) :
    IsGermOf (deriv (0, w) γ) fun p => (fderiv ℝ H p.2 w : ℂ) := by
  refine (hγ.deriv (0, w)).congr ?_
  have h1 : ∀ᶠ x in 𝓝 p₀.2, DifferentiableAt ℝ H x :=
    ((hH.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt (by simp)
  filter_upwards [continuousAt_snd.eventually h1] with p hp
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp p (hp.hasFDerivAt.comp p hasFDerivAt_snd)
  exact congrArg (fun L : T × E →L[ℝ] ℂ => L (0, w)) h2.fderiv

omit [DecidableEq ι] in
/-- The derivative of the matrix of the complex structures in the direction of a parameter. -/
theorem IsKaehlerFamilyAt.isGermOf_deriv_complexStructure (v : T) (j k : ι ⊕ ι) :
    IsGermOf (deriv (v, 0) (h.complexStructure b j k)) fun p =>
      (b.coord k (fderiv ℝ J p (v, 0) (b j)) : ℂ) := by
  have h0 : IsGermOf (h.complexStructure b j k) fun p => (b.coord k (J p (b j)) : ℂ) := rfl
  refine (h0.deriv (v, 0)).congr ?_
  have h1 : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ J p :=
    ((h.contDiffAt_complexStructure.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  filter_upwards [h1] with p hp
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp p
    ((b.coord k).toContinuousLinearMap.hasFDerivAt.comp p
      (hp.hasFDerivAt.clm_apply (hasFDerivAt_const (b j) p)))
  refine (congrArg (fun L : T × E →L[ℝ] ℂ => L (v, 0)) h2.fderiv).trans ?_
  simp

include hφ hH hX hXH hβ hf hβf in
/-- Hitchin's operator through Hamiltonian vector fields. -/
theorem IsKaehlerFamilyAt.isGermOf_hitchin :
    IsGermOf ((h.hitchinFrame b q Φ).hitchin (deriv (v, 0)) F) fun p =>
      ∑ a, (fibreCov θ q (β a) p (X a p.2) + fderiv ℝ φ p (0, X a p.2) * β a p) := by
  set K := h.hitchinFrame b q Φ with hK
  have hreal : ∀ {g : E → ℝ}, ContDiffAt ℝ ∞ g p₀.2 →
      ContDiffAt ℝ ∞ (fun p : T × E => (g p.2 : ℂ)) p₀ := fun hg =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp p₀ (hg.comp p₀ contDiffAt_snd)
  let η : α → smoothGerm p₀ := fun a => smoothGerm.mk _ (hreal (hH a))
  let β' : α → smoothGerm p₀ := fun a => smoothGerm.mk _ (hβ a)
  have h1 : ∀ i, ∑ a, K.d i (η a) * β' a = K.variation (deriv (v, 0)) i F :=
    fun i => by
      have e1 : IsGermOf (∑ a, K.d i (η a) * β' a) fun p =>
          ∑ a, (fderiv ℝ (H a) p.2 (b i) : ℂ) * β a p := IsGermOf.sum fun a _ =>
        (isGermOf_deriv_ofReal (hH a) (b i) (isGermOf_mk _)).mul (isGermOf_mk _)
      have e0 : ∀ k l, IsGermOf (K.J k l) fun p => (b.coord l (J p (b k)) : ℂ) := fun k l => rfl
      have e2 : IsGermOf (K.variation (deriv (v, 0)) i F) fun p =>
          2⁻¹ * ∑ l, ((b.coord l (fderiv ℝ J p (v, 0) (b i)) : ℂ) - Complex.I *
            ∑ k, (b.coord k (fderiv ℝ J p (v, 0) (b i)) : ℂ) * (b.coord l (J p (b k)) : ℂ)) *
              fibreCov θ q f p (b l) :=
        (IsGermOf.sum fun l _ => ((h.isGermOf_deriv_complexStructure b v i l).sub
          ((IsGermOf.sum fun k _ => (h.isGermOf_deriv_complexStructure b v i k).mul
            (e0 k l)).smul Complex.I)).mul (h.isGermOf_cov b hf l)).smul 2⁻¹
      refine e1.ext e2 ?_
      filter_upwards [hβf] with p hp
      have e3 : ∀ l w, (b.coord l (J p w) : ℂ) =
          ∑ k, (b.coord k w : ℂ) * (b.coord l (J p (b k)) : ℂ) := fun l w => by
        conv_lhs => rw [← b.sum_repr w]
        simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
          Module.Basis.coord_apply]
      rw [hp, apply_eq_sum_coord b _ (fderiv ℝ J p (v, 0) (b i)),
        apply_eq_sum_coord b _ (J p (fderiv ℝ J p (v, 0) (b i))), Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [e3 l]
      ring
  -- the Hamiltonian vector fields
  have h2 : ∀ a j, ContDiffAt ℝ ∞ (fun x => b.coord j (X a x)) p₀.2 := fun a j =>
    (b.coord j).toContinuousLinearMap.contDiff.contDiffAt.comp p₀.2 (hX a)
  let ξ : α → ι ⊕ ι → smoothGerm p₀ := fun a j => smoothGerm.mk _ (hreal (h2 a j))
  have h3 : ∀ a i, ∑ j, ξ a j * K.form j i = K.d i (η a) := fun a i => by
    have e1 : IsGermOf (∑ j, ξ a j * K.form j i) fun p =>
        ∑ j, (b.coord j (X a p.2) : ℂ) * (curvatureOf θ p.2 (b j) (b i) : ℂ) :=
      IsGermOf.sum fun j _ => (isGermOf_mk _).mul (by
        have e2 : K.form = h.twoForm b := h.symplecticFrame_form b
        rw [e2]
        rfl)
    refine e1.ext (isGermOf_deriv_ofReal (hH a) (b i) (isGermOf_mk _)) ?_
    filter_upwards [continuousAt_snd.eventually hXH] with p hp
    rw [← hp a (b i)]
    conv_rhs => rw [← b.sum_repr (X a p.2)]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Module.Basis.coord_apply]
  have h4 : ∀ a j, ∑ i, K.d i (η a) * K.inv i j = ξ a j := fun a j => by
    have e1 : ∀ l, ∑ i, K.form l i * K.inv i j = if l = j then 1 else 0 := fun l => by
      rw [← Matrix.mul_apply, K.form_mul_inv, Matrix.one_apply]
    simp only [← h3, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, e1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h5 : K.hitchin (deriv (v, 0)) F =
      ∑ a, ∑ j, ξ a j * (K.cov j (β' a) + K.d j K.φ * β' a) := by
    rw [K.hitchin_eq_sum h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, h4]
  rw [h5]
  refine (IsGermOf.sum fun a _ => IsGermOf.sum fun j _ => (isGermOf_mk _).mul
    ((h.isGermOf_cov b (isGermOf_mk (hβ a)) j).add ((hφ.deriv (0, b j)).mul
      (isGermOf_mk (hβ a))))).congr (.of_forall fun p => ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 := apply_eq_sum_coord b ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ T E)) (X a p.2)
  rw [apply_eq_sum_coord b (fibreCov θ q (β a) p), show fderiv ℝ φ p (0, X a p.2) = _ from e1,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, ← mul_assoc]
  rfl

end FurtherTheory.Faithful

end
