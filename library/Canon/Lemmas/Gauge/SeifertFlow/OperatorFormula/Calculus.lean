/-
The calculus of a unit field on the smooth forms with twisted derivative.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Fibre
import Canon.Lemmas.Gauge.CircleInvariant.Algebra

/-!
# The twisted calculus of a unit field

On an oriented Riemannian three-manifold with a unit field `X`, let `Φ` be a coefficient form
whose curvature vanishes on `X`.  The smooth forms with values in `W`, the derivative `d_Φ`, the
contraction with `X`, the products with `η` and `dη` and the Hodge star then satisfy the
identities of `Gauge.CircleCalculus`.

## Main results

* `Gauge.FibreData.smoothContract`, `Gauge.FibreData.smoothWedge`, `Gauge.FibreData.smoothCurv`,
  `Gauge.FibreData.smoothStar`: its operators as linear maps of smooth forms.
* `Gauge.FibreData.calculus`: the calculus.
-/

open scoped Manifold ContDiff Bundle
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}

/-- The Hodge star of smooth forms with values in `W` is smooth. -/
def HasSmoothStar (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Prop :=
  ∀ (k l : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W),
    Manifold.IsSmoothForm I β → Manifold.IsSmoothForm I (Manifold.hodgeStar g o l β)

namespace FibreData

variable (D : FibreData g o) {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}

omit [FiniteDimensional ℝ E] in
/-- The twisted derivative of a smooth form is smooth. -/
theorem isSmoothForm_twistedExtDeriv (hΦ : Manifold.IsSmoothForm I Φ) {k : ℕ}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W} (hβ : Manifold.IsSmoothForm I β) :
    Manifold.IsSmoothForm I (twistedExtDeriv Φ β) :=
  hβ.extDeriv.add (Manifold.IsSmoothForm.wedgeOne _ hΦ hβ)

/-- The product with the dual form of a smooth form is smooth. -/
theorem isSmoothForm_wedgeForm {k : ℕ} {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W}
    (hβ : Manifold.IsSmoothForm I β) : Manifold.IsSmoothForm I (D.wedgeForm k β) :=
  Manifold.IsSmoothForm.wedgeOne _ D.isSmoothForm_form hβ

variable {D} (h3 : finrank ℝ E = 3) (hstar : HasSmoothStar g o W)

include h3 hstar in
/-- The contraction of a smooth form is smooth. -/
theorem isSmoothForm_contractForm (k : ℕ)
    (β : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W) (hβ : Manifold.IsSmoothForm I β) :
    Manifold.IsSmoothForm I (D.contractForm k β) := by
  have key : ∀ j, k + (j + 1) = 3 → Manifold.IsSmoothForm I (D.contractForm k β) := fun j hj => by
    have h := hodgeStar_wedgeForm (D := D) h3 j k (Manifold.hodgeStar g o j β) hj
    rw [hodgeStar_hodgeStar h3 (k + 1) j β (by omega) D] at h
    have hc : D.contractForm k β =
        (-1 : ℝ) ^ j • Manifold.hodgeStar g o k (D.wedgeForm j (Manifold.hodgeStar g o j β)) := by
      rw [h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rw [hc]
    exact (hstar _ k _ (D.isSmoothForm_wedgeForm (hstar _ j β hβ))).const_smul _
  rcases lt_or_ge k 3 with hk | hk
  · exact key (2 - k) (by omega)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [eq_zero_of_finrank_lt h3 β, show D.contractForm (j + 3) 0 =
      (0 : (x : M) → TangentSpace I x [⋀^Fin (j + 3)]→L[ℝ] W) from rfl]
    exact Manifold.isSmoothForm_zero

include h3 hstar in
/-- The product of a smooth form with the derivative of the dual form is smooth. -/
theorem isSmoothForm_curvForm : ∀ (k : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W),
    Manifold.IsSmoothForm I β → Manifold.IsSmoothForm I (curvForm D k β)
  | 0, _, hβ => Manifold.IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ)
      D.contMDiff_curvature (hstar _ 2 _ (D.isSmoothForm_wedgeForm hβ))
  | 1, β, hβ => Manifold.IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ)
      D.contMDiff_curvature (hstar _ 3 _ (isSmoothForm_contractForm h3 hstar 0 β hβ))
  | _ + 2, _, _ => Manifold.isSmoothForm_zero

include h3 in
/-- The derivative of the dual form times a function, on two vectors. -/
theorem curvForm_zero_apply (h : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W) (x : M)
    (u v : TangentSpace I x) :
    curvForm D 0 h x ![u, v] = Manifold.extDeriv I D.form x ![u, v] • h x ![] := by
  obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
  have he : Manifold.hodgeStar g o 2 (D.wedgeForm 0 h) x =
      (ContinuousLinearMap.toSpanSingleton ℝ (h x ![])).compContinuousAlternatingMap
        (Manifold.hodgeStar g o 2 D.form x) := by
    refine ext_two B fun i => ?_
    refine (Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho _ i).trans ?_
    rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho,
      wedgeForm_zero_frame hB h0, form_frame hB h0]
    split_ifs <;> simp
  rw [D.extDeriv_form]
  simp only [curvForm, ContinuousAlternatingMap.smul_apply, he,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_smul]

include h3 in
/-- **The Leibniz rule** for the product with the dual form. -/
theorem twistedExtDeriv_wedgeForm (k : ℕ) {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W}
    (hβ : Manifold.IsSmoothForm I β) :
    twistedExtDeriv Φ (D.wedgeForm k β) =
      curvForm D k β - D.wedgeForm (k + 1) (twistedExtDeriv Φ β) := by
  match k, β, hβ with
  | 0, β, hβ =>
    funext x
    obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
    refine ext_two B fun i => ?_
    generalize B (i + 1) = u, B (i + 2) = v
    obtain ⟨f, hf⟩ : ∃ f : M → W, f = fun y => β y ![] := ⟨_, rfl⟩
    have he : β = fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y) := by
      funext y
      ext w
      rw [hf]
      exact congrArg (β y) (Subsingleton.elim w _)
    have hfs : ContMDiff I 𝓘(ℝ, W) ∞ f :=
      (Manifold.isSmoothForm_constOfIsEmpty_iff f).1 (he ▸ hβ)
    have hfd : MDifferentiableAt I 𝓘(ℝ, W) f x := (hfs x).mdifferentiableAt (by simp)
    have hd : ∀ w : TangentSpace I x, Manifold.extDeriv I β x ![w] =
        NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, W) f x w) := fun w => by
      conv_lhs => rw [he]
      exact Manifold.extDeriv_constOfIsEmpty_apply f x hfd w
    have hw : D.wedgeForm 0 β = fun y =>
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W).flip
          (f y)).compContinuousAlternatingMap (D.form y) :=
      oneForm_ext fun y w => by
        rw [wedgeForm, Manifold.wedgeOne_apply_zero, hf]
        rfl
    have r0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
      funext j
      fin_cases j
      rfl
    have r1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
      funext j
      fin_cases j
      rfl
    have hl : Manifold.extDeriv I (D.wedgeForm 0 β) x ![u, v] =
        D.form x ![v] • Manifold.extDeriv I β x ![u] -
            D.form x ![u] • Manifold.extDeriv I β x ![v] +
          Manifold.extDeriv I D.form x ![u, v] • β x ![] := by
      rw [hw, Manifold.extDeriv_bilinear_comp_apply _ hfd
        (D.isSmoothForm_form.differentiableWithinAt x), Fin.sum_univ_two, r0, r1, hd, hd]
      simp [hf, sub_eq_add_neg]
    rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, twistedExtDeriv_apply_vec2, hl,
      curvForm_zero_apply h3, wedgeForm, wedgeForm, Manifold.wedgeOne_apply_one,
      Manifold.wedgeOne_apply_zero, Manifold.wedgeOne_apply_zero, twistedExtDeriv_apply_vec1,
      twistedExtDeriv_apply_vec1]
    simp only [ContinuousLinearMap.lsmul_apply, map_smul, smul_add]
    abel
  | 1, β, hβ =>
    funext x
    obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
    refine ext_three B ?_
    have hs : curvForm D 1 β x ![B 0, B 1, B 2] =
        Manifold.extDeriv I D.form x ![B 0, B 1] • β x ![B 2] -
          Manifold.extDeriv I D.form x ![B 0, B 2] • β x ![B 1] +
          Manifold.extDeriv I D.form x ![B 1, B 2] • β x ![B 0] := by
      have hs := Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho D.form
      have e0 : Manifold.hodgeStar g o 2 D.form x ![B 1, B 2] = 1 :=
        (hs 0).trans (by rw [form_frame hB h0]; rfl)
      have e1 : Manifold.hodgeStar g o 2 D.form x ![B 2, B 0] = 0 :=
        (hs 1).trans (by rw [form_frame hB h0]; rfl)
      have e2 : Manifold.hodgeStar g o 2 D.form x ![B 0, B 1] = 0 :=
        (hs 2).trans (by rw [form_frame hB h0]; rfl)
      rw [D.extDeriv_form]
      simp only [curvForm, ContinuousAlternatingMap.smul_apply,
        hodgeStar_zero_form_apply_frame h3 hB ho, contractForm_apply, e0, e2,
        swap_two (Manifold.hodgeStar g o 2 D.form x) (B 2) (B 0), e1, ← h0]
      simp
    rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hs, twistedExtDeriv_apply_vec3,
      wedgeForm, wedgeForm, Manifold.extDeriv_wedgeOne_apply_one _ D.isSmoothForm_form hβ,
      Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one,
      Manifold.wedgeOne_apply_two, twistedExtDeriv_apply_vec2, twistedExtDeriv_apply_vec2,
      twistedExtDeriv_apply_vec2]
    simp only [ContinuousLinearMap.lsmul_apply, map_smul, map_sub, smul_add, smul_sub]
    abel
  | _ + 2, β, _ =>
    exact (eq_zero_of_finrank_lt h3 _).trans (eq_zero_of_finrank_lt h3 _).symm

variable (hF : ∀ (x : M) (v : TangentSpace I x), twistedCurvature Φ x (D.field x) v = 0)

include hF in
/-- On functions, the Lie derivative commutes with `d_Φ`. -/
theorem contractForm_twice_zero (hΦ : Manifold.IsSmoothForm I Φ)
    {h : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W} (hh : Manifold.IsSmoothForm I h) :
    D.contractForm 1 (twistedExtDeriv Φ (twistedExtDeriv Φ h)) = 0 :=
  oneForm_ext fun x u => by
    rw [contractForm_apply]
    exact (twistedExtDeriv_twice_zero hΦ hh x _ u).trans (by rw [hF]; rfl)

include h3 hF hstar in
/-- The Lie derivative commutes with `d_Φ`. -/
theorem contractForm_twice (hΦ : Manifold.IsSmoothForm I Φ) (k : ℕ)
    {β : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W} (hβ : Manifold.IsSmoothForm I β) :
    D.contractForm (k + 2) (twistedExtDeriv Φ (twistedExtDeriv Φ β)) =
      twistedExtDeriv Φ (twistedExtDeriv Φ (D.contractForm k β)) := by
  match k, β, hβ with
  | 0, β, hβ =>
    funext x
    obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
    refine ext_two B fun i => ?_
    rw [contractForm_apply]
    refine (twistedExtDeriv_twice_one hΦ hβ x _ _ _).trans ?_
    rw [twistedExtDeriv_twice_zero hΦ (isSmoothForm_contractForm h3 hstar 0 β hβ), hF, hF,
      contractForm_apply]
    simp
  | 1, β, hβ =>
    funext x
    obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
    refine ext_three B ?_
    rw [eq_zero_of_finrank_lt h3 (twistedExtDeriv Φ (twistedExtDeriv Φ β)),
      twistedExtDeriv_twice_one hΦ (isSmoothForm_contractForm h3 hstar 1 β hβ), h0, hF, hF]
    have hz : D.contractForm 1 β x ![D.field x] = 0 := by
      rw [contractForm_apply]
      exact (β x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)
    simp [hz, contractForm_apply]
  | _ + 2, β, _ =>
    exact (eq_zero_of_finrank_lt h3 _).trans (eq_zero_of_finrank_lt h3 _).symm

variable (D)

/-- The contraction of smooth forms. -/
def smoothContract (k : ℕ) : valuedForms I M W (k + 1) →ₗ[ℝ] valuedForms I M W k where
  toFun β := ⟨D.contractForm k β.1, isSmoothForm_contractForm h3 hstar k β.1 β.2⟩
  map_add' β γ := Subtype.ext (by funext x; ext v; simp [contractForm_apply])
  map_smul' c β := Subtype.ext (by funext x; ext v; simp [contractForm_apply])

/-- The product of smooth forms with the dual form. -/
def smoothWedge (k : ℕ) : valuedForms I M W k →ₗ[ℝ] valuedForms I M W (k + 1) where
  toFun β := ⟨D.wedgeForm k β.1, D.isSmoothForm_wedgeForm β.2⟩
  map_add' _ _ := Subtype.ext (Manifold.wedgeOne_add_right _ _ _ _)
  map_smul' _ _ := Subtype.ext (Manifold.wedgeOne_smul_right _ _ _ _)

/-- The product of smooth forms with the derivative of the dual form. -/
def smoothCurv (k : ℕ) : valuedForms I M W k →ₗ[ℝ] valuedForms I M W (k + 2) where
  toFun β := ⟨curvForm D k β.1, isSmoothForm_curvForm h3 hstar k β.1 β.2⟩
  map_add' β γ := Subtype.ext <| match k, β, γ with
    | 0, β, γ => by
      funext x
      simp [curvForm, wedgeForm, Manifold.wedgeOne_add_right, smul_add]
    | 1, β, γ => by
      funext x
      have h : D.contractForm 0 (β.1 + γ.1) = D.contractForm 0 β.1 + D.contractForm 0 γ.1 := by
        funext y; ext v; simp [contractForm_apply]
      simp [curvForm, h, smul_add]
    | _ + 2, _, _ => (add_zero _).symm
  map_smul' c β := Subtype.ext <| match k, β with
    | 0, β => by
      funext x
      simp [curvForm, wedgeForm, Manifold.wedgeOne_smul_right, smul_comm c]
    | 1, β => by
      funext x
      have h : D.contractForm 0 (c • β.1) = c • D.contractForm 0 β.1 := by
        funext y; ext v; simp [contractForm_apply]
      simp [curvForm, h, smul_comm c]
    | _ + 2, _ => (smul_zero _).symm

/-- The Hodge star of smooth forms. -/
def smoothStar (hstar : HasSmoothStar g o W) (k l : ℕ) :
    valuedForms I M W k →ₗ[ℝ] valuedForms I M W l where
  toFun β := ⟨Manifold.hodgeStar g o l β.1, hstar k l β.1 β.2⟩
  map_add' β γ := Subtype.ext (map_add _ β.1 γ.1)
  map_smul' c β := Subtype.ext (map_smul _ c β.1)

/-- **The calculus of a unit field** on smooth forms with values in `W`, twisted by a coefficient
form whose curvature vanishes on the field. -/
def calculus (hΦ : Manifold.IsSmoothForm I Φ) :
    CircleCalculus fun k => valuedForms I M W k where
  d k := (twistedExtDerivLinear Φ k).codRestrict _ fun β => isSmoothForm_twistedExtDeriv hΦ β.2
  contract := D.smoothContract h3 hstar
  wedge := D.smoothWedge
  curv := D.smoothCurv h3 hstar
  star := smoothStar hstar
  contract_contract _ β := Subtype.ext (contractForm_contractForm β.1)
  wedge_wedge k β := Subtype.ext (wedgeForm_wedgeForm h3 k β.1)
  contract_wedge_zero h := Subtype.ext (contractForm_wedgeForm_zero h.1)
  contract_wedge k β := Subtype.ext (contractForm_wedgeForm h3 k β.1)
  wedge_contract_three β := Subtype.ext (wedgeForm_contractForm_two h3 β.1)
  contract_curv_zero h := Subtype.ext (contractForm_curvForm_zero h3 h.1)
  contract_curv k β := Subtype.ext (contractForm_curvForm h3 k β.1)
  wedge_curv k β := Subtype.ext (wedgeForm_curvForm h3 k β.1)
  d_wedge k β := Subtype.ext (twistedExtDeriv_wedgeForm h3 k β.2)
  contract_d_d_zero h := Subtype.ext (contractForm_twice_zero hF hΦ h.2)
  contract_d_d k β := Subtype.ext (contractForm_twice h3 hstar hF hΦ k β.2)
  star_star k l β h := Subtype.ext (hodgeStar_hodgeStar h3 k l β.1 h D)
  star_wedge k l β h := Subtype.ext (hodgeStar_wedgeForm h3 k l β.1 h)

end FibreData

end Gauge

end
