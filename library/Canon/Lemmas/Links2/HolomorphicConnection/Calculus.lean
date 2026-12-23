/-
The covariant derivative of type `(1, 0)` of tensor valued forms, at a point of a chart.
-/
import Canon.Manifold.AtiyahClass
import Canon.Lemmas.RozanskyWitten.AntilinearCalculus
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Covariant derivatives at a point

In a chart the covariant derivative of a form with values in covariant tensors is made from three
data at a point: the Christoffel symbols `G`, the value `P` of the form and the derivative `D` of
its coefficients.  The result depends smoothly on them.
-/

open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.HolomorphicConnection

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q r : ℕ}

/-- The complex linear part of a real linear map, as a continuous function of the map. -/
def linearPartL (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] : (E →L[ℝ] V) →L[ℝ] E →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := linearPart
      map_add' := fun L L' => by ext u; simp only [linearPart_apply, add_apply]; module
      map_smul' := fun c L => by
        ext u
        simp only [linearPart_apply, smul_apply, RingHom.id_apply, ← Complex.coe_smul]
        module }
    1 fun L => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
      have h : ‖Complex.I • L (Complex.I • u)‖ ≤ ‖L‖ * ‖u‖ := by
        simpa [norm_smul] using L.le_opNorm (Complex.I • u)
      have h' := (norm_sub_le (L u) (Complex.I • L (Complex.I • u))).trans
        (add_le_add (L.le_opNorm u) h)
      change ‖(2 : ℂ)⁻¹ • (L u - Complex.I • L (Complex.I • u))‖ ≤ _
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith

/-- The sum over the slots of a covariant tensor of the tensors in which an endomorphism is applied
to the argument in that slot. -/
def slotwise (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℕ) :
    (E →L[ℂ] E) →L[ℂ] CovariantTensor E r →L[ℂ] CovariantTensor E r :=
  ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ (fun _ : Fin r => E)
      (fun _ => E) ℂ).linearDeriv fun _ => ContinuousLinearMap.id ℂ E).comp
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ (E →L[ℂ] E))

theorem slotwise_apply (L : E →L[ℂ] E) (T : CovariantTensor E r) (w : Fin r → E) :
    slotwise E r L T w = ∑ i, T (Function.update w i (L (w i))) := by
  change (((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ
    (fun _ : Fin r => E) (fun _ => E) ℂ).linearDeriv fun _ => ContinuousLinearMap.id ℂ E)
      fun _ => L) T w = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change T (fun j => Function.update (fun _ => ContinuousLinearMap.id ℂ E) i L j (w j)) = _
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- The covariant derivative at a point of a chart of a form with values in covariant tensors:
`G` are the Christoffel symbols, `D` is the real derivative of the coefficients of the form and `P`
their value.  The direction of the derivative is the first slot of the resulting tensor. -/
def derivativeAt (G : E →L[ℂ] E →L[ℂ] E) (D : E →L[ℝ] E [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    (P : E [⋀^Fin q]→L[ℝ] CovariantTensor E r) : E [⋀^Fin q]→L[ℝ] CovariantTensor E (r + 1) :=
  ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (r + 1) => E)
      ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
        ℝ).compContinuousAlternatingMap
    ((linearPartL E (CovariantTensor E r)).compContinuousAlternatingMap D.flipAlternating -
      (((slotwise E r).comp G).flip.restrictScalars ℝ).compContinuousAlternatingMap P)

theorem derivativeAt_apply (G : E →L[ℂ] E →L[ℂ] E)
    (D : E →L[ℝ] E [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    (P : E [⋀^Fin q]→L[ℝ] CovariantTensor E r) (u : Fin q → E) (v : Fin (r + 1) → E) :
    derivativeAt G D P u v =
      (2 : ℂ)⁻¹ * (D (v 0) u (Fin.tail v) - Complex.I * D (Complex.I • v 0) u (Fin.tail v)) -
        ∑ i, P u (Function.update (Fin.tail v) i (G (v 0) (v i.succ))) :=
  congrArg (_ - ·) (slotwise_apply _ _ _)

section Smooth

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {s : Set E}

/-- Composition with a continuous linear map keeps smoothness. -/
private theorem contDiffOn_clm {f : E → V} (hf : ContDiffOn ℝ ∞ f s) (L : V →L[ℝ] W) :
    ContDiffOn ℝ ∞ (fun z => L (f z)) s :=
  L.contDiff.comp_contDiffOn hf

/-- The composition of a smooth family of linear maps with one of alternating maps is smooth. -/
theorem contDiffOn_compContinuousAlternatingMap {A : E → E [⋀^Fin q]→L[ℝ] V}
    {g : E → V →L[ℝ] W} (hg : ContDiffOn ℝ ∞ g s) (hA : ContDiffOn ℝ ∞ A s) :
    ContDiffOn ℝ ∞ (fun z => (g z).compContinuousAlternatingMap (A z)) s :=
  (contDiffOn_clm (W := (E [⋀^Fin q]→L[ℝ] V) →L[ℝ] E [⋀^Fin q]→L[ℝ] W) hg
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E _ _ _)).clm_apply hA

/-- The exchange of the arguments of a linear map to alternating maps is smooth. -/
theorem contDiffOn_flipAlternating {D : E → E →L[ℝ] E [⋀^Fin q]→L[ℝ] V}
    (hD : ContDiffOn ℝ ∞ D s) : ContDiffOn ℝ ∞ (fun z => (D z).flipAlternating) s := by
  let F₀ : (E →L[ℝ] E [⋀^Fin q]→L[ℝ] V) →ₗ[ℝ] E [⋀^Fin q]→L[ℝ] (E →L[ℝ] V) :=
    { toFun := fun L => L.flipAlternating
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine contDiffOn_clm hD (F₀.mkContinuous 1 fun L => ?_)
  refine ContinuousAlternatingMap.opNorm_le_bound (f := F₀ L)
    (by positivity : (0 : ℝ) ≤ 1 * ‖L‖) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (by positivity : (0 : ℝ) ≤ 1 * ‖L‖ * ∏ i, ‖u i‖) fun v => ?_
  have h := mul_le_mul_of_nonneg_right (L.le_opNorm v)
    (Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u i))
  exact ((L v).le_opNorm u).trans (h.trans_eq (by ring))

/-- A smooth family of endomorphisms that depend linearly on a vector acts smoothly. -/
theorem contDiffOn_comp_flip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {G : E → E →L[ℂ] E →L[ℂ] E} (hG : ContDiffOn ℝ ∞ G s) (T : (E →L[ℂ] E) →L[ℂ] V →L[ℂ] V) :
    ContDiffOn ℝ ∞ (fun z => ((T.comp (G z)).flip.restrictScalars ℝ)) s := by
  let S : (E →L[ℂ] E →L[ℂ] E) →L[ℂ] V →L[ℂ] E →L[ℂ] V :=
    (ContinuousLinearMap.flipₗᵢ ℂ E V V).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℂ E (E →L[ℂ] E) _ T)
  exact contDiffOn_clm (W := V →L[ℝ] E →L[ℂ] V) hG
    ((ContinuousLinearMap.restrictScalarsL ℂ V (E →L[ℂ] V) ℝ ℝ).comp (S.restrictScalars ℝ))

/-- The covariant derivative of a family is smooth where the data are. -/
theorem contDiffOn_derivativeAt {G : E → E →L[ℂ] E →L[ℂ] E}
    {D : E → E →L[ℝ] E [⋀^Fin q]→L[ℝ] CovariantTensor E r}
    {P : E → E [⋀^Fin q]→L[ℝ] CovariantTensor E r} (hG : ContDiffOn ℝ ∞ G s)
    (hD : ContDiffOn ℝ ∞ D s) (hP : ContDiffOn ℝ ∞ P s) :
    ContDiffOn ℝ ∞ (fun z => derivativeAt (G z) (D z) (P z)) s :=
  contDiffOn_compContinuousAlternatingMap contDiffOn_const
    ((contDiffOn_compContinuousAlternatingMap contDiffOn_const (contDiffOn_flipAlternating hD)).sub
      (contDiffOn_compContinuousAlternatingMap (contDiffOn_comp_flip hG _) hP))

end Smooth

end Published2.HolomorphicConnection

end
