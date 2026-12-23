/-
Operators with inner products with vectors as further conditions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Inner products with vectors as further conditions

The kernel of an operator has as many dimensions as a vector space `U`, and two maps from `U` give
vectors whose products with the kernel are coordinates.  Then both maps differ by an endomorphism of
`U`, whose determinant has the relative sign of the operators with these further conditions.  It is
the derivative of each map which identifies two families of vectors to first order.

## Main results

* `FurtherProofs.InstantonKnot.exists_hasFDerivAt_of_withVectors`: the endomorphism.
* `FurtherProofs.InstantonKnot.relSign_withVectors`: its determinant.
* `FurtherProofs.InstantonKnot.isInvertible_withVectors_of_injective`: vectors which complete the
  operator.
-/

open Set Filter Module Topology Asymptotics
open FurtherProofs.PropertyP (relSign)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {U X Y Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {k : ℕ} {L : X →L[ℝ] Y × Unit} {q : X →L[ℝ] Z →L[ℝ] ℝ}

/-- Vectors in the space `U` with given products with the kernel. -/
private theorem exists_projection {e : Basis (Fin k) ℝ U} {B : U →L[ℝ] Z}
    (h : (withVectors L q fun i => B (e i)).IsInvertible) :
    ∃ (x : Fin k → X) (m : Z →L[ℝ] U), (∀ i, L (x i) = 0) ∧ (∀ v, m (B v) = v) ∧
      (∀ ζ, m ζ = ∑ i, q (x i) ζ • e i) ∧ ∀ y, L y = 0 → ∀ ζ, q y (B (m ζ)) = q y ζ := by
  set T := withVectors L q fun i => B (e i) with hT
  let x (i : Fin k) : X := T.inverse (0, (), EuclideanSpace.single i 1)
  have hx (i : Fin k) : T (x i) = (0, (), EuclideanSpace.single i 1) := h.self_apply_inverse _
  have hxB (i j : Fin k) : q (x i) (B (e j)) = if i = j then 1 else 0 := by
    have h1 : q (x i) (B (e j)) = (T (x i)).2.2 j := rfl
    rw [h1, hx]
    simp [eq_comm]
  let m : Z →L[ℝ] U := ∑ i, (q (x i)).smulRight (e i)
  have hm (ζ : Z) : m ζ = ∑ i, q (x i) ζ • e i := by simp [m]
  have hx0 (i : Fin k) : L (x i) = 0 := Prod.ext (by
    have h1 : (L (x i)).1 = (T (x i)).1 := rfl
    rw [h1, hx]
    rfl) rfl
  refine ⟨x, m, hx0, fun v => ?_, hm, fun y hy ζ => ?_⟩
  · have h1 : m ∘L B = .id ℝ U := ContinuousLinearMap.coe_injective (e.ext fun j => by
      show m (B (e j)) = e j
      simp [hm, hxB])
    exact DFunLike.congr_fun h1 v
  · have h1 : y = ∑ i, q y (B (e i)) • x i := by
      refine h.injective (Prod.ext ?_ (Prod.ext rfl (PiLp.ext fun j => ?_)))
      · have h2 (z : X) : (T z).1 = (L z).1 := rfl
        rw [h2, h2, hy, map_sum]
        simp [hx0]
      · have h2 (z : X) : (T z).2.2 j = q z (B (e j)) := rfl
        rw [h2, h2, map_sum, sum_apply]
        simp [hxB]
    rw [hm, map_sum, map_sum]
    conv_rhs => rw [h1, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp [mul_comm]

/-- The determinant of the transpose of an endomorphism. -/
private theorem det_transpose (e : Basis (Fin k) ℝ U) (f : U →ₗ[ℝ] U) :
    ∃ C : (Unit × EuclideanSpace ℝ (Fin k)) →L[ℝ] Unit × EuclideanSpace ℝ (Fin k),
      C.det = LinearMap.det f ∧ ∀ φ c i, (C (φ, c)).2 i = ∑ j, e.repr (f (e i)) j * c j := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    Matrix.toLin b b (LinearMap.toMatrix e e f).transpose
  have : Module.Free ℝ Unit := .of_subsingleton ℝ Unit
  refine ⟨(LinearMap.id.prodMap D).toContinuousLinearMap, ?_, fun φ c i => ?_⟩
  · rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_prodMap,
      LinearMap.det_id, one_mul, LinearMap.det_toLin, Matrix.det_transpose, LinearMap.det_toMatrix]
  · have h1 : (((LinearMap.id.prodMap D).toContinuousLinearMap (φ, c)).2 : _) = D c := rfl
    rw [h1, Matrix.toLin_apply]
    simp [b, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, Pi.single_apply]

/-- **Two families of vectors**, given by maps of the space `U`, of which one completes the operator
`L`, differ by an endomorphism of `U`, as far as products with the kernel are concerned. -/
theorem exists_hasFDerivAt_of_withVectors {e : Basis (Fin k) ℝ U} {B B' : U →L[ℝ] Z}
    (h' : (withVectors L q fun i => B' (e i)).IsInvertible) :
    ∃ θ' : U →L[ℝ] U, (∀ x, L x = 0 → ∀ v, q x (B v) = q x (B' (θ' v))) ∧
      ∀ {θ : U → U} {s : U} {δ δ' : U → Z}, ContinuousAt θ s → HasFDerivAt δ B s →
        HasFDerivAt δ' B' (θ s) → δ s = δ' (θ s) →
          (∀ x, L x = 0 → ∀ c > 0, ∀ᶠ u in 𝓝 s,
            |q x (δ u - δ' (θ u))| ≤ c * (‖θ u - θ s‖ + ‖u - s‖)) → HasFDerivAt θ θ' s := by
  obtain ⟨x, m, hx, hm, hmx, hq⟩ := exists_projection h'
  refine ⟨m ∘L B, fun y hy v => (hq y hy _).symm, fun {θ s δ δ'} hθ hδ hδ' h0 hf => ?_⟩
  refine hasFDerivAt_of_isLittleO (.refl ℝ U) (m ∘L B) ?_
  have h2 : (fun u => δ u - δ s - B (u - s)) =o[𝓝 s] fun u => ‖θ u - θ s‖ + ‖u - s‖ :=
    (hasFDerivAt_iff_isLittleO.1 hδ).trans_isBigO (.of_bound 1 (.of_forall fun u => by
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      linarith [norm_nonneg (θ u - θ s)]))
  have h3 : (fun u => δ' (θ u) - δ' (θ s) - B' (θ u - θ s)) =o[𝓝 s]
      fun u => ‖θ u - θ s‖ + ‖u - s‖ :=
    ((hasFDerivAt_iff_isLittleO.1 hδ').comp_tendsto hθ).trans_isBigO
      (.of_bound 1 (.of_forall fun u => by
        rw [one_mul, Real.norm_of_nonneg (by positivity)]
        exact le_add_of_nonneg_right (norm_nonneg _)))
  have h4 : (fun u => m (δ u - δ' (θ u))) =o[𝓝 s] fun u => ‖θ u - θ s‖ + ‖u - s‖ := by
    have h5 (i : Fin k) : (fun u => q (x i) (δ u - δ' (θ u)) • e i) =o[𝓝 s]
        fun u => ‖θ u - θ s‖ + ‖u - s‖ := by
      refine ((ContinuousLinearMap.toSpanSingleton ℝ (e i)).isBigO_comp
        (fun u => q (x i) (δ u - δ' (θ u))) (𝓝 s)).trans_isLittleO
          (isLittleO_iff.2 fun c hc => ?_)
      filter_upwards [hf (x i) (hx i) c hc] with u hu
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h6 := IsLittleO.sum fun i (_ : i ∈ Finset.univ) => h5 i
    exact h6.congr_left fun u => by rw [hmx, Finset.sum_apply]
  refine (((m.isBigO_comp _ _).trans_isLittleO h2).sub
    ((m.isBigO_comp _ _).trans_isLittleO h3)).sub h4 |>.congr_left fun u => ?_
  simp only [ContinuousLinearEquiv.refl_apply, ContinuousLinearMap.comp_apply, map_sub, hm, h0]
  abel

/-- **The relative sign** of the operators which two families of vectors complete. -/
theorem relSign_withVectors {e : Basis (Fin k) ℝ U} {B B' : U →L[ℝ] Z}
    (h : (withVectors L q fun i => B (e i)).IsInvertible)
    (h' : (withVectors L q fun i => B' (e i)).IsInvertible) {θ' : U →L[ℝ] U}
    (hθ' : ∀ x, L x = 0 → ∀ v, q x (B v) = q x (B' (θ' v))) :
    relSign (withVectors L q fun i => B' (e i)) (withVectors L q fun i => B (e i)) =
      SignType.sign θ'.det := by
  obtain ⟨C, hC, hCx⟩ := det_transpose e θ'.toLinearMap
  rw [ContinuousLinearMap.det, ← hC]
  refine WeakSpaces.relSign_eq_sign_det h' h (fun y => rfl) fun y c hy =>
    Prod.ext rfl (PiLp.ext fun i => ?_)
  have h2 : L y = 0 := Prod.ext (congrArg Prod.fst hy :) rfl
  have h3 (j : Fin k) : q y (B' (e j)) = c.2 j :=
    congrArg (fun z : Y × (Unit × EuclideanSpace ℝ (Fin k)) => z.2.2 j) hy
  refine (hθ' y h2 (e i)).trans (Eq.trans ?_ (hCx c.1 c.2 i).symm)
  conv_lhs => rw [← e.sum_repr (θ' (e i)), map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, map_smul, h3]
    rfl

/-- **Vectors which have the same products with the kernel**, up to an injective endomorphism of
`U`, complete the operator, too. -/
theorem isInvertible_withVectors_of_injective [CompleteSpace X] [CompleteSpace Y]
    {e : Basis (Fin k) ℝ U} {B B' : U →L[ℝ] Z}
    (h : (withVectors L q fun i => B' (e i)).IsInvertible) {θ' : U →L[ℝ] U}
    (hi : Function.Injective θ') (hθ' : ∀ x, L x = 0 → ∀ v, q x (B v) = q x (B' (θ' v))) :
    (withVectors L q fun i => B (e i)).IsInvertible := by
  have := e.finiteDimensional_of_finite
  let g := LinearEquiv.ofInjectiveEndo θ'.toLinearMap hi
  set T' := withVectors L q fun i => B' (e i)
  have h0 {x : X} (hx : (L x).1 = 0) : L x = 0 := Prod.ext hx rfl
  have h1 {B : U →L[ℝ] Z} {x : X} {m : U →ₗ[ℝ] ℝ} (hx : ∀ i, q x (B (e i)) = m (e i)) (v : U) :
      q x (B v) = m v := DFunLike.congr_fun (e.ext hx : (q x ∘L B).toLinearMap = m) v
  refine ⟨.ofBijective (withVectors L q fun i => B (e i))
    (LinearMap.ker_eq_bot'.2 fun x hx => ?_) (LinearMap.range_eq_top.2 fun y => ?_), rfl⟩
  · have h2 : (L x).1 = 0 := congrArg Prod.fst hx
    have h3 := h1 (m := 0) fun i => congrArg (fun y => y.2.2 i) hx
    refine (map_eq_zero_iff T' h.injective).1 (Prod.ext h2 (Prod.ext rfl (PiLp.ext fun i => ?_)))
    refine Eq.trans ?_ ((hθ' x (h0 h2) (g.symm (e i))).symm.trans (h3 _))
    exact congrArg (fun v => q x (B' v)) (g.apply_symm_apply (e i)).symm
  · let x := T'.inverse (y.1, (), 0)
    let m : U →ₗ[ℝ] ℝ := e.constr ℝ fun i => y.2.2 i - q x (B (e i))
    let x' := T'.inverse (0, (), WithLp.toLp 2 fun i => m (g.symm (e i)))
    have hx : T' x = (y.1, (), 0) := h.self_apply_inverse _
    have hx' : T' x' = (0, (), WithLp.toLp 2 fun i => m (g.symm (e i))) := h.self_apply_inverse _
    have h2 := h1 (m := m ∘ₗ g.symm.toLinearMap) fun i => congrArg (fun y => y.2.2 i) hx'
    refine ⟨x + x', Prod.ext ?_ (Prod.ext rfl (PiLp.ext fun i => ?_))⟩
    · refine (congrArg Prod.fst (map_add L x x')).trans ?_
      exact (congrArg₂ (· + ·) (congrArg Prod.fst hx) (congrArg Prod.fst hx')).trans (add_zero _)
    · have h3 : q x' (B (e i)) = m (e i) := by
        rw [hθ' x' (h0 (congrArg Prod.fst hx')), h2]
        exact congrArg m (g.symm_apply_apply (e i))
      refine (congrArg (· (B (e i))) (map_add q x x')).trans ?_
      rw [add_apply, h3, e.constr_basis, add_sub_cancel]

end FurtherProofs.InstantonKnot
