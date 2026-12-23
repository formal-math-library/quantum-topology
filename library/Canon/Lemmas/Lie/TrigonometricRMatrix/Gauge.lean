import Canon.Lemmas.Lie.TrigonometricRMatrix.Equivalence
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopTransport
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Equation
import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator

/-!
# Changes of a family of operators and of its grading

An automorphism that keeps the form conjugates the kernel of a family. When two families on two
gradings agree along vectors on which `ad b` is the difference of the degrees divided by the
periods, the kernel of the second is `exp (u ad b)` after that of the first. Either change gives
holomorphically equivalent tensors.

## Main results

* `LieAlgebra.BelavinDrinfeld.loopKernel_map`: the kernel of a conjugate family.
* `LieAlgebra.BelavinDrinfeld.loopKernel_regrade`: the kernel after a change of grading.
* `LieAlgebra.BelavinDrinfeld.isHolomorphicallyEquivalent_map`,
  `LieAlgebra.BelavinDrinfeld.isHolomorphicallyEquivalent_regrade`: the tensors.
-/

noncomputable section

open Module TensorProduct Complex Filter Topology Set

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- The exponential of `u ad a` on an eigenvector of `ad a`. -/
theorem expAdjoint_apply_of_lie_eq_smul {a y : g} {d : ℂ} (h : ⁅a, y⁆ = d • y) (u : ℂ) :
    expAdjoint a u y = exp (d * u) • y := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ξ ↦ ?_)
  have hf : ∀ v, HasDerivAt (fun w ↦ ξ (expAdjoint a w y) * exp (-(d * w))) 0 v := fun v ↦ by
    refine ((hasDerivAt_expAdjoint a y ξ v).1.fun_mul
      (((hasDerivAt_id v).const_mul d).neg.cexp)).congr_deriv ?_
    simp only [h, map_smul, smul_eq_mul, id_eq]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun v ↦ (hf v).differentiableAt)
    (fun v ↦ (hf v).deriv) u 0
  rw [(hasDerivAt_expAdjoint a y ξ 0).2.1, mul_zero, neg_zero, exp_zero, mul_one] at hconst
  rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul, ← hconst, mul_comm (exp _), mul_assoc,
    ← exp_add, neg_add_cancel, exp_zero, mul_one]

namespace BelavinDrinfeld

section Transport

variable {B : LinearMap.BilinForm ℂ g} {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g}

omit [FiniteDimensional ℂ g] in
/-- The operator of the second leg of the image of a tensor under an automorphism that keeps the
form. -/
theorem tensorOperator_comm_map (φ : g ≃ₗ⁅ℂ⁆ g) (hφ : ∀ x y, B (φ x) (φ y) = B x y)
    (t : g ⊗[ℂ] g) :
    B.tensorOperator (TensorProduct.comm ℂ g g
        (TensorProduct.map (φ : g →ₗ[ℂ] g) (φ : g →ₗ[ℂ] g) t)) =
      φ.toLinearEquiv.conj (B.tensorOperator (TensorProduct.comm ℂ g g t)) := by
  rw [← TensorProduct.map_comm, tensorOperator_map φ hφ]

omit [FiniteDimensional ℂ g] in
/-- The kernel of a conjugate family. -/
theorem loopKernel_map (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate) (φ : g ≃ₗ⁅ℂ⁆ g)
    (hφ : ∀ x y, B (φ x) (φ y) = B x y) (u : ℂ) :
    loopKernel N (mapGrading φ V) (conjFamily φ F) u =
      φ.toLinearEquiv.conj (loopKernel N V F u) := by
  have hV' := (hF.map φ hφ).grading
  have hP : ∀ n, gradingProj N (mapGrading φ V) n = φ.toLinearEquiv.conj (gradingProj N V n) := by
    intro n
    refine hV'.hom_ext fun m x hx ↦ ?_
    rw [hV'.gradingProj_apply hB hx, LinearEquiv.conj_apply_apply]
    rw [mem_mapGrading] at hx
    change _ = φ (gradingProj N V n (φ.symm x))
    rw [hF.grading.gradingProj_apply hB hx]
    split_ifs <;> simp
  obtain ⟨D, hD⟩ := hF.eventually
  have hD' : ∀ (n : ℤ) (x : g), x ∈ mapGrading φ V n →
      ((D : ℤ) < n → conjFamily φ F n x = x) ∧ (n < -(D : ℤ) → conjFamily φ F n x = 0) := by
    intro n x hx
    rw [mem_mapGrading] at hx
    exact ⟨fun h ↦ by rw [conjFamily_apply, (hD n _ hx).1 h, φ.apply_symm_apply],
      fun h ↦ by rw [conjFamily_apply, (hD n _ hx).2 h, map_zero]⟩
  have hG : ∀ n, loopCorrection N (mapGrading φ V) (conjFamily φ F) n =
      φ.toLinearEquiv.conj (loopCorrection N V F n) := by
    intro n
    refine LinearMap.ext fun x ↦ ?_
    rw [loopCorrection, Module.End.mul_apply, LinearMap.sub_apply, conjFamily_apply, hP,
      LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, loopCorrection,
      Module.End.mul_apply, LinearMap.sub_apply]
    change φ (F n (φ.symm (φ _))) - _ = φ (_ - _)
    rw [φ.symm_apply_apply, map_sub]
    split_ifs <;> simp
  simp only [loopKernel, loopPrincipal, loopTail_eq_sum hD, loopTail_eq_sum hD', hP, hG, map_sub,
    map_smul, map_sum]

/-- Tensors with the kernels of a family and of its conjugate are holomorphically equivalent. -/
theorem isHolomorphicallyEquivalent_map (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate)
    (φ : g ≃ₗ⁅ℂ⁆ g) (hφ : ∀ x y, B (φ x) (φ y) = B x y) {r r' : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, exp u ≠ 1 →
      B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u)
    (hr' : ∀ u, exp u ≠ 1 → B.tensorOperator (TensorProduct.comm ℂ g g (r' u)) =
      loopKernel N (mapGrading φ V) (conjFamily φ F) u) :
    IsHolomorphicallyEquivalent r r' := by
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  have hinj : ∀ {s t : g ⊗[ℂ] g}, B.tensorOperator (TensorProduct.comm ℂ g g s) =
      B.tensorOperator (TensorProduct.comm ℂ g g t) → s = t := fun h ↦
    (TensorProduct.comm ℂ g g).injective
      ((LinearMap.BilinForm.tensorOperator_bijective hbij).injective h)
  refine isHolomorphicallyEquivalent_smul_map φ one_ne_zero one_ne_zero fun w hw' hw ↦ ?_
  rw [one_mul] at hw ⊢
  rw [one_smul]
  refine hw'.eq_of_eventuallyEq (r' := fun z ↦
    TensorProduct.map (φ : g →ₗ[ℂ] g) (φ : g →ₗ[ℂ] g) (r z)) ?_ ?_
  · exact fun ψ ↦ hw (ψ ∘ₗ TensorProduct.map (φ : g →ₗ[ℂ] g) (φ : g →ₗ[ℂ] g))
  · filter_upwards [(hasDerivAt_exp w).eventually_ne (exp_ne_zero w) (c := 1)] with z hz
    exact hinj (by rw [hr' z hz, tensorOperator_comm_map φ hφ, hr z hz, loopKernel_map hF hB φ hφ])

end Transport

section Regrade

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

variable {B : LinearMap.BilinForm ℂ g}

/-- The series of the kernel on a homogeneous vector, indexed by the class of its degree. -/
theorem hasSum_loopKernel_apply {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g}
    (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate) {n : ℤ} {x : g} (hx : x ∈ V n) {u : ℂ}
    (hu : u.re < 0) :
    HasSum (fun k : ℤ ↦ loopExp N (n + N * k) u • F (n + N * k) x) (-loopKernel N V F u x) := by
  obtain ⟨D, hD⟩ := hF.eventually
  have h := (ContinuousLinearMap.apply ℂ g x).hasSum
    (hasSum_loopKernel_of_re_neg hD hF.grading hB hu)
  have he : Function.Injective fun k : ℤ ↦ n + N * k := fun k l hkl ↦
    mul_left_cancel₀ (by exact_mod_cast hF.grading.ne_zero) (add_left_cancel hkl)
  rw [← he.hasSum_iff] at h
  · convert h using 1
    swap
    · simp
    funext k
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', Module.End.mul_apply]
    rw [hF.grading.gradingProj_apply hB hx, if_pos ⟨-k, by ring⟩]
  · intro m hm
    simp only [ContinuousLinearMap.apply_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
      Module.End.mul_apply]
    rw [hF.grading.gradingProj_apply hB hx, if_neg, map_zero, smul_zero]
    rintro ⟨k, hk⟩
    exact hm ⟨-k, by dsimp only; rw [mul_neg]; omega⟩

variable {N M : ℕ} {V W : ℤ → Submodule ℂ g} {F G : ℤ → Module.End ℂ g} {b : g} {S : Set g}

/-- The data of a change of grading by an element `b`, on a spanning set. -/
def IsRegradingBy (N M : ℕ) (V W : ℤ → Submodule ℂ g) (F G : ℤ → Module.End ℂ g) (b : g)
    (S : Set g) : Prop :=
  Submodule.span ℂ S = ⊤ ∧ ∀ x ∈ S, ∃ n m : ℤ, x ∈ V n ∧ x ∈ W m ∧
    ⁅b, x⁆ = ((m : ℂ) / M - (n : ℂ) / N) • x ∧
    ∀ k : ℤ, G (m + M * k) x = F (n + N * k) x ∧
      ⁅b, F (n + N * k) x⁆ = ((m : ℂ) / M - (n : ℂ) / N) • F (n + N * k) x

variable (hF : IsLoopCayley B N V F) (hG : IsLoopCayley B M W G) (hB : B.Nondegenerate)
  (hreg : IsRegradingBy N M V W F G b S)
include hF hB hreg

/-- The numerator of the kernel commutes with `ad b` on the spanning set. -/
theorem lie_loopNumerator_apply {x : g} (hx : x ∈ S) (u : ℂ) :
    ∃ d : ℂ, ⁅b, x⁆ = d • x ∧
      ⁅b, loopNumerator N V F u x⁆ = d • loopNumerator N V F u x := by
  obtain ⟨n, m, hxV, -, hbx, hk⟩ := hreg.2 x hx
  refine ⟨_, hbx, ?_⟩
  obtain ⟨D, hD⟩ := hF.eventually
  refine sub_eq_zero.1 (eq_zero_of_eqOn_re_neg (f := fun v ↦
    (adCLM b) (loopNumerator N V F v x) -
      ((m : ℂ) / M - (n : ℂ) / N) • loopNumerator N V F v x) ?_ (fun v hv ↦ ?_) u)
  · have hd := differentiable_loopNumerator_apply hD differentiable_id (differentiable_const x)
      (N := N)
    exact ((adCLM b).differentiable.comp hd).fun_sub (hd.fun_const_smul _)
  have hs := hasSum_loopKernel_apply hF hB hxV hv
  have heq := ((adCLM b).hasSum hs).unique
    ((hs.const_smul ((m : ℂ) / M - (n : ℂ) / N)).congr_fun fun k ↦ by
      rw [map_smul, adCLM_apply, (hk k).2, smul_smul, smul_smul, mul_comm])
  rw [map_neg, smul_neg, neg_inj, adCLM_apply] at heq
  simp only [loopNumerator_eq_smul (exp_ne_one_of_re_neg hv), LinearMap.smul_apply, adCLM_apply,
    lie_smul, heq, smul_smul, mul_comm, sub_self]

include hG in
/-- The numerator of the kernel after a change of grading, on the spanning set. -/
theorem loopNumerator_regrade_apply {x : g} (hx : x ∈ S) (u : ℂ) :
    loopNumerator M W G u x = expAdjoint b u (loopNumerator N V F u x) := by
  obtain ⟨d, hd, hcomm⟩ := lie_loopNumerator_apply hF hB hreg hx u
  rw [expAdjoint_apply_of_lie_eq_smul hcomm]
  obtain ⟨n, m, hxV, hxW, hbx, hk⟩ := hreg.2 x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain rfl : d = (m : ℂ) / M - (n : ℂ) / N := smul_left_injective ℂ hx0 (hd.symm.trans hbx)
  clear hd hcomm
  obtain ⟨D, hD⟩ := hF.eventually
  obtain ⟨D', hD'⟩ := hG.eventually
  refine sub_eq_zero.1 (eq_zero_of_eqOn_re_neg (f := fun v ↦ loopNumerator M W G v x -
    exp (((m : ℂ) / M - (n : ℂ) / N) * v) • loopNumerator N V F v x) ?_ (fun v hv ↦ ?_) u)
  · exact (differentiable_loopNumerator_apply hD' differentiable_id
      (differentiable_const x)).fun_sub ((differentiable_id.const_mul _).cexp.fun_smul
        (differentiable_loopNumerator_apply hD differentiable_id (differentiable_const x)))
  have hs := hasSum_loopKernel_apply hF hB hxV hv
  have heq := (hasSum_loopKernel_apply hG hB hxW hv).unique
    ((hs.const_smul (exp (((m : ℂ) / M - (n : ℂ) / N) * v))).congr_fun fun k ↦ by
      rw [(hk k).1, smul_smul]
      congr 1
      rw [loopExp, loopExp, ← exp_add]
      have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hF.grading.ne_zero
      have hM : (M : ℂ) ≠ 0 := by exact_mod_cast hG.grading.ne_zero
      congr 1
      push_cast
      field_simp
      ring)
  rw [smul_neg, neg_inj] at heq
  simp only [loopNumerator_eq_smul (exp_ne_one_of_re_neg hv), LinearMap.smul_apply, heq,
    smul_smul, mul_comm, sub_self]

include hG in
/-- The kernel after a change of grading. -/
theorem loopKernel_regrade {u : ℂ} (hu : exp u ≠ 1) :
    loopKernel M W G u = expAdjoint b u ∘ₗ loopKernel N V F u := by
  refine LinearMap.ext_on hreg.1 fun x hx ↦ ?_
  have h := loopNumerator_regrade_apply hF hG hB hreg hx u
  rw [loopNumerator_eq_smul hu, loopNumerator_eq_smul hu, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul] at h
  exact smul_right_injective g (sub_ne_zero.mpr hu) h

omit hF hB hreg in
/-- The operator of the second leg of `⁅a, t⁆`. -/
theorem tensorOperator_comm_lie (hinv : B.lieInvariant g) (a : g) (t : g ⊗[ℂ] g) (η : g) :
    B.tensorOperator (TensorProduct.comm ℂ g g ⁅a, t⁆) η =
      ⁅a, B.tensorOperator (TensorProduct.comm ℂ g g t) η⁆ -
        B.tensorOperator (TensorProduct.comm ℂ g g t) ⁅a, η⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [lie_add, map_add, LinearMap.add_apply, hs, ht]
    abel
  | tmul x y =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply,
      TensorProduct.comm_tmul, LinearMap.BilinForm.tensorOperator_tmul, lie_smul]
    rw [hinv a y η, neg_smul]
    abel

/-- A tensor with the kernel of the first family as operator is annihilated by `b`. -/
theorem lie_eq_zero_of_regrading (hinv : B.lieInvariant g) {r : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, exp u ≠ 1 →
      B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u)
    {u : ℂ} (hu : IsRegularAt r u) : ⁅b, r u⁆ = 0 := by
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  let L : g ⊗[ℂ] g →ₗ[ℂ] g ⊗[ℂ] g := LieModule.toEnd ℂ g (g ⊗[ℂ] g) b
  refine IsRegularAt.eq_of_eventuallyEq (r := fun z ↦ L (r z)) (r' := fun _ ↦ 0)
    (fun ψ ↦ hu (ψ ∘ₗ L)) (fun _ ↦ analyticAt_const) ?_
  filter_upwards [(hasDerivAt_exp u).eventually_ne (exp_ne_zero u) (c := 1)] with z hz
  refine (TensorProduct.comm ℂ g g).injective
    ((LinearMap.BilinForm.tensorOperator_bijective hbij).injective ?_)
  simp only [L, map_zero, LieModule.toEnd_apply_apply]
  refine LinearMap.ext_on hreg.1 fun x hx ↦ ?_
  obtain ⟨d, hd, hcomm⟩ := lie_loopNumerator_apply hF hB hreg hx z
  rw [tensorOperator_comm_lie hinv, hr z hz, hd, map_smul, LinearMap.zero_apply, sub_eq_zero]
  rw [loopNumerator_eq_smul hz, LinearMap.smul_apply, lie_smul, smul_comm] at hcomm
  exact smul_right_injective g (sub_ne_zero.mpr hz) hcomm

include hG in
/-- Tensors with the kernels of the two families are holomorphically equivalent. -/
theorem isHolomorphicallyEquivalent_regrade (hinv : B.lieInvariant g) {r r' : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, exp u ≠ 1 →
      B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u)
    (hr' : ∀ u, exp u ≠ 1 →
      B.tensorOperator (TensorProduct.comm ℂ g g (r' u)) = loopKernel M W G u) :
    IsHolomorphicallyEquivalent r r' := by
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  refine IsGaugeStep.isHolomorphicallyEquivalent
    ⟨1, 1, LieEquiv.refl, b, fun u hu ↦ lie_eq_zero_of_regrading hF hB hreg hinv hr hu, ?_⟩
  have hmem : {u : ℂ | exp u ≠ 1} ∈ codiscrete ℂ := mem_codiscrete.2 fun z ↦ by
    rw [disjoint_principal_right, compl_compl]
    exact (hasDerivAt_exp z).eventually_ne (exp_ne_zero z)
  filter_upwards [hmem] with u hu
  refine (TensorProduct.comm ℂ g g).injective
    ((LinearMap.BilinForm.tensorOperator_bijective hbij).injective ?_)
  have hop : ∀ (f : g →ₗ[ℂ] g) (t : g ⊗[ℂ] g),
      B.tensorOperator (TensorProduct.comm ℂ g g (LinearMap.rTensor g f t)) =
        f ∘ₗ B.tensorOperator (TensorProduct.comm ℂ g g t) := by
    intro f t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, LinearMap.comp_add]
    | tmul x y => exact LinearMap.ext fun η ↦ by simp
  have hid : ((LieEquiv.refl : g ≃ₗ⁅ℂ⁆ g) : g →ₗ[ℂ] g) = LinearMap.id := rfl
  rw [one_smul, Units.val_one, one_mul, hid, TensorProduct.map_id, LinearMap.id_apply, hop, hr u hu,
    hr' u hu, loopKernel_regrade hF hG hB hreg hu]

end Regrade

end BelavinDrinfeld

end LieAlgebra
