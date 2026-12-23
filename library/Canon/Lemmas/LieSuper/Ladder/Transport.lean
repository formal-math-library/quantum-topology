/-
Transport of the rung relations of a metrized Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Ladder.Basic
import Canon.Lemmas.LieSuper.Ladder.Equiv
import Canon.Lemmas.LieSuper.Casimir
import Canon.Lemmas.LieSuper.Supertrace

/-!
# The rung relations along an isomorphism and under a rescaling of the form

Let `e` be an isomorphism of Lie superalgebras from `g` to `g'`, and let `B'` be a form on `g'`.
In corresponding homogeneous bases the dual vectors, the rung operator, the graded exchange,
the Casimir tensor and the ladder operators of `g'` with `B'` are the images under `e` of those
of `g` with the form `B' (e ·) (e ·)`. So a cubic relation for the rung, Vogel parameters and a
ladder value pass from `g` to `g'`. The corresponding basis is
`LieSuperalgebraB.HomogeneousBasis.mapEquiv`.

Replacing the form `B` by `l • B` divides the dual vectors, the rung operator and the Casimir
tensor by `l`, and the ladder operator with `k` rungs by `l ^ k`. So the Vogel parameters are
divided by `l` and a ladder value with `k` rungs by `l ^ k`.

## Main results

* `LieSuperalgebraB.dualVec_mapEquiv`, `LieSuperalgebraB.rung_map_equiv`,
  `LieSuperalgebraB.superSwap_map_equiv`, `LieSuperalgebraB.casimirTensor_mapEquiv`,
  `LieSuperalgebraB.ladderOp_conj_apply`, `LieSuperalgebraB.supertrace_conj`: the operators in
  corresponding bases.
* `LieSuperalgebraB.HasVogelParameters.of_linearEquiv`,
  `LieSuperalgebraB.HasLadderValue.of_linearEquiv`: transport along an isomorphism.
* `LieSuperalgebraB.IsMetrized.smul`: a non-zero multiple of a metrizing form is metrizing.
* `LieSuperalgebraB.HasVogelParameters.smul`, `LieSuperalgebraB.HasLadderValue.smul`: the effect
  of rescaling the form.
-/

noncomputable section

open TensorProduct

namespace LieSuperalgebraB

section Equiv

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {L' : Type*} [AddCommGroup L'] [Module K L'] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'} {B' : LinearMap.BilinForm K L'}

/-- The dual vectors of the image of a basis under a linear equivalence `e`, for a form `B'`,
are the images of the dual vectors of the basis for the form `B' (e ·) (e ·)`. -/
theorem dualVec_mapEquiv (e : L ≃ₗ[K] L') (w : Module.Basis ι K L) (a : ι) :
    dualVec B' (w.map e) a =
      e (dualVec (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) w a) := by
  have hM : LinearMap.BilinForm.toMatrix (w.map e) B' =
      LinearMap.BilinForm.toMatrix w (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]
  simp only [dualVec, casimirMatrix, hM, map_sum, map_smul, Module.Basis.map_apply]

variable (e : L ≃ₗ[K] L') (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
  (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y))

include hp in
/-- A linear equivalence that preserves the degrees commutes with the parity operators. -/
theorem parityOperator_apply_equiv (x : L) :
    g'.parityOperator (e x) = e (g.parityOperator x) := by
  have key : g'.parityOperator ∘ₗ (e : L →ₗ[K] L') = (e : L →ₗ[K] L') ∘ₗ g.parityOperator := by
    refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun a x hx => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LieSuper.parityOperator_apply_of_mem g'.part g'.isCompl (hp a x hx),
      LieSuper.parityOperator_apply_of_mem g.part g.isCompl hx, map_smul]
  exact LinearMap.congr_fun key x

include hp in
/-- A linear equivalence that preserves the degrees commutes with the projections onto the odd
parts. -/
theorem projection_one_apply_equiv (x : L) :
    (g'.part 1).projection (g'.part 0) g'.isCompl.symm (e x) =
      e ((g.part 1).projection (g.part 0) g.isCompl.symm x) := by
  have key : (g'.part 1).projection (g'.part 0) g'.isCompl.symm ∘ₗ (e : L →ₗ[K] L') =
      (e : L →ₗ[K] L') ∘ₗ (g.part 1).projection (g.part 0) g.isCompl.symm := by
    refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun a x hx => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rcases LieSuper.zmod_two_cases a with rfl | rfl
    · rw [Submodule.projection_apply_of_mem_right _ (hp 0 x hx),
        Submodule.projection_apply_of_mem_right _ hx, map_zero]
    · rw [Submodule.projection_apply_of_mem_left _ (hp 1 x hx),
        Submodule.projection_apply_of_mem_left _ hx]
  exact LinearMap.congr_fun key x

include hb in
/-- The adjoint action of the image of `x` under an isomorphism is the conjugate of the adjoint
action of `x`. -/
theorem bracket_apply_equiv (x : L) : g'.bracket (e x) = e.conj (g.bracket x) :=
  LinearMap.ext fun y => by rw [LinearEquiv.conj_apply_apply, hb, e.apply_symm_apply]

include hp in
/-- An isomorphism commutes with the powers of the parity operators. -/
theorem parityOperator_pow_apply_equiv (n : ℕ) (x : L) :
    (g'.parityOperator ^ n) (e x) = e ((g.parityOperator ^ n) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply,
      parityOperator_apply_equiv e hp, ih]

include hp in
/-- The supertrace of the conjugate of an endomorphism by an isomorphism that preserves the
degrees is the supertrace of the endomorphism. -/
theorem supertrace_conj (f : Module.End K L) : g'.supertrace (e.conj f) = g.supertrace f := by
  have h1 : g'.parityOperator * e.conj f = e.conj (g.parityOperator * f) := by
    ext y
    rw [Module.End.mul_apply, LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
      Module.End.mul_apply, parityOperator_apply_equiv e hp]
  rw [LieSuper.supertrace_apply, LieSuper.supertrace_apply, h1, LinearMap.trace_conj']

include hp hb in
/-- The rung operators of two isomorphic Lie superalgebras, for corresponding forms and
homogeneous bases, are intertwined by the isomorphism. -/
theorem rung_map_equiv (b : g.HomogeneousBasis ι) (v : L ⊗[K] L) :
    rung g' B' (b.mapEquiv e hp) (TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L') v) =
      TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L')
        (rung g (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) b v) := by
  have key : rung g' B' (b.mapEquiv e hp) ∘ₗ
        TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L') =
      TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L') ∘ₗ
        rung g (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) b := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [rung, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.sum_apply, map_sum,
      LinearEquiv.coe_coe, HomogeneousBasis.mapEquiv, dualVec_mapEquiv, Module.Basis.map_apply,
      parityOperator_pow_apply_equiv e hp, hb]
  exact LinearMap.congr_fun key v

include hp in
/-- The graded exchanges of the factors for two isomorphic Lie superalgebras are intertwined
by the isomorphism. -/
theorem superSwap_map_equiv (v : L ⊗[K] L) :
    superSwap g' (TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L') v) =
      TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L') (superSwap g v) := by
  have key : superSwap g' ∘ₗ TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L') =
      TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L') ∘ₗ superSwap g := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [superSwap, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, projection_one_apply_equiv e hp]
  exact LinearMap.congr_fun key v

/-- The Casimir tensor of the image of a basis under a linear equivalence. -/
theorem casimirTensor_mapEquiv (w : Module.Basis ι K L) :
    casimirTensor B' (w.map e) = TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L')
      (casimirTensor (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) w) := by
  simp only [casimirTensor, dualVec_mapEquiv, Module.Basis.map_apply, map_sum,
    TensorProduct.map_tmul, LinearEquiv.coe_coe]

include hp hb in
/-- The ladder operators of two isomorphic Lie superalgebras, for corresponding forms and
homogeneous bases, are intertwined by the isomorphism. -/
theorem ladderOp_conj_apply (b : g.HomogeneousBasis ι) (k : ℕ) (X : Module.End K L) (y : L) :
    ladderOp g' B' (b.mapEquiv e hp) k (e.conj X) (e y) =
      e (ladderOp g (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) b k X y) := by
  induction k generalizing X y with
  | zero =>
    simp only [ladderOp, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      supertrace_conj e hp]
  | succ k ih =>
    have h1 : ∀ a, e.conj X ∘ₗ g'.bracket (e (b.basis a)) =
        e.conj (X ∘ₗ g.bracket (b.basis a)) := fun a => by
      rw [bracket_apply_equiv e hb, LinearEquiv.conj_comp]
    simp only [ladderOp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
      HomogeneousBasis.mapEquiv, dualVec_mapEquiv, Module.Basis.map_apply, h1, ← hb]
    exact Finset.sum_congr rfl fun a _ => ih _ _

include hp hb in
/-- A cubic relation for the rung is carried along an isomorphism of Lie superalgebras with
corresponding forms. -/
theorem HasRungCubic.of_linearEquiv {b : g.HomogeneousBasis ι} {e₁ e₂ e₃ κ : K}
    (hc : g.HasRungCubic (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) b e₁ e₂ e₃ κ) :
    g'.HasRungCubic B' (b.mapEquiv e hp) e₁ e₂ e₃ κ := by
  intro x' y'
  have hxy : x' ⊗ₜ[K] y' = TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L')
      (e.symm x' ⊗ₜ[K] e.symm y') := by
    rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, e.apply_symm_apply, e.apply_symm_apply]
  have h1 := congrArg (TensorProduct.map (e : L →ₗ[K] L') (e : L →ₗ[K] L'))
    (hc (e.symm x') (e.symm y'))
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.pow_apply, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq, Module.End.one_apply, map_sub, map_add, map_smul, ← rung_map_equiv e hp hb,
    ← superSwap_map_equiv e hp, ← hxy, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe,
    e.apply_symm_apply] at h1 ⊢
  rw [h1]
  exact congrArg _ (casimirTensor_mapEquiv e b.basis).symm

include hp hb in
/-- Vogel parameters are carried along an isomorphism of Lie superalgebras with corresponding
forms. -/
theorem HasVogelParameters.of_linearEquiv {a b c : K}
    (hv : g.HasVogelParameters (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) a b c) :
    g'.HasVogelParameters B' a b c := by
  obtain ⟨hk, n, w, hw⟩ := hv
  refine ⟨fun x' y' => ?_, n, w.mapEquiv e hp, hw.of_linearEquiv e hp hb⟩
  have h1 := hk (e.symm x') (e.symm y')
  rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
    e.apply_symm_apply] at h1
  rw [← h1, ← supertrace_conj e hp, LinearEquiv.conj_comp, ← bracket_apply_equiv e hb,
    ← bracket_apply_equiv e hb, e.apply_symm_apply, e.apply_symm_apply]

include hp hb in
/-- A ladder value is carried along an isomorphism of Lie superalgebras with corresponding
forms. -/
theorem HasLadderValue.of_linearEquiv {k : ℕ} {c : K}
    (hv : g.HasLadderValue (B'.comp (e : L →ₗ[K] L') (e : L →ₗ[K] L')) k c) :
    g'.HasLadderValue B' k c := by
  obtain ⟨n, w, z, y, hz, hzy, hl⟩ := hv
  refine ⟨n, w.mapEquiv e hp, e z, e y, hp 0 z hz, ?_, ?_⟩
  · rw [← hb]
    exact fun h0 => hzy (e.map_eq_zero_iff.1 h0)
  · rw [bracket_apply_equiv e hb, ladderOp_conj_apply e hp hb, hl, map_smul,
      LinearEquiv.conj_apply_apply, e.symm_apply_apply]

end Equiv

section Smul

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {l : K}

/-- A non-zero multiple of a form that metrizes a Lie superalgebra metrizes it. -/
theorem IsMetrized.smul (h : g.IsMetrized B) (hl : l ≠ 0) : g.IsMetrized (l • B) where
  nondegenerate := by
    refine ⟨fun x hx => h.nondegenerate.1 x fun y => ?_,
      fun y hy => h.nondegenerate.2 y fun x => ?_⟩
    · exact (mul_eq_zero.1 (hx y)).resolve_left hl
    · exact (mul_eq_zero.1 (hy x)).resolve_left hl
  even x hx y hy := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      (h.even x hx y hy).1, (h.even x hx y hy).2, smul_zero]
    exact ⟨rfl, rfl⟩
  supersymmetric i j x y hx hy := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      h.supersymmetric i j x y hx hy, smul_eq_mul, smul_eq_mul, mul_left_comm]
  invariant x y z := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      h.invariant]

/-- The dual vectors of a basis for a multiple `l • B` of a form are the dual vectors for `B`
divided by `l`. -/
theorem dualVec_smul_form {w : Module.Basis ι K L}
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det) (hl : l ≠ 0) (a : ι) :
    dualVec (l • B) w a = l⁻¹ • dualVec B w a := by
  have hM : casimirMatrix (l • B) w = l⁻¹ • casimirMatrix B w := by
    rw [casimirMatrix, casimirMatrix, map_smul]
    exact Matrix.inv_smul' (LinearMap.BilinForm.toMatrix w B) (Units.mk0 l hl) hG
  simp only [dualVec, hM, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- The rung operator for a multiple `l • B` of the form is the rung operator for `B` divided
by `l`. -/
theorem rung_smul_form (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (hl : l ≠ 0) :
    rung g (l • B) b = l⁻¹ • rung g B b := by
  simp only [rung, dualVec_smul_form (h.isUnit_det_toMatrix b.basis) hl, map_smul,
    LinearMap.smul_comp, TensorProduct.map_smul_left, Finset.smul_sum]

/-- The Casimir tensor of a multiple `l • B` of a form is the Casimir tensor of `B` divided by
`l`. -/
theorem casimirTensor_smul_form {w : Module.Basis ι K L}
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det) (hl : l ≠ 0) :
    casimirTensor (l • B) w = l⁻¹ • casimirTensor B w := by
  simp only [casimirTensor, dualVec_smul_form hG hl, TensorProduct.smul_tmul', Finset.smul_sum]

/-- The ladder operator with `k` rungs for a multiple `l • B` of the form is the ladder operator
for `B` divided by `l ^ k`. -/
theorem ladderOp_smul_form (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (hl : l ≠ 0) (k : ℕ)
    (X : Module.End K L) : ladderOp g (l • B) b k X = (l⁻¹) ^ k • ladderOp g B b k X := by
  induction k generalizing X with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ k ih =>
    simp only [ladderOp, ih, dualVec_smul_form (h.isUnit_det_toMatrix b.basis) hl, map_smul,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, Finset.smul_sum, pow_succ']

/-- A cubic relation for the rung with the form `B` gives one for a multiple `l • B`, with the
coefficients divided by the powers of `l`. -/
theorem HasRungCubic.smul (h : g.IsMetrized B) {b : g.HomogeneousBasis ι} {e₁ e₂ e₃ κ : K}
    (hc : g.HasRungCubic B b e₁ e₂ e₃ κ) (hl : l ≠ 0) :
    g.HasRungCubic (l • B) b (e₁ / l) (e₂ / l ^ 2) (e₃ / l ^ 3) (κ / l ^ 3) := by
  intro x y
  have h1 := hc x y
  have h2 : ((l⁻¹ • rung g B b) ^ 3 - (e₁ / l) • (l⁻¹ • rung g B b) ^ 2 +
      (e₂ / l ^ 2) • (l⁻¹ • rung g B b) - (e₃ / l ^ 3) • 1 : Module.End K (L ⊗[K] L)) =
      (l⁻¹) ^ 3 • (rung g B b ^ 3 - e₁ • rung g B b ^ 2 + e₂ • rung g B b - e₃ • 1) := by
    simp only [smul_pow, div_eq_mul_inv, inv_pow]
    module
  rw [rung_smul_form h b hl, casimirTensor_smul_form (h.isUnit_det_toMatrix b.basis) hl, h2,
    LinearMap.smul_apply, h1, smul_smul, smul_smul]
  congr 1
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- Rescaling the form by `l` divides the Vogel parameters by `l`. -/
theorem HasVogelParameters.smul (h : g.IsMetrized B) {a b c : K}
    (hv : g.HasVogelParameters B a b c) (hl : l ≠ 0) :
    g.HasVogelParameters (l • B) (a / l) (b / l) (c / l) := by
  obtain ⟨hk, n, w, hw⟩ := hv
  refine ⟨fun x y => ?_, n, w, ?_⟩
  · rw [hk]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    field_simp
  · have h1 := hw.smul h hl
    have e1 : -(a / l + b / l + c / l) = -(a + b + c) / l := by field_simp
    have e2 : a / l * (b / l) + b / l * (c / l) + c / l * (a / l) =
        (a * b + b * c + c * a) / l ^ 2 := by field_simp
    have e3 : -(a / l * (b / l) * (c / l)) = -(a * b * c) / l ^ 3 := by field_simp
    have e4 : a / l * (b / l) * (c / l) = a * b * c / l ^ 3 := by field_simp
    rw [e1, e2, e3, e4]
    exact h1

/-- Rescaling the form by `l` divides the ladder value with `k` rungs by `l ^ k`. -/
theorem HasLadderValue.smul (h : g.IsMetrized B) {k : ℕ} {c : K}
    (hv : g.HasLadderValue B k c) (hl : l ≠ 0) : g.HasLadderValue (l • B) k (c / l ^ k) := by
  obtain ⟨n, w, z, y, hz, hzy, hw⟩ := hv
  refine ⟨n, w, z, y, hz, hzy, ?_⟩
  rw [ladderOp_smul_form h w hl, LinearMap.smul_apply, hw, smul_smul, div_eq_mul_inv, inv_pow,
    mul_comm]

end Smul

end LieSuperalgebraB
