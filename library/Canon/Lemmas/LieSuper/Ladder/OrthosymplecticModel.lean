import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.SupertraceForm
import Canon.Lemmas.LieSuper.Ladder.Basic
import Canon.Lemmas.LieSuper.Ladder.BrauerBracket
import Canon.Lemmas.LieSuper.Ladder.CasimirEigenvalue
import Canon.Lemmas.LieSuper.Ladder.Orthosymplectic
import Canon.Lemmas.LieSuper.Ladder.OrthosymplecticData
import Canon.Lemmas.LieSuper.Ladder.OrthosymplecticSeparating
import Mathlib.RingTheory.Flat.Basic

/-!
# The rung operator of a Lie superalgebra of matrices that preserve a form

Let `F` be a form in normal shape on a super vector space (`LieSuper.FormData`) and let `S` be
the space of the matrices `X` that preserve the form in the graded sense: those for which the
matrix `X G⁻¹` with lowered second index is antisymmetric in the graded sense. With the
supercommutator `S` is the orthosymplectic Lie superalgebra of the form. This file identifies
`S ⊗ S` with a space of tensors with four indices and shows that, for the supertrace form, the
rung operator becomes the operator `H = A (s₂ - e₂)` of `LieSuper.FormData.ladder`, the graded
exchange of the factors becomes the exchange of the two pairs of places, and the Casimir tensor
becomes half the antisymmetrised inverse form. The cubic relation for `H` then gives the Vogel
parameters `-1`, `2`, `(δ - 4) / 2` of the Lie superalgebra with its supertrace form, where `δ`
is the superdimension of the vector space.

## Main definitions

* `LieSuper.FormData.hat`: lowering the second index of a matrix.
* `LieSuper.FormData.tensorMap`: the map from `S ⊗ S` to the tensors with four indices.

## Main results

* `LieSuper.FormData.tensorMap_comp_rung`: the rung operator is `H`.
* `LieSuper.FormData.hasVogelParameters_of_isSkew`: the Vogel parameters.
-/

open Finset TensorProduct Matrix

namespace LieSuper

namespace FormData

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] (F : FormData K I)

/-! ### Lowering an index -/

/-- Lowering the second index of a matrix with the inverse form: the matrix `X G⁻¹`. -/
def hat : Matrix I I K →ₗ[K] (I → I → K) where
  toFun X := fun a b => X a (F.bar b) * F.γ b
  map_add' X Y := by funext a b; simp [add_mul]
  map_smul' r X := by funext a b; simp [mul_assoc]

omit [Fintype I] [DecidableEq I] in
/-- The entries of a matrix with lowered second index. -/
theorem hat_apply (X : Matrix I I K) (a b : I) : F.hat X a b = X a (F.bar b) * F.γ b := rfl

omit [Fintype I] [DecidableEq I] in
/-- Lowering the second index of a matrix is injective. -/
theorem hat_injective : Function.Injective F.hat := by
  intro X Y h
  ext a q
  have h1 := congrFun (congrFun h a) (F.bar q)
  simp only [hat_apply, bar_bar] at h1
  have h2 := congrArg (· * F.γ (F.bar q)) h1
  simpa [mul_assoc] using h2

omit [Fintype I] [DecidableEq I] in
/-- The sign `sg a` of a basis vector is the power `(-1)^(ε a)`. -/
theorem neg_one_pow_val_eq_sg (a : I) : (-1 : K) ^ (F.ε a).val = F.sg a := by
  rcases F.ε_cases a with h | h <;> simp [sg, h, ZMod.val_one]

/-- The supercommutator of matrices in terms of the matrices with lowered index. -/
theorem hat_superCommutator (X Y : Matrix I I K) :
    F.hat (LieSuper.superCommutator (parityPart (R := K) F.ε) X Y) =
      F.hbr (F.hat X) (F.hat Y) := by
  funext a b
  rw [hat_apply, LieSuperalgebraB.superCommutator_matrix_apply, hbr, sum_mul,
    ← Equiv.sum_comp F.barEquiv]
  refine sum_congr rfl fun p _ => ?_
  simp only [barEquiv_apply, hat_apply, neg_one_pow_eq_sgm, sgm_bar_mid, sgm_bar_right]
  linear_combination (-(X a (F.bar p) * Y (F.bar p) (F.bar b) * F.γ b -
    F.sgm a p b * (Y a (F.bar p) * X (F.bar p) (F.bar b) * F.γ b))) * F.γ_mul_self p

omit [DecidableEq I] in
/-- The supertrace of a product of matrices is the complete contraction of the product of the
matrices with lowered index. -/
theorem supertrace_mul_eq_contr (X Y : Matrix I I K) :
    Matrix.supertrace F.ε (X * Y) = F.contr (tprod (F.hat X) (F.hat Y)) := by
  rw [Matrix.supertrace_apply, contr]
  refine sum_congr rfl fun q _ => ?_
  have e : ∀ r, F.γ (F.bar r) * tprod (F.hat X) (F.hat Y) q (F.bar r) (F.bar (F.bar r))
      (F.bar q) = X q r * Y r q * F.γ (F.bar q) := by
    intro r
    simp only [tprod_apply, hat_apply, bar_bar]
    linear_combination (X q r * Y r q * F.γ (F.bar q)) * F.γ_mul_self (F.bar r)
  rw [← Equiv.sum_comp F.barEquiv]
  simp only [barEquiv_apply, e, ← sum_mul, Matrix.mul_apply, neg_one_pow_val_eq_sg]
  rw [γ_bar']
  linear_combination (-(F.sg q * ∑ r, X q r * Y r q)) * F.γ_mul_self q

/-! ### The reproducing matrices -/

/-- The matrix whose form with lowered index is the tensor `zcas c d`. -/
def zmat (c d : I) : Matrix I I K := fun a q => F.zcas c d a (F.bar q) * F.γ (F.bar q)

omit [Fintype I] in
/-- The matrix `zmat c d` with lowered second index is the tensor `zcas c d`. -/
theorem hat_zmat (c d : I) : F.hat (F.zmat c d) = F.zcas c d := by
  funext a b
  simp only [hat_apply, zmat, bar_bar]
  linear_combination (F.zcas c d a b) * F.γ_mul_self b

omit [DecidableEq I] in
/-- The complete contraction is additive. -/
theorem contr_add (T T' : Tensor₄ K I) : F.contr (T + T') = F.contr T + F.contr T' := by
  simp only [contr, Pi.add_apply, mul_add, sum_add_distrib]

/-! ### The tensor square of a space of matrices -/

section Model

open LieSuperalgebraB

variable {L : Type*} [AddCommGroup L] [Module K L] (j : L →ₗ[K] Matrix I I K)

/-- The map from `L ⊗ L` to the tensors with four indices, for a space `L` of matrices:
`X ⊗ Y` goes to the product of the matrices with lowered index. -/
def tensorMap : L ⊗[K] L →ₗ[K] Tensor₄ K I :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun X Y : L => tprod (F.hat (j X)) (F.hat (j Y)))
    (fun X X' Y => by
      funext a b c d
      simp only [tprod_apply, LinearMap.map_add, Pi.add_apply, add_mul])
    (fun r X Y => by
      funext a b c d
      simp only [tprod_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun X Y Y' => by
      funext a b c d
      simp only [tprod_apply, LinearMap.map_add, Pi.add_apply, mul_add])
    (fun r X Y => by
      funext a b c d
      simp only [tprod_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
      ring))

omit [Fintype I] [DecidableEq I] in
/-- The image of `X ⊗ Y` under `tensorMap`: the product of the two matrices with lowered index. -/
theorem tensorMap_tmul (X Y : L) :
    F.tensorMap j (X ⊗ₜ[K] Y) = tprod (F.hat (j X)) (F.hat (j Y)) :=
  rfl

/-- A tensor in `L ⊗ L` is determined by its image among the tensors with four indices. -/
theorem tensorMap_injective (hj : Function.Injective j) : Function.Injective (F.tensorMap j) := by
  let Ψ : Tensor₄ K I →ₗ[K] Matrix I I K ⊗[K] Matrix I I K :=
    { toFun := fun T => ∑ a, ∑ b, ∑ c, ∑ d, (T a b c d * F.γ b * F.γ d) •
        (single a (F.bar b) (1 : K) ⊗ₜ[K] single c (F.bar d) (1 : K))
      map_add' := fun T T' => by
        simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r T => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hs : ∀ (a b : I) (r : K), single a b r = r • single a b (1 : K) := fun a b r => by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have h1 : Ψ ∘ₗ F.tensorMap j = TensorProduct.map j j := by
    refine TensorProduct.ext' fun x y => ?_
    rw [LinearMap.comp_apply, tensorMap_tmul, TensorProduct.map_tmul]
    conv_rhs => rw [Matrix.matrix_eq_sum_single (j x), Matrix.matrix_eq_sum_single (j y)]
    simp only [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp F.barEquiv (fun q => ∑ c, ∑ r,
      single a q (j x a q) ⊗ₜ[K] single c r (j y c r))]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp F.barEquiv (fun r =>
      single a (F.barEquiv b) (j x a (F.barEquiv b)) ⊗ₜ[K] single c r (j y c r))]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [barEquiv_apply]
    rw [hs a (F.bar b) (j x a (F.bar b)), hs c (F.bar d) (j y c (F.bar d)),
      TensorProduct.smul_tmul_smul]
    congr 1
    simp only [tprod_apply, hat_apply]
    linear_combination (j x a (F.bar b) * j y c (F.bar d) * F.γ d * F.γ d) * F.γ_mul_self b +
      (j x a (F.bar b) * j y c (F.bar d)) * F.γ_mul_self d
  have h2 : Function.Injective (TensorProduct.map j j) :=
    TensorProduct.map_injective_of_flat_flat _ _ hj hj
  intro z z' hz
  apply h2
  rw [← h1, LinearMap.comp_apply, LinearMap.comp_apply, hz]

/-! ### The dictionary -/

variable {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  (hpart : ∀ (i : ZMod 2) (X : L), X ∈ g.part i → j X ∈ parityPart F.ε i)
  (hbr : ∀ X Y : L, j (g.bracket X Y) =
    LieSuper.superCommutator (parityPart (R := K) F.ε) (j X) (j Y))
  (hS : ∀ X : Matrix I I K, X ∈ LinearMap.range j ↔ F.IsSkew (F.hat X))
  (hB : ∀ X Y : L, B X Y = Matrix.supertrace F.ε (j X * j Y))

include hS in
omit [Fintype I] [DecidableEq I] in
/-- If the matrices `j X` are exactly those whose form with lowered index is antisymmetric in the
graded sense, then `hat (j X)` is antisymmetric for every `X` in `L`. -/
theorem isSkew_hat (X : L) : F.IsSkew (F.hat (j X)) := (hS _).1 ⟨X, rfl⟩

include hS in
omit [Fintype I] in
/-- If the matrices `j X` are exactly those whose form with lowered index is antisymmetric in the
graded sense, then every matrix `zmat c d` is one of them. -/
theorem exists_eq_zmat (c d : I) : ∃ Z : L, j Z = F.zmat c d :=
  (hS _).2 (by rw [hat_zmat]; exact F.isSkew_zcas c d)

include hS hB in
/-- The form with a matrix `zmat c d` is the entry at `c`, `d` of the matrix with lowered
index. -/
theorem form_eq_hat [CharZero K] (X : L) {c d : I} {Z : L} (hZ : j Z = F.zmat c d) :
    B X Z = F.hat (j X) c d := by
  rw [hB, supertrace_mul_eq_contr, hZ, hat_zmat]
  exact F.contr_tprod_zcas (F.isSkew_hat j hS X) c d

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (hM : g.IsMetrized B)
  (w : g.HomogeneousBasis ι')

include hS hB hM in
/-- The matrix `zmat c d` in terms of the dual vectors of a basis. -/
theorem sum_hat_smul_dualVec [CharZero K] {c d : I} {Z : L} (hZ : j Z = F.zmat c d) :
    ∑ k, F.hat (j (w.basis k)) c d • dualVec B w.basis k = Z := by
  have h := sum_form_smul_dualVec (hM.isUnit_det_toMatrix w.basis) Z
  simpa only [F.form_eq_hat j hS hB _ hZ] using h

include hS hB hM in
/-- A linear map on the dual vectors, weighted with the entries of the basis. -/
theorem sum_hat_mul_hat_dualVec [CharZero K] (f : L →ₗ[K] L) (a b : I) {c d : I} {Z : L}
    (hZ : j Z = F.zmat c d) :
    ∑ k, F.hat (j (f (dualVec B w.basis k))) a b * F.hat (j (w.basis k)) c d =
      F.hat (j (f Z)) a b := by
  rw [← F.sum_hat_smul_dualVec j hS hB hM w hZ]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun k _ => mul_comm _ _

include hS hB hM hbr in
/-- The rung operator on the tensors of homogeneous matrices is the operator `H`. -/
theorem tensorMap_rung_tmul [CharZero K] {i i' : ZMod 2} {X Y : L} (hX : X ∈ g.part i)
    (hY : Y ∈ g.part i') :
    F.tensorMap j (rung g B w (X ⊗ₜ[K] Y)) = F.ladder (F.tensorMap j (X ⊗ₜ[K] Y)) := by
  funext a b c d
  obtain ⟨Z, hZ⟩ := F.exists_eq_zmat j hS c d
  rw [RungCalc.rung_tmul_eq_neg_sum hM w hX hY, map_neg, map_sum]
  simp only [tensorMap_tmul, Pi.neg_apply, Finset.sum_apply, tprod_apply]
  have h := F.sum_hat_mul_hat_dualVec j hS hB hM w (g.bracket X ∘ₗ g.bracket Y) a b hZ
  simp only [LinearMap.comp_apply] at h
  rw [h, hbr, hat_superCommutator, hbr, hat_superCommutator, hZ, hat_zmat]
  exact F.neg_hbr_hbr_zcas (F.isSkew_hat j hS X) (F.isSkew_hat j hS Y) a b c d

include hS hB hM hbr in
/-- The rung operator of the supertrace form is the operator `H` on the tensors with four
indices. -/
theorem tensorMap_comp_rung [CharZero K] :
    F.tensorMap j ∘ₗ rung g B w = F.ladder ∘ₗ F.tensorMap j :=
  RungCalc.tensor_ext (g := g) fun _ _ _ _ hx hy =>
    F.tensorMap_rung_tmul j hbr hS hB hM w hx hy

include hpart in
omit [Fintype I] [DecidableEq I] in
/-- The graded exchange of the factors on the tensors of homogeneous matrices is the exchange
of the two pairs of places. -/
theorem tensorMap_superSwap_tmul {i i' : ZMod 2} {X Y : L} (hX : X ∈ g.part i)
    (hY : Y ∈ g.part i') :
    F.tensorMap j (superSwap g (X ⊗ₜ[K] Y)) = F.tau (F.tensorMap j (X ⊗ₜ[K] Y)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [RungCalc.superSwap_tmul g hX hY, LinearMap.map_smul, tensorMap_tmul, tensorMap_tmul]
  funext a b c d
  simp only [Pi.smul_apply, smul_eq_mul, tau_apply, tprod_apply, hat_apply]
  by_cases h1 : F.ε c + F.ε d = i
  · by_cases h2 : F.ε a + F.ε b = i'
    · subst h1 h2
      rcases F.ε_cases a with ha | ha <;> rcases F.ε_cases b with hb | hb <;>
        rcases F.ε_cases c with hc | hc <;> rcases F.ε_cases d with hd | hd <;>
        simp only [Jacobi.Diagram.ksgn, κ, ha, hb, hc, hd, zero_add, add_zero, h11, zero_ne_one,
          and_self, and_true, and_false, if_true, if_false] <;> ring
    · have h : j Y a (F.bar b) = 0 := hpart i' Y hY a (F.bar b) (by rwa [ε_bar])
      simp [h]
  · have h : j X c (F.bar d) = 0 := hpart i X hX c (F.bar d) (by rwa [ε_bar])
    simp [h]

include hpart in
omit [Fintype I] [DecidableEq I] in
/-- The graded exchange of the factors is the exchange of the two pairs of places of the
tensors with four indices. -/
theorem tensorMap_comp_superSwap : F.tensorMap j ∘ₗ superSwap g = F.tau ∘ₗ F.tensorMap j :=
  RungCalc.tensor_ext (g := g) fun _ _ _ _ hx hy => F.tensorMap_superSwap_tmul j hpart hx hy

include hS hB hM in
/-- The Casimir tensor of the supertrace form is half the antisymmetrised inverse form. -/
theorem tensorMap_casimirTensor [CharZero K] :
    F.tensorMap j (casimirTensor B w.basis) = (2⁻¹ : K) • F.asym F.cas := by
  funext a b c d
  obtain ⟨Z, hZ⟩ := F.exists_eq_zmat j hS c d
  rw [casimirTensor, map_sum]
  simp only [tensorMap_tmul, Finset.sum_apply, tprod_apply, Pi.smul_apply, smul_eq_mul,
    asym_cas_apply]
  have h := F.sum_hat_mul_hat_dualVec j hS hB hM w LinearMap.id a b hZ
  simp only [LinearMap.id_apply] at h
  rw [h, hZ, hat_zmat]
  field_simp

/-! ### The cubic relation and the Vogel parameters -/

include hpart hbr hS hB hM in
/-- The cubic relation for the rung operator of the supertrace form. -/
theorem hasRungCubic_of_isSkew [CharZero K] (hj : Function.Injective j) :
    g.HasRungCubic B w (-((F.δ - 2) / 2)) ((F.δ - 8) / 2) (F.δ - 4) (-(F.δ - 4)) := by
  intro x y
  apply F.tensorMap_injective j hj
  have hr : ∀ t, F.tensorMap j (rung g B w t) = F.ladder (F.tensorMap j t) :=
    fun t => LinearMap.congr_fun (F.tensorMap_comp_rung j hbr hS hB hM w) t
  have hsw : ∀ t, F.tensorMap j (superSwap g t) = F.tau (F.tensorMap j t) :=
    fun t => LinearMap.congr_fun (F.tensorMap_comp_superSwap j hpart) t
  have hc := F.ladder_cubic_symmetrized (F.s₁_tprod (F.isSkew_hat j hS x) (F.hat (j y)))
    (F.s₃_tprod (F.hat (j x)) (F.isSkew_hat j hS y))
  have hB' : B x y = F.contr (tprod (F.hat (j x)) (F.hat (j y))) := by
    rw [hB, supertrace_mul_eq_contr]
  rw [contr_add, contr_tau] at hc
  change F.tensorMap j (rung g B w (rung g B w (rung g B w (x ⊗ₜ[K] y + superSwap g (x ⊗ₜ[K] y)))) -
    (-((F.δ - 2) / 2)) • rung g B w (rung g B w (x ⊗ₜ[K] y + superSwap g (x ⊗ₜ[K] y))) +
    ((F.δ - 8) / 2) • rung g B w (x ⊗ₜ[K] y + superSwap g (x ⊗ₜ[K] y)) -
    (F.δ - 4) • (x ⊗ₜ[K] y + superSwap g (x ⊗ₜ[K] y))) = _
  simp only [LinearMap.map_sub, LinearMap.map_add, LinearMap.map_smul, hr, hsw, tensorMap_tmul,
    F.tensorMap_casimirTensor j hS hB hM w, hB']
  simp only [LinearMap.map_add] at hc
  linear_combination (norm := module) hc

include hpart hbr hS hB in
/-- **The Vogel parameters of the orthosymplectic Lie superalgebra.** A Lie superalgebra of
matrices, those that preserve a form in the graded sense, with the supercommutator as bracket,
when it is simple and metrized by its supertrace form, has the Vogel parameters `-1`, `2` and
`(δ - 4) / 2`, where `δ` is the superdimension of the vector space. -/
theorem hasVogelParameters_of_isSkew [IsAlgClosed K] [CharZero K] (hj : Function.Injective j)
    (hs : g.IsSimple) (hM : g.IsMetrized B) :
    g.HasVogelParameters B (-1) 2 ((F.δ - 4) / 2) := by
  have hfin : FiniteDimensional K L := FiniteDimensional.of_injective j hj
  obtain ⟨n, ⟨w⟩⟩ := nonempty_homogeneousBasis g
  have ht : rung g B w (casimirTensor B w.basis) =
      -((2 * ((F.δ - 2) / 2)) • casimirTensor B w.basis) := by
    apply F.tensorMap_injective j hj
    have hr := LinearMap.congr_fun (F.tensorMap_comp_rung j hbr hS hB hM w)
      (casimirTensor B w.basis)
    simp only [LinearMap.comp_apply] at hr
    rw [hr, map_neg, LinearMap.map_smul, F.tensorMap_casimirTensor j hS hB hM w,
      LinearMap.map_smul, ladder_asym_cas]
    module
  refine HasVogelParameters.of_hasRungCubic hM ?_ w ?_
  · intro x y
    rw [hM.supertrace_bracket_comp_bracket_of_rung_casimirTensor hs w ht x y]
    ring
  · have hc := F.hasRungCubic_of_isSkew j hpart hbr hS hB hM w hj
    have e1 : -((-1 : K) + 2 + (F.δ - 4) / 2) = -((F.δ - 2) / 2) := by ring
    have e2 : (-1 : K) * 2 + 2 * ((F.δ - 4) / 2) + (F.δ - 4) / 2 * (-1) = (F.δ - 8) / 2 := by
      ring
    have e3 : -((-1 : K) * 2 * ((F.δ - 4) / 2)) = F.δ - 4 := by ring
    have e4 : (-1 : K) * 2 * ((F.δ - 4) / 2) = -(F.δ - 4) := by ring
    rw [e1, e2, e3, e4]
    exact hc

end Model

end FormData

end LieSuper

/-! ### The orthosymplectic Lie superalgebras -/

namespace LieSuperalgebraB

open LieSuper Matrix

variable {K : Type*} [Field K]

/-- **The Vogel parameters of the model of `osp(m|2n)`.** The Lie superalgebra of the matrices
that preserve the standard form of `osp(m|2n)`, when it is simple and metrized by its supertrace
form, has the Vogel parameters `-1`, `2` and `(m - 2 n - 4) / 2`. -/
theorem hasVogelParameters_ospSubmodule [IsAlgClosed K] [CharZero K] (m n : ℕ)
    (hs : (ofSubmodule (parityPart (R := K) (blockParity (Fin m) (Fin n ⊕ Fin n)))
      (ospSubmodule K m n) (ospSubmodule_closed K m n) (ospSubmodule_graded K m n)).IsSimple)
    (hM : (ofSubmodule (parityPart (R := K) (blockParity (Fin m) (Fin n ⊕ Fin n)))
      (ospSubmodule K m n) (ospSubmodule_closed K m n) (ospSubmodule_graded K m n)).IsMetrized
        (supertraceFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule K m n))) :
    (ofSubmodule (parityPart (R := K) (blockParity (Fin m) (Fin n ⊕ Fin n)))
      (ospSubmodule K m n) (ospSubmodule_closed K m n)
        (ospSubmodule_graded K m n)).HasVogelParameters
          (supertraceFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule K m n))
          (-1) 2 (((m : K) - 2 * n - 4) / 2) := by
  have h := (ospFormData K m n).hasVogelParameters_of_isSkew (ospSubmodule K m n).subtype
    (fun _ _ hX => hX) (fun _ _ => rfl)
    (fun X => by
      rw [Submodule.range_subtype]
      exact mem_ospSubmodule_iff_ospFormData X)
    (fun _ _ => rfl) (Submodule.injective_subtype _) hs hM
  rwa [ospFormData_δ] at h

variable {L : Type*} [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- **The Vogel parameters of `osp(m|2n)`.** A simple Lie superalgebra that is `osp(m|2n)`,
metrized by a form `B`, has the Vogel parameters `-2 s`, `4 s` and `(m - 2 n - 4) s` for some
scalar `s`. -/
theorem IsOsp.exists_hasVogelParameters [IsAlgClosed K] [CharZero K] [FiniteDimensional K L]
    {m n : ℕ} (hg : g.IsOsp m (2 * n)) (hs : g.IsSimple) (h : g.IsMetrized B) :
    ∃ s : K, g.HasVogelParameters B (-2 * s) (4 * s) (((m : K) - 2 * n - 4) * s) :=
  IsOsp.exists_hasVogelParameters_of_model (supertraceFormOn_ospSubmodule_separating m n)
    (hasVogelParameters_ospSubmodule m n) hg hs h

end LieSuperalgebraB
