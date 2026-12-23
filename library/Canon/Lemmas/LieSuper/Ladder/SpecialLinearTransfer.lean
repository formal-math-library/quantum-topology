import Canon.Lemmas.LieSuper.Ladder.Basic
import Canon.Lemmas.LieSuper.Ladder.GlCasimir

/-!
# The rung operator of a quotient of the matrices of supertrace zero

Let `S` be the Lie superalgebra of the matrices of supertrace zero on a super vector space with
degrees `p`, and let `φ : S → g` be a surjective linear map onto a Lie superalgebra `g` metrized
by a form `B`, which preserves the degree and the bracket and pulls `s B` back to the supertrace
form `str (x y)`. Let `θ` be an even matrix of supertrace one such that `φ` kills `1 - δ θ`,
where `δ` is the superdimension. This covers `sl(m|n)` for `m ≠ n` (with `θ = 1 / δ`) and
`psl(n|n)` (where `δ = 0` and `φ` kills the scalar matrices).

The images of the matrices `E_ab - str (E_ab) θ` give a family of vectors of `g` which is dual
to itself for `B` up to the scalar `s`, so the rung operator of `g` is `s` times the image of
the rung operator of `S ⊗ S`, and the cubic relation of the latter passes to `g`.

## Main results

* `LieSuperalgebraB.sum_form_smul_toKer`: the family of vectors dual to itself.
* `LieSuperalgebraB.rung_map_map`: the rung operator of `g` on the image of `S ⊗ S`.
* `LieSuperalgebraB.hasRungCubic_of_kerStr`: the cubic relation of the rung operator of `g`,
  with the coefficients of the parameters `-2 s`, `2 s` and `δ s`.
-/

noncomputable section

open LieSuper Matrix TensorProduct LieSuper.GlTensor

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {I : Type*} [Fintype I] [DecidableEq I] {p : I → ZMod 2}
  {φ : kerStr K p →ₗ[K] L} {θ : Matrix I I K} {hθ : Matrix.supertrace p θ = 1} {s : K}

/-- The family of vectors of `g` dual to itself up to a scalar: with `h a b` the image of
`E_ab - str (E_ab) θ`, every `X` is the sum of `s (-1)^|b| B (X, h a b) h b a`. -/
theorem sum_form_smul_toKer (hφ : Function.Surjective φ) (hζ : φ (toKer p θ hθ 1) = 0)
    (hB : ∀ x y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = s * B (φ x) (φ y))
    (X : L) :
    ∑ k : I × I, B X ((s * sign K (p k.2)) • φ (toKer p θ hθ (single k.1 k.2 1))) •
      φ (toKer p θ hθ (single k.2 k.1 1)) = X := by
  obtain ⟨x, rfl⟩ := hφ X
  rw [Fintype.sum_prod_type]
  have h := congrArg φ (sum_supertrace_mul_toKer p θ hθ x)
  simp only [map_sum, map_sub, map_smul, hζ, smul_zero, sub_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_) h
  rw [map_smul, hB, smul_eq_mul]
  congr 1
  ring

/-- The images of the matrices `E_ba - str (E_ba) θ` are homogeneous. -/
theorem toKer_single_mem_part
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (hθ0 : θ ∈ parityPart p 0) (k : I × I) :
    φ (toKer p θ hθ (single k.2 k.1 1)) ∈ g.part (p k.1 + p k.2) := by
  refine hpart _ _ ?_
  rw [coe_toKer, supertrace_single]
  intro i j hij
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply]
  by_cases hk : k.2 = k.1
  · have h0 : p k.1 + p k.2 = 0 := by
      rw [hk]
      rcases zmod_two_cases (p k.1) with h | h <;> rw [h] <;> decide
    rw [h0] at hij
    rw [hθ0 i j hij, if_neg, smul_zero, sub_zero]
    rintro ⟨rfl, rfl⟩
    exact hij (by rw [add_comm]; exact h0)
  · rw [if_neg hk, zero_smul, sub_zero, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hij (add_comm _ _)

/-- The map `φ` sends the supercommutator with a matrix of supertrace zero to the bracket. -/
theorem map_adS
    (hbr : ∀ x y z : kerStr K p, (z : Matrix I I K) =
      superCommutator (parityPart p) (x : Matrix I I K) (y : Matrix I I K) →
      φ z = g.bracket (φ x) (φ y))
    (x y : kerStr K p) : φ (adS p (x : Matrix I I K) y) = g.bracket (φ x) (φ y) :=
  hbr x y (adS p (x : Matrix I I K) y) rfl

omit [DecidableEq I] in
/-- The image of the odd component of a matrix is the odd component of its image. -/
theorem projection_map_eq_map_oddS
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (x : kerStr K p) :
    (g.part 1).projection (g.part 0) g.isCompl.symm (φ x) = φ (oddS p x) := by
  have h0 : φ (x - oddS p x) ∈ g.part 0 := by
    refine hpart 0 _ ?_
    have h := parityComponent_zero_add_one p (x : Matrix I I K)
    have h' : ((x - oddS p x : kerStr K p) : Matrix I I K) = parityComponent p 0 x := by
      rw [Submodule.coe_sub, sub_eq_iff_eq_add]
      exact h.symm
    rw [h']
    exact parityComponent_mem p 0 _
  have h1 : φ (oddS p x) ∈ g.part 1 := hpart 1 _ (parityComponent_mem p 1 _)
  have hx : φ x = φ (oddS p x) + φ (x - oddS p x) := by
    rw [← map_add, add_sub_cancel]
  conv_lhs => rw [hx]
  rw [map_add, Submodule.projection_apply_of_mem_left _ h1,
    (Submodule.projection_apply_eq_zero_iff _).2 h0, add_zero]

omit [DecidableEq I] in
/-- The map `φ` intertwines the parity operators. -/
theorem map_parS
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (x : kerStr K p) : φ (parS p x) = g.parityOperator (φ x) := by
  have hpar : parS p x = x - (2 : K) • oddS p x := by
    refine Subtype.ext ?_
    ext i j
    have h := coe_parS_pow p 1 x i j
    rw [ZMod.val_one, pow_one, one_mul] at h
    rw [h, Submodule.coe_sub, Submodule.coe_smul, Matrix.sub_apply, Matrix.smul_apply]
    change _ = _ - (2 : K) • parityComponent p 1 (x : Matrix I I K) i j
    rw [parityComponent, Matrix.of_apply]
    rcases zmod_two_cases (p i + p j) with hij | hij
    · rw [hij, if_neg (by decide)]
      simp
    · rw [hij, if_pos rfl]
      simp
      ring
  rw [hpar, map_sub, map_smul]
  change _ = ((g.part 0).projection (g.part 1) g.isCompl -
    (g.part 1).projection (g.part 0) g.isCompl.symm) (φ x)
  rw [LinearMap.sub_apply, projection_map_eq_map_oddS hpart,
    Submodule.projection_eq_self_sub_projection g.isCompl.symm (φ x),
    projection_map_eq_map_oddS hpart]
  module

omit [DecidableEq I] in
/-- The map `φ` intertwines the powers of the parity operators with exponent a degree. -/
theorem map_parS_pow
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (i : ZMod 2) (x : kerStr K p) :
    φ ((parS p ^ i.val) x) = (g.parityOperator ^ i.val) (φ x) := by
  rcases zmod_two_cases i with rfl | rfl
  · rw [ZMod.val_zero, pow_zero, pow_zero]
    rfl
  · rw [ZMod.val_one, pow_one, pow_one, map_parS hpart]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rung operator of `g` on the image of `S ⊗ S` is `s` times the image of the rung operator
of `S ⊗ S`. -/
theorem rung_map_map (h : g.IsMetrized B) (w : g.HomogeneousBasis ι)
    (hφ : Function.Surjective φ)
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (hbr : ∀ x y z : kerStr K p, (z : Matrix I I K) =
      superCommutator (parityPart p) (x : Matrix I I K) (y : Matrix I I K) →
      φ z = g.bracket (φ x) (φ y))
    (hθ0 : θ ∈ parityPart p 0) (hζ : φ (toKer p θ hθ 1) = 0)
    (hB : ∀ x y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = s * B (φ x) (φ y))
    (z : kerStr K p ⊗[K] kerStr K p) :
    rung g B w (TensorProduct.map φ φ z) = s • TensorProduct.map φ φ (rungS p z) := by
  have key : ∀ a b : I,
      TensorProduct.map
          (g.bracket ((s * sign K (p b)) • φ (toKer p θ hθ (single a b 1))) ∘ₗ
            g.parityOperator ^ (p a + p b).val)
          (g.bracket (φ (toKer p θ hθ (single b a 1)))) (TensorProduct.map φ φ z) =
        s • TensorProduct.map φ φ (sign K (p b) • TensorProduct.map
          (adS p (toKer p θ hθ (single a b 1) : kerStr K p) ∘ₗ parS p ^ (p a + p b).val)
          (adS p (toKer p θ hθ (single b a 1) : kerStr K p)) z) := by
    intro a b
    have h1 : (g.bracket ((s * sign K (p b)) • φ (toKer p θ hθ (single a b 1))) ∘ₗ
        g.parityOperator ^ (p a + p b).val) ∘ₗ φ =
        φ ∘ₗ ((s * sign K (p b)) • (adS p (toKer p θ hθ (single a b 1) : kerStr K p) ∘ₗ
          parS p ^ (p a + p b).val)) := by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_adS hbr,
        map_parS_pow hpart]
    have h2 : g.bracket (φ (toKer p θ hθ (single b a 1))) ∘ₗ φ =
        φ ∘ₗ adS p (toKer p θ hθ (single b a 1) : kerStr K p) := by
      ext x
      simp only [LinearMap.comp_apply, map_adS hbr]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, h1, h2, TensorProduct.map_comp,
      LinearMap.comp_apply, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul,
      map_smul, smul_smul]
  have hz : TensorProduct.map φ φ (TensorProduct.map
      (adS p (toKer p θ hθ 1 : kerStr K p)) (adS p θ) z) = 0 := by
    have h1 : φ ∘ₗ adS p (toKer p θ hθ 1 : kerStr K p) = 0 := by
      ext x
      simp only [LinearMap.comp_apply, map_adS hbr, hζ, map_zero, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, h1, TensorProduct.map_zero_left,
      LinearMap.zero_apply]
  rw [rung_eq_sum_of_forall h w _ _ _ (toKer_single_mem_part hpart hθ0)
    (sum_form_smul_toKer hφ hζ hB), LinearMap.sum_apply, Fintype.sum_prod_type]
  simp only [key]
  simp only [← Finset.smul_sum, ← map_sum]
  rw [sum_map_adS_toKer, map_sub, hz, sub_zero]

omit [DecidableEq I] in
/-- The symmetric tensor of the images of two matrices is the image of their symmetric tensor. -/
theorem tmul_add_superSwap_map
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (x y : kerStr K p) :
    φ x ⊗ₜ[K] φ y + superSwap g (φ x ⊗ₜ[K] φ y) = TensorProduct.map φ φ (symS p x y) := by
  rw [symS, superSwap, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, TensorProduct.map_tmul, projection_map_eq_map_oddS hpart,
    projection_map_eq_map_oddS hpart, map_sub, map_smul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.comm_tmul, map_add, map_sub, map_smul,
    TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]

/-- The Casimir tensor of `g` is `s` times the image of the Casimir tensor of the matrices of
supertrace zero. -/
theorem casimirTensor_eq_smul_map (h : g.IsMetrized B) (w : Module.Basis ι K L)
    (hφ : Function.Surjective φ) (hζ : φ (toKer p θ hθ 1) = 0)
    (hB : ∀ x y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = s * B (φ x) (φ y)) :
    casimirTensor B w = s • TensorProduct.map φ φ (∑ a, ∑ b, sign K (p b) •
      (toKer p θ hθ (single a b 1) ⊗ₜ[K] toKer p θ hθ (single b a 1))) := by
  rw [casimirTensor_eq_sum_tmul h.nondegenerate w _ _ (sum_form_smul_toKer hφ hζ hB),
    Fintype.sum_prod_type]
  simp only [map_sum, map_smul, TensorProduct.map_tmul, Finset.smul_sum, TensorProduct.smul_tmul',
    smul_smul]

/-- The cubic relation of the rung operator of `g`, with the coefficients of the parameters
`-2 s`, `2 s` and `δ s`. -/
theorem hasRungCubic_of_kerStr (h : g.IsMetrized B) (w : g.HomogeneousBasis ι)
    (hφ : Function.Surjective φ)
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (hbr : ∀ x y z : kerStr K p, (z : Matrix I I K) =
      superCommutator (parityPart p) (x : Matrix I I K) (y : Matrix I I K) →
      φ z = g.bracket (φ x) (φ y))
    (hθ0 : θ ∈ parityPart p 0) (hζ : φ (toKer p θ hθ 1) = 0)
    (hB : ∀ x y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = s * B (φ x) (φ y)) :
    g.HasRungCubic B w
      (-(-2 * s + 2 * s + Matrix.supertrace p (1 : Matrix I I K) * s))
      (-2 * s * (2 * s) + 2 * s * (Matrix.supertrace p (1 : Matrix I I K) * s) +
        Matrix.supertrace p (1 : Matrix I I K) * s * (-2 * s))
      (-(-2 * s * (2 * s) * (Matrix.supertrace p (1 : Matrix I I K) * s)))
      (-2 * s * (2 * s) * (Matrix.supertrace p (1 : Matrix I I K) * s)) := by
  intro X Y
  obtain ⟨x, rfl⟩ := hφ X
  obtain ⟨y, rfl⟩ := hφ Y
  have hr := fun z => rung_map_map h w hφ hpart hbr hθ0 hζ hB z
  have hc := congrArg (TensorProduct.map φ φ) (rungS_cubic p x y (pureS_casimirS p θ hθ))
  rw [map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, map_sub, map_smul,
    TensorProduct.map_tmul, hζ, TensorProduct.zero_tmul, sub_zero, hB] at hc
  rw [tmul_add_superSwap_map hpart, casimirTensor_eq_smul_map h w.basis hφ hζ hB]
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hr, map_smul]
  generalize TensorProduct.map φ φ (rungS p (rungS p (rungS p (symS p x y)))) = A at hc ⊢
  generalize TensorProduct.map φ φ (rungS p (rungS p (symS p x y))) = A₂ at hc ⊢
  generalize TensorProduct.map φ φ (rungS p (symS p x y)) = A₁ at hc ⊢
  generalize TensorProduct.map φ φ (symS p x y) = A₀ at hc ⊢
  generalize TensorProduct.map φ φ (∑ a, ∑ b, sign K (p b) •
      (toKer p θ hθ (single a b 1) ⊗ₜ[K] toKer p θ hθ (single b a 1))) = E at hc ⊢
  linear_combination (norm := module) (s ^ 3) • hc

end LieSuperalgebraB
