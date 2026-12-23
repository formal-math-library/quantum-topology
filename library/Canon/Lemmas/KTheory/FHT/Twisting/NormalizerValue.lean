/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Twisting.BlockFamily

/-!
# Values at normalisers of the torus

An element of the reflection group of the roots that are integral at a point `a` is induced by an
element of the component of the centraliser of `a`.  At every point of the closed face of `a` the
conjugate of the lift of a torus point by this element is the lift of the moved torus point times
the phase of the value of `F a` on the difference of the two points.

For one element the phase is a continuous function, and the determinant fixes its power with the
dimension of the representation, so it fixes the phase; the values of the form at the coroots
are the same at all points of the closed face.

## Main results

* `LieStrata.StarRep.value_eq_smul_lift`: the phase at one normalising element.
* `LieStrata.IsCompactFrame.exists_normalizer_value_eq`: normalisers with the common phase.
-/

open Module LieAlgebra
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace LieStrata

/-- Unitary matrices that differ by a scalar have the same conjugation. -/
theorem conj_eq_conj_of_eq_smul {δ : Type*} [Fintype δ] [DecidableEq δ] {A B : Matrix δ δ ℂ}
    {c : ℂ} (hA : A ∈ Matrix.unitaryGroup δ ℂ) (hB : B ∈ Matrix.unitaryGroup δ ℂ)
    (h : A = c • B) (M : Matrix δ δ ℂ) : A * M * star A = B * M * star B := by
  have key : ∀ N, A * N * star A = (c * star c) • (B * N * star B) := fun N => by
    rw [h, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h1 := key 1
  rw [mul_one, mul_one, Matrix.mem_unitaryGroup_iff.1 hA, Matrix.mem_unitaryGroup_iff.1 hB] at h1
  rw [key M, ← smul_one_mul (c * star c), ← h1, one_mul]

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {F : LinearMap.BilinForm ℝ (ι → ℝ)}

namespace StarRep

variable {w : ι → ℝ} (R : StarRep b φ τ F w)

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The identity does not move the lifts. -/
theorem value_one (x : ι → ℝ) : R.value 1 x = R.lift x := by
  obtain ⟨z, hz⟩ := R.rep_torus 0
  rw [IsCompactFrame.torusPoint_zero, R.lift_int 0 IsIntegral.zero] at hz
  rw [value, conj_eq_conj_of_eq_smul (R.rep_mem 1 (one_mem _)) (one_mem _) hz, star_one, mul_one,
    one_mul]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The conjugation by a product is the composite of the conjugations. -/
theorem value_mul {g h : Matrix n n ℂ} (hg : g ∈ centralizerComponent φ τ (torusPoint b φ w))
    (hh : h ∈ centralizerComponent φ τ (torusPoint b φ w)) (x : ι → ℝ) :
    R.value (g * h) x = R.rep g * R.value h x * star (R.rep g) := by
  obtain ⟨z, hz⟩ := R.rep_mul g hg h hh
  rw [value, conj_eq_conj_of_eq_smul (R.rep_mem _ (mul_mem hg hh))
    (mul_mem (R.rep_mem g hg) (R.rep_mem h hh)) hz, star_mul]
  simp only [value, mul_assoc]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The determinant of a conjugate of a lift is that of the lift. -/
theorem det_value {g : Matrix n n ℂ} (hg : g ∈ centralizerComponent φ τ (torusPoint b φ w))
    (x : ι → ℝ) : (R.value g x).det = (R.lift x).det := by
  rw [value, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Matrix.mem_unitaryGroup_iff.1 (R.rep_mem g hg), Matrix.det_one, one_mul]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **The phase at a normalising element.**  If the degree of the differences `x - A x` is the
multiple by the dimension of a linear form `f`, then the phase is that of `f`. -/
theorem value_eq_smul_lift (hF : IsCompactFrame G φ b τ) {q : Matrix n n ℂ}
    (hq : q ∈ centralizerComponent φ τ (torusPoint b φ w)) {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hqA : ∀ x, q * torusDir b φ x * q.adjugate = torusDir b φ (A x)) {f : Dual ℝ (ι → ℝ)}
    (hdeg : ∀ x, R.degree (x - A x) = R.dim * f (x - A x)) (x : ι → ℝ) :
    R.value q x = Complex.exp (2 * Real.pi * Complex.I * f (x - A x)) • R.lift (A x) := by
  classical
  set i₀ : Fin R.dim := ⟨0, R.dim_pos⟩
  have hqG := hF.centralizerComponent_le _ hq
  have hT : ∀ y, torusPoint b φ y ∈ centralizerComponent φ τ (torusPoint b φ w) :=
    hF.torusPoint_mem_centralizerComponent w
  have hscal : ∀ y, ∃ c : ℂ, R.value q y = c • R.lift (A y) := by
    intro y
    obtain ⟨z₁, hz₁⟩ := R.rep_mul q hq _ (hT y)
    obtain ⟨z₂, hz₂⟩ := R.rep_mul _ (hT (A y)) q hq
    obtain ⟨c₁, hc₁⟩ := R.rep_torus y
    obtain ⟨c₂, hc₂⟩ := R.rep_torus (A y)
    have hcomm : q * torusPoint b φ y = torusPoint b φ (A y) * q := by
      rw [← hF.conj_torusPoint hqG hqA y, mul_assoc, hF.adjugate_mul hqG, mul_one]
    rw [hc₁, mul_smul_comm, smul_smul] at hz₁
    rw [hc₂, smul_mul_assoc, smul_smul, ← hcomm] at hz₂
    have hne : z₁ * c₁ ≠ 0 := fun h0 => by
      have h1 := Matrix.mem_unitaryGroup_iff'.1 (R.rep_mem _ (mul_mem hq (hT y)))
      rw [hz₁, h0, zero_smul, mul_zero] at h1
      exact zero_ne_one (congrFun (congrFun h1 i₀) i₀ |>.trans (Matrix.one_apply_eq i₀))
    refine ⟨(z₁ * c₁)⁻¹ * (z₂ * c₂), ?_⟩
    have h2 := congrArg (fun M => (z₁ * c₁)⁻¹ • (M * star (R.rep q))) (hz₁.symm.trans hz₂)
    simp only [smul_mul_assoc, smul_smul, mul_assoc (R.lift (A y)),
      Matrix.mem_unitaryGroup_iff.1 (R.rep_mem q hq), mul_one, inv_mul_cancel₀ hne, one_smul]
      at h2
    exact h2
  let c : (ι → ℝ) → ℂ := fun y => (R.value q y * star (R.lift (A y))) i₀ i₀
  have hAc : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have hc : ∀ y, R.value q y = c y • R.lift (A y) := by
    intro y
    obtain ⟨z, hz⟩ := hscal y
    have hz' : c y = z := by
      simp [c, hz, Matrix.mem_unitaryGroup_iff.1 (R.lift_mem (A y))]
    rw [hz', hz]
  have hcc : Continuous c :=
    (continuous_apply i₀).comp ((continuous_apply i₀).comp
      (((continuous_const.mul R.lift_continuous).mul continuous_const).mul
        (R.lift_continuous.comp hAc).star))
  let e : (ι → ℝ) → ℂ := fun y => Complex.exp (2 * Real.pi * Complex.I * f (y - A y))
  have hec : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (f.continuous_of_finiteDimensional.comp (continuous_id.sub hAc))))
  have hpow : ∀ y, (c y / e y) ^ R.dim = 1 := fun y => by
    have h1 := R.det_value hq y
    rw [hc y, Matrix.det_smul, Fintype.card_fin, R.lift_det, R.lift_det] at h1
    have h2 : c y ^ R.dim = e y ^ R.dim := by
      refine mul_right_cancel₀ (Complex.exp_ne_zero
        (2 * Real.pi * Complex.I * R.degree (A y))) (h1.trans ?_)
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have h3 : R.degree y = R.dim * f (y - A y) + R.degree (A y) := by
        rw [← hdeg y, map_sub, sub_add_cancel]
      rw [h3]
      push_cast
      ring
    rw [div_pow, h2, div_self (pow_ne_zero _ (Complex.exp_ne_zero _))]
  have hfin : (Set.range fun y => c y / e y).Finite := by
    refine (Polynomial.nthRoots R.dim (1 : ℂ)).toFinset.finite_toSet.subset ?_
    rintro _ ⟨y, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots R.dim_pos]
    exact hpow y
  have h0 : c 0 / e 0 = 1 := by
    have hl : R.lift 0 = 1 := R.lift_int 0 IsIntegral.zero
    have hv : R.value q 0 = 1 := by
      rw [value, hl, mul_one, Matrix.mem_unitaryGroup_iff.1 (R.rep_mem q hq)]
    simp [c, e, hv, hl]
  have h1 := apply_eq_of_finite (hcc.div hec fun y => Complex.exp_ne_zero _) hfin x 0
  rw [Pi.div_apply, Pi.div_apply, h0, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h1
  rw [hc x, h1]

end StarRep

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)
include hF

/-- **Normalisers with the common phase.**  An automorphism in the reflection group of the roots
integral at `a` is induced by an element of the component at `a` whose conjugation of the lifts
has the phase of `F a`, at all points of the closed face of `a`. -/
theorem exists_normalizer_value_eq
    (hFr : ∀ α ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b τ α) = q * α x) {a : ι → ℝ}
    {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ hF.alcoveSystem.stabilizerGroup a) :
    ∃ h ∈ centralizerComponent φ τ (torusPoint b φ a),
      (∀ x, h * torusDir b φ x * h.adjugate = torusDir b φ (A x)) ∧
      ∀ {w : ι → ℝ}, w ∈ hF.closedFace a → ∀ (R : StarRep b φ τ F w) (x : ι → ℝ),
        R.value h x =
          Complex.exp (2 * Real.pi * Complex.I * F a (x - A x)) • R.lift (A x) := by
  induction hA using Subgroup.closure_induction with
  | mem A hA =>
    obtain ⟨α, hα, ⟨k, hk⟩, rfl⟩ := hA
    obtain ⟨q, hq, hqA⟩ := hF.exists_mem_centralizerComponent_of_mem_stabilizerGroup (x := a)
      (Subgroup.subset_closure ⟨α, hα, ⟨k, hk⟩, rfl⟩)
    refine ⟨q, hq, hqA, fun {w} hw R x => R.value_eq_smul_lift hF
      (hF.centralizerComponent_le_of_mem_closedFace hw hq) hqA (fun y => ?_) x⟩
    obtain ⟨β, hβ, hne, hβα⟩ := mem_rootForms.1 hα
    have hαw : α w = k := hw.2 α hα k hk
    obtain ⟨l, hl⟩ := hFr α hα
    have hd : R.degree (corootOf b τ α) = R.dim * F a (corootOf b τ α) := by
      rw [← hβα, R.degree_coroot β ⟨hβ, hne, k, by rw [hβα]; exact hαw⟩, hβα, hl w, hl a, hαw,
        hk]
    simp only [Module.reflection_apply, sub_sub_cancel, map_smul, smul_eq_mul]
    rw [show hF.alcoveSystem.coroot α = corootOf b τ α from rfl, hd]
    ring
  | one =>
    refine ⟨1, one_mem _, fun x => by simp, fun {w} _ R x => ?_⟩
    rw [R.value_one, LinearEquiv.coe_one, id_eq, sub_self, map_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul]
  | mul A A' _ _ hA hA' =>
    obtain ⟨q, hq, hqA, hv⟩ := hA
    obtain ⟨q', hq', hqA', hv'⟩ := hA'
    refine ⟨q * q', mul_mem hq hq', fun x => ?_, fun {w} hw R x => ?_⟩
    · rw [LinearEquiv.mul_apply, ← hqA, ← hqA', Matrix.adjugate_mul_distrib]
      simp only [mul_assoc]
    · have hK := hF.centralizerComponent_le_of_mem_closedFace hw
      rw [R.value_mul (hK hq) (hK hq'), hv' hw R, mul_smul_comm, smul_mul_assoc,
        ← StarRep.value, hv hw R, smul_smul, LinearEquiv.mul_apply, ← Complex.exp_add, ← mul_add,
        ← Complex.ofReal_add, ← map_add, sub_add_sub_cancel]
  | inv A _ hA =>
    obtain ⟨q, hq, hqA, hv⟩ := hA
    have hqG := hF.centralizerComponent_le _ hq
    have hq' := hF.adjugate_mem_centralizerComponent hq
    refine ⟨q.adjugate, hq', fun x => ?_, fun {w} hw R x => ?_⟩
    · rw [show q.adjugate.adjugate = q from
        left_inv_eq_right_inv (hF.adjugate_mul (hF.adjugate_mem hqG)) (hF.adjugate_mul hqG),
        show A⁻¹ x = A.symm x from rfl]
      conv_lhs => rw [← A.apply_symm_apply x, ← hqA]
      simp only [mul_assoc, hF.adjugate_mul hqG, mul_one, ← mul_assoc q.adjugate q, one_mul]
    · have hK := hF.centralizerComponent_le_of_mem_closedFace hw
      have h1 := R.value_mul (hK hq') (hK hq) (A.symm x)
      rw [hF.adjugate_mul hqG, R.value_one, hv hw R, LinearEquiv.apply_symm_apply, mul_smul_comm,
        smul_mul_assoc, ← StarRep.value] at h1
      rw [show A⁻¹ x = A.symm x from rfl, h1, smul_smul, ← Complex.exp_add, ← mul_add,
        ← Complex.ofReal_add, ← map_add, sub_add_sub_cancel, sub_self, map_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]

end IsCompactFrame

end LieStrata
