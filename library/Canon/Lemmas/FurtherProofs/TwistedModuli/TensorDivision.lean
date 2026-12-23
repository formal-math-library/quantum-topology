/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.TensorFamily
import Canon.Lemmas.FurtherProofs.TwistedModuli.TensorRepresentations
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MaximumPrinciple

/-!
# Flat bundles with a tensor factor

If the tensor product of a vector bundle with the flat bundle of a unitary representation is a flat
bundle, then the vector bundle is one.  For the endomorphisms of the second factor are constant, by
the maximum principle.

## Main results

* `UnitaryBundles.Cover.exists_forall_eq`: sections of flat unitary bundles are constant.
* `TwistedModuli.exists_isTwistedFlat`: **the tensor factor of a flat bundle is flat**.
-/

noncomputable section

open Matrix UpperHalfPlane FlatConnection UnitaryBundles
open ClassicalLanglands.Picard (TwoChartCurve)
open LowDimensionalTopology.TwistedHodge (RelatorGroup IsProperCocompact)
open scoped MatrixGroups Kronecker

namespace UnitaryBundles

variable {g : ℕ} {j : RelatorGroup g →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Holomorphic sections of flat unitary bundles** are constant. -/
theorem Cover.exists_forall_eq (hj : IsProperCocompact j)
    {f₀ : {z // z ∉ U.D₀} → Matrix κ κ ℂ} {f₁ : {z // z ∉ U.D₁} → Matrix κ κ ℂ}
    (hf₀ : ∀ a b, (fun z => f₀ z a b) ∈ TwistedModuli.polarFunctions U.D₀)
    (hf₁ : ∀ a b, (fun z => f₁ z a b) ∈ TwistedModuli.polarFunctions U.D₁)
    (h₀ : ∀ x (z z' : {z // z ∉ U.D₀}), j (.of x) • z.1 = z' → ∃ X ∈ unitaryGroup κ ℂ,
      ∃ Y ∈ unitaryGroup κ ℂ, f₀ z' = X * f₀ z * Y)
    (h₁ : ∀ x (z z' : {z // z ∉ U.D₁}), j (.of x) • z.1 = z' → ∃ X ∈ unitaryGroup κ ℂ,
      ∃ Y ∈ unitaryGroup κ ℂ, f₁ z' = X * f₁ z * Y)
    (h : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, f₁ ⟨z, fun h => z.2 (.inr h)⟩ =
      f₀ ⟨z, fun h => z.2 (.inl h)⟩) : ∃ c, (∀ z, f₀ z = c) ∧ ∀ z, f₁ z = c := by
  classical
  have h3 (z) (hz : z ∈ U.D₀) : z ∉ U.D₁ := U.disjoint.notMem_of_mem_left hz
  let f (z : ℍ) : Matrix κ κ ℂ := if hz : z ∈ U.D₀ then f₁ ⟨z, h3 z hz⟩ else f₀ ⟨z, hz⟩
  have e₀ (z : {z // z ∉ U.D₀}) : f z = f₀ z := dif_neg z.2
  have e₁ (z : {z // z ∉ U.D₁}) : f z = f₁ z := by
    by_cases hz : z.1 ∈ U.D₀
    · exact dif_pos hz
    · exact (dif_neg hz).trans (h ⟨z, fun h => h.elim hz z.2⟩).symm
  have key := eq_of_forall_mem_unitaryGroup hj (f := f) (fun a b z hz => ?_)
    (PresentedGroup.closure_range_of _) (by
      rintro _ ⟨x, rfl⟩ z
      by_cases hz : z ∈ U.D₀
      · have hz' := h3 z hz
        have := h₁ x ⟨z, hz'⟩ ⟨_, fun h => hz' ((U.isChart₁.smul_mem_iff _ z).1 h)⟩ rfl
        rwa [← e₁, ← e₁] at this
      · have := h₀ x ⟨z, hz⟩ ⟨_, fun h => hz ((U.isChart₀.smul_mem_iff _ z).1 h)⟩ rfl
        rwa [← e₀, ← e₀] at this)
  · exact ⟨f I, fun z => (e₀ z).symm.trans (key _ _), fun z => (e₁ z).symm.trans (key _ _)⟩
  · lift z to ℍ using hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hz : z ∈ U.D₀
    · obtain ⟨n, hn⟩ := hf₁ a b
      simp only [← e₁] at hn
      exact U.isChart₁.differentiableAt hj hn (h3 z hz)
    · obtain ⟨n, hn⟩ := hf₀ a b
      simp only [← e₀] at hn
      exact U.isChart₀.differentiableAt hj hn hz

end UnitaryBundles

namespace TwistedModuli

variable {g n r L : ℕ} {j : RelatorGroup g →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C}
  {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {ζ' : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)}
  {w : Subgroup.center (specialUnitaryGroup (Fin L) ℂ)} {e : Fin n × Fin r ≃ Fin L}

/-- The entries of the constant matrix. -/
theorem IsFlatHom.factorRatio_mem {D : Set ℍ} {ω τ : centralHolonomyVariety g _ w}
    {F : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ} (hF : IsFlatHom j ω τ F)
    (hd : ∀ z, (F z).det = 1) (a b) :
    (fun z => factorRatio ((F z).submatrix e e) a b) ∈ polarFunctions D := by
  obtain ⟨Φ, rfl⟩ := hF.exists_matrix
  have h1 : IsUnit (Φ.submatrix e e).det := by
    rw [det_submatrix_equiv_self]
    exact (Subtype.ext (funext fun z => (det_valueAt z Φ).symm.trans (hd z)) : Φ.det = 1) ▸
      isUnit_one
  refine (congrArg (· ∈ polarFunctions D) (funext fun z => ?_)).mp
    (factorRatio (Φ.submatrix e e) a b).2
  exact (congrFun (congrFun (factorRatio_map h1 ((Pi.evalRingHom (fun _ => ℂ) z).comp
    (polarFunctions D).val.toRingHom)) a) b).symm

theorem submatrix_mul_kronecker {hz : kroneckerHom e (ζ, ζ') = w}
    {σ : centralHolonomyVariety g _ ζ'} {ρ₀ : centralHolonomyVariety g _ ζ}
    {τ : centralHolonomyVariety g _ w} {D : Set ℍ} {F : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ}
    (hF : IsFlatHom j (combine hz σ ρ₀) τ F) {x} {z z' : {z // z ∉ D}}
    (h : j (.of x) • z.1 = z') :
    (F z').submatrix e e * (ρ₀.1 (some x)).1 ⊗ₖ (σ.1 (some x)).1 =
      (τ.1 (some x)).1.submatrix e e * (F z).submatrix e e := by
  have h1 := congrArg (fun M => M.submatrix e e) (hF.apply_smul x z z' h)
  rw [← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e] at h1
  rw [← h1]
  congr 1
  exact ((reindex e e).symm_apply_apply _).symm

theorem factorRatio_smul {hz : kroneckerHom e (ζ, ζ') = w}
    {σ : centralHolonomyVariety g _ ζ'} {ρ₀ : centralHolonomyVariety g _ ζ}
    {τ : centralHolonomyVariety g _ w} {D : Set ℍ} {F : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ}
    (hF : IsFlatHom j (combine hz σ ρ₀) τ F) (hd : ∀ z, (F z).det = 1) {x} {z z' : {z // z ∉ D}}
    (h : j (.of x) • z.1 = z') : ∃ X ∈ unitaryGroup _ ℂ, ∃ Y ∈ unitaryGroup _ ℂ,
      factorRatio ((F z').submatrix e e) = X * factorRatio ((F z).submatrix e e) * Y := by
  have hu (z) : IsUnit ((F z).submatrix e e).det := by
    rw [det_submatrix_equiv_self, hd]
    exact isUnit_one
  have h1 := factorRatio_mul (hu z) (hu z') (submatrix_mul_kronecker hF h)
  have h2 := kronecker_mem_unitary (submatrix_mem_unitaryGroup (τ.1 (some x)).2.1 e)
    (σ.1 (some x)).2.1
  have h3 := submatrix_mem_unitaryGroup h2 (exchange (Fin n) (Fin r))
  refine ⟨_, h2, _, Unitary.star_mem h3, ?_⟩
  rw [← h1, mul_assoc, mem_unitaryGroup_iff.1 h3, mul_one]

/-- The determinant of a matrix of functions with poles. -/
theorem det_mem_polarFunctions {D : Set ℍ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : {z // z ∉ D} → Matrix κ κ ℂ} (hf : ∀ a b, (fun z => f z a b) ∈ polarFunctions D) :
    (fun z => (f z).det) ∈ polarFunctions D := by
  refine (congrArg (· ∈ polarFunctions D) (funext fun z => ?_)).mp
    (of fun a b => (⟨_, hf a b⟩ : polarFunctions D)).det.2
  exact (det_valueAt z _).symm

/-- Roots of unity differ by unitary matrices with one entry. -/
private theorem exists_unit_eq {a b : ℂ} {r : ℕ} (hr : r ≠ 0) (ha : a ^ r = 1) (hb : b ^ r = 1) :
    ∃ X ∈ unitaryGroup Unit ℂ, ∃ Y ∈ unitaryGroup Unit ℂ,
      (of fun _ _ => a : Matrix Unit Unit ℂ) = X * (of fun _ _ => b) * Y := by
  have hb0 : b ≠ 0 := fun h => by simp [h, hr] at hb
  have h1 : ‖a * b⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_eq_one_of_pow_eq_one ha hr,
      Complex.norm_eq_one_of_pow_eq_one hb hr,
      inv_one, mul_one]
  refine ⟨of fun _ _ => a * b⁻¹, mem_unitaryGroup_iff.2 ?_, 1, one_mem _, ?_⟩
  · ext
    rw [mul_apply, Fintype.sum_unique, star_apply, of_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h1]
    simp
  · ext
    simp [mul_apply, hb0]

/-- The entries of a factor have poles. -/
theorem mem_polarFunctions_of_eq_kronecker [NeZero r] {D : Set ℍ}
    {F : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ} (hF : ∀ a b, ∃ k, HasPoles k fun z => F z a b)
    {k : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ} (hk : k.det = 1)
    {f : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ z, (F z).submatrix e e = k * f z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) (a b) :
    (fun z => f z a b) ∈ polarFunctions D := by
  have h1 := (polarFunctions D).sum_mem fun y (_ : y ∈ Finset.univ) =>
    (polarFunctions D).smul_mem (hF (e y) (e (b, 0))) (k⁻¹ (a, 0) y)
  refine (congrArg (· ∈ polarFunctions D) (funext fun z => ?_)).mp h1
  have h2 : f z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) = k⁻¹ * (F z).submatrix e e := by
    rw [hf, nonsing_inv_mul_cancel_left _ _ (hk ▸ isUnit_one)]
  have h3 := congrFun (congrFun h2 (a, 0)) (b, 0)
  rw [kroneckerMap_apply, one_apply_eq, mul_one, mul_apply] at h3
  rw [h3, Finset.sum_apply]
  rfl

/-- The factor is a homomorphism between the bundles of two representations. -/
theorem IsFlatHom.of_eq_kronecker [NeZero r] {hz : kroneckerHom e (ζ, ζ') = w}
    {σ : centralHolonomyVariety g _ ζ'} {ρ₀ ρ : centralHolonomyVariety g _ ζ}
    {τ : centralHolonomyVariety g _ w} {D : Set ℍ} {F : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ}
    (hF : IsFlatHom j (combine hz σ ρ₀) τ F) {k : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ}
    (hk : k.det = 1) {f : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ z, (F z).submatrix e e = k * f z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))
    {R : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hR : ∀ x, (τ.1 (some x)).1.submatrix e e * k = k * R x ⊗ₖ (σ.1 (some x)).1)
    {c : Matrix (Fin n) (Fin n) ℂ} (hc : c.det = 1) (hρ : ∀ x, (ρ.1 (some x)).1 = c * R x * c⁻¹) :
    IsFlatHom j ρ₀ ρ fun z => c * f z := by
  refine ⟨fun a b => ?_, fun x z z' h => ?_⟩
  · have h1 := (polarFunctions D).sum_mem fun d (_ : d ∈ Finset.univ) =>
      (polarFunctions D).smul_mem
        (mem_polarFunctions_of_eq_kronecker hF.exists_hasPoles hk hf d b) (c a d)
    refine (congrArg (· ∈ polarFunctions D) (funext fun z => ?_)).mp h1
    rw [Finset.sum_apply]
    rfl
  · have h1 : f z' * (ρ₀.1 (some x)).1 = R x * f z := by
      refine eq_of_kronecker_eq (σ.1 (some x)).2.1
        (((isUnit_iff_isUnit_det k).2 (hk ▸ isUnit_one)).mul_left_cancel ?_)
      have h1 := submatrix_mul_kronecker hF h
      rw [hf, hf, ← mul_assoc, hR, mul_assoc, mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
        one_mul, mul_one] at h1
      exact h1
    rw [mul_assoc, h1, hρ, mul_assoc (c * R x), nonsing_inv_mul_cancel_left _ _ (hc ▸ isUnit_one),
      mul_assoc]

theorem exists_eq_mul_kronecker_of_isFlatHom [NeZero r] (hj : IsProperCocompact j)
    {hz : kroneckerHom e (ζ, ζ') = w}
    {σ : centralHolonomyVariety g _ ζ'} {ρ₀ : centralHolonomyVariety g _ ζ}
    {τ : centralHolonomyVariety g _ w} {F₀ : {z // z ∉ U.D₀} → Matrix (Fin L) (Fin L) ℂ}
    {F₁ : {z // z ∉ U.D₁} → Matrix (Fin L) (Fin L) ℂ}
    (hF₀ : IsFlatHom j (combine hz σ ρ₀) τ F₀) (hF₁ : IsFlatHom j (combine hz σ ρ₀) τ F₁)
    (hd₀ : ∀ z, (F₀ z).det = 1) (hd₁ : ∀ z, (F₁ z).det = 1)
    {X : {z // z ∉ U.D₀ ∪ U.D₁} → Matrix (Fin n) (Fin n) ℂ} (hX : ∀ z, (X z).det = 1)
    (h : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, (F₁ ⟨z, fun h => z.2 (.inr h)⟩).submatrix e e =
      (F₀ ⟨z, fun h => z.2 (.inl h)⟩).submatrix e e * X z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) :
    ∃ (k : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ)
      (h₀ : {z // z ∉ U.D₀} → Matrix (Fin n) (Fin n) ℂ)
      (h₁ : {z // z ∉ U.D₁} → Matrix (Fin n) (Fin n) ℂ), k.det = 1 ∧
        (∀ z, (F₀ z).submatrix e e = k * h₀ z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
        (∀ z, (F₁ z).submatrix e e = k * h₁ z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
        (∀ z, (h₀ z).det = 1) ∧ (∀ z, (h₁ z).det = 1) ∧
        ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, h₁ ⟨z, fun h => z.2 (.inr h)⟩ =
          h₀ ⟨z, fun h => z.2 (.inl h)⟩ * X z := by
  have hu₀ (z) : IsUnit ((F₀ z).submatrix e e).det := by
    rw [det_submatrix_equiv_self, hd₀]
    exact isUnit_one
  have hu₁ (z) : IsUnit ((F₁ z).submatrix e e).det := by
    rw [det_submatrix_equiv_self, hd₁]
    exact isUnit_one
  obtain ⟨c, hc₀, hc₁⟩ := U.exists_forall_eq hj (hF₀.factorRatio_mem hd₀) (hF₁.factorRatio_mem hd₁)
    (fun x z z' => factorRatio_smul hF₀ hd₀) (fun x z z' => factorRatio_smul hF₁ hd₁) fun z => by
      have h1 := factorRatio_mul (X := 1) (hu₁ ⟨z, fun h => z.2 (.inr h)⟩)
        (hu₀ ⟨z, fun h => z.2 (.inl h)⟩) ((h z).symm.trans (one_mul _).symm)
      rwa [one_kronecker_one, submatrix_one_equiv, mul_one, one_mul, eq_comm] at h1
  -- a point that does not lie over the first chart
  obtain ⟨z₀⟩ : Nonempty {z // z ∉ U.D₀} := by
    obtain ⟨S, -, ⟨z, hz⟩, hS⟩ := U.isChart₁.exists_finite
    exact ⟨z, U.disjoint.notMem_of_mem_right ((hS z).2 ⟨1, by simpa using hz⟩)⟩
  obtain ⟨k, h₀, h₁, hk, e₀, e₁, h2⟩ : ∃ (k : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ)
      (h₀ : {z // z ∉ U.D₀} → Matrix (Fin n) (Fin n) ℂ)
      (h₁ : {z // z ∉ U.D₁} → Matrix (Fin n) (Fin n) ℂ), k.det = 1 ∧
        (∀ z, (F₀ z).submatrix e e = k * h₀ z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
        (∀ z, (F₁ z).submatrix e e = k * h₁ z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) ∧ h₀ z₀ = 1 := by
    refine ⟨_, _, _, (det_submatrix_equiv_self _ _).trans (hd₀ z₀),
      fun z => exists_eq_mul_kronecker (hu₀ z) (hu₀ z₀) ((hc₀ z).trans (hc₀ _).symm) 0,
      fun z => exists_eq_mul_kronecker (hu₁ z) (hu₀ z₀) ((hc₁ z).trans (hc₀ _).symm) 0, ?_⟩
    rw [nonsing_inv_mul _ (hu₀ _)]
    exact submatrix_one _ fun _ _ h => congrArg Prod.fst h
  have hX' (z : {z // z ∉ U.D₀ ∪ U.D₁}) : h₁ ⟨z, fun h => z.2 (.inr h)⟩ =
      h₀ ⟨z, fun h => z.2 (.inl h)⟩ * X z := by
    refine eq_of_kronecker_eq (one_mem (unitaryGroup (Fin r) ℂ))
      (((isUnit_iff_isUnit_det k).2 (hk ▸ isUnit_one)).mul_left_cancel ?_)
    rw [← e₁, h, e₀, mul_assoc, ← mul_kronecker_mul, one_mul]
  have hdet {A : Matrix (Fin L) (Fin L) ℂ} {B : Matrix (Fin n) (Fin n) ℂ} (hA : A.det = 1)
      (h : A.submatrix e e = k * B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) : B.det ^ r = 1 := by
    have h1 := congrArg det h
    rw [det_submatrix_equiv_self, hA, det_mul, hk, one_mul, det_kronecker, det_one, one_pow,
      mul_one, Fintype.card_fin] at h1
    exact h1.symm
  obtain ⟨d, hd₀', hd₁'⟩ := U.exists_forall_eq hj (κ := Unit)
    (f₀ := fun z => of fun _ _ => (h₀ z).det) (f₁ := fun z => of fun _ _ => (h₁ z).det)
    (fun _ _ => det_mem_polarFunctions
      (mem_polarFunctions_of_eq_kronecker hF₀.exists_hasPoles hk e₀))
    (fun _ _ => det_mem_polarFunctions
      (mem_polarFunctions_of_eq_kronecker hF₁.exists_hasPoles hk e₁))
    (fun _ z z' _ => exists_unit_eq (NeZero.ne r) (hdet (hd₀ z') (e₀ z')) (hdet (hd₀ z) (e₀ z)))
    (fun _ z z' _ => exists_unit_eq (NeZero.ne r) (hdet (hd₁ z') (e₁ z')) (hdet (hd₁ z) (e₁ z)))
    fun z => by rw [hX', det_mul, hX, mul_one]
  have hd : d () () = 1 := by
    rw [← hd₀' z₀, h2, det_one]
    rfl
  exact ⟨k, h₀, h₁, hk, e₀, e₁, fun z => (congrFun (congrFun (hd₀' z) ()) ()).trans hd,
    fun z => (congrFun (congrFun (hd₁' z) ()) ()).trans hd, hX'⟩

/-- **The tensor factor of a flat bundle is flat.** If the product of the bundle glued by `M` with
the flat bundle of `σ` is the flat bundle of `τ`, then the former is the flat bundle of a
representation. -/
theorem exists_isTwistedFlat [NeZero L] (hj : IsProperCocompact j) {hz : kroneckerHom e (ζ, ζ') = w}
    {σ : centralHolonomyVariety g _ ζ'} {ρ₀ : centralHolonomyVariety g _ ζ}
    {τ : centralHolonomyVariety g _ w} {e₀ : {z // z ∉ U.D₀} → GL (Fin n) ℂ} {G : GL (Fin n) C.A}
    {M : Matrix (Fin n) (Fin n) C.A} (hM : M.det = G.1.det)
    {a₀ : {z // z ∉ U.D₀} → Matrix (Fin L) (Fin L) ℂ}
    {a₁ : {z // z ∉ U.D₁} → Matrix (Fin L) (Fin L) ℂ}
    (h₀ : IsFlatHom j (combine hz σ ρ₀) τ a₀) (d₀ : ∀ z, (a₀ z).det = 1)
    (h₁ : IsFlatHom j (combine hz σ ρ₀) τ a₁) (d₁ : ∀ z, (a₁ z).det = 1)
    (ha : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, a₁ ⟨z, fun h => z.2 (.inr h)⟩ =
      a₀ ⟨z, fun h => z.2 (.inl h)⟩ * tensorHom e ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
        (M * G⁻¹.1).map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1)) :
    ∃ ρ, IsTwistedFlat U ρ₀ e₀ G ρ M ∧
      (Quotient.mk'' τ : MulAction.orbitRel.Quotient (ConjAct (specialUnitaryGroup (Fin L) ℂ))
        (centralHolonomyVariety g _ w)) = Quotient.mk'' (combine hz σ ρ) := by
  have : NeZero r := ⟨by rintro rfl; exact (e.symm 0).2.elim0⟩
  let X (z : {z // z ∉ U.D₀ ∪ U.D₁}) := (e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
    (M * G⁻¹.1).map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1
  have hX (z) : (X z).det = 1 := by
    have h1 : (M * G⁻¹.1).det = 1 := by
      rw [det_mul, hM, ← det_mul, Units.mul_inv, det_one]
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul]
    exact ((U.v z).map_det _).symm.trans (h1 ▸ map_one _)
  obtain ⟨k, f₀, f₁, hk, hf₀, hf₁, hd₀, hd₁, hf⟩ :=
    exists_eq_mul_kronecker_of_isFlatHom hj h₀ h₁ d₀ d₁ hX fun z => by
      rw [ha, ← submatrix_mul_equiv _ _ _ e]
      congr 1
      exact (reindex e e).symm_apply_apply (X z ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))
  -- the matrices of the representation
  obtain ⟨z₀⟩ : Nonempty {z // z ∉ U.D₀} := by
    obtain ⟨S, -, ⟨z, hz⟩, hS⟩ := U.isChart₁.exists_finite
    exact ⟨z, U.disjoint.notMem_of_mem_right ((hS z).2 ⟨1, by simpa using hz⟩)⟩
  let y (x) : {z // z ∉ U.D₀} :=
    ⟨j (.of x) • z₀.1, fun h => z₀.2 ((U.isChart₀.smul_mem_iff _ z₀.1).1 h)⟩
  have hu : IsUnit (f₀ z₀).det := hd₀ z₀ ▸ isUnit_one
  have hR (x) : (τ.1 (some x)).1.submatrix e e * k =
      k * (f₀ (y x) * (ρ₀.1 (some x)).1 * (f₀ z₀)⁻¹) ⊗ₖ (σ.1 (some x)).1 := by
    have h1 := congrArg (· * (f₀ z₀)⁻¹ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))
      (submatrix_mul_kronecker h₀ (z := z₀) (z' := y x) rfl)
    simp only [hf₀, mul_assoc, ← mul_kronecker_mul, one_mul, mul_one, mul_nonsing_inv _ hu,
      one_kronecker_one] at h1
    rw [← h1, mul_assoc]
  obtain ⟨c, ρ, hc, hρ, hτ⟩ := exists_mk_combine_eq hz hk (fun x => by
    rw [det_mul, det_mul, det_nonsing_inv, hd₀, hd₀, (mem_specialUnitaryGroup_iff.1 (ρ₀.1 _).2).2,
      Ring.inverse_one, one_mul, one_mul]) hR
  refine ⟨ρ, ⟨fun z => c * f₀ z, fun z => c * f₁ z, h₀.of_eq_kronecker hk hf₀ hR hc hρ,
    h₁.of_eq_kronecker hk hf₁ hR hc hρ, fun z => ?_, fun z => ?_, fun z => ?_⟩, hτ⟩
  · rw [det_mul, hc, hd₀, one_mul]
  · rw [det_mul, hc, hd₁, one_mul]
  · exact (congrArg (c * ·) (hf z)).trans (mul_assoc _ _ _).symm

end TwistedModuli
