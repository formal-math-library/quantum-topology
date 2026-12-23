/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Energy
import Canon.Lemmas.FurtherProofs.AffineModules.RootVectors

/-!
# Conformal weights

The conformal weight of a highest weight vector of integral weight is a real number, which is
positive unless the weight is `0`: the norm of a weight and its pairing with the sum of the positive
roots are traces of operators with real eigenvalues, and those on the raising part are not negative.

## Main result

* `LieAlgebra.AffineDatum.IsHighest.exists_energy_nonneg`: the conformal weight.
-/

noncomputable section

open LinearMap.BilinForm LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Basis

variable {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra ℂ g] {H : LieSubalgebra ℂ g}
  (c : Basis ι H)

/-- If the simple roots are not negative at an element, the raising part is spanned by eigenvectors
whose eigenvalues are not negative. -/
theorem upper_le_span_eigenvectors {ω : g} {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (he : ∀ i, ⁅ω, c.e i⁆ = (m i : ℂ) • c.e i) :
    c.upper ≤ Submodule.span ℂ {x | x ∈ c.upper ∧ ∃ μ : ℝ, 0 ≤ μ ∧ ⁅ω, x⁆ = (μ : ℂ) • x} := by
  set S := {x | x ∈ c.upper ∧ ∃ μ : ℝ, 0 ≤ μ ∧ ⁅ω, x⁆ = (μ : ℂ) • x}
  have hS : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
    rintro x ⟨hx, μ, hμ, h⟩ y ⟨hy, ν, hν, h'⟩
    refine ⟨LieSubalgebra.lie_mem _ hx hy, μ + ν, add_nonneg hμ hν, ?_⟩
    rw [leibniz_lie, h, h', smul_lie, lie_smul, Complex.ofReal_add, add_smul]
  let P : LieSubalgebra ℂ g :=
    { Submodule.span ℂ S with
      lie_mem' := fun {x y} hx hy => by
        change ⁅x, y⁆ ∈ Submodule.span ℂ S
        replace hx : x ∈ Submodule.span ℂ S := hx
        replace hy : y ∈ Submodule.span ℂ S := hy
        induction hx, hy using Submodule.span_induction₂ with
        | mem_mem x y hx hy => exact Submodule.subset_span (hS x hx y hy)
        | zero_left y _ => simp
        | zero_right x _ => simp
        | add_left x y z _ _ _ h h' => rw [add_lie]; exact add_mem h h'
        | add_right x y z _ _ _ h h' => rw [lie_add]; exact add_mem h h'
        | smul_left a x y _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ _ h
        | smul_right a x y _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ _ h }
  refine (LieSubalgebra.lieSpan_le (K := P)).2 ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨subset_lieSpan ⟨i, rfl⟩, m i, hm i, he i⟩

/-- Such an element has a basis of eigenvectors with real eigenvalues, which are not negative on the
raising part. -/
theorem exists_eigenbasis {ω : g} (hω : ω ∈ H) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (he : ∀ i, ⁅ω, c.e i⁆ = (m i : ℂ) • c.e i) (hf : ∀ i, ⁅ω, c.f i⁆ = -(m i : ℂ) • c.f i) :
    ∃ (S : Set g) (b : Module.Basis S ℂ g) (μ : S → ℝ), (∀ a, ⁅ω, b a⁆ = (μ a : ℂ) • b a) ∧
      ∀ a, b a ∈ c.upper ∧ 0 ≤ μ a ∨ b a ∈ H.toSubmodule ⊔ c.lower := by
  let S : Set g := {x | ∃ μ : ℝ, ⁅ω, x⁆ = (μ : ℂ) • x ∧
    (x ∈ c.upper ∧ 0 ≤ μ ∨ x ∈ H.toSubmodule ⊔ c.lower)}
  have hS : ⊤ ≤ Submodule.span ℂ S := fun x _ => by
    obtain ⟨h, hh, y, hy, z, hz, rfl⟩ := c.exists_add_add x
    refine add_mem (add_mem (Submodule.subset_span ⟨0, ?_, .inr (Submodule.mem_sup_left hh)⟩)
      (Submodule.span_mono ?_ (c.symm.upper_le_span_eigenvectors (ω := -ω) hm (fun i => ?_) hy)))
      (Submodule.span_mono ?_ (c.upper_le_span_eigenvectors hm he hz))
    · have := c.isLieAbelian_cartan
      rw [Complex.ofReal_zero, zero_smul]
      exact congrArg Subtype.val (trivial_lie_zero H H ⟨ω, hω⟩ ⟨h, hh⟩)
    · rintro x ⟨hx, μ, -, h⟩
      exact ⟨-μ, by rw [Complex.ofReal_neg, neg_smul, ← h, neg_lie, neg_neg],
        .inr (Submodule.mem_sup_right hx)⟩
    · rw [c.symm_e, neg_lie, hf, neg_smul, neg_neg]
    · rintro x ⟨hx, μ, hμ, h⟩
      exact ⟨μ, h, .inl ⟨hx, hμ⟩⟩
  choose μ hμ using fun a => Module.Basis.ofSpan_subset hS ⟨a, rfl⟩
  exact ⟨_, Module.Basis.ofSpan hS, μ, fun a => (hμ a).1, fun a => (hμ a).2⟩

end LieAlgebra.Basis

namespace LieAlgebra.AffineDatum

variable {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra ℂ g] [LieAlgebra.IsSimple ℂ g]
  [FiniteDimensional ℂ g] (D : AffineDatum ι g)

/-- The pairings of an element at which the simple roots are not negative with itself and with the
sum of the positive roots. -/
theorem form_add_nonneg {ω τ : g} (hω : ω ∈ D.cartan) (hτ : ∀ i, D.form τ (D.gen.h i) = 2)
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (he : ∀ i, ⁅ω, D.gen.e i⁆ = (m i : ℂ) • D.gen.e i)
    (hf : ∀ i, ⁅ω, D.gen.f i⁆ = -(m i : ℂ) • D.gen.f i) :
    ∃ q : ℝ, 0 ≤ q ∧ (m ≠ 0 → 0 < q) ∧ D.form ω (ω + τ) = q := by
  classical
  obtain ⟨S, b, μ, hb, hμ⟩ := D.gen.exists_eigenbasis hω hm he hf
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite S
  set p := D.gen.upperPart D.form_inv D.form_symm D.form_nondegenerate with hp
  have htr : ∀ (T : Module.End ℂ g) (t : S → ℝ), (∀ a, T (b a) = (t a : ℂ) • b a) →
      LinearMap.trace ℂ g T = ∑ a, (t a : ℂ) := fun T t h => by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, map_smul, Finsupp.smul_apply, b.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hν : ∀ a, ∃ ν : ℝ, 0 ≤ ν ∧ ⁅ω, p (b a)⁆ = (ν : ℂ) • b a := fun a => by
    rcases hμ a with ⟨h, h0⟩ | h
    · refine ⟨μ a, h0, ?_⟩
      rw [show p (b a) = b a from Submodule.projection_apply_of_mem_left _ h, hb]
    · refine ⟨0, le_rfl, ?_⟩
      rw [show p (b a) = 0 from Submodule.projection_apply_of_mem_right _ h]
      simp
  choose ν hν0 hν using hν
  have hh : (0 : ℝ) < 2 * D.coxeter := by
    rw [coxeter]
    positivity
  have h1 : D.form ω ω = (((2 * D.coxeter : ℝ)⁻¹ * ∑ a, μ a ^ 2 : ℝ) : ℂ) := by
    have h := (D.killingForm_apply ω ω).symm.trans (htr _ (fun a => μ a ^ 2) fun a => by
      change ⁅ω, ⁅ω, b a⁆⁆ = _
      rw [hb, lie_smul, hb, smul_smul, ← Complex.ofReal_mul, ← pow_two])
    have h0 : (2 * D.coxeter : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast at h ⊢
    rw [← h, inv_mul_cancel_left₀ h0]
  have h2 : D.form ω τ = ((∑ a, ν a : ℝ) : ℂ) := by
    let F : g →ₗ[ℂ] ℂ := LinearMap.trace ℂ g ∘ₗ LinearMap.lcomp ℂ g p ∘ₗ
      (LieAlgebra.ad ℂ g : g →ₗ[ℂ] Module.End ℂ g)
    rw [D.form_symm.eq, ← D.gen.eq_of_mem_cartan (F := F) (G := D.form τ) (fun i =>
      (D.gen.trace_upperPart D.form_inv D.form_symm D.form_nondegenerate i).trans (hτ i).symm) hω,
      Complex.ofReal_sum]
    exact htr _ ν hν
  have h3 : 0 ≤ (2 * D.coxeter : ℝ)⁻¹ * ∑ a, μ a ^ 2 :=
    mul_nonneg (inv_nonneg.2 hh.le) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have h4 : 0 ≤ ∑ a, ν a := Finset.sum_nonneg fun a _ => hν0 a
  refine ⟨(2 * D.coxeter : ℝ)⁻¹ * ∑ a, μ a ^ 2 + ∑ a, ν a, add_nonneg h3 h4, fun hm0 =>
    add_pos_of_nonneg_of_pos h3 (h4.lt_of_ne fun h => hm0 (funext fun i => ?_)), ?_⟩
  · have h5 : LieAlgebra.ad ℂ g ω * p = 0 := b.ext fun a => (hν a).trans (by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun a _ => hν0 a).1 h.symm a (Finset.mem_univ a)]
      simp)
    have hi : D.gen.e i ∈ D.gen.upper := subset_lieSpan ⟨i, rfl⟩
    have h6 := (LinearMap.congr_fun h5 (D.gen.e i)).symm.trans
      ((congrArg (⁅ω, ·⁆) (Submodule.projection_apply_of_mem_left _ hi)).trans (he i))
    exact Complex.ofReal_eq_zero.1 ((smul_eq_zero.1 h6.symm).resolve_right (D.gen.sl2 i).e_ne_zero)
  · rw [map_add, h1, h2, Complex.ofReal_add]

variable {D} {M : Type*} [AddCommGroup M] [Module ℂ M]

open AffineLaurent

/-- **The conformal weight** of a highest weight vector of integral weight is a real number. It is
positive unless the weight is `0`. -/
theorem IsHighest.exists_energy_nonneg {K : ℕ} {ρ : D.LevelModule (K : ℂ) M}
    {hρ : IsSmoothModule ρ} {w : ι → ℕ} {v : M} (h : D.IsHighest ρ (fun i => (w i : ℂ)) v) :
    ∃ q : ℝ, 0 ≤ q ∧ (w ≠ 0 → 0 < q) ∧ energy ρ hρ v = (q : ℂ) • v := by
  obtain ⟨τ, -, hτ⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate 2
  obtain ⟨ω, hω, hωh⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate
    fun i => w i
  have he : ∀ i, ⁅ω, D.gen.e i⁆ = D.gen.baseSupp i ⟨ω, hω⟩ • D.gen.e i := fun i =>
    (D.gen.baseSupp_apply_smul_e i ⟨ω, hω⟩).symm
  have hf : ∀ i, ⁅ω, D.gen.f i⁆ = -D.gen.baseSupp i ⟨ω, hω⟩ • D.gen.f i := fun i => by
    rw [neg_smul, D.gen.baseSupp_apply_smul_f i ⟨ω, hω⟩, neg_neg]
    rfl
  have hm : ∀ i, D.gen.baseSupp i ⟨ω, hω⟩ = ((w i / D.ratio i : ℝ) : ℂ) := fun i => by
    have h1 := D.form_inv (D.gen.e i) ω (D.gen.f i)
    rw [← lie_skew, he, (D.gen.sl2 i).lie_e_f, hωh, map_neg, LinearMap.neg_apply, neg_inj, map_smul,
      LinearMap.smul_apply, D.form_e_f, smul_eq_mul] at h1
    push_cast
    rw [← h1, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (D.ratio_pos i).ne')]
  obtain ⟨q, hq0, hq1, hq⟩ := D.form_add_nonneg hω hτ (m := fun i => w i / D.ratio i)
    (fun i => by positivity) (fun i => by rw [he, hm]) fun i => by rw [hf, hm]
  have hc := D.gen.sum_apply_eq D.form_inv D.form_symm D.form_nondegenerate (Module.finBasis ℂ g)
    (constantRep ρ) hω hτ h.raise fun i => by rw [hωh]; exact h.weight i
  have hK : (0 : ℝ) < 2 * (K + D.coxeter) := by
    rw [coxeter]
    positivity
  refine ⟨(2 * (K + D.coxeter) : ℝ)⁻¹ * q, mul_nonneg (inv_nonneg.2 hK.le) hq0, fun hw =>
    mul_pos (inv_pos.2 hK) (hq1 fun h0 => hw (funext fun i => ?_)), ?_⟩
  · have h1 := (div_eq_zero_iff.1 (congrFun h0 i)).resolve_right
      (Nat.cast_ne_zero.2 (D.ratio_pos i).ne')
    exact_mod_cast h1
  · rw [h.energy_apply, hc, hq, smul_smul]
    push_cast
    rfl

end LieAlgebra.AffineDatum
