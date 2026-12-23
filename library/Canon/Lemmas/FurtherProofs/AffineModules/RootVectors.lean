/-
The loops of all root vectors act locally nilpotently on integrable modules.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.RootLoops
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Root vectors

The Killing form of a simple Lie algebra is a positive multiple of its normalised form, so the
roots have positive length.  Hence the loops of every common eigenvector of the coroots whose
weight is not zero act locally nilpotently on the integrable modules of the affine algebra.

## Main results

* `LieAlgebra.AffineDatum.killingForm_apply`: the Killing form.
* `LieAlgebra.AffineDatum.sum_mul_div_ratio_pos`: the length of the roots.
* `LieAlgebra.AffineDatum.IsIntegrable.exists_pow_mono_of_root`: the loops of root vectors.
-/

noncomputable section

open Finset LinearMap.BilinForm

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]

/-- The Killing form is the normalised form times twice the dual Coxeter number. -/
theorem killingForm_apply (D : AffineDatum ι g) (y z : g) :
    killingForm ℂ g y z = 2 * D.coxeter * D.form y z := by
  set b := Module.finBasis ℂ g
  have hn := D.form_nondegenerate
  have h := congrArg (fun x => D.form x z) (D.sum_lie_lie_dualBasis b y)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [← h, map_sum, LinearMap.sum_apply, killingForm, LieModule.traceForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, repr_eq_dualBasis_apply hn]
  have e1 : ⁅D.form.dualBasis hn b i, y⁆ = -⁅y, D.form.dualBasis hn b i⁆ := (lie_skew _ _).symm
  have e2 : ⁅b i, z⁆ = -⁅z, b i⁆ := (lie_skew _ _).symm
  have e3 := D.form_inv y (D.form.dualBasis hn b i) ⁅z, b i⁆
  rw [D.form_inv, e1, e2, map_neg, map_neg, LinearMap.neg_apply, neg_neg, e3, neg_neg]
  rfl

omit [LieAlgebra.IsSimple ℂ g] in
/-- A root is an integral combination of the simple ones. -/
theorem _root_.LieAlgebra.Basis.exists_apply_h'_eq [IsKilling ℂ g] {H : LieSubalgebra ℂ g}
    (b : LieAlgebra.Basis ι H) [H.IsCartanSubalgebra] (α : H.root) :
    ∃ γ : ι → ℤ, ∀ i, α.1 (b.h' i) = ∑ j, γ j * b.A j i := by
  let S : AddSubgroup (Module.Dual ℂ H) :=
    { carrier := {φ | ∃ γ : ι → ℤ, ∀ i, φ (b.h' i) = ∑ j, γ j * b.A j i}
      zero_mem' := ⟨0, fun i => by simp⟩
      add_mem' := fun {φ ψ} ⟨γ, hγ⟩ ⟨δ, hδ⟩ => ⟨γ + δ, fun i => by
        simp [hγ, hδ, add_mul, sum_add_distrib]⟩
      neg_mem' := fun {φ} ⟨γ, hγ⟩ => ⟨-γ, fun i => by simp [hγ]⟩ }
  have hS : AddSubmonoid.closure
      ((IsKilling.rootSystem H).root '' Set.range b.baseSupp') ≤ S.toAddSubmonoid := by
    classical
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨Pi.single i 1, fun j => (b.baseSupp_apply_h' i j).trans ?_⟩
    simp [Pi.single_apply]
  rcases b.root_mem_or_mem_neg α with h | h
  · exact hS h
  · exact S.neg_mem_iff.1 (hS h)

/-- An integral combination of simple roots which is not zero has positive length. -/
theorem sum_mul_div_ratio_pos (D : AffineDatum ι g) {γ n : ι → ℤ}
    (hn : ∀ i, n i = ∑ j, γ j * D.gen.A j i) (hn0 : n ≠ 0) :
    0 < ∑ i, (γ i * n i : ℚ) / D.ratio i := by
  have := D.gen.isCartanSubalgebra
  have hr : ∀ j, (D.ratio j : ℂ) ≠ 0 := fun j => Nat.cast_ne_zero.2 (D.ratio_pos j).ne'
  have hA : ∀ i j, (D.gen.A j i : ℂ) * D.ratio j = D.gen.A i j * D.ratio i := fun i j => by
    exact_mod_cast D.ratio_mul_A i j
  let t : D.cartan := ∑ i, ((γ i : ℂ) / D.ratio i) • D.gen.h' i
  -- the roots have rational values at `t`
  choose δ hδ using fun β : D.cartan.root => D.gen.exists_apply_h'_eq β
  let r : D.cartan.root → ℚ := fun β =>
    ∑ i, (γ i : ℚ) / D.ratio i * ((∑ j, δ β j * D.gen.A j i : ℤ) : ℚ)
  have hβ : ∀ β : D.cartan.root, β.1 t = r β := fun β => by
    rw [← LieModule.Weight.toLinear_apply, map_sum, Rat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    push_cast
    congr 1
    exact (hδ β i).trans (by push_cast; rfl)
  -- the form at `t`
  have ht : ∀ k, D.form t (D.gen.h k) = n k := fun k => by
    have h : (t : g) = ∑ i, ((γ i : ℂ) / D.ratio i) • D.gen.h i := by
      simp [t, LieAlgebra.Basis.h']
    rw [h, map_sum, LinearMap.sum_apply, hn]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, D.form_h_h, hA, smul_eq_mul]
    have := hr i
    field_simp
  have htt : D.form t t = ((∑ i, (γ i * n i : ℚ) / D.ratio i : ℚ) : ℂ) := by
    have h : (t : g) = ∑ i, ((γ i : ℂ) / D.ratio i) • D.gen.h i := by
      simp [t, LieAlgebra.Basis.h']
    nth_rw 2 [h]
    rw [map_sum]
    push_cast
    exact sum_congr rfl fun i _ => by rw [map_smul, ht, smul_eq_mul]; ring
  -- the Killing form at `t`
  set q := ∑ i, (γ i * n i : ℚ) / D.ratio i
  have hK : 2 * D.coxeter * q = ∑ β, r β * r β := Rat.cast_injective (α := ℂ) <| by
    have h := LinearMap.congr_fun₂
      (IsKilling.restrict_killingForm_eq_sum (K := ℂ) (H := D.cartan)) t t
    rw [LinearMap.sum_apply, LinearMap.sum_apply, ← sum_coe_sort] at h
    have h2 : killingForm ℂ g t t = ∑ β : D.cartan.root, β.1 t * β.1 t := h
    rw [D.killingForm_apply, htt, sum_congr rfl fun β _ => by rw [hβ β]] at h2
    push_cast at h2 ⊢
    exact h2
  have hc : (0 : ℚ) < 2 * D.coxeter :=
    mul_pos two_pos (Nat.cast_pos.2 (Nat.add_pos_left one_pos (∑ i, D.comark i)))
  refine pos_of_mul_pos_right ?_ hc.le
  refine (hK ▸ sum_nonneg fun β _ => mul_self_nonneg _).lt_of_ne fun h0 => hn0 (funext fun i => ?_)
  -- a simple root which is not orthogonal to `t`
  have h1 := (sum_eq_zero_iff_of_nonneg fun β _ => mul_self_nonneg (r β)).1 (h0.trans hK).symm
    (D.gen.baseSupp' i) (mem_univ _)
  have h2 := hβ (D.gen.baseSupp' i)
  rw [mul_self_eq_zero.1 h1, Rat.cast_zero, ← LieModule.Weight.toLinear_apply, map_sum] at h2
  have h3 : ∀ k, ((D.gen.baseSupp' i).1.toLinear : D.cartan →ₗ[ℂ] ℂ)
      (((γ k : ℂ) / D.ratio k) • D.gen.h' k) = (γ k * D.gen.A k i : ℂ) / D.ratio i := fun k => by
    rw [map_smul, smul_eq_mul]
    have h : ((D.gen.baseSupp' i).1.toLinear : D.cartan →ₗ[ℂ] ℂ) (D.gen.h' k) = D.gen.A i k :=
      D.gen.baseSupp_apply_h' i k
    have := hr i
    have := hr k
    rw [h]
    field_simp
    linear_combination (γ k : ℂ) * hA k i
  rw [sum_congr rfl fun k _ => h3 k, ← sum_div, div_eq_zero_iff, or_iff_left (hr i)] at h2
  rw [hn]
  exact_mod_cast h2

/-- The weight of a root vector is an integral combination of simple roots. -/
theorem exists_coefficients (D : AffineDatum ι g) {x : g} (hx0 : x ≠ 0) {z : ι → ℂ} (hz : z ≠ 0)
    (hx : ∀ i, ⁅D.gen.h i, x⁆ = z i • x) :
    ∃ γ n : ι → ℤ, (∀ i, z i = n i) ∧ ∀ i, n i = ∑ j, γ j * D.gen.A j i := by
  have := D.gen.isCartanSubalgebra
  obtain ⟨ω, -, hω⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate z
  have hχ : ∀ y : D.cartan, ⁅(y : g), x⁆ = D.form ω y • x := fun y =>
    D.gen.eq_of_mem_cartan (F := (LieAlgebra.ad ℂ g : g →ₗ[ℂ] Module.End ℂ g).flip x)
      (G := (D.form ω).smulRight x) (fun i => by
        rw [LinearMap.smulRight_apply, hω]
        exact hx i) y.2
  have hmem : x ∈ rootSpace D.cartan fun y : D.cartan => D.form ω y := by
    rw [LieModule.mem_genWeightSpace]
    refine fun y => ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    exact hχ y
  let α : LieModule.Weight ℂ D.cartan g := ⟨fun y => D.form ω y, fun h =>
    hx0 ((LieSubmodule.eq_bot_iff _).1 h x hmem)⟩
  have hα : ∀ i, α (D.gen.h' i) = z i := hω
  have hα0 : α ∈ D.cartan.root := by
    simp only [LieSubalgebra.root, mem_filter, mem_univ, true_and]
    exact fun h => hz (funext fun i => by rw [← hα, h, Pi.zero_apply, Pi.zero_apply])
  obtain ⟨γ, hγ⟩ := D.gen.exists_apply_h'_eq ⟨α, hα0⟩
  exact ⟨γ, fun i => ∑ j, γ j * D.gen.A j i, fun i => (hα i).symm.trans (by
    rw [hγ i]), fun i => rfl⟩

/-- **The loops of a root vector act locally nilpotently on an integrable module.** -/
theorem IsIntegrable.exists_pow_mono_of_root [DecidableEq ι] {D : AffineDatum ι g} {K : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule (K : ℂ) M} {w : ι → ℂ} {v : M}
    (h : D.IsIntegrable ρ w v) {x : g} {z : ι → ℂ} (hz : z ≠ 0)
    (hx : ∀ i, ⁅D.gen.h i, x⁆ = z i • x) (m : ℤ) (u : M) :
    ∃ k, (ρ.toLieHom (D.mono m x) ^ k) u = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨1, by rw [mono_zero, map_zero, pow_one, LinearMap.zero_apply]⟩
  obtain ⟨γ, n, hn, hγ⟩ := D.exists_coefficients hx0 hz hx
  exact h.exists_pow_mono hγ (fun i => by rw [hx, hn, Int.cast_smul_eq_zsmul])
    (D.sum_mul_div_ratio_pos hγ fun h0 => hz (funext fun i => by simp [hn, h0])) m u

end LieAlgebra.AffineDatum

end
