/-
The Casimir tensor of the Killing form of a Lie algebra with one pair of Chevalley generators.
-/
import Canon.Lie.Casimir
import Canon.Lemmas.Lie.BlockForm
import Canon.Lemmas.Lie.NormalisedCasimir
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Killing

/-!
# The Casimir tensor of the Killing form in rank one

Let `𝔤` be a Lie algebra over a field of characteristic zero with Chevalley generators `e`, `f`,
`h` indexed by a one-element set.  Then `e`, `f`, `h` span `𝔤`, and when the Killing form `κ` is
nondegenerate its Casimir tensor is `(2 / κ(h, h)) (e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h)`.

## Main results

* `LieAlgebra.Basis.exists_eq_smul_add_of_subsingleton`: every element is a combination of `e`,
  `f`, `h`.
* `LieAlgebra.Basis.killingForm_h_h_ne_zero_of_subsingleton`: `κ(h, h) ≠ 0`.
* `LieAlgebra.Basis.casimirTensor_killingForm_of_subsingleton`: the Casimir tensor of the
  Killing form.
-/

open scoped TensorProduct

namespace LieAlgebra.Basis

variable {ι K L : Type*} [Finite ι] [Subsingleton ι] [Field K] [CharZero K] [LieRing L]
  [LieAlgebra K L] {H : LieSubalgebra K L} (b : Basis ι H)

omit [CharZero K] in
/-- In rank one every element of the Lie algebra is a combination of `e`, `f` and `h`. -/
theorem exists_eq_smul_add_of_subsingleton (i : ι) (x : L) :
    ∃ α β γ : K, x = α • b.e i + β • b.f i + γ • b.h i := by
  have hx : x ∈ LieSubalgebra.lieSpan K L (Set.range b.e ∪ Set.range b.f) := by
    rw [b.span_ef]
    exact LieSubalgebra.mem_top x
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem u hu =>
    rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨1, 0, 0, by rw [Subsingleton.elim j i]; simp⟩
    · exact ⟨0, 1, 0, by rw [Subsingleton.elim j i]; simp⟩
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨α, β, γ, rfl⟩ := hu
    obtain ⟨α', β', γ', rfl⟩ := hv
    exact ⟨α + α', β + β', γ + γ', by module⟩
  | smul t u _ hu =>
    obtain ⟨α, β, γ, rfl⟩ := hu
    exact ⟨t * α, t * β, t * γ, by module⟩
  | lie u v _ _ hu hv =>
    obtain ⟨α, β, γ, rfl⟩ := hu
    obtain ⟨α', β', γ', rfl⟩ := hv
    have hef : ⁅b.e i, b.f i⁆ = b.h i := (b.sl2 i).lie_e_f
    have hfe : ⁅b.f i, b.e i⁆ = -b.h i := by rw [← lie_skew, hef]
    have hhe : ⁅b.h i, b.e i⁆ = (2 : K) • b.e i := by
      rw [(b.sl2 i).lie_h_e_nsmul, ofNat_smul_eq_nsmul K]
    have heh : ⁅b.e i, b.h i⁆ = -((2 : K) • b.e i) := by rw [← lie_skew, hhe]
    have hhf : ⁅b.h i, b.f i⁆ = -((2 : K) • b.f i) := by
      rw [(b.sl2 i).lie_h_f_nsmul, ofNat_smul_eq_nsmul K]
    have hfh : ⁅b.f i, b.h i⁆ = (2 : K) • b.f i := by rw [← lie_skew, hhf, neg_neg]
    refine ⟨2 * (γ * α' - α * γ'), 2 * (β * γ' - γ * β'), α * β' - β * α', ?_⟩
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hef, hfe, hhe, heh, hhf, hfh]
    module

omit [Subsingleton ι] in
/-- The values of the Killing form `κ` on Chevalley generators: `κ(h, e) = κ(h, f) = 0`,
`κ(e, e) = κ(f, f) = 0` and `2 κ(e, f) = κ(h, h)`. -/
theorem killingForm_generators (i : ι) :
    killingForm K L (b.h i) (b.e i) = 0 ∧ killingForm K L (b.h i) (b.f i) = 0 ∧
      killingForm K L (b.e i) (b.e i) = 0 ∧ killingForm K L (b.f i) (b.f i) = 0 ∧
        2 * killingForm K L (b.e i) (b.f i) = killingForm K L (b.h i) (b.h i) := by
  have hhe : ⁅b.h i, b.e i⁆ = (2 : K) • b.e i := by
    rw [(b.sl2 i).lie_h_e_nsmul, ofNat_smul_eq_nsmul K]
  have hhf : ⁅b.h i, b.f i⁆ = -((2 : K) • b.f i) := by
    rw [(b.sl2 i).lie_h_f_nsmul, ofNat_smul_eq_nsmul K]
  have hfh : ⁅b.f i, b.h i⁆ = (2 : K) • b.f i := by rw [← lie_skew, hhf, neg_neg]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h1 := LieModule.traceForm_apply_lie_apply K L L (b.h i) (b.h i) (b.e i)
  have h3 := LieModule.traceForm_apply_lie_apply K L L (b.h i) (b.h i) (b.f i)
  have h4 := LieModule.traceForm_apply_lie_apply K L L (b.h i) (b.e i) (b.e i)
  have h5 := LieModule.traceForm_apply_lie_apply K L L (b.h i) (b.f i) (b.f i)
  have h6 := LieModule.traceForm_apply_lie_apply K L L (b.e i) (b.f i) (b.h i)
  rw [lie_self, map_zero, LinearMap.zero_apply, hhe, map_smul, smul_eq_mul] at h1
  rw [lie_self, map_zero, LinearMap.zero_apply, hhf, map_neg, map_smul, smul_eq_mul] at h3
  rw [lie_self, map_zero, hhe, map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
  rw [lie_self, map_zero, hhf, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    smul_eq_mul] at h5
  rw [(b.sl2 i).lie_e_f, hfh, map_smul, smul_eq_mul] at h6
  refine ⟨?_, ?_, ?_, ?_, h6.symm⟩
  · exact (mul_eq_zero.mp h1.symm).resolve_left h2
  · exact (mul_eq_zero.mp (neg_eq_zero.mp h3.symm)).resolve_left h2
  · exact (mul_eq_zero.mp h4).resolve_left h2
  · exact (mul_eq_zero.mp (neg_eq_zero.mp h5)).resolve_left h2

/-- In rank one `κ(h, h) ≠ 0` when the Killing form `κ` is nondegenerate. -/
theorem killingForm_h_h_ne_zero_of_subsingleton (hκ : (killingForm K L).Nondegenerate) (i : ι) :
    killingForm K L (b.h i) (b.h i) ≠ 0 := by
  intro h0
  obtain ⟨he, hf, -, -, -⟩ := b.killingForm_generators (K := K) i
  refine (b.sl2 i).h_ne_zero (hκ.1 _ fun z => ?_)
  obtain ⟨α, β, γ, rfl⟩ := b.exists_eq_smul_add_of_subsingleton i z
  rw [map_add, map_add, map_smul, map_smul, map_smul, he, hf, h0]
  simp

/-- **The Casimir tensor of the Killing form in rank one.**  For Chevalley generators `e`, `f`,
`h` indexed by a one-element set and a nondegenerate Killing form `κ`, the Casimir tensor of `κ`
is `(2 / κ(h, h)) (e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h)`. -/
theorem casimirTensor_killingForm_of_subsingleton [FiniteDimensional K L]
    (hκ : (killingForm K L).Nondegenerate) (i : ι) :
    casimirTensor (killingForm K L) =
      (2 / killingForm K L (b.h i) (b.h i)) •
        (b.e i ⊗ₜ[K] b.f i + b.f i ⊗ₜ[K] b.e i + (2 : K)⁻¹ • (b.h i ⊗ₜ[K] b.h i)) := by
  have hB := bijective_of_nondegenerate hκ
  have h0 := b.killingForm_h_h_ne_zero_of_subsingleton hκ i
  obtain ⟨he, hf, hee, hff, hef⟩ := b.killingForm_generators (K := K) i
  have hfe : killingForm K L (b.f i) (b.e i) = killingForm K L (b.e i) (b.f i) :=
    LieModule.traceForm_comm K L L _ _
  have heh : killingForm K L (b.e i) (b.h i) = 0 :=
    (LieModule.traceForm_comm K L L _ _).trans he
  have hfh : killingForm K L (b.f i) (b.h i) = 0 :=
    (LieModule.traceForm_comm K L L _ _).trans hf
  refine tensor_ext_of_lid_rTensor_flip (killingForm K L) hB fun z => ?_
  rw [lid_rTensor_flip_casimirTensor _ hB]
  obtain ⟨α, β, γ, rfl⟩ := b.exists_eq_smul_add_of_subsingleton i z
  simp only [map_smul, map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply, he, hf, hee, hff,
    hfe, heh,
    hfh, smul_eq_mul, mul_zero, add_zero, zero_add]
  have e2 : killingForm K L (b.e i) (b.f i) = killingForm K L (b.h i) (b.h i) / 2 := by
    rw [← hef]
    field_simp
  rw [e2]
  match_scalars <;> field_simp

end LieAlgebra.Basis
