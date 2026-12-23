/-
Units of the adic completion of an algebra.
-/
import Canon.Lemmas.Hopf.AdicAlgebra
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Units of the adic completion of an algebra

An element of the `I`-adic completion of a `k`-algebra `S` is invertible as soon as its
components modulo the ideals `Iⁿ S` are. In particular `1 - a • s` becomes invertible in the
completion for every `a` in `I`: its inverse is the sum of the geometric series.
-/

namespace AdicAlgebra

variable {k : Type*} [CommRing k] (I : Ideal k) (S : Type*) [Ring S] [Algebra k S]

/-- An element of the completion is invertible as soon as all its components are: the inverses
of the components form a compatible family. -/
theorem isUnit_of_forall_isUnit (x : completion I S) (h : ∀ n : ℕ, IsUnit (x.1 n)) :
    IsUnit x := by
  choose u hu using h
  have hc : (fun n => ((u n)⁻¹ : (S ⧸ powIdeal I S n)ˣ).val) ∈ completion I S := by
    intro m n hmn
    have h₁ : Ideal.Quotient.factor (powIdeal_le I S hmn) ((u n)⁻¹ : (S ⧸ powIdeal I S n)ˣ).val *
        x.1 m = 1 := by
      rw [← completion_factor I S x hmn, ← hu n, ← map_mul, Units.inv_mul, map_one]
    have h₂ : x.1 m * ((u m)⁻¹ : (S ⧸ powIdeal I S m)ˣ).val = 1 := by
      rw [← hu m, Units.mul_inv]
    exact left_inv_eq_right_inv h₁ h₂
  refine ⟨⟨x, ⟨_, hc⟩, completion_ext I S fun n => ?_, completion_ext I S fun n => ?_⟩, rfl⟩
  · change x.1 n * ((u n)⁻¹ : (S ⧸ powIdeal I S n)ˣ).val = 1
    rw [← hu n, Units.mul_inv]
  · change ((u n)⁻¹ : (S ⧸ powIdeal I S n)ˣ).val * x.1 n = 1
    rw [← hu n, Units.inv_mul]

/-- For `a` in `I`, the class of `a • s` modulo `Iⁿ S` is nilpotent. -/
theorem isNilpotent_mk_smul {a : k} (ha : a ∈ I) (s : S) (n : ℕ) :
    IsNilpotent (Ideal.Quotient.mk (powIdeal I S n) (a • s)) := by
  refine ⟨n, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, smul_pow, Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow ha n))

/-- For `a` in `I`, the element `1 - a • s` of `S` becomes invertible in the `I`-adic
completion of `S`, where its inverse is the sum of the geometric series. -/
theorem isUnit_of_one_sub_smul {a : k} (ha : a ∈ I) (s : S) : IsUnit (of I S (1 - a • s)) := by
  refine isUnit_of_forall_isUnit I S _ fun n => ?_
  rw [of_apply, map_sub, map_one]
  exact (isNilpotent_mk_smul I S ha s n).isUnit_one_sub

variable {S}

/-- If two elements of `S` have the same image in the completion, their images under an algebra
map `ψ : S → T` are congruent modulo `Iⁿ T` for every `n`. -/
theorem map_sub_mem_powIdeal_of_of_eq {T : Type*} [Ring T] [Algebra k T] (ψ : S →ₐ[k] T)
    {x y : S} (h : of I S x = of I S y) (n : ℕ) : ψ x - ψ y ∈ powIdeal I T n := by
  have h₁ : x - y ∈ powIdeal I S n :=
    (of_eq_zero_iff I S (x - y)).1 (by rw [map_sub, h, sub_self]) n
  have h₂ := Ideal.mem_map_of_mem ψ.toRingHom h₁
  rwa [powIdeal, Ideal.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap,
    RingHom.coe_coe, map_sub] at h₂

end AdicAlgebra
