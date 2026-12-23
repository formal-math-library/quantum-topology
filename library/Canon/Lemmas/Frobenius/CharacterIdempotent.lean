import Canon.Lemmas.Frobenius.GroupAlgebraCenter
import Mathlib.RepresentationTheory.Character

/-!
# The idempotent of an irreducible character

For a finite group `G`, a function `f` on `G` gives the element `∑ g, f g • g` of the group
algebra; its coefficient at `x` is `f x` (`Frobenius.coeff_sum_single`), products are
convolutions (`Frobenius.coeff_sum_single_mul_sum_single`) and class functions give central
elements (`Frobenius.sum_single_mem_center`).

Let `χ` be the character of an irreducible representation of `G` on a finite-dimensional space
`V` over an algebraically closed field in which the order of `G` is invertible. By Schur's lemma
the operator `∑ g, χ (g⁻¹) • ρ g` is a scalar `c` with `c * dim V = |G|`
(`Frobenius.exists_sum_character_inv_smul_eq_smul_id`), so that `dim V • (χ * χ) = |G| • χ`
under convolution (`Frobenius.finrank_smul_sum_single_character_mul_self`), and
`(dim V / |G|) • χ` is a central idempotent of the group algebra
(`Frobenius.smul_sum_single_character_mul_self`,
`Frobenius.sum_single_character_mem_center`) whose coefficient at the identity is
`dim V * dim V / |G|` (`Frobenius.coeff_one_smul_sum_single_character`).
-/

open Module

namespace Frobenius

section Coefficients

variable {R : Type*} [CommSemiring R] {G : Type*} [Fintype G]

/-- The element `∑ g, f g • g` of the monoid algebra on a finite type has the coefficient `f x`
at `x`. -/
theorem coeff_sum_single (f : G → R) (x : G) :
    (∑ g : G, MonoidAlgebra.single g (f g)).coeff x = f x := by
  classical
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]

variable [Group G]

/-- The element `∑ g, f g • g` of the group algebra is central when `f` is a class function. -/
theorem sum_single_mem_center {f : G → R} (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) :
    ∑ g : G, MonoidAlgebra.single g (f g) ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  rw [mem_center_groupAlgebra_iff]
  intro g h
  rw [coeff_sum_single, coeff_sum_single, hf]

/-- Convolution: the coefficient at `g` of the product of `∑ h, a h • h` and `∑ x, b x • x` is
`∑ h, a h * b (h⁻¹ g)`. -/
theorem coeff_sum_single_mul_sum_single (a b : G → R) (g : G) :
    ((∑ h : G, MonoidAlgebra.single h (a h)) * ∑ x : G, MonoidAlgebra.single x (b x)).coeff g =
      ∑ h : G, a h * b (h⁻¹ * g) := by
  have h : ∀ B : MonoidAlgebra R G, ((∑ h : G, MonoidAlgebra.single h (a h)) * B).coeff g =
      ∑ h : G, a h * B.coeff (h⁻¹ * g) := fun B => by
    simp [Finset.sum_mul, MonoidAlgebra.coeff_sum]
  rw [h]
  exact Finset.sum_congr rfl fun h _ => by rw [coeff_sum_single]

end Coefficients

section Character

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
  {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- The class function `χ` of a representation, as the element `∑ g, χ g • g` of the group
algebra, is central. -/
theorem sum_single_character_mem_center :
    ∑ g : G, MonoidAlgebra.single g (ρ.character g) ∈
      Subalgebra.center k (MonoidAlgebra k G) :=
  sum_single_mem_center fun g h => ρ.char_conj g h

variable [FiniteDimensional k V] [IsAlgClosed k] [Invertible (Fintype.card G : k)]
  [ρ.IsIrreducible]

/-- Schur's lemma for the character of an irreducible representation `ρ` on `V` over an
algebraically closed field in which the order of `G` is invertible: the operator
`∑ g, χ (g⁻¹) • ρ g` is a scalar `c` with `c * dim V = |G|`. -/
theorem exists_sum_character_inv_smul_eq_smul_id :
    ∃ c : k, c * (finrank k V : k) = (Fintype.card G : k) ∧
      ∑ g : G, ρ.character g⁻¹ • ρ g = c • LinearMap.id := by
  have hz : ∑ g : G, MonoidAlgebra.single g (ρ.character g⁻¹) ∈
      Submonoid.center (MonoidAlgebra k G) := by
    have h := sum_single_mem_center (R := k) (f := fun g : G => ρ.character g⁻¹) fun g h => by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
      exact ρ.char_conj g⁻¹ h
    exact Submonoid.mem_center_iff.mpr fun b => Subalgebra.mem_center_iff.mp h b
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 (Representation.IntertwiningMap.centralAlgebraMul ρ hz)
  have h1 : ∑ g : G, ρ.character g⁻¹ • ρ g = c • LinearMap.id := by
    have h := congrArg Representation.IntertwiningMap.toLinearMap hc
    rw [Representation.IntertwiningMap.algebraMap_apply] at h
    change c • LinearMap.id = ρ.asAlgebraHom _ at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun g _ => (ρ.asAlgebraHom_single g _).symm
  refine ⟨c, ?_, h1⟩
  have : Invertible (Nat.card G : k) := by
    rw [Nat.card_eq_fintype_card]
    infer_instance
  have h2 := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at h2
  have h3 := congrArg (LinearMap.trace k V) h1
  rw [map_sum, map_smul, LinearMap.trace_id, smul_eq_mul] at h3
  have h4 : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Fintype.card G : k) := by
    have h5 : (Nat.card G : k) ≠ 0 := Invertible.ne_zero _
    rw [inv_mul_eq_iff_eq_mul₀ h5, mul_one, Nat.card_eq_fintype_card] at h2
    exact h2
  rw [← h3, ← h4]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The convolution square of the character `χ` of an irreducible representation on `V`, over
an algebraically closed field in which the order of `G` is invertible:
`dim V • (χ * χ) = |G| • χ` in the group algebra, where `χ` stands for `∑ g, χ g • g`. -/
theorem finrank_smul_sum_single_character_mul_self :
    (finrank k V : k) • ((∑ g : G, MonoidAlgebra.single g (ρ.character g)) *
        ∑ g : G, MonoidAlgebra.single g (ρ.character g)) =
      (Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (ρ.character g) := by
  obtain ⟨c, hc, hA⟩ := exists_sum_character_inv_smul_eq_smul_id ρ
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply,
    coeff_sum_single_mul_sum_single, coeff_sum_single, smul_eq_mul, smul_eq_mul]
  have h1 : ∑ h : G, ρ.character h • ρ h⁻¹ = c • LinearMap.id := by
    rw [← hA]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun h => by simp
  have h2 := congrArg (fun A : Module.End k V => LinearMap.trace k V (A * ρ g)) h1
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul] at h2
  have key : ∑ h : G, ρ.character h * ρ.character (h⁻¹ * g) = c * ρ.character g := by
    refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) (h2.trans ?_)
    · rw [Representation.character, Representation.character, map_mul]
    · rw [← Module.End.one_eq_id, one_mul]
      rfl
  rw [key, ← mul_assoc, mul_comm _ c, hc]

/-- For an irreducible representation on `V` with character `χ`, over an algebraically closed
field in which the order of `G` is invertible, the element `(dim V / |G|) • ∑ g, χ g • g` of the
group algebra is an idempotent. -/
theorem smul_sum_single_character_mul_self :
    ((⅟(Fintype.card G : k) * (finrank k V : k)) •
        ∑ g : G, MonoidAlgebra.single g (ρ.character g)) *
      ((⅟(Fintype.card G : k) * (finrank k V : k)) •
        ∑ g : G, MonoidAlgebra.single g (ρ.character g)) =
      (⅟(Fintype.card G : k) * (finrank k V : k)) •
        ∑ g : G, MonoidAlgebra.single g (ρ.character g) := by
  have h := finrank_smul_sum_single_character_mul_self ρ
  generalize (∑ g : G, MonoidAlgebra.single g (ρ.character g)) = S at h ⊢
  have hN : ⅟(Fintype.card G : k) * (Fintype.card G : k) = 1 := invOf_mul_self _
  rw [smul_mul_smul_comm,
    show ⅟(Fintype.card G : k) * (finrank k V : k) * (⅟(Fintype.card G : k) * (finrank k V : k)) =
      ⅟(Fintype.card G : k) * ⅟(Fintype.card G : k) * (finrank k V : k) * (finrank k V : k) by ring,
    mul_smul _ (finrank k V : k), h, smul_smul]
  congr 1
  linear_combination (⅟(Fintype.card G : k) * (finrank k V : k)) * hN

end Character

section Coefficient

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)

/-- The coefficient at the identity of `(dim V / |G|) • ∑ g, χ g • g`, for the character `χ` of
a representation on `V`, is `dim V * dim V / |G|`. -/
theorem coeff_one_smul_sum_single_character [Invertible (Fintype.card G : k)] :
    ((⅟(Fintype.card G : k) * (finrank k V : k)) •
        ∑ g : G, MonoidAlgebra.single g (ρ.character g)).coeff 1 =
      ⅟(Fintype.card G : k) * (finrank k V : k) * (finrank k V : k) := by
  rw [MonoidAlgebra.coeff_smul_apply, coeff_sum_single, Representation.char_one, smul_eq_mul]

end Coefficient

end Frobenius
