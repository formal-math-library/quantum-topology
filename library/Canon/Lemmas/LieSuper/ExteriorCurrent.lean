/-
The exterior current algebra as a tensor product and by generators and relations.
-/
import Canon.Lemmas.Checks.AnnularSl2.Presentation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.BaseChange

/-!
# The exterior current algebra

The exterior current algebra of a Lie algebra `g` is `g ⊗ R[ε]` with the dual numbers `R[ε]`, the
exterior algebra on one generator.  For `sl₂(ℂ)` it is the Lie superalgebra with the six generators
and the relations of Grigsby, Licata and Wehrli.

## Main results

* `LieSuperalgebraB.exteriorCurrent.exists_equiv_tensorProduct`: the tensor product.
* `LieSuperalgebraB.exteriorCurrent.exists_presentation`: the presentation for `sl₂(ℂ)`.
-/

open TensorProduct DualNumber

namespace LieSuperalgebraB

variable (R : Type*) [CommRing R] (g : Type*) [LieRing g] [LieAlgebra R g]

variable {R g} in
/-- The bracket of sums of two pure tensors over a commutative algebra. -/
private theorem lie_tmul_add_tmul {A : Type*} [CommRing A] [Algebra R A] (p q r s : A)
    (x y z w : g) :
    ⁅p ⊗ₜ[R] x + q ⊗ₜ[R] y, r ⊗ₜ[R] z + s ⊗ₜ[R] w⁆ =
      (p * r) ⊗ₜ[R] ⁅x, z⁆ + (p * s) ⊗ₜ[R] ⁅x, w⁆ +
        ((q * r) ⊗ₜ[R] ⁅y, z⁆ + (q * s) ⊗ₜ[R] ⁅y, w⁆) := by
  simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul]
  exact add_add_add_comm _ _ _ _

/-- **The exterior current algebra is `g ⊗ ∧[ω]`.**  The map `(a, b) ↦ 1 ⊗ a + ε ⊗ b` is an
isomorphism with the dual numbers over `g` and carries the bracket to the bracket
`[r ⊗ x, s ⊗ y] = r s ⊗ [x, y]`; the even part is `1 ⊗ g` and the odd part `ε ⊗ g`. -/
theorem exteriorCurrent.exists_equiv_tensorProduct :
    ∃ e : (g × g) ≃ₗ[R] R[ε] ⊗[R] g,
      (∀ a b, e (a, b) = (1 : R[ε]) ⊗ₜ[R] a + (ε : R[ε]) ⊗ₜ[R] b) ∧
      (∀ x y, e ((exteriorCurrent R g).bracket x y) = ⁅e x, e y⁆) ∧
      (∀ x, x ∈ (exteriorCurrent R g).part 0 ↔ ∃ a, e x = (1 : R[ε]) ⊗ₜ[R] a) ∧
      ∀ x, x ∈ (exteriorCurrent R g).part 1 ↔ ∃ b, e x = (ε : R[ε]) ⊗ₜ[R] b := by
  let f : (g × g) →ₗ[R] R[ε] ⊗[R] g :=
    LinearMap.coprod (TensorProduct.mk R R[ε] g 1) (TensorProduct.mk R R[ε] g ε)
  let i : R[ε] ⊗[R] g →ₗ[R] g × g :=
    TensorProduct.lift (LinearMap.mk₂ R (fun (r : R[ε]) (a : g) => (r.fst • a, r.snd • a))
      (fun r s a => by simp [add_smul]) (fun c r a => by simp [mul_smul])
      (fun r a b => by simp [smul_add]) fun c r a => by simp [smul_comm c])
  have h1 : f.comp i = LinearMap.id := by
    refine TensorProduct.ext' fun r a => ?_
    simp only [f, i, LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      LinearMap.coprod_apply, TensorProduct.mk_apply, LinearMap.id_apply]
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp
  have h2 : i.comp f = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [f, i]
  let E : (g × g) ≃ₗ[R] R[ε] ⊗[R] g := LinearEquiv.ofLinearMap f i h1 h2
  have hf : ∀ a b, E (a, b) = (1 : R[ε]) ⊗ₜ[R] a + (ε : R[ε]) ⊗ₜ[R] b := fun a b => rfl
  refine ⟨E, hf, fun x y => ?_, fun x => ⟨fun hx => ?_, ?_⟩,
    fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    have hb : (exteriorCurrent R g).bracket (a, b) (c, d) = (⁅a, c⁆, ⁅a, d⁆ + ⁅b, c⁆) := rfl
    rw [hb, hf, hf, hf]
    refine .trans ?_ (lie_tmul_add_tmul (1 : R[ε]) ε 1 ε a b c d).symm
    rw [mul_one, mul_one, one_mul, DualNumber.eps_mul_eps, TensorProduct.zero_tmul, add_zero,
      TensorProduct.tmul_add, add_assoc]
  · rcases exists_of_mem_currentPart R g hx with ⟨-, a, rfl⟩ | ⟨h, -⟩
    · exact ⟨a, by rw [hf, TensorProduct.tmul_zero, add_zero]⟩
    · exact absurd h (by decide)
  · rintro ⟨a, ha⟩
    have : x = (a, 0) := E.injective
      (by rw [ha, hf, TensorProduct.tmul_zero, add_zero])
    simp [this, exteriorCurrent, currentPart]
  · rcases exists_of_mem_currentPart R g hx with ⟨h, -⟩ | ⟨-, b, rfl⟩
    · exact absurd h (by decide)
    · exact ⟨b, by rw [hf, TensorProduct.tmul_zero, zero_add]⟩
  · rintro ⟨b, hb⟩
    have : x = (0, b) := E.injective
      (by rw [hb, hf, TensorProduct.tmul_zero, zero_add])
    simp [this, exteriorCurrent, currentPart]

open Checks.AnnularSl2 FurtherTheory.AnnularCurrent in
/-- **The presentation of `sl₂(∧)`.**  The elements `e`, `f`, `h` of the even copy of `sl₂(ℂ)` and
`v₂ = e`, `v₋₂ = f`, `v₀ = h` of the odd copy satisfy the defining relations, and for six elements
of a Lie superalgebra with these relations there is exactly one homomorphism that sends the former
to the latter. -/
theorem exteriorCurrent.exists_presentation :
    IsWedgeBasis (exteriorCurrent ℂ ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
        (slOf 1 0 0, 0) (slOf 0 1 0, 0) (slOf 0 0 1, 0)
        (0, slOf 1 0 0) (0, slOf 0 1 0) (0, slOf 0 0 1) ∧
      ∀ {M : Type*} [AddCommGroup M] [Module ℂ M] (L : LieSuperalgebraB ℂ M) {e f h v w u : M},
        IsWedgeBasis L e f h v w u → ∃! φ : (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ×
            ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) →ₗ[ℂ] M,
          (∀ i x, x ∈ (exteriorCurrent ℂ _).part i → φ x ∈ L.part i) ∧
          (∀ x y, φ ((exteriorCurrent ℂ _).bracket x y) = L.bracket (φ x) (φ y)) ∧
          φ (slOf 1 0 0, 0) = e ∧ φ (slOf 0 1 0, 0) = f ∧ φ (slOf 0 0 1, 0) = h ∧
          φ (0, slOf 1 0 0) = v ∧ φ (0, slOf 0 1 0) = w ∧ φ (0, slOf 0 0 1) = u :=
  ⟨isWedgeBasis_slTwoWedge, fun L _ _ _ _ _ _ r => existsUnique_wedgeHom L r⟩

end LieSuperalgebraB
