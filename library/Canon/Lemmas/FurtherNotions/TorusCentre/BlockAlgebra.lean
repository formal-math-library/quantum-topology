/-
The block of an algebra at a central idempotent.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.TwistedBlocks
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The block of an algebra at a central idempotent

Lemmas only: the block of an algebra `B` at a central idempotent `e` is a surjective homomorphism
`π` from `B` to an algebra `C` whose kernel consists of the elements killed by `e`.  Blocks inherit
the properties of `B`, they go with base change, and automorphisms that fix `e` act on them.

## Main results

* `FurtherNotions.TorusCentre.exists_block`
* `FurtherNotions.TorusCentre.projective_of_block`
* `FurtherNotions.TorusCentre.map_eq_zero_iff_of_block`
* `FurtherNotions.TorusCentre.exists_ringEquiv_of_block`
* `FurtherNotions.TorusCentre.mem_twistedCommutators_of_permuted_blocks`
-/

universe u

open StatementNotions.GenusOne
open scoped TensorProduct

namespace FurtherNotions.TorusCentre

/-- The block at a central idempotent exists. -/
theorem exists_block {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {e : B}
    (he : e * e = e) (hc : ∀ b, e * b = b * e) :
    ∃ (C : Type u) (_ : Ring C) (_ : Algebra R C) (π : B →ₐ[R] C),
      Function.Surjective π ∧ ∀ b, π b = 0 ↔ e * b = 0 := by
  let c : RingCon B :=
    { r := fun a b => e * a = e * b
      iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      add' := fun {a b c d} h h' => by rw [mul_add, mul_add, h, h']
      mul' := fun {a b c d} h h' => by
        have key (x y : B) : e * (x * y) = e * x * (e * y) := by
          rw [mul_assoc, ← mul_assoc x, ← hc x, mul_assoc e x, ← mul_assoc e e, he]
        rw [key, key, h, h'] }
  refine ⟨c.Quotient, inferInstance, inferInstance, c.mkₐ (α := R), c.mkₐ_surjective, fun b => ?_⟩
  exact (RingCon.eq c).trans (by rw [show c b 0 ↔ e * b = e * 0 from Iff.rfl, mul_zero])

section

variable {R B C : Type*} [CommRing R] [Ring B] [Algebra R B] [Ring C] [Algebra R C] {e : B}
  {π : B →ₐ[R] C} (hπ : Function.Surjective π) (hker : ∀ b, π b = 0 ↔ e * b = 0)
include hπ hker

/-- A block is a direct summand. -/
theorem exists_section_of_block (he : e * e = e) :
    ∃ ι : C →ₗ[R] B, (∀ b, ι (π b) = e * b) ∧ ∀ c, π (ι c) = c := by
  have h1 (a b : B) (h : π a = π b) : e * a = e * b := by
    rw [← sub_eq_zero, ← mul_sub, ← hker, map_sub, h, sub_self]
  have hs (b : B) : e * Function.surjInv hπ (π b) = e * b := h1 _ _ (Function.surjInv_eq hπ _)
  have he1 : π e = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub, hker, mul_sub, he, mul_one, sub_self]
  refine ⟨{ toFun := fun c => e * Function.surjInv hπ c
            map_add' := fun c d => ?_
            map_smul' := fun r c => ?_ }, hs, fun c => ?_⟩
  · rw [← mul_add]
    exact h1 _ _ (by simp only [map_add, Function.surjInv_eq hπ])
  · rw [RingHom.id_apply, ← mul_smul_comm]
    exact h1 _ _ (by simp only [map_smul, Function.surjInv_eq hπ])
  · change π (e * Function.surjInv hπ c) = c
    rw [map_mul, he1, one_mul, Function.surjInv_eq hπ]

omit hker in
/-- A module over a quotient of a ring is projective if it is projective over the ring. -/
theorem projective_of_surjective {M : Type*} [AddCommGroup M] [Module B M] [Module C M]
    (hM : ∀ b (m : M), b • m = π b • m) [Module.Projective B M] : Module.Projective C M := by
  refine .of_lifting_property'' fun f hf => ?_
  let _ : Module B (M →₀ C) := Module.compHom _ π.toRingHom
  have hB (b : B) (x : M →₀ C) : b • x = π b • x := rfl
  let f' : (M →₀ C) →ₗ[B] M :=
    { toFun := f, map_add' := map_add f, map_smul' := fun b x => by simp [hB, hM] }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f' LinearMap.id hf
  refine ⟨{ toFun := s, map_add' := map_add s, map_smul' := fun c m => ?_ },
    LinearMap.ext fun m => LinearMap.congr_fun hs m⟩
  obtain ⟨b, rfl⟩ := hπ c
  rw [← hM, map_smul, hB, RingHom.id_apply]

omit hker in
/-- If the lattices over an algebra are projective, so are the lattices over its quotients. -/
theorem projective_of_block
    (hB : ∀ (M : Type u) [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
      [Module.Finite R M] [Module.Projective R M], Module.Projective B M)
    (M : Type u) [AddCommGroup M] [Module C M] [Module R M] [IsScalarTower R C M]
    [Module.Finite R M] [Module.Projective R M] : Module.Projective C M := by
  let _ : Module B M := Module.compHom _ π.toRingHom
  have h (b : B) (x : M) : b • x = π b • x := rfl
  have : IsScalarTower R B M := ⟨fun r b x => by simp [h]⟩
  have := hB M
  exact projective_of_surjective hπ h

omit hker in
/-- The base change of the map onto a block is surjective. -/
theorem surjective_map_of_block (S : Type*) [CommRing S] [Algebra R S] :
    Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S) π) := fun x => by
  induction x with
  | zero => exact ⟨0, map_zero _⟩
  | tmul s c =>
    obtain ⟨b, rfl⟩ := hπ c
    exact ⟨s ⊗ₜ b, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

/-- **Blocks go with base change.** -/
theorem map_eq_zero_iff_of_block (he : e * e = e) (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] B) : Algebra.TensorProduct.map (AlgHom.id S S) π x = 0 ↔ 1 ⊗ₜ e * x = 0 := by
  obtain ⟨ι, hι, hι'⟩ := exists_section_of_block hπ hker he
  let j : S ⊗[R] C →ₗ[R] S ⊗[R] B := ι.lTensor S
  have h1 (x : S ⊗[R] B) : j (Algebra.TensorProduct.map (AlgHom.id S S) π x) = 1 ⊗ₜ e * x := by
    induction x with
    | zero => simp
    | tmul s b => simp [j, hι]
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  have h2 : Algebra.TensorProduct.map (AlgHom.id S S) π (1 ⊗ₜ e) = 1 := by
    have he1 : π e = 1 := by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, hker, mul_sub, he, mul_one, sub_self]
    simp [he1, Algebra.TensorProduct.one_def]
  refine ⟨fun h => by rw [← h1, h, map_zero], fun h => ?_⟩
  rw [← one_mul (Algebra.TensorProduct.map _ _ x), ← h2, ← map_mul, h, map_zero]

/-- An automorphism that fixes the idempotent acts on the block. -/
theorem exists_ringEquiv_of_block (θ : B ≃+* B) (hθ : θ e = e) :
    ∃ η : C ≃+* C, ∀ b, η (π b) = π (θ b) := by
  have key (θ : B ≃+* B) (hθ : θ e = e) (a b : B) (h : π a = π b) : π (θ a) = π (θ b) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hker]
    nth_rw 1 [← hθ]
    rw [← map_mul, (hker _).1 (by rw [map_sub, h, sub_self]), map_zero]
  have hs (c : C) : π (Function.surjInv hπ c) = c := Function.surjInv_eq hπ c
  have hθ' : θ.symm e = e := θ.symm_apply_eq.2 hθ.symm
  have h1 (b : B) : π (θ (Function.surjInv hπ (π b))) = π (θ b) := key θ hθ _ _ (hs _)
  refine ⟨{ toFun := fun c => π (θ (Function.surjInv hπ c))
            invFun := fun c => π (θ.symm (Function.surjInv hπ c))
            left_inv := fun c => ?_
            right_inv := fun c => ?_
            map_mul' := fun c d => ?_
            map_add' := fun c d => ?_ }, h1⟩
  · refine (key θ.symm hθ' _ _ (hs _)).trans ?_
    rw [θ.symm_apply_apply, hs]
  · refine (key θ hθ _ _ (hs _)).trans ?_
    rw [θ.apply_symm_apply, hs]
  · obtain ⟨c, rfl⟩ := hπ c
    obtain ⟨d, rfl⟩ := hπ d
    rw [← map_mul, h1, h1, h1, map_mul, map_mul]
  · obtain ⟨c, rfl⟩ := hπ c
    obtain ⟨d, rfl⟩ := hπ d
    rw [← map_add, h1, h1, h1, map_add, map_add]

end

/-- **Torsion modulo twisted commutators comes from the blocks that stay where they are**, for an
automorphism that permutes the blocks. -/
theorem mem_twistedCommutators_of_permuted_blocks {R S B ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Ring B] [Algebra R B] [Fintype ι] {e : ι → B}
    (he : CompleteOrthogonalIdempotents e) (hc : ∀ i b, e i * b = b * e i)
    {C : ι → Type*} [∀ i, Ring (C i)] [∀ i, Algebra R (C i)] (π : ∀ i, B →ₐ[R] C i)
    (hπ : ∀ i, Function.Surjective (π i)) (hker : ∀ i b, π i b = 0 ↔ e i * b = 0)
    (θ : S ⊗[R] B ≃+* S ⊗[R] B) (σ : Equiv.Perm ι) (hθ : ∀ i, θ (1 ⊗ₜ e i) = 1 ⊗ₜ e (σ i)) {r : S}
    (h : ∀ i, σ i = i → ∀ η : S ⊗[R] C i ≃+* S ⊗[R] C i,
      (∀ x, η (Algebra.TensorProduct.map (AlgHom.id S S) (π i) x) =
        Algebra.TensorProduct.map (AlgHom.id S S) (π i) (θ x)) →
      ∀ b, r • b ∈ twistedCommutators S (η : S ⊗[R] C i →+* S ⊗[R] C i) →
        b ∈ twistedCommutators S (η : S ⊗[R] C i →+* S ⊗[R] C i))
    {x : S ⊗[R] B} (hx : r • x ∈ twistedCommutators S (θ : S ⊗[R] B →+* S ⊗[R] B)) :
    x ∈ twistedCommutators S (θ : S ⊗[R] B →+* S ⊗[R] B) := by
  have hcS (i : ι) (a : S ⊗[R] B) : 1 ⊗ₜ e i * a = a * 1 ⊗ₜ e i := by
    induction a with
    | zero => simp
    | tmul s b => simp [hc]
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  have hS (i : ι) := surjective_map_of_block (hπ i) S
  have hkerS (i : ι) := map_eq_zero_iff_of_block (hπ i) (hker i) (he.idem i) S
  refine mem_twistedCommutators_of_blocks (S := S) (A := S ⊗[R] B) (B := fun i => S ⊗[R] C i)
    (e := fun i => (1 : S) ⊗ₜ[R] e i) hcS
    (by rw [← TensorProduct.tmul_sum, he.complete, Algebra.TensorProduct.one_def])
    (fun i => Algebra.TensorProduct.map (AlgHom.id S S) (π i)) hS
    (fun i a => (hkerS i a).1) (fun i => ?_) hx
  obtain hi | hi := eq_or_ne (σ i) i
  · obtain ⟨η, hη⟩ := exists_ringEquiv_of_block (hS i) (hkerS i) θ (by rw [hθ, hi])
    exact .inr ⟨by rw [RingHom.coe_coe, hθ, hi], η, fun a => (hη a).symm, h i hi η hη⟩
  · have hi' : σ.symm i ≠ i := fun h => hi (by nth_rw 1 [← h]; exact σ.apply_symm_apply i)
    refine .inl ⟨1 ⊗ₜ e (σ.symm i), hcS _, ?_, ?_⟩
    · rw [RingHom.coe_coe, hθ, σ.apply_symm_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        (he.idem i).eq]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, he.ortho hi', TensorProduct.tmul_zero]

end FurtherNotions.TorusCentre
