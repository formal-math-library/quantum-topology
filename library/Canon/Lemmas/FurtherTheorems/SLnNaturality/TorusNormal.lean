/-
Monomials normalise the fractions of a sublattice of a quantum torus.
-/
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict
import Canon.Lemmas.QuantumTorus.NonnegMonomial

/-!
# Fractions of a sublattice up to monomials

In the skew field of fractions of a quantum torus the monomials normalise the skew field of
fractions of every sublattice.  So a homomorphism that sends generating monomials to monomials, up
to fractions of the sublattice, does this with all monomials.

## Main results

* `FurtherTheorems.SLnNaturality.exists_semiconjBy_e`: the monomials normalise.
* `FurtherTheorems.SLnNaturality.exists_map_e`: values of homomorphisms on monomials.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein QuantumTorus FractionField

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ₀ Λ : Type*} [AddCommGroup Λ₀]
  [UniqueSums Λ₀] [AddCommGroup Λ] [UniqueSums Λ] {ω₀ : Λ₀ →+ Λ₀ →+ ℤ} {ω : Λ →+ Λ →+ ℤ}
  {φ : Λ₀ →+ Λ} (h : ∀ a b, ω (φ a) (φ b) = ω₀ a b) (hφ : Function.Injective φ)

/-- **The monomials normalise the fractions of a sublattice.** -/
theorem exists_semiconjBy_e (x : Λ) (c : FractionField R q ω₀) :
    ∃ c', SemiconjBy (toFractionField q ω (e q ω x)) (mapLattice φ h hφ c)
      (mapLattice φ h hφ c') := by
  let j := mapLattice (R := R) (q := q) φ h hφ
  let S : Subalgebra R (FractionField R q ω₀) :=
    { carrier := {c | ∃ c', SemiconjBy (toFractionField q ω (e q ω x)) (j c) (j c')}
      mul_mem' := by
        rintro a b ⟨a', ha⟩ ⟨b', hb⟩
        exact ⟨a' * b', by rw [map_mul, map_mul]; exact ha.mul_right hb⟩
      add_mem' := by
        rintro a b ⟨a', ha⟩ ⟨b', hb⟩
        exact ⟨a' + b', by rw [map_add, map_add]; exact ha.add_right hb⟩
      algebraMap_mem' := fun r => ⟨algebraMap R _ r, by
        rw [AlgHom.commutes]
        exact (Algebra.commutes r _).symm⟩ }
  have hS : S = ⊤ := eq_top_of_inv_mem S
    (fun a => ⟨((q ^ (ω x (φ a) - ω (φ a) x) : Rˣ) : R) • toFractionField q ω₀ (e q ω₀ a), by
      rw [map_smul, mapLattice_toFractionField_e, SemiconjBy, smul_mul_assoc, ← map_mul, ← map_mul,
        ← map_smul, e_mul_e_comm]⟩)
    fun a ⟨a', ha⟩ => ⟨a'⁻¹, by rw [map_inv₀, map_inv₀]; exact ha.inv_right₀⟩
  exact (hS ▸ Algebra.mem_top : c ∈ S)

variable {q' : Rˣ} {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- **Homomorphisms that send monomials to monomials** up to fractions of a sublattice. -/
theorem exists_map_e (Ψ : FractionField R q' ω' →ₐ[R] FractionField R q ω) {s : Set Λ'}
    (hs : AddSubgroup.closure s = ⊤) (G : AddSubgroup (Λ' × Λ))
    (hG : ∀ a ∈ s, ∃ x, (a, x) ∈ G ∧ ∃ c, Ψ (toFractionField q' ω' (e q' ω' a)) =
      mapLattice φ h hφ c * toFractionField q ω (e q ω x)) (a : Λ') :
    ∃ x, (a, x) ∈ G ∧ ∃ c, Ψ (toFractionField q' ω' (e q' ω' a)) =
      mapLattice φ h hφ c * toFractionField q ω (e q ω x) := by
  let j := mapLattice (R := R) (q := q) φ h hφ
  let P : FractionField R q ω → Λ → Prop := fun u x => ∃ c, u = j c * toFractionField q ω (e q ω x)
  have hsmul : ∀ (r : R) {u x}, P u x → P (r • u) x := fun r _ _ ⟨c, hc⟩ =>
    ⟨r • c, by rw [hc, map_smul, smul_mul_assoc]⟩
  have hmul : ∀ {u v x y}, P u x → P v y → P (u * v) (x + y) := by
    rintro _ _ x y ⟨c, rfl⟩ ⟨d, rfl⟩
    obtain ⟨d', hd⟩ := exists_semiconjBy_e h hφ x d
    refine ⟨((q ^ ω x y : Rˣ) : R) • (c * d'), ?_⟩
    rw [map_smul, map_mul, smul_mul_assoc, ← mul_smul_comm, ← toFractionField_e_mul, mul_assoc,
      ← mul_assoc _ (j d), hd.eq, mul_assoc, mul_assoc]
  have hinv : ∀ {u x}, P u x → P u⁻¹ (-x) := by
    rintro _ x ⟨c, rfl⟩
    obtain ⟨c', hc⟩ := exists_semiconjBy_e h hφ (-x) c⁻¹
    refine ⟨((q ^ ω x x : Rˣ) : R) • c', ?_⟩
    rw [mul_inv_rev, inv_toFractionField_e, ← map_inv₀, smul_mul_assoc, hc.eq, map_smul,
      smul_mul_assoc]
  let L : AddSubgroup Λ' :=
    { carrier := {a | ∃ x, (a, x) ∈ G ∧ P (Ψ (toFractionField q' ω' (e q' ω' a))) x}
      zero_mem' := ⟨0, zero_mem G, 1, by simp only [e_zero, map_one, one_mul]⟩
      add_mem' := by
        rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
        refine ⟨x + y, add_mem hx hy, ?_⟩
        rw [e_add, map_smul, map_smul, map_mul, map_mul]
        exact hsmul _ (hmul ha hb)
      neg_mem' := by
        rintro a ⟨x, hx, ha⟩
        refine ⟨-x, neg_mem hx, ?_⟩
        have h1 := hsmul (((q' ^ ω' a a)⁻¹ : Rˣ) : R) (hinv ha)
        rwa [← map_inv₀, inv_toFractionField_e, map_smul, smul_smul, Units.inv_mul,
          one_smul] at h1 }
  have hL : L = ⊤ := top_unique (hs ▸ (AddSubgroup.closure_le L).2 hG)
  exact (hL ▸ AddSubgroup.mem_top a : a ∈ L)

end FurtherTheorems.SLnNaturality
