/-
Homomorphisms from a quantum torus to its fractions that have finite order on generators.
-/
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.QuantumTorus.NonnegMonomial

/-!
# Periodic homomorphisms of quantum tori

A homomorphism from a quantum torus to its skew field of fractions that permutes elements, with
cycles of length four, extends to an automorphism of the skew field if enough monomials are
polynomials in these elements.

## Main results

* `FurtherTheorems.SLnNaturality.exists_mul_e_mem`: monomials as common denominators.
* `FurtherTheorems.SLnNaturality.exists_algEquiv_of_periodic`: the automorphism.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein QuantumTorus FractionField

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- If the monomials in a subalgebra generate the lattice, then every element has a multiple by such
a monomial in the subalgebra. -/
theorem exists_mul_e_mem {B : Subalgebra R (QuantumTorus R q ω)}
    (hB : AddSubgroup.closure {a | e q ω a ∈ B} = ⊤) (t : QuantumTorus R q ω) :
    ∃ a, e q ω a ∈ B ∧ t * e q ω a ∈ B := by
  have hadd : ∀ {a b}, e q ω a ∈ B → e q ω b ∈ B → e q ω (a + b) ∈ B := fun ha hb => by
    rw [e_add]
    exact B.smul_mem (B.mul_mem ha hb) _
  have hdiff : ∀ a, ∃ b, e q ω b ∈ B ∧ e q ω (a + b) ∈ B := by
    let G : AddSubgroup Λ :=
      { carrier := {a | ∃ b, e q ω b ∈ B ∧ e q ω (a + b) ∈ B}
        zero_mem' := ⟨0, by rw [e_zero]; exact one_mem B, by rw [zero_add, e_zero]; exact one_mem B⟩
        add_mem' := by
          rintro a a' ⟨b, hb, hab⟩ ⟨b', hb', hab'⟩
          refine ⟨b + b', hadd hb hb', ?_⟩
          rw [add_add_add_comm]
          exact hadd hab hab'
        neg_mem' := by
          rintro a ⟨b, hb, hab⟩
          exact ⟨a + b, hab, by rwa [neg_add_cancel_left]⟩ }
    have hG : G = ⊤ := top_unique (hB ▸ (AddSubgroup.closure_le G).2 fun a ha =>
      ⟨0, by rw [e_zero]; exact one_mem B, by rw [add_zero]; exact ha⟩)
    exact fun a => (show a ∈ G from hG ▸ AddSubgroup.mem_top a)
  have ht : t ∈ Submodule.span R (Set.range (e q ω : Λ → QuantumTorus R q ω)) := by
    rw [span_e]
    exact Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, rfl⟩ := ht
    obtain ⟨b, hb, hab⟩ := hdiff a
    exact ⟨b, hb, by rw [e_mul_e]; exact B.smul_mem hab _⟩
  | zero => exact ⟨0, by rw [e_zero]; exact one_mem B, by rw [zero_mul]; exact zero_mem B⟩
  | add t u _ _ ht hu =>
    obtain ⟨a, ha, hta⟩ := ht
    obtain ⟨b, hb, hub⟩ := hu
    refine ⟨a + b, hadd ha hb, ?_⟩
    rw [add_mul]
    refine B.add_mem ?_ ?_
    · rw [e_add, mul_smul_comm, ← mul_assoc]
      exact B.smul_mem (B.mul_mem hta hb) _
    · rw [add_comm a b, e_add, mul_smul_comm, ← mul_assoc]
      exact B.smul_mem (B.mul_mem hub ha) _
  | smul c t _ ht =>
    obtain ⟨a, ha, hta⟩ := ht
    exact ⟨a, ha, by rw [smul_mul_assoc]; exact B.smul_mem hta c⟩

variable [IsDomain R] [UniqueSums Λ]

/-- The elements that a homomorphism to the fractions permutes with period four. -/
def periodic (φ : QuantumTorus R q ω →ₐ[R] FractionField R q ω) :
    Subalgebra R (QuantumTorus R q ω) where
  carrier := {x | ∃ x₁ x₂ x₃, φ x = toFractionField q ω x₁ ∧ φ x₁ = toFractionField q ω x₂ ∧
    φ x₂ = toFractionField q ω x₃ ∧ φ x₃ = toFractionField q ω x}
  mul_mem' := by
    rintro x y ⟨x₁, x₂, x₃, h1, h2, h3, h4⟩ ⟨y₁, y₂, y₃, g1, g2, g3, g4⟩
    exact ⟨x₁ * y₁, x₂ * y₂, x₃ * y₃, by rw [map_mul, map_mul, h1, g1],
      by rw [map_mul, map_mul, h2, g2], by rw [map_mul, map_mul, h3, g3],
      by rw [map_mul, map_mul, h4, g4]⟩
  add_mem' := by
    rintro x y ⟨x₁, x₂, x₃, h1, h2, h3, h4⟩ ⟨y₁, y₂, y₃, g1, g2, g3, g4⟩
    exact ⟨x₁ + y₁, x₂ + y₂, x₃ + y₃, by rw [map_add, map_add, h1, g1],
      by rw [map_add, map_add, h2, g2], by rw [map_add, map_add, h3, g3],
      by rw [map_add, map_add, h4, g4]⟩
  algebraMap_mem' r := ⟨algebraMap R _ r, algebraMap R _ r, algebraMap R _ r, by
    simp only [AlgHom.commutes, and_self]⟩

/-- **The automorphism of a periodic homomorphism.** -/
theorem exists_algEquiv_of_periodic (φ : QuantumTorus R q ω →ₐ[R] FractionField R q ω)
    (h : AddSubgroup.closure {a | e q ω a ∈ periodic φ} = ⊤) :
    ∃ ρ : FractionField R q ω ≃ₐ[R] FractionField R q ω,
      (∀ x, ρ (toFractionField q ω x) = φ x) ∧ ∀ x, ρ (ρ (ρ (ρ x))) = x := by
  have h0 : ∀ {x y : QuantumTorus R q ω}, φ x = toFractionField q ω y → x = 0 → y = 0 :=
    fun {x y} hxy hx => by
      rw [hx, map_zero] at hxy
      exact toFractionField_eq_zero_iff.1 hxy.symm
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun t ht => ?_
    obtain ⟨a, -, x₁, x₂, x₃, h1, h2, h3, h4⟩ := exists_mul_e_mem h t
    rw [map_mul, ht, zero_mul] at h1
    have h5 := h0 h4 (h0 h3 (h0 h2 (toFractionField_eq_zero_iff.1 h1.symm)))
    exact ((isUnit_e a).mul_left_eq_zero).1 h5
  let ρ := lift φ hφ
  have hρ : ∀ x, ρ (toFractionField q ω x) = φ x := lift_toFractionField φ hφ
  have h4 : (ρ.comp ρ).comp (ρ.comp ρ) = AlgHom.id R _ := by
    let E := AlgHom.equalizer ((ρ.comp ρ).comp (ρ.comp ρ)) (AlgHom.id R _)
    have hinv : ∀ x ∈ E, x⁻¹ ∈ E := fun x hx => by
      have hx' : ρ (ρ (ρ (ρ x))) = x := hx
      show ρ (ρ (ρ (ρ x⁻¹))) = x⁻¹
      rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀, hx']
    have hE : ∀ a ∈ {a | e q ω a ∈ periodic φ},
        toFractionField q ω (e q ω a) ∈ E ∧ toFractionField q ω (e q ω (-a)) ∈ E := by
      rintro a ⟨x₁, x₂, x₃, h1, h2, h3, h4⟩
      have ha : toFractionField q ω (e q ω a) ∈ E := by
        show ρ (ρ (ρ (ρ (toFractionField q ω (e q ω a))))) = toFractionField q ω (e q ω a)
        rw [hρ, h1, hρ, h2, hρ, h3, hρ, h4]
      refine ⟨ha, ?_⟩
      have h5 := E.smul_mem (hinv _ ha) (((q ^ ω a a)⁻¹ : Rˣ) : R)
      rwa [inv_toFractionField_e, smul_smul, Units.inv_mul, one_smul] at h5
    have hT : E = ⊤ := eq_top_of_inv_mem E
      (fun a => toFractionField_mem_of_closure E _ h hE (e q ω a)) hinv
    exact AlgHom.ext fun x => (hT ▸ Algebra.mem_top : x ∈ E)
  refine ⟨AlgEquiv.ofAlgHom ρ (ρ.comp (ρ.comp ρ)) ?_ ?_, hρ, fun x => DFunLike.congr_fun h4 x⟩
  · exact h4
  · exact h4

end FurtherTheorems.SLnNaturality
