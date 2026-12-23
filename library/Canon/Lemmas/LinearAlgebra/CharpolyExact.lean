/-
Characteristic polynomials along exact sequences of finite dimensional vector spaces.
-/
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Exact.Basic

/-!
# Characteristic polynomials along exact sequences

The characteristic polynomial is multiplicative along short exact sequences of finite
dimensional vector spaces with compatible endomorphisms, hence its alternating product along a
longer exact sequence is `1`.  This file proves the statement for short exact sequences, for a
sequence that is exact at one term (in terms of the endomorphisms induced on the images of the
two maps), and for exact sequences with five terms.

## Main results

* `LinearMap.charpoly_eq_mul_of_exact`: for `0 → A → B → C → 0`, the characteristic polynomial
  on `B` is the product of those on `A` and `C`.
* `LinearMap.charpoly_eq_mul_of_exact_range`: for `A → B → C` exact at `B`, the characteristic
  polynomial on `B` is the product of those on the image of `A` in `B` and on the image of `B`
  in `C`.
* `LinearMap.charpoly_mul_mul_eq_mul_of_exact`: for `0 → A₁ → A₂ → A₃ → A₄ → A₅ → 0`, the
  product of the characteristic polynomials on `A₁`, `A₃`, `A₅` is the product of those on
  `A₂`, `A₄`.
* `Module.Finite.of_exact_ends`: the middle term of an exact sequence of vector spaces with finite
  dimensional ends is finite dimensional.
-/

open Module

namespace LinearMap

variable {k : Type*} [Field k]

section Triangular

variable {A C : Type*} [AddCommGroup A] [Module k A] [Module.Finite k A] [AddCommGroup C]
  [Module k C] [Module.Finite k C]

/-- The characteristic polynomial of the endomorphism `(a, c) ↦ (fA a + φ c, fC c)` of a product
of two finite dimensional vector spaces is the product of those of `fA` and `fC`. -/
theorem charpoly_prod_coprod_comp_snd (fA : A →ₗ[k] A) (fC : C →ₗ[k] C) (φ : C →ₗ[k] A) :
    ((fA.coprod φ).prod (fC ∘ₗ LinearMap.snd k A C)).charpoly = fA.charpoly * fC.charpoly := by
  classical
  let bA := Module.Free.chooseBasis k A
  let bC := Module.Free.chooseBasis k C
  have hM : toMatrix (bA.prod bC) (bA.prod bC) ((fA.coprod φ).prod (fC ∘ₗ LinearMap.snd k A C)) =
      Matrix.fromBlocks (toMatrix bA bA fA) (toMatrix bC bA φ) 0 (toMatrix bC bC fC) := by
    ext (i | i) (j | j) <;> simp [toMatrix]
  rw [← charpoly_toMatrix fA bA, ← charpoly_toMatrix fC bC,
    ← charpoly_toMatrix ((fA.coprod φ).prod (fC ∘ₗ LinearMap.snd k A C)) (bA.prod bC), hM,
    Matrix.charpoly_fromBlocks_zero₂₁]

end Triangular

section Exact

variable {A B C : Type*} [AddCommGroup A] [Module k A] [Module.Finite k A] [AddCommGroup B]
  [Module k B] [Module.Finite k B] [AddCommGroup C] [Module k C] [Module.Finite k C]

/-- **The characteristic polynomial is multiplicative along short exact sequences.**  Let
`0 → A → B → C → 0` be a short exact sequence of finite dimensional vector spaces, with
endomorphisms `fA`, `fB`, `fC` that commute with the two maps.  Then the characteristic
polynomial of `fB` is the product of those of `fA` and `fC`. -/
theorem charpoly_eq_mul_of_exact (fA : A →ₗ[k] A) (fB : B →ₗ[k] B) (fC : C →ₗ[k] C)
    (i : A →ₗ[k] B) (p : B →ₗ[k] C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (hiA : ∀ a, i (fA a) = fB (i a)) (hpB : ∀ b, p (fB b) = fC (p b)) :
    fB.charpoly = fA.charpoly * fC.charpoly := by
  obtain ⟨σ, hσ⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  have hσ' : ∀ c, p (σ c) = c := fun c => congrArg (fun f : C →ₗ[k] C => f c) hσ
  -- the defect of the section with respect to the endomorphisms, as a map to `A`
  have hmem : ∀ c, fB (σ c) - σ (fC c) ∈ LinearMap.range i := by
    intro c
    rw [LinearMap.mem_range]
    refine (hex _).1 ?_
    rw [map_sub, hpB, hσ', hσ', sub_self]
  let φ : C →ₗ[k] A := (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range i) (fB ∘ₗ σ - σ ∘ₗ fC) hmem
  have hφ : ∀ c, i (φ c) = fB (σ c) - σ (fC c) := by
    intro c
    have h1 := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective i hi)
      (LinearMap.codRestrict (LinearMap.range i) (fB ∘ₗ σ - σ ∘ₗ fC) hmem c)
    exact congrArg Subtype.val h1
  -- the isomorphism `A × C ≃ B`
  have hbij : Function.Bijective (i.coprod σ) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, c⟩ h
      rw [LinearMap.coprod_apply] at h
      have hc : c = 0 := by
        have h1 := congrArg p h
        rwa [map_add, hσ', (hex (i a)).2 ⟨a, rfl⟩, zero_add, map_zero] at h1
      subst hc
      rw [map_zero, add_zero] at h
      have ha : a = 0 := hi (h.trans (map_zero i).symm)
      rw [ha]
      rfl
    · intro b
      obtain ⟨a, ha⟩ := (hex (b - σ (p b))).1 (by rw [map_sub, hσ', sub_self])
      exact ⟨(a, p b), by rw [LinearMap.coprod_apply, ha, sub_add_cancel]⟩
  let e : (A × C) ≃ₗ[k] B := LinearEquiv.ofBijective (i.coprod σ) hbij
  have hconj : e.conj ((fA.coprod φ).prod (fC ∘ₗ LinearMap.snd k A C)) = fB := by
    apply LinearMap.ext
    intro b
    obtain ⟨⟨a, c⟩, rfl⟩ := e.surjective b
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change i (fA a + φ c) + σ (fC c) = fB (i a + σ c)
    rw [map_add, hφ, hiA, map_add]
    abel
  rw [← hconj, LinearEquiv.charpoly_conj, charpoly_prod_coprod_comp_snd]

end Exact

section Range

variable {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C]

/-- **The characteristic polynomial at an exact term.**  Let `A → B → C` be exact at the finite
dimensional vector space `B`, with endomorphisms `tB` of `B` and `tC` of `C` that commute with the
second map and preserve the images of the two maps.  Then the characteristic polynomial of `tB`
is the product of those of the endomorphisms induced on the image of `A` in `B` and on the image
of `B` in `C`. -/
theorem charpoly_eq_mul_of_exact_range [Module.Finite k B] [Module.Finite k C]
    (tB : B →ₗ[k] B) (tC : C →ₗ[k] C) (f : A →ₗ[k] B)
    (g : B →ₗ[k] C) (hex : Function.Exact f g)
    (hB : ∀ b ∈ LinearMap.range f, tB b ∈ LinearMap.range f)
    (hC : ∀ c ∈ LinearMap.range g, tC c ∈ LinearMap.range g) (hg : ∀ b, g (tB b) = tC (g b)) :
    tB.charpoly = (tB.restrict hB).charpoly * (tC.restrict hC).charpoly := by
  refine charpoly_eq_mul_of_exact (tB.restrict hB) tB (tC.restrict hC)
    (LinearMap.range f).subtype g.rangeRestrict (Submodule.injective_subtype _)
    g.surjective_rangeRestrict ?_ (fun a => rfl) (fun b => Subtype.ext (hg b))
  intro b
  constructor
  · intro h
    have h1 : g b = 0 := congrArg Subtype.val h
    exact ⟨⟨b, LinearMap.mem_range.2 ((hex b).1 h1)⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((hex _).2 (LinearMap.mem_range.1 x.2))

/-- The endomorphism induced on the image of a surjective map is conjugate to the endomorphism of
the target: they have the same characteristic polynomial. -/
theorem charpoly_restrict_range_of_surjective [Module.Finite k B] (tB : B →ₗ[k] B)
    (f : A →ₗ[k] B) (hf : Function.Surjective f)
    (hB : ∀ b ∈ LinearMap.range f, tB b ∈ LinearMap.range f) :
    (tB.restrict hB).charpoly = tB.charpoly := by
  let e : LinearMap.range f ≃ₗ[k] B := LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hf)
  have hconj : e.conj (tB.restrict hB) = tB := by
    apply LinearMap.ext
    intro b
    obtain ⟨x, rfl⟩ := e.surjective b
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  calc (tB.restrict hB).charpoly = (e.conj (tB.restrict hB)).charpoly :=
        (LinearEquiv.charpoly_conj e _).symm
    _ = tB.charpoly := by rw [hconj]

/-- The endomorphism induced on the image of an injective map that commutes with endomorphisms
`tA` of the source and `tB` of the target is conjugate to `tA`: they have the same
characteristic polynomial. -/
theorem charpoly_restrict_range_of_injective [Module.Finite k A] [Module.Finite k B]
    (tA : A →ₗ[k] A) (tB : B →ₗ[k] B) (f : A →ₗ[k] B) (hf : Function.Injective f)
    (hft : ∀ a, f (tA a) = tB (f a)) (hB : ∀ b ∈ LinearMap.range f, tB b ∈ LinearMap.range f) :
    (tB.restrict hB).charpoly = tA.charpoly := by
  let e : A ≃ₗ[k] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hconj : e.conj tA = tB.restrict hB := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (hft a)
  rw [← hconj, LinearEquiv.charpoly_conj]

end Range

section FiveTerm

variable {A₁ A₂ A₃ A₄ A₅ : Type*} [AddCommGroup A₁] [Module k A₁] [Module.Finite k A₁]
  [AddCommGroup A₂] [Module k A₂] [Module.Finite k A₂] [AddCommGroup A₃] [Module k A₃]
  [Module.Finite k A₃] [AddCommGroup A₄] [Module k A₄] [Module.Finite k A₄] [AddCommGroup A₅]
  [Module k A₅] [Module.Finite k A₅]

/-- **Characteristic polynomials along an exact sequence with five terms.**  Let
`0 → A₁ → A₂ → A₃ → A₄ → A₅ → 0` be an exact sequence of finite dimensional vector spaces with
endomorphisms `t₁, …, t₅` that commute with its maps.  Then the product of the characteristic
polynomials of `t₁`, `t₃`, `t₅` equals the product of those of `t₂`, `t₄`. -/
theorem charpoly_mul_mul_eq_mul_of_exact (t₁ : A₁ →ₗ[k] A₁) (t₂ : A₂ →ₗ[k] A₂)
    (t₃ : A₃ →ₗ[k] A₃) (t₄ : A₄ →ₗ[k] A₄) (t₅ : A₅ →ₗ[k] A₅) (f₁ : A₁ →ₗ[k] A₂)
    (f₂ : A₂ →ₗ[k] A₃) (f₃ : A₃ →ₗ[k] A₄) (f₄ : A₄ →ₗ[k] A₅) (h₁ : Function.Injective f₁)
    (h₁₂ : Function.Exact f₁ f₂) (h₂₃ : Function.Exact f₂ f₃) (h₃₄ : Function.Exact f₃ f₄)
    (h₄ : Function.Surjective f₄) (c₁ : ∀ x, f₁ (t₁ x) = t₂ (f₁ x))
    (c₂ : ∀ x, f₂ (t₂ x) = t₃ (f₂ x)) (c₃ : ∀ x, f₃ (t₃ x) = t₄ (f₃ x))
    (c₄ : ∀ x, f₄ (t₄ x) = t₅ (f₄ x)) :
    t₁.charpoly * t₃.charpoly * t₅.charpoly = t₂.charpoly * t₄.charpoly := by
  have hR₁ : ∀ b ∈ LinearMap.range f₁, t₂ b ∈ LinearMap.range f₁ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨t₁ x, c₁ x⟩
  have hR₂ : ∀ b ∈ LinearMap.range f₂, t₃ b ∈ LinearMap.range f₂ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨t₂ x, c₂ x⟩
  have hR₃ : ∀ b ∈ LinearMap.range f₃, t₄ b ∈ LinearMap.range f₃ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨t₃ x, c₃ x⟩
  have hR₄ : ∀ b ∈ LinearMap.range f₄, t₅ b ∈ LinearMap.range f₄ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨t₄ x, c₄ x⟩
  rw [charpoly_eq_mul_of_exact_range t₂ t₃ f₁ f₂ h₁₂ hR₁ hR₂ c₂,
    charpoly_eq_mul_of_exact_range t₃ t₄ f₂ f₃ h₂₃ hR₂ hR₃ c₃,
    charpoly_eq_mul_of_exact_range t₄ t₅ f₃ f₄ h₃₄ hR₃ hR₄ c₄,
    charpoly_restrict_range_of_injective t₁ t₂ f₁ h₁ c₁ hR₁,
    charpoly_restrict_range_of_surjective t₅ f₄ h₄ hR₄]
  ring

end FiveTerm

end LinearMap

/-- The middle term of an exact sequence `A → B → C` of vector spaces with finite dimensional
ends is finite dimensional. -/
theorem Module.Finite.of_exact_ends {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
    [Module.Finite k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [Module.Finite k C] (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hex : Function.Exact f g) :
    Module.Finite k B := by
  have h1 : Module.Finite k (LinearMap.ker g) := by
    rw [LinearMap.exact_iff.1 hex]
    exact Module.Finite.range f
  have h2 : Module.Finite k (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
