import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Polynomials in classes of degree two

Commuting endomorphisms of degree two of an object `L`, for instance the classes of line bundles,
and a morphism `E ⟶ L` give morphisms from `E` to the shifts of `L` for all polynomials.

## Main results

* `exists_polynomialAction`: the morphisms.
* `comp_polynomialAction`: compatibility with a morphism `L ⟶ L'`.
-/

universe v

open CategoryTheory MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {K : Type v} [Field K] {n : ℕ} {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [Linear K 𝒟]
  [HasShift 𝒟 ℤ] {E L L' : 𝒟}

open IsMulCommutative in
/-- Commuting endomorphisms of degree two of `L` and a morphism `u` from `E` to a shift of `L` give
morphisms for all polynomials. -/
theorem exists_polynomialAction (x : Fin n → ShiftedHom L L (2 : ℤ))
    (hx : ∀ a b, (x a).comp (x b) rfl = (x b).comp (x a) rfl) {m₀ : ℤ} (u : ShiftedHom E L m₀) :
    ∃ φ : MvPolynomial (Fin n) K →ₗ[K] ∀ m : ℤ, ShiftedHom E L m, φ 1 = Pi.single m₀ u ∧
      ∀ a f (m m' : ℤ) (e : 2 + m = m'), (φ f m).comp (x a) e = φ (X a * f) m' := by
  -- the action of a class on the morphisms of all degrees
  let T (a : Fin n) : Module.End K (∀ m : ℤ, ShiftedHom E L m) :=
    { toFun v m := (v (m - 2)).comp (x a) (add_sub_cancel 2 m)
      map_add' v v' := funext fun m => ShiftedHom.add_comp _ _ _ _
      map_smul' c v := funext fun m => ShiftedHom.smul_comp _ _ _ _ }
  have hT (a b : Fin n) : T a * T b = T b * T a := by
    refine LinearMap.ext fun v => funext fun m => ?_
    refine (ShiftedHom.comp_assoc _ _ _ _ rfl (by omega)).trans (Eq.trans ?_
      (ShiftedHom.comp_assoc _ _ _ _ rfl (by omega)).symm)
    rw [hx]
  have := Algebra.isMulCommutative_adjoin K (s := Set.range T) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hT a b)
  let ψ := aeval (R := K) (S₁ := Algebra.adjoin K (Set.range T)) fun a =>
    ⟨T a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  refine ⟨LinearMap.applyₗ (Pi.single m₀ u) ∘ₗ (Algebra.adjoin K (Set.range T)).val.toLinearMap ∘ₗ
    ψ.toLinearMap, by simp, fun a f m m' e => ?_⟩
  have h : ψ (X a * f) = ⟨T a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * ψ f := by rw [map_mul, aeval_X]
  obtain rfl : m = m' - 2 := by omega
  exact congr((($h : Module.End K _) (Pi.single m₀ u)) m').symm

/-- A morphism `L ⟶ L'` that is compatible with the endomorphisms of degree two is compatible with
the polynomials. -/
theorem comp_polynomialAction {x : Fin n → ShiftedHom L L (2 : ℤ)}
    {x' : Fin n → ShiftedHom L' L' (2 : ℤ)}
    {φ : MvPolynomial (Fin n) K →ₗ[K] ∀ m : ℤ, ShiftedHom E L m}
    {φ' : MvPolynomial (Fin n) K →ₗ[K] ∀ m : ℤ, ShiftedHom E L' m}
    (hφ : ∀ a f (m m' : ℤ) (e : 2 + m = m'), (φ f m).comp (x a) e = φ (X a * f) m')
    (hφ' : ∀ a f (m m' : ℤ) (e : 2 + m = m'), (φ' f m).comp (x' a) e = φ' (X a * f) m')
    (σ : Fin n → Fin n) (ρ : L ⟶ L') (h : ∀ a, x a ≫ ρ⟦(2 : ℤ)⟧' = ρ ≫ x' (σ a))
    (h₁ : ∀ m, φ 1 m ≫ ρ⟦m⟧' = φ' 1 m) (f : MvPolynomial (Fin n) K) (m : ℤ) :
    φ f m ≫ ρ⟦m⟧' = φ' (rename σ f) m := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C c =>
    rw [rename_C, ← mul_one (C c), ← smul_eq_C_mul, map_smul, map_smul, Pi.smul_apply,
      Pi.smul_apply, Linear.smul_comp, h₁]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, Preadditive.add_comp, hf, hg]
  | mul_X f a hf =>
    obtain ⟨m, rfl⟩ : ∃ m', m = 2 + m' := ⟨m - 2, by omega⟩
    rw [map_mul (rename σ), rename_X, mul_comm, mul_comm _ (X (σ a)), ← hφ a f m _ rfl,
      ← hφ' _ _ m _ rfl, ← hf, ← ShiftedHom.comp_mk₀ _ 0 rfl ρ, ← ShiftedHom.comp_mk₀ _ 0 rfl ρ,
      ShiftedHom.comp_assoc _ _ _ rfl (zero_add 2) (by omega), ShiftedHom.comp_mk₀, h,
      ← ShiftedHom.mk₀_comp 0 rfl ρ,
      ShiftedHom.comp_assoc _ _ _ (zero_add m) (add_zero 2) (by omega)]

end ComparisonTheorems.GeometricCanonicalBasis
