import Canon.Lemmas.GeometricCanonicalBasis.ConstantEnd
import Canon.Lemmas.GeometricCanonicalBasis.Line.PointHoms
import Canon.Lemmas.GeometricCanonicalBasis.LineClass.Basis
import Canon.Lemmas.GeometricCanonicalBasis.PointAdic
import Canon.Lemmas.GeometricCanonicalBasis.UnitEnd

/-!
# Bases of the cohomology over a point

Let `X` be a scheme over an algebraically closed field and `x` a class of degree `n` such that `1`
and `x` are a basis of the cohomology of `X`. Then every class of degree zero is a multiple of `1`,
and every class of degree `n` is a multiple of `x`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis.AdicComplex

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S X : Scheme.{u}} {n : ℤ}

/-- A class that is a basis together with `1` is not zero. -/
theorem IsClassBasis.ne_zero [Nonempty S] [PreconnectedSpace S] {q : X ⟶ S}
    {x : ShiftedHom (constant ℓ X) (constant ℓ X) n} (h : IsClassBasis q x) : x ≠ 0 := by
  rintro rfl
  have h₁ := congrArg Prod.snd ((h.bijective (add_zero n)).1
    (a₁ := (0, ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _))) (a₂ := (0, 0)) (by simp))
  exact one_ne_zero (α := End (constant ℓ S)) ((ShiftedHom.homEquiv (0 : ℤ) rfl).injective
    (h₁.trans (by simp [ShiftedHom.homEquiv, ShiftedHom.mk₀])))

variable {k : Type u} [Field k]

/-- The classes of degree zero of a point are the scalars. -/
theorem exists_eq_smul_one (b : ShiftedHom (constant ℓ (Spec (.of k))) (constant ℓ (Spec (.of k)))
    (0 : ℤ)) : ∃ a : PadicAlgCl ℓ, b = a • ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _) := by
  let F := DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ (Spec (.of k))) 0
  have : F.Linear (PadicAlgCl ℓ) := linear_lift ..
  obtain ⟨φ, rfl⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective b
  obtain ⟨ψ, rfl⟩ := (bijective_singleFunctor_map _ _).2 φ
  obtain ⟨a, rfl⟩ := exists_smul_id_eq ψ
  refine ⟨a, ?_⟩
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, ← ShiftedHom.mk₀_smul]
  rfl

variable [IsAlgClosed k] {q : X ⟶ Spec (.of k)} {x : ShiftedHom (constant ℓ X) (constant ℓ X) n}
  (h : IsClassBasis q x) (hn : n ≠ 0)

include h hn

/-- The classes of degree `n` are the multiples of `x`. -/
theorem IsClassBasis.exists_eq_smul (y : ShiftedHom (constant ℓ X) (constant ℓ X) n) :
    ∃ a : PadicAlgCl ℓ, y = a • x := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (h.bijective (add_zero n)).2 y
  obtain rfl : a = 0 := constant_hom_shift_eq_zero ℓ hn a
  obtain ⟨b, rfl⟩ := exists_eq_smul_one b
  exact ⟨b, by simp [pullbackClass_smul, pullbackClass_one, pullbackClass_zero]⟩

/-- The classes of degree zero are the multiples of `1`. -/
theorem IsClassBasis.exists_eq_smul_id (y : ShiftedHom (constant ℓ X) (constant ℓ X) (0 : ℤ)) :
    ∃ a : PadicAlgCl ℓ, y = a • ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (h.bijective (add_neg_cancel n)).2 y
  obtain rfl : b = 0 := constant_hom_shift_eq_zero ℓ (neg_ne_zero.2 hn) b
  obtain ⟨a, rfl⟩ := exists_eq_smul_one a
  exact ⟨a, by simp [pullbackClass_smul, pullbackClass_one, pullbackClass_zero]⟩

end ComparisonTheorems.GeometricCanonicalBasis.AdicComplex
