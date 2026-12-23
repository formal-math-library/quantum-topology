/-
A representation with a fixed vector and no invariant form.
-/
import Mathlib.RepresentationTheory.FDRep

/-!
# A representation with a fixed vector and no invariant form

The group of the automorphisms of `ℚ²` that fix the vector `(0, 1)` acts on `ℚ²`.  There is a
non-zero morphism from the trivial representation to this one, and none in the other direction.

## Main results

* `FurtherTheory.FixedVector.exists_unit_hom_ne_zero`.
* `FurtherTheory.FixedVector.hom_unit_eq_zero`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheory.FixedVector

/-- The automorphisms of `ℚ²` that fix `(0, 1)`. -/
abbrev group : Subgroup ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)) :=
  MulAction.stabilizer ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)) ((0, 1) : ℚ × ℚ)

/-- Their action on `ℚ²`. -/
def rep : FDRep ℚ group :=
  FDRep.of ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp group.subtype :
    Representation ℚ group (ℚ × ℚ))

/-- The fixed vector is a morphism out of the trivial representation. -/
theorem exists_unit_hom_ne_zero : ∃ f : 𝟙_ (FDRep ℚ group) ⟶ rep, f ≠ 0 := by
  let φ := LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (0, 1)
  let f : 𝟙_ (FDRep ℚ group) ⟶ rep :=
    ⟨InducedCategory.homMk (ModuleCat.ofHom φ), fun g => by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      show φ x = g.1 (φ x)
      rw [LinearMap.toSpanSingleton_apply, map_smul, show g.1 (0, 1) = (0, 1) from g.2]⟩
  refine ⟨f, fun h => ?_⟩
  have h1 : φ 1 = 0 := congrArg (fun f : 𝟙_ (FDRep ℚ group) ⟶ rep => f.hom.hom.hom (1 : ℚ)) h
  simp [φ] at h1

/-- No form is invariant. -/
theorem hom_unit_eq_zero (f : rep ⟶ 𝟙_ (FDRep ℚ group)) : f = 0 := by
  let φ : ℚ × ℚ →ₗ[ℚ] ℚ := f.hom.hom.hom
  have hf : ∀ (g : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)), g (0, 1) = (0, 1) → ∀ v, φ (g v) = φ v :=
    fun g hg v => ConcreteCategory.congr_hom (f.comm (⟨g, hg⟩ : group)) v
  have h1 := hf (.skewProd (.smulOfNeZero ℚ ℚ 2 two_ne_zero) (.refl ℚ ℚ) 0) (by simp) (1, 0)
  have h2 := hf (.skewProd (.refl ℚ ℚ) (.refl ℚ ℚ) .id) (by simp) (1, 0)
  have e1 : φ (2, 0) = 2 * φ (1, 0) := by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e2 : φ (1, 1) = φ (1, 0) + φ (0, 1) := by
    rw [← map_add]
    simp
  simp only [LinearEquiv.skewProd_apply] at h1 h2
  norm_num at h1 h2
  have hφ : φ = 0 := by
    ext
    · simp
      linarith
    · simp
      linarith
  exact Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun ψ : ℚ × ℚ →ₗ[ℚ] ℚ => ψ x) hφ)

end FurtherTheory.FixedVector

end
