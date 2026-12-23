/-
Lifts to `SL(2, ℂ)` of homomorphisms to `PSL(2, ℂ)`, and the pleated surfaces that they carry.
-/
import Canon.Hyperbolic.PleatedSurface
import Canon.Lemmas.Hyperbolic.PleatedSurface
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Lifts of homomorphisms to `PSL(2, ℂ)`

Two matrices of `SL(2, ℂ)` have the same class in `PSL(2, ℂ)` exactly when they are equal or
opposite, and then they act in the same way on hyperbolic space.  Hence two homomorphisms to
`SL(2, ℂ)` with the same composite to `PSL(2, ℂ)` carry the same pleated surfaces.  Every
homomorphism from a free group or from an infinite cyclic group to `PSL(2, ℂ)` lifts to
`SL(2, ℂ)`.
-/

universe u

namespace Hyperbolic

namespace Pleated

open Matrix UpperHalfSpace

/-- Two matrices of `SL(2, ℂ)` have the same class in `PSL(2, ℂ)` if and only if they are equal
or opposite. -/
theorem coe_eq_coe_iff (g h : SpecialLinearGroup (Fin 2) ℂ) :
    (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = h ↔ h = g ∨ h = -g := by
  rw [QuotientGroup.eq, SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, hscalar⟩
    have hr2 : r = 1 ∨ r = -1 := by
      have h2 : r ^ 2 = 1 := by simpa using hr
      exact sq_eq_one_iff.mp h2
    have key : g * (g⁻¹ * h) = h := mul_inv_cancel_left g h
    rcases hr2 with rfl | rfl
    · left
      have e : g⁻¹ * h = 1 := Subtype.ext (by rw [← hscalar]; simp)
      rw [← key, e, mul_one]
    · right
      have e : g⁻¹ * h = -1 := Subtype.ext (by
        rw [← hscalar]
        ext i j
        fin_cases i <;> fin_cases j <;> simp)
      rw [← key, e, mul_neg, mul_one]
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow _, by simp⟩
    · refine ⟨-1, by simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp

/-- Two matrices of `SL(2, ℂ)` with the same class in `PSL(2, ℂ)` act in the same way on
hyperbolic space. -/
theorem smul_eq_smul_of_coe_eq {g h : SpecialLinearGroup (Fin 2) ℂ}
    (e : (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = h) (q : UpperHalfSpace) :
    g • q = h • q := by
  rcases (coe_eq_coe_iff g h).mp e with rfl | rfl
  · rfl
  · have e1 : -g = (-1 : SpecialLinearGroup (Fin 2) ℂ) * g := by rw [neg_one_mul]
    rw [e1, mul_smul, neg_one_smul]

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {X : Type*} [TopologicalSpace X]

/-- Two homomorphisms to `SL(2, ℂ)` with the same classes in `PSL(2, ℂ)` carry the same pleated
surfaces. -/
theorem isPleatedSurface_of_coe_eq (T : Surface.IdealTriangulation S F E) (p : C(X, S)) (x₀' : X)
    {x₀ : S} (ρ ρ' : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ)
    (f : X → UpperHalfSpace)
    (e : ∀ γ, (ρ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ' γ)
    (h : IsPleatedSurface T p x₀' ρ f) : IsPleatedSurface T p x₀' ρ' f := by
  obtain ⟨hcov, hsurj, hsc, hedge, hface, h₀, heq⟩ := h
  refine ⟨hcov, hsurj, hsc, hedge, hface, h₀, fun x y a b hxy => ?_⟩
  rw [heq x y a b hxy]
  exact smul_eq_smul_of_coe_eq (e _) _

/-- Every homomorphism from a free group to `PSL(2, ℂ)` lifts to `SL(2, ℂ)`. -/
theorem exists_lift_of_freeGroup {α : Type*}
    (r : FreeGroup α →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ∃ ρ : FreeGroup α →* SpecialLinearGroup (Fin 2) ℂ,
      ∀ γ, (ρ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ := by
  choose σ hσ using fun a => QuotientGroup.mk_surjective (r (FreeGroup.of a))
  refine ⟨FreeGroup.lift σ, fun γ => ?_⟩
  have e : (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp
      (FreeGroup.lift σ) = r :=
    FreeGroup.ext_hom _ _ fun a => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact hσ a
  exact DFunLike.congr_fun e γ

/-- Every homomorphism from an infinite cyclic group to `PSL(2, ℂ)` lifts to `SL(2, ℂ)`. -/
theorem exists_lift_of_mulEquiv_int {G : Type*} [Group G] (e : G ≃* Multiplicative ℤ)
    (r : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ∃ ρ : G →* SpecialLinearGroup (Fin 2) ℂ,
      ∀ γ, (ρ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (r (e.symm (Multiplicative.ofAdd 1)))
  refine ⟨(zpowersHom (SpecialLinearGroup (Fin 2) ℂ) g).comp e.toMonoidHom, fun γ => ?_⟩
  have h1 : γ = e.symm (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd (e γ)) := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, e.symm_apply_apply]
  have h2 : (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) g).comp e.toMonoidHom γ =
      g ^ (Multiplicative.toAdd (e γ)) := rfl
  rw [h2, QuotientGroup.mk_zpow, hg, ← map_zpow, ← h1]

end Pleated

end Hyperbolic
