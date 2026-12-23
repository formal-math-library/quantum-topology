import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Angles
import Mathlib.LinearAlgebra.Determinant

/-!
# The degree of a pair of graded Lagrangian planes

Two transverse Lagrangian planes with real lifts of their squared phases have a Maslov degree: the
angles of a common orthonormal basis add up to the difference of the lifts up to an integer.
-/

open Set Module EmbeddedKahler
open scoped InnerProductSpace

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The squared phase of a plane is that of any of its real bases. -/
theorem phase_eq_of_basis {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {Λ : Submodule ℝ E} {z : Circle}
    (h : HasSquaredPhase η Λ z) {e : Fin d → E} (he : LinearIndependent ℝ e)
    (hs : Submodule.span ℝ (range e) = Λ) :
    η e ≠ 0 ∧ (z : ℂ) = η e ^ 2 / (‖η e‖ : ℂ) ^ 2 := by
  obtain ⟨b, hb, hz⟩ := h
  subst hs
  let b' := Basis.span he
  have hb' : (fun i => (b' i : E)) = e := funext fun i => congrArg _ (Basis.span_apply he i)
  let ηr : E [⋀^Fin d]→ₗ[ℝ] ℂ :=
    { η.toMultilinearMap.restrictScalars ℝ with map_eq_zero_of_eq' := η.map_eq_zero_of_eq' }
  let f := ηr.compLinearMap (Submodule.span ℝ (range e)).subtype
  have hf : ∀ v, f v = η fun i => (v i : E) := fun _ => rfl
  have key : η e = (b.det b' : ℂ) * η (fun i => (b i : E)) := by
    have hg (g : ℂ →ₗ[ℝ] ℝ) : g (f ⇑b') = g (f ⇑b) * b.det b' := by
      simpa using DFunLike.congr_fun ((g.compAlternatingMap f).eq_smul_basis_det b) ⇑b'
    rw [hf, hf, hb'] at hg
    refine Complex.ext ?_ ?_
    · simpa [mul_comm] using hg Complex.reLm
    · simpa [mul_comm] using hg Complex.imLm
  have hd : (b.det b' : ℂ) ≠ 0 := by
    exact_mod_cast (b.isUnit_det b').ne_zero
  have hn : (‖η (fun i => (b i : E))‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  refine ⟨key ▸ mul_ne_zero hd hb, hz.trans ?_⟩
  rw [key, norm_mul, Complex.norm_real, Complex.ofReal_mul, mul_pow, mul_pow, ← Complex.ofReal_pow
    (‖b.det b'‖), Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  field_simp

/-- The plane turned by the angles `π α_j` has the squared phase multiplied by `exp (2πi ∑ α_j)`. -/
theorem phase_rotated {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {e : Fin d → E} {α : Fin d → ℝ}
    (he : LinearIndependent ℂ e) {a₀ a₁ : ℝ}
    (h₀ : HasSquaredPhase η (Submodule.span ℝ (range e)) (Circle.exp (2 * Real.pi * a₀)))
    (h₁ : HasSquaredPhase η
      (Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j))
      (Circle.exp (2 * Real.pi * a₁))) :
    ∃ m : ℤ, a₁ - a₀ - ∑ j, α j = m := by
  have he' := linearIndependent_smul he fun j => Circle.coe_ne_zero (Circle.exp (Real.pi * α j))
  obtain ⟨hη, hz₀⟩ := phase_eq_of_basis h₀ (he.restrict_scalars' ℝ) rfl
  obtain ⟨-, hz₁⟩ := phase_eq_of_basis h₁ (he'.restrict_scalars' ℝ) rfl
  have hprod : η (fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) =
      (Circle.exp (Real.pi * ∑ j, α j) : ℂ) * η e := by
    rw [η.map_smul_univ, smul_eq_mul, Finset.mul_sum]
    congr 1
    simp [Complex.exp_sum, Finset.sum_mul]
  have hc : Circle.exp (2 * Real.pi * a₁) =
      Circle.exp (2 * Real.pi * ((∑ j, α j) + a₀)) := by
    refine Circle.ext ?_
    rw [hz₁, hprod, norm_mul, Circle.norm_coe, one_mul, mul_pow, mul_div_assoc, ← hz₀, mul_add,
      Circle.exp_add, Circle.coe_mul, ← Circle.coe_pow, sq, ← Circle.exp_add]
    congr 4
    ring
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hc
  refine ⟨m, ?_⟩
  have hp := Real.two_pi_pos.ne'
  have h1 : 2 * Real.pi * (a₁ - a₀ - ∑ j, α j - m) = 0 := by linarith
  have := (mul_eq_zero.1 h1).resolve_left hp
  linarith

/-- Two transverse Lagrangian planes in the tangent space of `Y`, a complex space of dimension `d`,
with lifts of their squared phases have a degree. -/
theorem exists_hasMaslovDegree {Y : Set E} {y : E} {T : Submodule ℂ E} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) (hY : T.restrictScalars ℝ = tangent Y y) {Λ₀ Λ₁ : Submodule ℝ E}
    (hΛ₀ : Λ₀ ≤ tangent Y y) (hΛ₁ : Λ₁ ≤ tangent Y y)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, symplecticForm v w = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, symplecticForm v w = 0) (h : Λ₀ ⊓ Λ₁ = ⊥)
    {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {a₀ a₁ : ℝ}
    (h₀ : HasSquaredPhase η Λ₀ (Circle.exp (2 * Real.pi * a₀)))
    (h₁ : HasSquaredPhase η Λ₁ (Circle.exp (2 * Real.pi * a₁))) :
    ∃ k : ℤ, HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k := by
  have hd : ∀ {Λ : Submodule ℝ E} {z : Circle}, HasSquaredPhase η Λ z → finrank ℝ Λ = d :=
    fun ⟨b, _⟩ => by rw [finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨e, α, he, hs, hα, rfl, rfl⟩ := exists_angles hT (hY ▸ hΛ₀) (hY ▸ hΛ₁) (hd h₀) (hd h₁)
    hω₀ hω₁ h
  obtain ⟨m, hm⟩ := phase_rotated he.linearIndependent h₀ h₁
  refine ⟨m + d, d, e, α, he, hs ▸ hY, hα, rfl, rfl, ?_⟩
  push_cast
  linarith

end FurtherTheory.SymplecticKhovanov
