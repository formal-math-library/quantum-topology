/-
Operators whose matrices are known up to factors of the rows and the columns.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Changes of scale

The operators of the labels on the vacua of a torus permute, up to factors, the lines of a basis as
the fusion rules do.  After a change of scale the factors are gone.

## Main result

* `LevelVacua.exists_basis_toMatrix_eq`
-/

namespace LevelVacua

/-- Operators whose matrices are those of `N` up to factors of the row, of the column and of the
operator can be changed to have the matrices `N`; common eigenvectors stay such. -/
theorem exists_basis_toMatrix_eq {Λ E : Type*} [Fintype Λ] [DecidableEq Λ] [AddCommGroup E]
    [Module ℂ E] (b : Module.Basis Λ ℂ E) (X : Λ → Module.End ℂ E) {N : Λ → Matrix Λ Λ ℕ} {o : Λ}
    (ho : N o = 1) {f g h : Λ → ℂ} (hf : ∀ a, f a ≠ 0) (hg : ∀ x, g x ≠ 0) (hh : ∀ x, h x ≠ 0)
    (hX : ∀ a x y, LinearMap.toMatrix b b (X a) x y = f a * h x * g y * N a x y) :
    ∃ (b' : Module.Basis Λ ℂ E) (X' : Λ → Module.End ℂ E), (∀ x, ∃ c : ℂ, b' x = c • b x) ∧
      (∀ a, LinearMap.toMatrix b' b' (X' a) = (N a).map (Nat.cast : ℕ → ℂ)) ∧
      ∀ u, (∀ a, ∃ c : ℂ, X a u = c • u) → ∀ a, ∃ c : ℂ, X' a u = c • u := by
  have hXb (a y : Λ) : X a (b y) = ∑ x, (f a * h x * g y * N a x y) • b x := by
    rw [← b.sum_repr (X a (b y))]
    exact Finset.sum_congr rfl fun x _ => by rw [← hX, LinearMap.toMatrix_apply]
  have hoy (y : Λ) : X o (b y) = (f o * h y * g y) • b y := by
    rw [hXb, Finset.sum_eq_single y]
    · simp [ho]
    · intro x _ hxy
      simp [ho, Matrix.one_apply_ne hxy]
    · simp
  set b' := b.isUnitSMul fun x => (hh x).isUnit
  have hb (x : Λ) : b' x = h x • b x := b.isUnitSMul_apply _ x
  set X' : Λ → Module.End ℂ E := fun a => Matrix.toLin b' b' ((N a).map (Nat.cast : ℕ → ℂ))
  have h1 (a : Λ) : X' a ∘ₗ X o = (f o / f a) • X a := by
    refine b.ext fun y => ?_
    have h2 : X' a (b' y) = ∑ x, (N a x y : ℂ) • b' x := Matrix.toLin_self b' b' _ y
    have h3 : (f o * h y * g y) • b y = (f o * g y) • b' y := by
      rw [hb, smul_smul]
      ring_nf
    rw [LinearMap.comp_apply, hoy, h3, map_smul, h2, LinearMap.smul_apply, hXb, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hb, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff (hf a)]
    ring
  refine ⟨b', X', fun x => ⟨h x, hb x⟩, fun a => LinearMap.toMatrix_toLin b' b' _, fun u hu a => ?_⟩
  obtain ⟨c, hc⟩ := hu o
  obtain ⟨d, hd⟩ := hu a
  have h2 : c • X' a u = (f o / f a * d) • u := by
    rw [← map_smul, ← hc, ← LinearMap.comp_apply, h1, LinearMap.smul_apply, hd, smul_smul]
  obtain rfl | h0 := eq_or_ne c 0
  · have h3 (y : Λ) : b.coord y ∘ₗ X o = (f o * h y * g y) • b.coord y := by
      refine b.ext fun x => ?_
      obtain rfl | hxy := eq_or_ne x y
      · simp [hoy]
      · simp [hoy, hxy]
    have h4 : u = 0 := b.ext_elem fun y => by
      have h5 := LinearMap.congr_fun (h3 y) u
      rw [LinearMap.comp_apply, hc, zero_smul, map_zero] at h5
      simpa [hf, hh, hg] using h5.symm
    exact ⟨0, by rw [h4, map_zero, smul_zero]⟩
  · exact ⟨c⁻¹ * (f o / f a * d), by rw [mul_smul, ← h2, inv_smul_smul₀ h0]⟩

end LevelVacua
