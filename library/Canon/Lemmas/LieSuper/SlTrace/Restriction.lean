/-
The restriction to sl_n of an irreducible representation of gl_n.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Restriction of an irreducible representation of `gl_n` to `sl_n`

By Schur's lemma only scalars commute with an irreducible family of matrices over `ℂ`, so the
identity acts by a scalar and the restriction to the matrices of trace zero stays irreducible.

## Main definitions and results

* `SlTrace.exists_eq_smul_one_of_forall_commute`
* `SlTrace.restrictSl`, `SlTrace.eq_bot_or_eq_top_of_restrictSl`
-/

noncomputable section

open Matrix LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SlTrace

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Schur's lemma for matrices**: a matrix that commutes with an irreducible family of matrices
over `ℂ` is a scalar. -/
theorem exists_eq_smul_one_of_forall_commute {α : Type*} (A : α → Matrix κ κ ℂ)
    (hirr : ∀ W : Submodule ℂ (κ → ℂ), (∀ a, ∀ w ∈ W, A a *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    {Q : Matrix κ κ ℂ} (hQ : ∀ a, Commute Q (A a)) : ∃ r : ℂ, Q = r • 1 := by
  rcases subsingleton_or_nontrivial (κ → ℂ) with h | h
  · exact ⟨0, Matrix.toLin'.injective (LinearMap.ext fun v => Subsingleton.elim _ _)⟩
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Q)
  refine ⟨r, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have hinv : ∀ a, ∀ w ∈ Module.End.eigenspace (Matrix.toLin' Q) r,
      A a *ᵥ w ∈ Module.End.eigenspace (Matrix.toLin' Q) r := fun a w hw => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, (hQ a).eq, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  have htop := (hirr _ hinv).resolve_left hr
  have hv : v ∈ Module.End.eigenspace (Matrix.toLin' Q) r := htop ▸ Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff] at hv
  rw [hv]
  simp

variable {n : ℕ} (π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix κ κ ℂ)
  (hπ : ∀ x y, π (x * y - y * x) = π x * π y - π y * π x)

/-- The restriction to `sl_n` of a representation of `gl_n`. -/
def restrictSl : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix κ κ ℂ where
  toFun x := π x.1
  map_add' x y := map_add π x.1 y.1
  map_smul' c x := map_smul π c x.1
  map_lie' {x y} := hπ x.1 y.1

/-- The values of the restriction. -/
@[simp]
theorem restrictSl_apply (x : sl (Fin n) ℂ) : restrictSl π hπ x = π x.1 :=
  rfl

include hπ in
/-- The identity acts by a scalar in an irreducible representation. -/
theorem exists_map_one_eq_smul_one
    (hirr : ∀ W : Submodule ℂ (κ → ℂ), (∀ x, ∀ w ∈ W, π x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ r : ℂ, π 1 = r • 1 :=
  exists_eq_smul_one_of_forall_commute π hirr fun x => sub_eq_zero.1 <| by
    rw [← hπ, one_mul, mul_one, sub_self, map_zero]

include hπ in
/-- The restriction of an irreducible representation is irreducible. -/
theorem eq_bot_or_eq_top_of_restrictSl
    (hirr : ∀ W : Submodule ℂ (κ → ℂ), (∀ x, ∀ w ∈ W, π x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    (W : Submodule ℂ (κ → ℂ)) (hW : ∀ x, ∀ w ∈ W, restrictSl π hπ x *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨r, hr⟩ := exists_map_one_eq_smul_one π hπ hirr
  refine hirr W fun x w hw => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim x 0, map_zero, Matrix.zero_mulVec]
    exact zero_mem W
  set t : ℂ := Matrix.trace x / n
  have hmem : x - t • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ sl (Fin n) ℂ := by
    change Matrix.trace (x - t • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), sub_self]
  rw [show x = (x - t • (1 : Matrix (Fin n) (Fin n) ℂ)) + t • 1 by abel, map_add, map_smul, hr,
    Matrix.add_mulVec, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact add_mem (hW ⟨_, hmem⟩ w hw) (W.smul_mem _ hw)

end SlTrace

end
