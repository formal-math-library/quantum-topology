/-
Equivariant cochains on a cover of the core region, and the Čech complex.
-/
import Canon.Lemmas.Links2.CechCochains.Constant
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Cochain

/-!
# Equivariant Čech cochains

Deformations of a hyperbolic structure are found in the cochains on a cover of the core region by
cells, with values in the Lie algebra `𝔰𝔩(2, ℂ)`.  They are the cochains of Mathlib's Čech complex
of the cells, with constant coefficients, that are equivariant under the group of the structure, and
their coboundary is the differential of this complex.

## Main results

* `Published2.Links.CoreCover.mem_cochains_iff`: the cochains.
* `Published2.Links.CoreCover.coboundary_eq`: the coboundary.
-/

open scoped MatrixGroups

noncomputable section

namespace Published2.Links.CoreCover

open Canon Canon.CoreCover CechCochains

variable {ι : Type*} {V : Type} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) {n : ℕ}

/-- **The cochains.**  For every group `Γ` of isometries of hyperbolic space and every family of
cells, the cochains `Canon.CoreCover.cochains` are the Čech cochains of the cells with constant
coefficients in `𝔰𝔩(2, ℂ)` that turn translation by `γ` in `Γ` into the action of `γ` on the Lie
algebra. -/
theorem mem_cochains_iff (x : (Fin (n + 1) → Γ × V) → Sl2) :
    x ∈ Canon.CoreCover.cochains g h c r n ↔
      (∃ y : (complex (cell g h c r) ℝ Sl2).X n, (equiv (cell g h c r) ℝ Sl2 n y).1 = x) ∧
        ∀ (γ : Γ) s, x (translate γ s) = Sl2.adjoint γ.1 (x s) := by
  refine and_congr_left fun _ => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (equiv (cell g h c r) ℝ Sl2 n).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, rfl⟩
    exact (equiv (cell g h c r) ℝ Sl2 n y).2

/-- **The coboundary.**  On the Čech cochains of the cells `Canon.CoreCover.coboundary` is the
differential of the Čech complex. -/
theorem coboundary_eq (y : (complex (cell (Γ := Γ) g h c r) ℝ Sl2).X n) :
    coboundary g h c r n (equiv (cell g h c r) ℝ Sl2 n y).1 =
      (equiv (cell g h c r) ℝ Sl2 (n + 1) ((complex (cell g h c r) ℝ Sl2).d n (n + 1) y)).1 := by
  ext1 s
  rw [equiv_apply]
  by_cases hs : Meets g h c r s
  · refine (if_pos hs).trans (Eq.trans ?_ (value_d _ ℝ Sl2 y s hs).symm)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [equiv_apply, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · exact (if_neg hs).trans ((equiv (cell g h c r) ℝ Sl2 (n + 1) _).2 s hs).symm

end Published2.Links.CoreCover
