import Canon.FurtherTheory.GroupLikeElement
import Canon.Lemmas.StatementNotions.CompleteHopf.Properties

/-!
# Group-like elements of complete Hopf algebras

## Main results

* `FurtherTheory.counit_smul_of_comul_eq`: if the comultiplication sends `x` to `x ⊗ x`, then the
  counit of `x` acts on `x` as the identity.
* `FurtherTheory.isGroupLike_apply_iff`: isomorphisms of complete Hopf algebras preserve group-like
  elements and reflect them.
-/

open StatementNotions

namespace FurtherTheory

variable {k A A₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}

/-- If the comultiplication sends `x` to `x ⊗ x`, then the counit of `x` acts on `x` as the
identity. -/
theorem counit_smul_of_comul_eq (H : CompleteHopfAlgebra F F₂ l r Δ) {x : A}
    (hx : Δ x = l x * r x) : H.counit x • x = x := by
  refine sub_eq_zero.1 (H.eq_zero fun m => ?_)
  have h := H.counit_left m x (x ⊗ₜ x) (by
    rw [hx]
    exact (sub_self (l x * r x)).symm ▸ zero_mem _)
  rwa [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h

/-- Isomorphisms of complete Hopf algebras preserve group-like elements and reflect them. -/
theorem isGroupLike_apply_iff {B B₂ : Type*} [Ring B] [Algebra k B] [Ring B₂] [Algebra k B₂]
    {G : ℕ → Submodule k B} {G₂ : ℕ → Submodule k B₂} {l' r' Δ' : B →ₐ[k] B₂}
    {H : CompleteHopfAlgebra F F₂ l r Δ} {H' : CompleteHopfAlgebra G G₂ l' r' Δ'} {φ : A →ₐ[k] B}
    (hφ : H.IsIso H' φ) {x : A} : IsGroupLike H' (φ x) ↔ IsGroupLike H x := by
  obtain ⟨-, -, hε, -, ψ, hψ, -, hl, hr, hΔ⟩ := hφ
  refine and_congr (by rw [← hε]; rfl) ?_
  have h : ψ (l x * r x) = l' (φ x) * r' (φ x) :=
    (map_mul ψ _ _).trans (congrArg₂ (· * ·) (DFunLike.congr_fun hl x) (DFunLike.congr_fun hr x))
  rw [← h, ← AlgHom.comp_apply, ← hΔ, AlgHom.comp_apply]
  exact hψ.1.eq_iff

end FurtherTheory
