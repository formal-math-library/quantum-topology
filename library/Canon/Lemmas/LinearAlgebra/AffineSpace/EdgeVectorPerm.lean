import Canon.Lemmas.LinearAlgebra.AffineSpace.BasisPerm
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The edge vectors of a simplex after a permutation of its vertices

Let `w 0, …, w n` be points of a vector space whose edge vectors `w 1 - w 0, …, w n - w 0` form a
basis `b`.  The points are affinely independent (`Module.Basis.affineIndependent_of_sub_eq`), and
for a permutation `σ` of the points, the edge vectors `w (σ 1) - w (σ 0), …, w (σ n) - w (σ 0)`
of the permuted points have determinant the signature of `σ` with respect to `b`
(`Module.Basis.det_sub_perm`).
-/

open Module

namespace Module.Basis

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}

/-- Points `w 0, …, w n` whose edge vectors `w (i + 1) - w 0` form a basis are affinely
independent. -/
theorem affineIndependent_of_sub_eq (b : Basis (Fin n) k M) (w : Fin (n + 1) → M)
    (hw : ∀ i : Fin n, w i.succ - w 0 = b i) : AffineIndependent k w := by
  rw [affineIndependent_iff_linearIndependent_vsub k w 0]
  have h : (fun i : {x : Fin (n + 1) // x ≠ 0} => w i -ᵥ w 0) =
      b ∘ fun i => Fin.pred i.1 i.2 := by
    funext i
    rw [Function.comp_apply, ← hw, Fin.succ_pred]
    rfl
  rw [h]
  exact b.linearIndependent.comp _ fun i j h => Subtype.ext (Fin.pred_inj.1 h)

/-- If the edge vectors `w (i + 1) - w 0` of the points `w 0, …, w n` are the basis `b`, then the
edge vectors `w (σ (i + 1)) - w (σ 0)` of the points permuted by `σ` have determinant the
signature of `σ` with respect to `b`. -/
theorem det_sub_perm (b : Basis (Fin n) k M) (w : Fin (n + 1) → M)
    (hw : ∀ i : Fin n, w i.succ - w 0 = b i) (σ : Equiv.Perm (Fin (n + 1))) :
    b.det (fun i : Fin n => w (σ i.succ) - w (σ 0)) = ((Equiv.Perm.sign σ : ℤ) : k) := by
  have : FiniteDimensional k M := Module.Finite.of_basis b
  have hind : AffineIndependent k w := b.affineIndependent_of_sub_eq w hw
  have htop : affineSpan k (Set.range w) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  let ab : AffineBasis (Fin (n + 1)) k M := ⟨w, hind, htop⟩
  obtain ⟨F, hF⟩ := ab.exists_affineMap_apply_eq_perm σ
  have hdet := ab.det_linear_of_apply_eq_perm σ F hF
  have hcomp : (fun i : Fin n => w (σ i.succ) - w (σ 0)) = F.linear ∘ b := by
    funext i
    rw [Function.comp_apply, ← hw, ← vsub_eq_sub (w i.succ), F.linearMap_vsub]
    exact congrArg₂ _ (hF i.succ).symm (hF 0).symm
  rw [hcomp, Basis.det_comp, Basis.det_self, mul_one, hdet]

end Module.Basis
