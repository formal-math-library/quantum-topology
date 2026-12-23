import Canon.Lemmas.LatticeConjectures.WalkerWang.VertexCommute
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Symmetry of the plaquette operators

An operator that keeps a subspace, is idempotent on it and does not increase the norm there is
symmetric on it. So a plaquette operator of the Walker–Wang model, which commutes with the vertex
projections, is symmetric on admissible vectors when it is idempotent there and does not
increase norms.

## Main results

* `LatticeConjectures.inner_apply_left_eq_of_idempotent_contraction`
* `LatticeConjectures.PlaquetteCurves.inner_plaquetteOp_left_eq`
-/

open scoped InnerProductSpace

namespace LatticeConjectures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (B : E →L[ℂ] E)
  (S : Submodule ℂ E)

/-- On a subspace an idempotent contraction maps to vectors orthogonal to those it kills. -/
theorem inner_eq_zero_of_apply_eq_self_of_apply_eq_zero
    (hnorm : ∀ x ∈ S, ‖B x‖ ≤ ‖x‖) {u w : E} (hu : u ∈ S) (hw : w ∈ S) (hBu : B u = u)
    (hBw : B w = 0) : ⟪w, u⟫_ℂ = 0 := by
  by_contra h
  have hw0 : w ≠ 0 := fun e => h (by rw [e, inner_zero_left])
  have hww : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
  set t : ℂ := -(⟪w, u⟫_ℂ / (‖w‖ : ℂ) ^ 2) with ht
  have hle := hnorm (u + t • w) (S.add_mem hu (S.smul_mem t hw))
  rw [map_add, map_smul, hBu, hBw, smul_zero, add_zero] at hle
  have horth : ⟪t • w, u + t • w⟫_ℂ = 0 := by
    rw [inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
      show ⟪w, w⟫_ℂ = (‖w‖ : ℂ) ^ 2 by simp [inner_self_eq_norm_sq_to_K], ht]
    field_simp
    ring
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have ht0 : t • w ≠ 0 := smul_ne_zero (neg_ne_zero.2 (div_ne_zero h (pow_ne_zero 2 hww))) hw0
  have hpos := norm_pos_iff.2 ht0
  have hdec : u = -(t • w) + (u + t • w) := by abel
  have horth' : ⟪-(t • w), u + t • w⟫_ℂ = 0 := by rw [inner_neg_left, horth, neg_zero]
  have hu2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
  rw [← hdec, norm_neg] at hu2
  nlinarith [norm_nonneg u, norm_nonneg (u + t • w)]

/-- An operator that keeps a subspace, is idempotent on it and does not increase norms there is
symmetric on it. -/
theorem inner_apply_left_eq_of_idempotent_contraction (hmem : ∀ x ∈ S, B x ∈ S)
    (hidem : ∀ x ∈ S, B (B x) = B x) (hnorm : ∀ x ∈ S, ‖B x‖ ≤ ‖x‖) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) : ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := by
  have key : ∀ a ∈ S, ∀ c ∈ S, ⟪a - B a, B c⟫_ℂ = 0 := fun a ha c hc =>
    inner_eq_zero_of_apply_eq_self_of_apply_eq_zero B S hnorm (hmem c hc)
      (S.sub_mem ha (hmem a ha)) (hidem c hc) (by rw [map_sub, hidem a ha, sub_self])
  have h1 := key x hx y hy
  have h2 := key y hy x hx
  rw [inner_sub_left, sub_eq_zero] at h1 h2
  calc ⟪B x, y⟫_ℂ = starRingEnd ℂ ⟪y, B x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪B y, B x⟫_ℂ := by rw [h2]
    _ = ⟪B x, B y⟫_ℂ := inner_conj_symm _ _
    _ = ⟪x, B y⟫_ℂ := h1.symm

namespace PlaquetteCurves

open FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- A plaquette operator that is idempotent on admissible vectors and does not increase their
norm is symmetric on them. -/
theorem inner_plaquetteOp_left_eq (p : P)
    (hidem : ∀ x, (∀ v, T.vertexProj Γ b v x = x) →
      L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x)
    (hnorm : ∀ x, ‖L.plaquetteOp T B b p x‖ ≤ ‖x‖)
    {x y : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hx : ∀ v, T.vertexProj Γ b v x = x) (hy : ∀ v, T.vertexProj Γ b v y = y) :
    ⟪L.plaquetteOp T B b p x, y⟫_ℂ = ⟪x, L.plaquetteOp T B b p y⟫_ℂ := by
  set S : Submodule ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    ⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)
  have hS : ∀ z, z ∈ S ↔ ∀ v, T.vertexProj Γ b v z = z := by
    simp [S, Submodule.mem_iInf, sub_eq_zero]
  refine inner_apply_left_eq_of_idempotent_contraction _ S (fun z hz => (hS _).2 fun v => ?_)
    (fun z hz => hidem z ((hS z).1 hz)) (fun z _ => hnorm z) ((hS x).2 hx) ((hS y).2 hy)
  rw [← mul_apply_eq_comp, (L.commute_vertexProj_plaquetteOp T B b v p).eq, mul_apply_eq_comp,
      (hS z).1 hz v]

end PlaquetteCurves

end LatticeConjectures
