/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlgebraBundles.RankOne
import Canon.Lemmas.KTheory.Sections.Maps

/-!
# Automorphisms of the algebra of compact operators

Every automorphism of the algebra `K(H)` of the compact operators of a Hilbert space, as an algebra
with involution, is `T ↦ w⁻¹ T w` for a unitary operator `w`.  So the automorphisms are the frames
of the trivial bundle of algebras of compact operators.

## Main results

* `KTheory.exists_unitary_compactOperators`: automorphisms of `K(H)` are inner.
* `KTheory.Frame.existsUnique_restrict_eq`: they are the restrictions of the frames.
-/

noncomputable section

open Checks.CompactQuantumGroup CStarMinTensor InnerProductSpace QuantumCorep Filter Topology

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Automorphism

variable {F : compactOperators H → compactOperators H} (hb : Function.Bijective F)
  (ha : ∀ S T, F (S + T) = F S + F T) (hc : ∀ (c : ℂ) T, F (c • T) = c • F T)
  (hm : ∀ S T, F (S * T) = F S * F T) (hs : ∀ T, F (star T) = star (F T))

include hb ha hm in
/-- The image of the projection to a unit vector fixes a unit vector. -/
private theorem exists_fixed {e : H} (he : inner ℂ e e = 1) :
    ∃ f : H, (F (compactRankOne e e) : H →L[ℂ] H) f = f ∧ inner ℂ f f = 1 := by
  have h0 : F 0 = 0 := by
    have h := ha 0 0
    rwa [add_zero, left_eq_add] at h
  have hq : F (compactRankOne e e) ≠ 0 := fun h => by
    have h' : compactRankOne e e = 0 := hb.1 (h.trans h0.symm)
    have h'' : inner ℂ e e • e = 0 :=
      congrArg (fun T : H →L[ℂ] H => T e) (congrArg Subtype.val h')
    rw [he, one_smul] at h''
    rw [h'', inner_zero_left] at he
    exact zero_ne_one he
  have hqq : F (compactRankOne e e) * F (compactRankOne e e) = F (compactRankOne e e) := by
    rw [← hm, mul_compactRankOne]
    exact congrArg (fun x => F (compactRankOne x e)) ((rankOne_apply (𝕜 := ℂ) e e e).trans
      (by rw [he, one_smul]))
  obtain ⟨v, hv⟩ : ∃ v, (F (compactRankOne e e) : H →L[ℂ] H) v ≠ 0 := by
    by_contra! h
    exact hq (Subtype.ext (ContinuousLinearMap.ext h))
  refine ⟨((‖(F (compactRankOne e e) : H →L[ℂ] H) v‖⁻¹ : ℝ) : ℂ) •
    (F (compactRankOne e e) : H →L[ℂ] H) v, ?_, inner_self_inv_norm_smul hv⟩
  rw [map_smul]
  exact congrArg _ (congrArg (fun T : H →L[ℂ] H => T v) (congrArg Subtype.val hqq))

include hb ha hc hm hs in
private theorem exists_linearIsometryEquiv [Nontrivial H] : ∃ V : H ≃ₗᵢ[ℂ] H,
    ∀ (T : compactOperators H) x, (F T : H →L[ℂ] H) (V x) = V ((T : H →L[ℂ] H) x) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨f, hf, hff⟩ := exists_fixed hb ha hm (inner_self_inv_norm_smul hv)
  let e := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  let V₀ : H →ₗ[ℂ] H :=
    { toFun := fun x => (F (compactRankOne x e) : H →L[ℂ] H) f
      map_add' := fun x y => by rw [compactRankOne_add, ha]; rfl
      map_smul' := fun c x => by rw [compactRankOne_smul, hc]; rfl }
  have hV₀ : ∀ x, V₀ x = (F (compactRankOne x e) : H →L[ℂ] H) f := fun _ => rfl
  have hinner : ∀ x y, inner ℂ (V₀ x) (V₀ y) = inner ℂ x y := fun x y => by
    have h : star (F (compactRankOne x e)) * F (compactRankOne y e) =
        inner ℂ x y • F (compactRankOne e e) := by
      rw [← hs, star_compactRankOne, ← hm, mul_compactRankOne, ← hc, ← compactRankOne_smul]
      rfl
    have h' : star (F (compactRankOne x e) : H →L[ℂ] H) ((F (compactRankOne y e) : H →L[ℂ] H) f) =
        inner ℂ x y • (F (compactRankOne e e) : H →L[ℂ] H) f :=
      congrArg (fun T : H →L[ℂ] H => T f) (congrArg Subtype.val h)
    rw [hV₀, hV₀, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      h', hf, inner_smul_right, hff, mul_one]
  have hsurj : Function.Surjective V₀ := fun y => by
    obtain ⟨S, hS⟩ := hb.2 (compactRankOne y f)
    have h : F (compactRankOne ((S : H →L[ℂ] H) e) e) =
        compactRankOne y f * F (compactRankOne e e) := by
      rw [← mul_compactRankOne, hm, hS]
    have h' : (F (compactRankOne ((S : H →L[ℂ] H) e) e) : H →L[ℂ] H) f =
        rankOne ℂ y f ((F (compactRankOne e e) : H →L[ℂ] H) f) :=
      congrArg (fun T : H →L[ℂ] H => T f) (congrArg Subtype.val h)
    exact ⟨(S : H →L[ℂ] H) e, by rw [hV₀, h', hf, rankOne_apply, hff, one_smul]⟩
  refine ⟨LinearIsometryEquiv.ofSurjective (V₀.isometryOfInner hinner) hsurj, fun T x => ?_⟩
  have h : F T * F (compactRankOne x e) = F (compactRankOne ((T : H →L[ℂ] H) x) e) := by
    rw [← hm, mul_compactRankOne]
  exact congrArg (fun T : H →L[ℂ] H => T f) (congrArg Subtype.val h)

end Automorphism

/-- **Automorphisms of the algebra of compact operators are inner:** an automorphism of the algebra
`K(H)` with involution is `T ↦ w⁻¹ T w` for a unitary operator `w`. -/
theorem exists_unitary_compactOperators [Nontrivial H]
    (φ : compactOperators H ≃⋆ₐ[ℂ] compactOperators H) :
    ∃ w : unitary (H →L[ℂ] H), ∀ T : compactOperators H,
      (φ T : H →L[ℂ] H) = star (w : H →L[ℂ] H) * T * w := by
  obtain ⟨V, hV⟩ := exists_linearIsometryEquiv (F := φ) (EquivLike.bijective φ) (map_add φ)
    φ.map_smul' (map_mul φ) φ.map_star'
  let U : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm V
  refine ⟨star U, fun T => ?_⟩
  have h : (φ T : H →L[ℂ] H) * (U : H →L[ℂ] H) = (U : H →L[ℂ] H) * (T : H →L[ℂ] H) :=
    ContinuousLinearMap.ext (hV T)
  rw [Unitary.coe_star, star_star, ← h, mul_assoc, Unitary.mul_star_self_of_mem U.2, mul_one]

namespace Frame

/-- A frame, restricted to the compact operators, is an automorphism of their algebra. -/
def restrict (ψ : Frame H) : compactOperators H ≃⋆ₐ[ℂ] compactOperators H where
  toFun T := ⟨ψ.1 T, ψ.isCompactOperator T.2⟩
  invFun T := ⟨ψ.inverse T, ψ.isCompactOperator_inverse T.2⟩
  left_inv T := Subtype.ext (ψ.injective (ψ.apply_inverse _))
  right_inv T := Subtype.ext (ψ.apply_inverse _)
  map_mul' S T := Subtype.ext (ψ.map_mul S T)
  map_add' S T := Subtype.ext (by
    obtain ⟨w, hw⟩ := ψ.2
    change ψ.1 ((S : H →L[ℂ] H) + T) = ψ.1 S + ψ.1 T
    rw [hw, hw, hw, mul_add, add_mul])
  map_star' T := Subtype.ext (by
    obtain ⟨w, hw⟩ := ψ.2
    change ψ.1 (star (T : H →L[ℂ] H)) = star (ψ.1 T)
    rw [hw, hw, star_mul, star_mul, star_star, mul_assoc])
  map_smul' c T := Subtype.ext (by
    obtain ⟨w, hw⟩ := ψ.2
    change ψ.1 (c • (T : H →L[ℂ] H)) = c • ψ.1 T
    rw [hw, hw, mul_smul_comm, smul_mul_assoc])

/-- The restriction of a frame has the values of the frame. -/
theorem coe_restrict_apply (ψ : Frame H) (T : compactOperators H) :
    (ψ.restrict T : H →L[ℂ] H) = ψ.1 T :=
  rfl

/-- The inverse of the restriction has the values of the inverse of the frame. -/
theorem coe_restrict_symm_apply (ψ : Frame H) (T : compactOperators H) :
    (ψ.restrict.symm T : H →L[ℂ] H) = ψ.inverse T :=
  rfl

/-- **The automorphisms of the algebra of compact operators are the restrictions of the frames**,
each of exactly one. -/
theorem existsUnique_restrict_eq [Nontrivial H]
    (φ : compactOperators H ≃⋆ₐ[ℂ] compactOperators H) : ∃! ψ : Frame H, ψ.restrict = φ := by
  obtain ⟨w, hw⟩ := exists_unitary_compactOperators φ
  refine ⟨⟨fun T => star (w : H →L[ℂ] H) * T * w, w, fun _ => rfl⟩,
    StarAlgEquiv.ext fun T => Subtype.ext (hw T).symm, fun ψ hψ => ?_⟩
  obtain ⟨u, hu⟩ := ψ.2
  obtain ⟨z, hz⟩ := exists_eq_smul_one_of_forall_mul_comm
    ((u : H →L[ℂ] H) * star (w : H →L[ℂ] H)) fun T hT => by
      have h : star (u : H →L[ℂ] H) * T * u = star (w : H →L[ℂ] H) * T * w := by
        rw [← hu, ← hw ⟨T, hT⟩, ← hψ, coe_restrict_apply]
      have hu₁ : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem u.2
      have hw₁ : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
      calc T * ((u : H →L[ℂ] H) * star (w : H →L[ℂ] H))
          = (u : H →L[ℂ] H) * (star (u : H →L[ℂ] H) * T * u) * star (w : H →L[ℂ] H) := by
            rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hu₁, one_mul]
        _ = (u : H →L[ℂ] H) * star (w : H →L[ℂ] H) * T := by
            rw [h, mul_assoc, mul_assoc, mul_assoc, mul_assoc, hw₁, mul_one, ← mul_assoc]
  refine Subtype.ext (funext fun T => (hu T).trans (star_mul_mul_eq_of_eq_smul (z := z) ?_ T))
  have hw₂ : star (w : H →L[ℂ] H) * w = 1 := Unitary.star_mul_self_of_mem w.2
  have h := congrArg (· * (w : H →L[ℂ] H)) hz
  simpa only [mul_assoc, hw₂, mul_one, smul_mul_assoc, one_mul] using h

/-- A frame is determined by the inverse of its restriction. -/
theorem eq_of_restrict_symm_apply_eq [Nontrivial H] {ψ ψ' : Frame H}
    (h : ∀ T, ψ.restrict.symm T = ψ'.restrict.symm T) : ψ = ψ' :=
  (existsUnique_restrict_eq ψ'.restrict).unique
    (by rw [← ψ.restrict.symm_symm, StarAlgEquiv.ext h, StarAlgEquiv.symm_symm]) rfl

/-- The inverse of a frame moved by a unitary operator. -/
theorem restrict_act_symm_apply (ψ : Frame H) {u : unitary (H →L[ℂ] H)} {S T : compactOperators H}
    (h : (S : H →L[ℂ] H) = (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H)) :
    (ψ.act u).restrict.symm T = ψ.restrict.symm S := by
  refine EquivLike.injective (ψ.act u).restrict (Subtype.ext ?_)
  have hu : star (u : H →L[ℂ] H) * u = 1 := Unitary.star_mul_self_of_mem u.2
  rw [StarAlgEquiv.apply_symm_apply, coe_restrict_apply, act_apply, ← coe_restrict_apply,
    StarAlgEquiv.apply_symm_apply, h, mul_assoc, mul_assoc, hu, mul_one, ← mul_assoc, hu, one_mul]

end Frame

end KTheory

end
