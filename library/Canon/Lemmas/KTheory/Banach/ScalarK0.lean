/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CollapseCompression
import Canon.Lemmas.KTheory.Banach.TwistProjection
import Canon.Lemmas.KTheory.ScalarTwisting

/-!
# The group of the scalars without a group action

For the trivial group an idempotent matrix of numbers is a free module of its rank, so the group
`K_0` of an algebra isomorphic to `ℂ` is infinite cyclic.  Two isomorphisms of infinite cyclic
groups differ by a sign.

## Main results

* `KTheory.equivariantK0.exists_addEquiv_int`: for the numbers it is `ℤ`, by the rank.
* `KTheory.AlgAction.nonempty_k0_addEquiv_int`: the group is `ℤ`.
* `KTheory.eq_or_eq_neg_of_bijective`: two isomorphisms of infinite cyclic groups differ by a sign.
-/

open Matrix

noncomputable section

namespace KTheory

/-- Two isomorphisms from an infinite cyclic group differ by a sign. -/
theorem eq_or_eq_neg_of_bijective {N M : Type*} [AddCommGroup N] [AddCommGroup M]
    (hN : Nonempty (N ≃+ ℤ)) {f g : N →+ M} (hf : Function.Bijective f)
    (hg : Function.Bijective g) : f = g ∨ f = -g := by
  obtain ⟨e⟩ := hN
  let F : ℤ ≃+ ℤ := e.symm.trans
    ((AddEquiv.ofBijective f hf).trans ((AddEquiv.ofBijective g hg).symm.trans e))
  have hF : ∀ z : ℤ, F z = z * F 1 := fun z => by
    rw [← smul_eq_mul z (F 1), ← map_zsmul, smul_eq_mul, mul_one]
  have hu : F 1 = 1 ∨ F 1 = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans
      ((hF (F.symm 1)).symm.trans (F.apply_symm_apply 1)))
  have key : ∀ x, f x = g (e.symm (F (e x))) := fun x => by
    simp only [F, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    exact ((AddEquiv.ofBijective g hg).apply_symm_apply (f x)).symm
  refine hu.imp (fun h => AddMonoidHom.ext fun x => ?_) fun h => AddMonoidHom.ext fun x => ?_
  · rw [key, hF, h, mul_one, e.symm_apply_apply]
  · rw [key, hF, h, mul_neg, mul_one, map_neg, e.symm_apply_apply, map_neg]
    rfl

namespace equivariantK0

variable (G : Type*) [Group G] [TopologicalSpace G] [Subsingleton G]

/-- The free module of rank `r` over the numbers. -/
private def freeScalars (r : ℕ) : EquivariantIdempotent (1 : G →* (ℂ →ₐ[ℂ] ℂ)) where
  rank := r
  rep := 1
  continuous_rep := continuous_const
  matrix := 1
  isIdempotentElem := IsIdempotentElem.one
  equivariant g := by
    rw [show (1 : Matrix (Fin r) (Fin r) ℂ).map ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g) = 1 from
      Matrix.ext fun a b => by simp]
    simp

/-- **For the trivial group the equivariant `K_0` of the numbers is infinite cyclic**, by the
rank. -/
theorem exists_addEquiv_int : ∃ e : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ≃+ ℤ,
    ∀ x, rankHom (AlgHom.id ℂ ℂ) x = (e x : ℂ) := by
  have hsum : ∀ a b, of (freeScalars G (a + b)) = of (freeScalars G a) + of (freeScalars G b) := by
    intro a b
    rw [← of_sum]
    congr 1
    simp only [freeScalars, EquivariantIdempotent.sum]
    congr 1
    · exact MonoidHom.ext fun g => by
        simp [EquivariantIdempotent.sumRep]
    · exact (submatrix_one_equiv finSumFinEquiv.symm).symm.trans
        (congrArg (fun M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ =>
          reindex finSumFinEquiv finSumFinEquiv M) fromBlocks_one.symm)
  let z : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) := of (freeScalars G 1)
  have hfree : ∀ r, of (freeScalars G r) = (r : ℤ) • z := fun r => by
    induction r with
    | zero =>
      rw [Nat.cast_zero, zero_zsmul]
      exact add_eq_left.1 (hsum 0 0).symm
    | succ r ih => rw [hsum, ih, Nat.cast_succ, add_smul, one_smul]
  have hmem : ∀ P : EquivariantIdempotent (1 : G →* (ℂ →ₐ[ℂ] ℂ)), ∃ r : ℕ, of P = (r : ℤ) • z := by
    intro P
    obtain ⟨r, σ, -, ⟨u, v, h₁, h₂, h₃, h₄⟩, -⟩ := exists_idemEquiv_free (q := MonoidHom.id G)
      (χ := fun _ => 1) P.continuous_rep P.isIdempotentElem
      (fun g => by
        have h := P.equivariant g
        rw [show P.matrix.map ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g) = P.matrix from
          Matrix.ext fun a b => by simp] at h
        simpa using h)
    refine ⟨r, (of_eq_of_equivalent ?_).trans (hfree r)⟩
    have hσ : ∀ g, σ g = (freeScalars G r).rep g := fun g =>
      (congrArg σ (Subsingleton.elim g 1)).trans σ.map_one
    exact ⟨u, v, h₁, h₂, fun g => hσ g ▸ h₃ g, fun g => hσ g ▸ h₄ g⟩
  let rk := rankHom (α := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (AlgHom.id ℂ ℂ)
  have hrk : ∀ n : ℤ, rk (n • z) = n := fun n => by
    rw [map_zsmul]
    simp [rk, z, rankHom_of, freeScalars]
  have hb : Function.Bijective (zmultiplesHom _ z) := by
    refine ⟨fun n n' h => ?_, fun x => ?_⟩
    · simpa [hrk] using congrArg rk h
    · induction x using QuotientAddGroup.induction_on with
      | H x =>
        induction x using FreeAbelianGroup.induction_on with
        | zero => exact ⟨0, map_zero _⟩
        | of P =>
          obtain ⟨r, hr⟩ := hmem P
          exact ⟨r, hr.symm⟩
        | neg P h =>
          obtain ⟨n, hn⟩ := h
          exact ⟨-n, by rw [map_neg, hn]; rfl⟩
        | add a b ha hb =>
          obtain ⟨n, hn⟩ := ha
          obtain ⟨n', hn'⟩ := hb
          exact ⟨n + n', by rw [map_add, hn, hn']; rfl⟩
  refine ⟨(AddEquiv.ofBijective _ hb).symm, fun x => ?_⟩
  obtain ⟨n, rfl⟩ := (AddEquiv.ofBijective _ hb).surjective x
  rw [AddEquiv.symm_apply_apply, AddEquiv.ofBijective_apply, zmultiplesHom_apply]
  exact hrk n

end equivariantK0

namespace AlgAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [Subsingleton G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- **For the trivial group an algebra isomorphic to the numbers has infinite cyclic `K_0`.** -/
theorem nonempty_k0_addEquiv_int (α : AlgAction G A) (f : A →ₙₐ[ℂ] ℂ)
    (hf : Function.Bijective f) : Nonempty (α.k0 ≃+ ℤ) := by
  obtain ⟨e, -⟩ := equivariantK0.exists_addEquiv_int G
  have h : ∀ g b, f (α.toFun g b) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (f b) := fun g b => by
    rw [Subsingleton.elim g 1, α.map_one]
    rfl
  exact ⟨(AddEquiv.ofBijective ((equivariantK0.map (Unitization.lift f) (α.lift_unitAction f h)).comp
    α.k0.subtype) (α.bijective_map_k0 f h hf)).trans e⟩

end AlgAction

end KTheory
