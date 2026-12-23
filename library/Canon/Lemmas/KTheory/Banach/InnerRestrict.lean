/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BoundaryRestrict

/-!
# Inner changes of group act trivially

The equivariant `K_0` class of a group action does not change when the group is changed by
conjugation with one of its elements and the algebra is moved back by the action of the inverse
of that element: the representation of an idempotent intertwines the two.

## Main results

* `KTheory.AlgAction.k0Map_k0Restrict_conj`: the invariance of the classes.
-/

noncomputable section

open Matrix

namespace KTheory.AlgAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (α : AlgAction G A)

/-- An idempotent is equivalent to its translate. -/
private theorem equivalent_translate {g : G} {φ : G →* G} (hφ : ∀ h, φ h = g * h * g⁻¹)
    (hc : Continuous φ) {f : A →ₙₐ[ℂ] A} (hf : (α.comap φ hc).IsEquivariant α f)
    (hfa : ∀ a, f a = α.toFun g⁻¹ a) (P : EquivariantIdempotent α.unitAction) :
    EquivariantIdempotent.Equivalent
      ((α.restrictIdempotent φ hc P).map (AlgAction.unitMap f) hf.unitMap) P := by
  obtain ⟨n, ρ, hρ, e, he, hP⟩ := P
  set c : ℂ →+* Unitization ℂ A := algebraMap ℂ (Unitization ℂ A)
  set Rg := (ρ g).map c
  set Rg' := (ρ g⁻¹).map c
  have hmul : ∀ k l, (ρ k).map c * (ρ l).map c = (ρ (k * l)).map c := fun k l => by
    rw [map_mul, Matrix.map_mul]
  have hR : Rg * Rg' = 1 := by
    rw [hmul, mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hR' : Rg' * Rg = 1 := by
    rw [hmul, inv_mul_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hmat : e.map (AlgAction.unitMap f) = e.map (α.unitAction g⁻¹) := by
    ext i j <;> simp [unitAction_apply, hfa]
  have hconj : e.map (AlgAction.unitMap f) = Rg * e * Rg' := by
    rw [hmat, ← one_mul (e.map (α.unitAction g⁻¹)), ← hR, mul_assoc, mul_assoc]
    exact congrArg (Rg * ·) (hP g⁻¹)
  have hfix : ∀ (h : G) (M : Matrix (Fin n) (Fin n) ℂ),
      (M.map c).map (α.unitAction h) = M.map c := fun h M => by
    ext i j <;> simp [c]
  have h₁ : Rg * e * (e * Rg') = e.map (AlgAction.unitMap f) := by
    rw [hconj, mul_assoc Rg e (e * Rg'), ← mul_assoc e e Rg', he.eq, ← mul_assoc]
  have h₂ : e * Rg' * (Rg * e) = e := by
    rw [mul_assoc, ← mul_assoc Rg' Rg, hR', one_mul, he.eq]
  have h₃ : ∀ h, (ρ h).map c * (e * Rg').map (α.unitAction h) = e * Rg' * (ρ (φ h)).map c :=
    fun h => by
      rw [Matrix.map_mul, hfix, ← mul_assoc, hP h, mul_assoc, mul_assoc, hmul, hmul, hφ,
        mul_assoc g h, inv_mul_cancel_left]
  have h₄ : ∀ h, (ρ (φ h)).map c * (Rg * e).map (α.unitAction h) = Rg * e * (ρ h).map c :=
    fun h => by
      rw [Matrix.map_mul, hfix, ← mul_assoc, hmul, hφ, inv_mul_cancel_right, ← hmul, mul_assoc,
        hP h, ← mul_assoc]
  exact ⟨e * Rg', Rg * e, h₁, h₂, h₃, h₄⟩

/-- **The classes are invariant**: the change of group by conjugation with `g`, followed by the
action of `g⁻¹` on the algebra, is the identity. -/
theorem k0Map_k0Restrict_conj {g : G} {φ : G →* G} (hφ : ∀ h, φ h = g * h * g⁻¹)
    (hc : Continuous φ) {f : A →ₙₐ[ℂ] A} (hf : (α.comap φ hc).IsEquivariant α f)
    (hfa : ∀ a, f a = α.toFun g⁻¹ a) (x : α.k0) : k0Map f hf (α.k0Restrict φ hc x) = x := by
  refine Subtype.ext ?_
  show unitK0Map f hf (α.unitK0Restrict φ hc x) = x
  refine DFunLike.congr_fun (k0_hom_ext
    (φ := (unitK0Map f hf).comp (α.unitK0Restrict φ hc))
    (ψ := AddMonoidHom.id (equivariantK0 α.unitAction)) fun P => ?_)
    (x : equivariantK0 α.unitAction)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, unitK0Restrict,
    equivariantK0.lift_of, unitK0Map_of]
  exact equivariantK0.of_eq_of_equivalent (α.equivalent_translate hφ hc hf hfa P)

end KTheory.AlgAction
