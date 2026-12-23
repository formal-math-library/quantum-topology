import Canon.Lemmas.LieSuper.SymmetricAlgebra

/-!
# Derivations of the symmetric algebra of a Lie superalgebra

For a homogeneous element `x` of a Lie superalgebra `g` there is exactly one derivation of `S(g)`,
in the graded sense, that extends `y ↦ [x, y]`: the adjoint action of `x`. The invariants of `S(g)`
are the elements that all these derivations annihilate.

## Main results

* `LieSuper.eq_adjointAction_iff`;
* `LieSuper.mem_symmetricInvariants_iff_derivation`.
-/

namespace LieSuper

open UniversalEnveloping

variable {R L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L} {p : ZMod 2} {x : L}

/-- The adjoint action of a homogeneous `x ∈ g` is the only derivation of `S(g)`, in the graded
sense, that extends `y ↦ [x, y]`. -/
theorem eq_adjointAction_iff (hx : x ∈ g.part p)
    {D : SuperSymmetricAlgebra g →ₗ[R] SuperSymmetricAlgebra g} :
    D = adjointAction g x ↔
      (∀ y, D (SuperSymmetricAlgebra.ι g y) = SuperSymmetricAlgebra.ι g (g.bracket x y)) ∧
      ∀ i, ∀ a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i, ∀ b,
        D (a * b) = D a * b + (-1 : R) ^ (p.val * i.val) • (a * D b) := by
  refine ⟨?_, fun ⟨hι, hD⟩ => LinearMap.ext fun u => ?_⟩
  · rintro rfl
    exact ⟨adjointAction_ι x, fun i a ha b => adjointAction_mul hx ha b⟩
  have hom : ∀ (j : ZMod 2) (y : L), y ∈ g.part j → ∀ v, D v = adjointAction g x v →
      D (SuperSymmetricAlgebra.ι g y * v) =
        adjointAction g x (SuperSymmetricAlgebra.ι g y * v) := fun j y hy v hv => by
    rw [hD j _ (ι_mem_part hy), hι, hv, adjointAction_ι_mul hx hy]
  induction u using UniversalEnveloping.induction_left with
  | one =>
    have h := hD 0 1 (SetLike.one_mem_graded (part _)) 1
    rw [mul_one, mul_one, ZMod.val_zero, mul_zero, pow_zero, one_smul, one_mul,
      left_eq_add] at h
    rw [h, adjointAction_one]
  | add u v hu hv => rw [map_add, hu, hv, map_add]
  | smul r u hu => rw [map_smul, hu, map_smul]
  | ι_mul y v hv =>
    have h : SuperSymmetricAlgebra.ι g y * v =
        SuperSymmetricAlgebra.ι g ((g.part 0).projection (g.part 1) g.isCompl y) * v +
          SuperSymmetricAlgebra.ι g ((g.part 1).projection (g.part 0) g.isCompl.symm y) * v := by
      rw [← add_mul, ← map_add, Submodule.projection_add_projection_eq_self g.isCompl y]
    rw [h, map_add, hom 0 _ (Submodule.projection_apply_mem g.isCompl y) v hv,
      hom 1 _ (Submodule.projection_apply_mem g.isCompl.symm y) v hv, map_add]

/-- **The invariants of the symmetric algebra.** An element of `S(g)` is invariant if and only if it
is annihilated by every derivation of `S(g)`, in the graded sense, that extends `y ↦ [x, y]` for
some homogeneous `x ∈ g`. -/
theorem mem_symmetricInvariants_iff_derivation {u : SuperSymmetricAlgebra g} :
    u ∈ symmetricInvariants g ↔ ∀ (p : ZMod 2) (x : L), x ∈ g.part p →
      ∀ D : SuperSymmetricAlgebra g →ₗ[R] SuperSymmetricAlgebra g,
        (∀ y, D (SuperSymmetricAlgebra.ι g y) = SuperSymmetricAlgebra.ι g (g.bracket x y)) →
        (∀ i, ∀ a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i, ∀ b,
          D (a * b) = D a * b + (-1 : R) ^ (p.val * i.val) • (a * D b)) → D u = 0 := by
  refine (mem_symmetricInvariants_iff u).trans ⟨fun h p x hx D hι hD => ?_, fun h x => ?_⟩
  · rw [(eq_adjointAction_iff hx).2 ⟨hι, hD⟩, h]
  · have hom : ∀ (p : ZMod 2) (x : L), x ∈ g.part p → adjointAction g x u = 0 := fun p x hx =>
      h p x hx _ (adjointAction_ι x) fun i a ha b => adjointAction_mul hx ha b
    rw [← Submodule.projection_add_projection_eq_self g.isCompl x, adjointAction_add,
      LinearMap.add_apply, hom 0 _ (Submodule.projection_apply_mem g.isCompl x),
      hom 1 _ (Submodule.projection_apply_mem g.isCompl.symm x), add_zero]

end LieSuper
