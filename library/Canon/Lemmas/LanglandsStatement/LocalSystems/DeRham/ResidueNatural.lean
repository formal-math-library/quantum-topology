import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Forms of a base change are spanned by forms of the base

If `B` is the base change of an algebra `A` over `k` to `R`, the differentials of `B` over `R` are
spanned over `R` by the products `a db` of functions of `A`.  So a residue on them is determined
by its values there, and residues with the same values commute with extension of `R`.

## Main results

* `DeRhamPairing.span_smul_D_eq_top`.
* `DeRhamPairing.residue_ext`.
* `DeRhamPairing.residue_map_eq`: compatibility with extension of the ring of constants.
-/

universe u

namespace DeRhamPairing

open KaehlerDifferential

variable (k R A B : Type u) [CommRing k] [CommRing R] [CommRing A] [CommRing B] [Algebra k R]
  [Algebra k A] [Algebra k B] [Algebra A B] [Algebra R B] [IsScalarTower k R B]
  [IsScalarTower k A B]

/-- The products `a db` of functions of the base span the forms of a base change. -/
theorem span_smul_D_eq_top [Algebra.IsPushout k R A B] :
    Submodule.span R (Set.range fun p : A × A =>
      algebraMap A B p.1 • D R B (algebraMap A B p.2)) = ⊤ := by
  set S := Submodule.span R (Set.range fun p : A × A =>
    algebraMap A B p.1 • D R B (algebraMap A B p.2))
  have hA : ∀ (η : Ω[A⁄k]) (a : A), KaehlerDifferential.map k R A B (a • η) ∈ S := fun η => by
    induction (span_range_derivation k A ▸ Submodule.mem_top :
      η ∈ Submodule.span A (Set.range (D k A))) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      intro a
      rw [map_smul, map_D, ← algebraMap_smul B a]
      exact Submodule.subset_span ⟨(a, b), rfl⟩
    | zero => exact fun a => by simp
    | add x y _ _ hx hy => exact fun a => by rw [smul_add, map_add]; exact S.add_mem (hx a) (hy a)
    | smul c x _ hx => exact fun a => by rw [smul_smul]; exact hx _
  refine Submodule.eq_top_iff'.2 fun ω => ?_
  induction ω using (KaehlerDifferential.isBaseChange k R A B).inductionOn with
  | zero => exact S.zero_mem
  | tmul η => simpa using hA η 1
  | smul r x hx => exact S.smul_mem r hx
  | add x y hx hy => exact S.add_mem hx hy

/-- A linear form on the forms of a base change is determined by the products `a db`. -/
theorem residue_ext [Algebra.IsPushout k R A B] {N : Type*} [AddCommGroup N] [Module R N]
    {ρ ρ' : Ω[B⁄R] →ₗ[R] N}
    (h : ∀ a b, ρ (algebraMap A B a • D R B (algebraMap A B b)) =
      ρ' (algebraMap A B a • D R B (algebraMap A B b))) : ρ = ρ' :=
  LinearMap.ext_on_range (span_smul_D_eq_top k R A B) fun p => h p.1 p.2

variable {k R A B}

/-- Residues with the same values on the base commute with extension of the constants. -/
theorem residue_map_eq [Algebra.IsPushout k R A B] {R' B' : Type u} [CommRing R'] [CommRing B']
    [Algebra R R'] [Algebra B B']
    [Algebra R' B'] [Algebra R B'] [IsScalarTower R R' B'] [IsScalarTower R B B']
    [Algebra A B'] [IsScalarTower A B B'] {ρ : Ω[B⁄R] →ₗ[R] R} {ρ' : Ω[B'⁄R'] →ₗ[R'] R'}
    (h : ∀ a b, ρ' (algebraMap A B' a • D R' B' (algebraMap A B' b)) =
      algebraMap R R' (ρ (algebraMap A B a • D R B (algebraMap A B b)))) (ω : Ω[B⁄R]) :
    ρ' (KaehlerDifferential.map R R' B B' ω) = algebraMap R R' (ρ ω) := by
  refine LinearMap.congr_fun (residue_ext k R A B
    (ρ := (ρ'.restrictScalars R).comp ((KaehlerDifferential.map R R' B B').restrictScalars R))
    (ρ' := (Algebra.linearMap R R').comp ρ) fun a b => ?_) ω
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Algebra.linearMap_apply]
  rw [map_smul, map_D, ← algebraMap_smul B' (algebraMap A B a),
    ← IsScalarTower.algebraMap_apply A B B', ← IsScalarTower.algebraMap_apply A B B', h]

end DeRhamPairing
