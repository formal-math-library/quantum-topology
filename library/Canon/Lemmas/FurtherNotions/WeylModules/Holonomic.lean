import Canon.Lemmas.ClassicalLanglands.Holonomic.Bridge
import Canon.Lemmas.ClassicalLanglands.Holonomic.Operations
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-!
# Holonomic modules in exact sequences

Over a field of characteristic zero the holonomic modules over the Weyl algebra `D(n)` are a Serre
class, they have finite length, and those that are not zero have dimension exactly `n`.

## Main results

* `FurtherNotions.isSerreClass_holonomic`: submodules, quotients and extensions of holonomic modules are
  holonomic.
* `FurtherNotions.holonomic_le_isFiniteLength`: holonomic modules have finite length.
* `FurtherNotions.le_of_rank_span_le`: Bernstein's inequality.
-/

universe u w

open CategoryTheory WeylAction

namespace FurtherNotions

variable {k : Type u} [Field k] {n : ℕ}

/-- The submodules of a module over the Weyl algebra are invariant subspaces. -/
theorem isInvariant_restrictScalars {M : Type w} [AddCommGroup M] [Module k M]
    [Module (WeylAlgebra k (Fin n)) M] [IsScalarTower k (WeylAlgebra k (Fin n)) M]
    (N : Submodule (WeylAlgebra k (Fin n)) M) :
    (ofModule (k := k) (n := n) M).IsInvariant (N.restrictScalars k) :=
  ⟨fun _ _ hm => N.smul_mem _ hm, fun _ _ hm => N.smul_mem _ hm⟩

/-- An extension of holonomic modules is holonomic. -/
theorem isHolonomic_of_exact [CharZero k] {M M' M'' : Type w} [AddCommGroup M] [Module k M]
    [Module (WeylAlgebra k (Fin n)) M] [IsScalarTower k (WeylAlgebra k (Fin n)) M]
    [AddCommGroup M'] [Module k M'] [Module (WeylAlgebra k (Fin n)) M']
    [IsScalarTower k (WeylAlgebra k (Fin n)) M'] [AddCommGroup M''] [Module k M'']
    [Module (WeylAlgebra k (Fin n)) M''] [IsScalarTower k (WeylAlgebra k (Fin n)) M'']
    {f : M' →ₗ[WeylAlgebra k (Fin n)] M} {g : M →ₗ[WeylAlgebra k (Fin n)] M''}
    (h : Function.Exact f g) (h' : WeylAlgebra.IsHolonomic k (Fin n) M')
    (h'' : WeylAlgebra.IsHolonomic k (Fin n) M'') : WeylAlgebra.IsHolonomic k (Fin n) M := by
  rw [← isHolonomic_ofModule_iff] at h' h'' ⊢
  let N := (LinearMap.range f).restrictScalars k
  have hN : (ofModule (k := k) (n := n) M).IsInvariant N := isInvariant_restrictScalars _
  refine IsHolonomic.of_extension hN
    (h'.of_surjective ((f.restrictScalars k).codRestrict N fun x => ⟨x, rfl⟩)
      (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩) (fun i m => Subtype.ext (map_smul f _ m))
      fun i m => Subtype.ext (map_smul f _ m))
    (h''.of_injective (N.liftQ (g.restrictScalars k) fun _ hx => (h _).2 hx) ?_ ?_ ?_)
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨x⟩ hx
    exact (Submodule.Quotient.mk_eq_zero N).2 ((h x).1 hx)
  · rintro i ⟨m⟩
    exact map_smul g _ m
  · rintro i ⟨m⟩
    exact map_smul g _ m

/-- **Submodules, quotients and extensions of holonomic modules are holonomic.** -/
theorem isSerreClass_holonomic [CharZero k] :
    (WeylAlgebra.holonomic k (Fin n) :
      ObjectProperty (ModuleCat.{w} (WeylAlgebra k (Fin n)))).IsSerreClass := by
  let (M : ModuleCat.{w} (WeylAlgebra k (Fin n))) :=
    Module.restrictScalars k (WeylAlgebra k (Fin n)) M
  have (M : ModuleCat.{w} (WeylAlgebra k (Fin n))) :=
    IsScalarTower.restrictScalars k (WeylAlgebra k (Fin n)) M
  have h (M : ModuleCat.{w} (WeylAlgebra k (Fin n))) : WeylAlgebra.holonomic k (Fin n) M ↔
      (ofModule (k := k) (n := n) M).IsHolonomic := isHolonomic_ofModule_iff.symm
  exact
    { exists_zero := ⟨ModuleCat.of _ PUnit, ModuleCat.isZero_of_subsingleton _, (h _).2
        ⟨fun _ => ⊤, 0, ⟨fun _ _ _ => le_rfl, fun _ => inferInstance, fun _ _ _ _ => trivial,
          fun _ _ _ _ => trivial, fun _ => ⟨0, trivial⟩⟩, fun _ => by
            rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _⟩⟩
      prop_of_mono := fun {X Y} f _ hY => (h X).2 (((h Y).1 hY).of_injective
        (f.hom.restrictScalars k) ((ModuleCat.mono_iff_injective f).1 inferInstance)
        (fun _ m => map_smul f.hom _ m) fun _ m => map_smul f.hom _ m)
      prop_of_epi := fun {X Y} f _ hX => (h Y).2 (((h X).1 hX).of_surjective
        (f.hom.restrictScalars k) ((ModuleCat.epi_iff_surjective f).1 inferInstance)
        (fun _ m => map_smul f.hom _ m) fun _ m => map_smul f.hom _ m)
      prop_X₂_of_shortExact := fun {S} hS h₁ h₃ => isHolonomic_of_exact
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact) h₁ h₃ }

/-- **Holonomic modules have finite length.** -/
theorem holonomic_le_isFiniteLength [CharZero k] :
    (WeylAlgebra.holonomic k (Fin n) : ObjectProperty (ModuleCat.{w} (WeylAlgebra k (Fin n)))) ≤
      ModuleCat.isFiniteLength (WeylAlgebra k (Fin n)) := fun M hM => by
  let := Module.restrictScalars k (WeylAlgebra k (Fin n)) M
  have := IsScalarTower.restrictScalars k (WeylAlgebra k (Fin n)) M
  have hM : (ofModule (k := k) (n := n) M).IsHolonomic := isHolonomic_ofModule_iff.2 hM
  let e : Submodule (WeylAlgebra k (Fin n)) M ↪o
      {N : Submodule k M // (ofModule (k := k) (n := n) M).IsInvariant N} :=
    OrderEmbedding.ofMapLEIff
      (fun N => ⟨N.restrictScalars k, isInvariant_restrictScalars N⟩) fun _ _ => Iff.rfl
  have := hM.wellFoundedGT
  have := hM.wellFoundedLT
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_iff'.2 e.wellFoundedGT, e.wellFoundedLT⟩

/-- **Bernstein's inequality**: the dimension of a module that is not zero is at least `n`. -/
theorem le_of_rank_span_le [CharZero k] {M : Type w} [AddCommGroup M] [Module k M] [Nontrivial M]
    [Module (WeylAlgebra k (Fin n)) M] [IsScalarTower k (WeylAlgebra k (Fin n)) M] {S : Finset M}
    (hS : Submodule.span (WeylAlgebra k (Fin n)) (S : Set M) = ⊤) {c d : ℕ}
    (h : ∀ p : ℕ, Module.rank k (Submodule.span k (Set.image2 (· • ·)
      (WeylAlgebra.bernsteinFiltration k (Fin n) p : Set (WeylAlgebra k (Fin n))) (S : Set M))) ≤
        (c * (p + 1) ^ d : ℕ)) : n ≤ d :=
  (isFiltration_span hS fun p => Module.rank_lt_aleph0_iff.1
    ((h p).trans_lt Cardinal.natCast_lt_aleph0)).le_of_finrank_le
      fun p => Module.finrank_le_of_rank_le (h p)

end FurtherNotions
