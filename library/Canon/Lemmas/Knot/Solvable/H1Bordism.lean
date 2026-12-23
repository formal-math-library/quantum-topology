/-
Solutions, bordisms over the first homology and dual classes.
-/
import Canon.Knot.Solvable
import Canon.Lemmas.Knot.Solvable.DualLagrangians
import Mathlib.Algebra.Module.Torsion.Prod

/-!
# Bordisms over the first homology

A solution is an `H₁`-bordism, and an `H₁`-bordism for a space is one for every space homeomorphic
to it.  An `H₁`-bordism without torsion in its second homology is a solution exactly if it has dual
classes.

## Main results

* `TopManifold.IsSolution.isH1Bordism`: solutions are `H₁`-bordisms.
* `TopManifold.IsH1Bordism.comp_homeomorph`: change of the boundary space.
* `TopManifold.IsH1Bordism.isSolution`: bordisms without second homology are solutions.
* `Supplements.hasDualClasses_of_isSolution`: solutions have dual classes.
* `Supplements.isTorsionFree_of_isSolution`: their second homology has no torsion.
* `Supplements.nonempty_basis_of_isSolution`: it has a basis.
* `Supplements.isTorsionFree_of_linearEquiv`, `Supplements.isTorsionFree_of_bijective`: modules
  without torsion.
* `Supplements.HasDualClasses.isSolution`: dual classes make an `H₁`-bordism a solution.
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace TopManifold

variable {M M' W : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace W]
  {i : C(M, W)}

/-- A solution is an `H₁`-bordism. -/
theorem IsSolution.isH1Bordism {m : ℕ} (h : IsSolution m i) : IsH1Bordism i :=
  h.1

/-- An `H₁`-bordism for a space is one for every space homeomorphic to it. -/
theorem IsH1Bordism.comp_homeomorph (h : IsH1Bordism i) (e : M' ≃ₜ M) :
    IsH1Bordism (i.comp (e : C(M', M))) := by
  obtain ⟨hW, hc, hi, hr, hH⟩ := h
  refine ⟨hW, hc, hi.comp e.isEmbedding, ?_, ?_⟩
  · simp [Set.range_comp, e.surjective.range_eq, hr]
  · have : IsIso (TopCat.ofHom (e : C(M', M))) :=
      (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) e).isIso_hom
    have := (ConcreteCategory.isIso_iff_bijective _).2 hH
    rw [TopCat.ofHom_comp, Functor.map_comp]
    exact ConcreteCategory.bijective_of_isIso _

end TopManifold

namespace Supplements

open TopManifold

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)} {m : ℕ}

/-- A solution has dual classes. -/
theorem hasDualClasses_of_isSolution (h : IsSolution m i) :
    HasDualClasses ((m + 1) / 2) (m / 2) W :=
  hasDualClasses_of_hasLagrangianWithDuals h.2

/-- The second homology of a solution has no torsion. -/
theorem isTorsionFree_of_isSolution (h : IsSolution m i) :
    Module.IsTorsionFree ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨k, B, -⟩, -⟩ := h
  have := Module.Free.of_basis B
  infer_instance

/-- The second homology of a solution has a basis of `2k` classes, where `2k` is its rank. -/
theorem nonempty_basis_of_isSolution (h : IsSolution m i) {k : ℕ}
    (hk : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * k) :
    Nonempty (Module.Basis (Fin k ⊕ Fin k) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨l, B, -⟩, -⟩ := h
  rw [← B.mk_eq_rank'', Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin, ← two_mul] at hk
  have hk : 2 * l = 2 * k := by exact_mod_cast hk
  obtain rfl : l = k := by omega
  exact ⟨B⟩

/-- A module isomorphic to one without torsion has no torsion. -/
theorem isTorsionFree_of_linearEquiv {R A B : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [Module.IsTorsionFree R A] (e : A ≃ₗ[R] B) :
    Module.IsTorsionFree R B :=
  e.symm.injective.moduleIsTorsionFree e.symm (map_smul e.symm)

/-- A module that is the sum of two modules without torsion has no torsion. -/
theorem isTorsionFree_of_bijective {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C] [Module.IsTorsionFree R A]
    [Module.IsTorsionFree R B] {f : A →ₗ[R] C} {g : B →ₗ[R] C}
    (h : Function.Bijective fun p : A × B => f p.1 + g p.2) : Module.IsTorsionFree R C :=
  isTorsionFree_of_linearEquiv (.ofBijective (f.coprod g) h)

/-- Dual classes of an `H₁`-bordism without torsion in the second homology make it a solution. -/
theorem HasDualClasses.isSolution [Module.IsTorsionFree ℤ (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))]
    (hL : HasDualClasses ((m + 1) / 2) (m / 2) W) (h : IsH1Bordism i) : IsSolution m i :=
  ⟨h, hL.hasLagrangianWithDuals (by omega) h⟩

/-- An `H₁`-bordism without second homology is a solution of every level. -/
theorem _root_.TopManifold.IsH1Bordism.isSolution [Subsingleton (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))]
    (h : IsH1Bordism i) (m : ℕ) : IsSolution m i := by
  obtain ⟨⟨-, -, ⟨o⟩, -⟩, hc, -⟩ := id h
  exact HasDualClasses.isSolution ⟨W, W, _, _, .id W, .id W, Classical.arbitrary W, o, o, 0,
    Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩ h

end Supplements
