import Canon.Lemmas.ClassicalLanglands.SixOperations.Assembly
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDual
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjection
import Canon.Lemmas.LanglandsStatement.DeRhamDualityInputs
import Canon.Lemmas.LanglandsStatement.DeRhamStrata
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The size of compactly supported de Rham cohomology

The maps from `Ext^{n-j}(M_Z, O_n)` to `Ext^{2n}(O_n, O_n)` that commute with the endomorphisms of
`O_n` inject by the trace of Poincaré duality into the dual of `Ext^{n-j}(M_Z, O_n)`. So if these
groups vanish but for one dimension, the compactly supported de Rham cohomology is at most as large
as the remaining one; no connectedness is needed.

## Main results

* `Semipurity.finite_and_finrank_equivariant_le`: the trace.
* `Semipurity.finite_and_finrank_compactDeRham_le`: the bound.
-/

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace Semipurity

section Trace

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {O M : SheafOfModules.{u} R} {Z : Set T}
  (hZ : IsLocallyClosed Z) {n : ℕ} (j : ℤ)

/-- A functional making composition with endomorphisms non-degenerate embeds the equivariant maps
into the dual. -/
theorem finite_and_finrank_equivariant_le (τ : Ext.{u} O O (2 * n) →ₗ[k] k)
    (hτ : Function.Injective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))
    [Module.Finite k (IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j))] :
    Module.Finite k (SupportDual.equivariant (k := k) O M hZ n j) ∧
      Module.finrank k (SupportDual.equivariant (k := k) O M hZ n j) ≤
        Module.finrank k (IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j)) := by
  let L : SupportDual.equivariant (k := k) O M hZ n j →ₗ[k]
      Module.Dual k (IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j)) :=
    (LinearMap.llcomp k _ _ _ τ).comp (SupportDual.equivariant (k := k) O M hZ n j).subtype
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun φ hφ => Subtype.ext (LinearMap.ext fun b => ?_)
    refine hτ ((LinearMap.ext fun f => ?_).trans (map_zero _).symm)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective O O).2 f
    rw [LinearMap.compr₂_apply, yonedaMap_apply, ← φ.2 g b]
    exact LinearMap.congr_fun hφ _
  exact ⟨Module.Finite.of_injective L hL,
    (LinearMap.finrank_le_finrank_of_injective hL).trans_eq Subspace.dual_finrank_eq⟩

end Trace

/-- A product of functors to modules all but one of which vanish at an object is at most as large
there as that one. -/
theorem finite_and_finrank_moduleProduct_le {k : Type u} [Field k] {C : Type*} [Category C]
    (F : ℕ → C ⥤ ModuleCat.{u} k) (A : C) (n₀ : ℕ) [Module.Finite k ((F n₀).obj A)]
    (h : ∀ n, n ≠ n₀ → Subsingleton ((F n).obj A)) :
    Module.Finite k ((moduleProduct F).obj A) ∧
      Module.finrank k ((moduleProduct F).obj A) ≤ Module.finrank k ((F n₀).obj A) := by
  let p : (∀ n, (F n).obj A) →ₗ[k] (F n₀).obj A := LinearMap.proj n₀
  have hp : Function.Injective p := fun a b hab => funext fun n => by
    rcases eq_or_ne n n₀ with rfl | hn
    · exact hab
    · exact (h n hn).elim _ _
  have : Module.Finite k (∀ n, (F n).obj A) := Module.Finite.of_injective p hp
  exact ⟨this, LinearMap.finrank_le_finrank_of_injective hp⟩

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Z : Set X.left} (hZ : IsLocallyClosed Z)

/-- **The bound on compactly supported de Rham cohomology** when only one dimension contributes. -/
theorem finite_and_finrank_compactDeRham_le {j : ℤ} {n₀ q : ℕ} (hq : (q : ℤ) = n₀ - j)
    (hother : ∀ n p : ℕ, n ≠ n₀ → (p : ℤ) = n - j →
      Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModuleOfDim X n) p))
    [Module.Finite k (Ext.{u} ((extendByZero hZ).obj M) (structureModuleOfDim X n₀) q)] :
    Module.Finite k ((compactDeRham X hZ j).obj M) ∧
      Module.finrank k ((compactDeRham X hZ j).obj M) ≤
        Module.finrank k (Ext.{u} ((extendByZero hZ).obj M) (structureModuleOfDim X n₀) q) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  have hd := fun n => hasNatDuality_structureModuleOfDim_of_isProper holonomicPreservation
    (fun g hg => holonomicPreservation.exists_closedAdjunction g hg)
    (fun g hg => holonomicPreservation.nonempty_holDual_comp_holPush_iso g hg)
    (fun g hg => haveI := hg; holonomicPreservation.nonempty_holPush_comp g _)
    (fun f d hf => haveI : SmoothOfRelativeDimension d f.hom.left := hf
      nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension f.hom d) X n
  have hO := fun n (a : ℤ) => (holonomicComplexes X).le_shift a _
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (X := X) n))
  obtain ⟨τ, hτ, -⟩ := exists_perfect_yonedaMap (holonomicComplexes X) hO hd (hO n₀) n₀
  let e := intExtEquiv (k := k) ((extendByZero hZ).obj M) (structureModuleOfDim X n₀) hq
  have : Module.Finite k
      (IntExt ((extendByZero hZ).obj M) (structureModuleOfDim X n₀) ((n₀ : ℤ) - j)) :=
    Module.Finite.equiv e.symm
  obtain ⟨hfin, hle⟩ := finite_and_finrank_equivariant_le (M := M) hZ j τ hτ.1
  have hsub : ∀ n, n ≠ n₀ → Subsingleton
      (SupportDual.equivariant (k := k) (structureModuleOfDim X n) M hZ n j) := fun n hn => by
    have : Subsingleton
        (IntExt ((extendByZero hZ).obj M) (structureModuleOfDim X n) ((n : ℤ) - j)) :=
      ⟨fun a b => funext fun m => (hother n m.1 hn m.2).elim _ _⟩
    exact ⟨fun φ ψ => Subtype.ext (LinearMap.ext fun b => by
      rw [Subsingleton.elim b 0, map_zero, map_zero])⟩
  have : Module.Finite k ((SupportDual.equivariantFunctor k (structureModuleOfDim X n₀) hZ n₀
      j).obj M) := hfin
  have h := finite_and_finrank_moduleProduct_le
    (fun n => SupportDual.equivariantFunctor k (R := differentialOperatorSheaf X)
      (structureModuleOfDim X n) hZ n j) M n₀ hsub
  exact ⟨h.1, h.2.trans (hle.trans_eq e.finrank_eq)⟩

end Semipurity
