/-
Smooth functions with compact support as a class of families.
-/
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Morphisms
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyClass

/-!
# Smooth families with compact support

A family of elements of a convenient vector space over a manifold is smooth when its values under
the linear forms are smooth functions.  Bounded linear maps keep the smooth families that vanish
outside a given compact set.

## Main results

* `FamilyClass.isStable_smooth`: bounded linear maps keep these families.
-/

open Set
open scoped Manifold ContDiff

universe u

namespace FamilyClass

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]

variable (d) in
/-- The smooth functions on a manifold of dimension `d` that vanish outside a set. -/
def smooth (C : Set N) : Submodule ℝ (N → ℝ) where
  carrier := {f | ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ t ∉ C, f t = 0}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun t ht => by
    rw [Pi.add_apply, hf.2 t ht, hg.2 t ht, add_zero]⟩
  zero_mem' := ⟨contMDiff_const, fun _ _ => rfl⟩
  smul_mem' c _ hf := ⟨contMDiff_const.mul hf.1, fun t ht => by
    rw [Pi.smul_apply, hf.2 t ht, smul_zero]⟩

/-- **Bounded linear maps keep the smooth families that vanish outside a compact set.** -/
theorem isStable_smooth [IsManifold (𝓡 d) ∞ N] {C : Set N} (hC : IsCompact C) :
    IsStable.{u} (smooth d C) := by
  refine ⟨fun f hf => ?_, fun V ι _ _ φ S hS f hlin hf x hx hxC => ⟨?_, fun t ht => ?_⟩⟩
  · obtain ⟨r, hr⟩ := hC.exists_bound_of_continuousOn hf.1.continuous.continuousOn
    refine ⟨|r|, fun t => ?_⟩
    by_cases ht : t ∈ C
    · exact (hr t ht).trans (le_abs_self r)
    · rw [hf.2 t ht, abs_zero]
      exact abs_nonneg r
  · refine DifferentiableSpace.contMDiff_of_curves fun c hc => ?_
    have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 1) => p 0 := by fun_prop
    have h1 := (ConvenientCurves.isScalarlyBoundedMap_iff_contDiff hS (f := f)
      (ζ := fun (_ : Unit) (r : ℝ) => r) fun _ r x hx x' hx' => hlin r x hx x' hx').1
        (fun B hB hb _ => (hf B hB hb).imp fun C hC => by rintro _ ⟨x, hx, rfl⟩; exact hC x hx)
        1 (fun p => x (c (p 0))) (fun _ => hx _) (fun i => ((hxC i).1.comp hc).contDiff.comp h0) ()
    have h2 : ContDiff ℝ ∞ fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by fun_prop
    simpa [Function.comp_def] using h1.comp h2
  · dsimp only
    rw [hS.eq_zero _ (hx t) fun i => (hxC i).2 t ht]
    simpa using hlin 1 0 hS.zero_mem 0 hS.zero_mem

end FamilyClass
