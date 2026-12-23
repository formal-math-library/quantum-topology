/-
Criteria for prefactorization algebras in differentiable pro-cochain complexes.
-/
import Canon.FieldTheory.BV.QuantumObservables.DifferentiableDescent
import Canon.Lemmas.FurtherNotions.CompletedDescent.BoundedProducts
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothFamilies

/-!
# Prefactorization algebras in differentiable cochain complexes

A prefactorization algebra in differentiable cochain complexes has smooth products of all finite
families of disjoint opens.  It is enough that those of two opens are smooth.  A complete filtration
by convenient vector spaces gives one in differentiable pro-cochain complexes when each linear form
vanishes on a step.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.hasDifferentiableValues_of_mul`: products of two opens.
* `FurtherNotions.PrefactorizationAlgebra.isDifferentiableFiltration_of_forms`: filtrations.
-/

open Set TopologicalSpace

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] [Algebra ℝ R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- A prefactorization algebra whose values are convenient vector spaces, with a bounded
differential, is one in differentiable cochain complexes if the products of two disjoint opens are
bounded. -/
theorem hasDifferentiableValues_of_mul
    (h : ∀ (U : Opens X) (p : ℤ),
      letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
      IsConvenientOn (fun φ : probe U p => φ.1) univ)
    (hd : ∀ (U : Opens X) (p : ℤ), IsScalarlyBoundedMap (fun φ : probe U p => φ.1)
      (fun φ : probe U (p + 1) => φ.1) univ ((F.obj U).d p (p + 1)))
    (hmul : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r) (A : Set ((F.obj U).X p)) (B : Set ((F.obj V).X q)),
      IsScalarlyBounded (fun φ : probe U p => φ.1) A →
        IsScalarlyBounded (fun φ : probe V q => φ.1) B →
          IsScalarlyBounded (fun φ : probe W r => φ.1)
            (image2 (fun a b => F.mul hU hV h hr a b) A B)) :
    HasDifferentiableValues F probe :=
  ⟨h, hd, isScalarlyBoundedMap_extend hmul, isScalarlyBounded_prod hmul⟩

/-- **A complete filtration by convenient vector spaces** makes the values limits of their quotients
as differentiable vector spaces if each linear form vanishes on a step. -/
theorem isDifferentiableFiltration_of_forms
    {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)} (hS : IsCompleteFiltration F S)
    (h : ∀ (k : ℕ) (U : Opens X) (p : ℤ),
      letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
      IsConvenientOn (fun φ : probe U p => φ.1) (S k U p))
    (hP : ∀ (U : Opens X) (p : ℤ), ∀ φ ∈ probe U p, ∃ k, ∀ x ∈ S k U p, φ x = 0) :
    IsDifferentiableFiltration F S probe := by
  refine ⟨hS, fun k U p => ⟨h k U p, fun W hU a => hS.extend_mem hU⟩,
    fun d N _ _ _ _ _ U p b hb hbS => hS.exists_limit_families (fun φ hφ x y => ?_) (hP U p) hb hbS⟩
  exact @IsConvenientOn.map_add _ _ _ (_) _ _ (h 0 U p) ⟨φ, hφ⟩ x ((hS.zero U p).ge trivial) y
    ((hS.zero U p).ge trivial)

/-- The linear forms that make the values differentiable complexes separate points. -/
theorem HasDifferentiableValues.eq_zero (hP : HasDifferentiableValues F probe) {U : Opens X} {p : ℤ}
    {x : (F.obj U).X p} (h : ∀ φ ∈ probe U p, φ x = 0) : x = 0 :=
  @IsConvenientOn.eq_zero _ _ _ (_) _ _ (hP.1 U p) x trivial fun φ => h φ.1 φ.2

/-- These forms are linear. -/
theorem HasDifferentiableValues.map_smul [∀ U p, Module ℝ ((F.obj U).X p)]
    [∀ U p, IsScalarTower ℝ R ((F.obj U).X p)] (hP : HasDifferentiableValues F probe)
    {U : Opens X} {p : ℤ} {φ : (F.obj U).X p → ℝ} (hφ : φ ∈ probe U p) (r : ℝ)
    (x : (F.obj U).X p) : φ (r • x) = r * φ x := by
  rw [← algebraMap_smul R r x]
  exact @IsConvenientOn.map_smul _ _ _ (_) _ _ (hP.1 U p) ⟨φ, hφ⟩ r x trivial

end FurtherNotions.PrefactorizationAlgebra
