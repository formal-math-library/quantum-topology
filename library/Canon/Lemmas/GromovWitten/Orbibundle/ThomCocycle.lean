/-
Thom cocycles of an orbibundle.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.GromovWitten.Orbibundle.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Relative

/-!
# Thom cocycles

A Thom cocycle of an orbibundle of rank `v` is a complex cocycle of degree `2 v` on the total space
which vanishes off the zero section and restricts to the complex orientation of the fibres.

## Main definitions

* `GromovWitten.Orbibundle.IsThomCocycle`.

## Main results

* `GromovWitten.Orbibundle.IsThomCocycle.isRelCocycleOn_cup`: products with cocycles of the base.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type u} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ}

/-- A **Thom cocycle**: it vanishes on the simplices off the zero section, and has the value one on
the positive simplices round zero of the fibre of every chart over its centre. -/
structure IsThomCocycle (E : Orbibundle chart w) (τ : singularCochain E.Total ℂ (2 * v)) :
    Prop where
  isRelCocycleOn : IsRelCocycleOn (range E.zero) univ τ
  apply_eq_one : ∀ (b : B) (p : Fin (2 * v + 1) → (Fin v → ℂ)),
    ModuliIntersectionData.IsPositiveSimplexAtZero p →
    ∀ s : (TopCat.toSSet.obj (TopCat.of E.Total)) _⦋2 * v⦌,
      (∀ t, SingularSimplex.toMap s t = (E.chartAt b).toFun (0, SingularSimplex.affine p t)) →
        τ s = 1

/-- The product of a Thom cocycle and a cocycle of the base. -/
theorem IsThomCocycle.isRelCocycleOn_cup {E : Orbibundle chart w}
    {τ : singularCochain E.Total ℂ (2 * v)} (hτ : E.IsThomCocycle τ) {k N : ℕ} (hN : 2 * v + k = N)
    {c : singularCochain B ℂ k} (hc : singularCoboundary ℂ B ℂ k c = 0) :
    IsRelCocycleOn (range E.zero) univ (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) k N τ
      (singularCochainMap ℂ ℂ k E.proj c)) := by
  subst hN
  refine ⟨hτ.isRelCocycleOn.1.cochainCupAux_left _ _ _ _, isVanishingOn_univ_iff.2 ?_⟩
  exact mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles _
    (mem_singularCocycles_iff.2 (isVanishingOn_univ_iff.1 hτ.isRelCocycleOn.2))
    (mem_singularCocycles_iff.2 (by rw [← singularCochainMap_singularCoboundary, hc, map_zero])))

end GromovWitten.Orbibundle
