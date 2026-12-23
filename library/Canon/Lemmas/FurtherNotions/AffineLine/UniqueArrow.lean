import Canon.CategoryTheory.Enriched.ChainComplexDG
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.CorepresentedFamilies

/-!
# Complexes without common degrees

Between complexes without common degrees the differential graded nerve has only one arrow.

## Main results

* `FurtherNotions.eq_of_isZero_or_isZero`.
-/

universe u

open CategoryTheory Limits Simplicial InfinityCat EnrichedDGCategory LanglandsSpectral

namespace FurtherNotions

variable {C : Type (u + 1)} [EnrichedDGCategory.{u} ℤ C] {a : C} {X : ZeroCycles ℤ C}

/-- Without morphisms of degree zero there is at most one arrow. -/
theorem eq_of_subsingleton_hom (h : Subsingleton ((hom (k := ℤ) a X.as).X ((0 : ℕ) : ℤ)))
    {v w : (underVertex (dgVertex a)) _⦋0⦌}
    (hv : (underVertex.forget (dgVertex a)).app _ v = cycleVertex X)
    (hw : (underVertex.forget (dgVertex a)).app _ w = cycleVertex X) : v = w := by
  have key : ∀ v : (underVertex (dgVertex a)) _⦋0⦌,
      (underVertex.forget (dgVertex a)).app _ v = cycleVertex X →
        ∃ ψ : familySubgroup (hom (k := ℤ) a X.as) ⦋0⦌, pointArrow a X ψ = v := fun v hv => by
    obtain ⟨ψ, hψ⟩ := arrowSimplex.exists_of_const (a := a) (X := X) v.1
      (congrFun (congrArg DGNerve.Simplex.obj v.2) 0) hv
    exact ⟨ψ, Subtype.ext hψ⟩
  obtain ⟨ψ, rfl⟩ := key v hv
  obtain ⟨ψ', rfl⟩ := key w hw
  refine congrArg (pointArrow a X) (Subtype.ext (funext fun m => funext fun g => ?_))
  cases m with
  | zero => exact h.elim _ _
  | succ m =>
    have hg : ¬ Function.Injective g.toOrderHom := fun h =>
      absurd (h (Subsingleton.elim (α := Fin 1) (g.toOrderHom 0) (g.toOrderHom 1))) (by simp)
    rw [ψ.2.1 _ g hg, ψ'.2.1 _ g hg]

/-- **Between complexes without common degrees there is at most one arrow.** -/
theorem eq_of_isZero_or_isZero {R : Type u} [CommRing R] {L N : ChainComplex (ModuleCat.{u} R) ℤ}
    (h : ∀ i, IsZero (L.X i) ∨ IsZero (N.X i)) {v w : (underVertex (dgVertex L)) _⦋0⦌}
    (hv : (underVertex.forget (dgVertex L)).app _ v =
      cycleVertex ((chainMapCycles (ModuleCat.{u} R)).obj N))
    (hw : (underVertex.forget (dgVertex L)).app _ w =
      cycleVertex ((chainMapCycles (ModuleCat.{u} R)).obj N)) : v = w := by
  refine eq_of_subsingleton_hom ⟨fun f g => ?_⟩ hv hw
  refine CochainComplex.HomComplex.Cochain.ext (F := reindexUp (ModuleCat.{u} R) L)
    (G := reindexUp (ModuleCat.{u} R) N) f g fun p q hpq => ?_
  obtain rfl : p = q := by simpa using hpq
  exact (h (-p)).elim (fun h => h.eq_of_src _ _) fun h => h.eq_of_tgt _ _

end FurtherNotions
