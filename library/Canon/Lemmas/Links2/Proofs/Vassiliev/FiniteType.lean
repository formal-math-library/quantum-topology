import Canon.Lemmas.Links2.Proofs.Vassiliev.InvariantsOfOrder
import Canon.Published2.Vassiliev.FiniteType

/-!
# Knot invariants of finite type: the two versions agree

A function of knot types is of finite type in the sense of the proofs exactly when the function of
parametrized knots that it induces is a Vassiliev invariant, and every Vassiliev invariant of
parametrized knots arises in this way.

## Main results

* `Published2.Links.Vassiliev.isFiniteType_comp_knotType`
* `Published2.Links.Vassiliev.isFiniteType_iff_exists`
-/

open scoped Manifold

namespace Published2.Links.Vassiliev

variable {A : Type*} [AddCommGroup A]

/-- **A function of knot types is of finite type exactly when the function of parametrized knots
that it induces is.** -/
theorem isFiniteType_comp_knotType (v : Canon.KnotType → A) :
    Published2.Vassiliev.IsFiniteType (v ∘ knotType) ↔ Canon.IsFiniteType v :=
  exists_congr fun d => Knot.Link.isVassilievOfOrderLE_iff_isVassiliev d v

/-- The Vassiliev invariants of parametrized knots are the functions that a function of knot types
of finite type induces. -/
theorem isFiniteType_iff_exists (w : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → A) :
    Published2.Vassiliev.IsFiniteType w ↔ ∃ v, Canon.IsFiniteType v ∧ v ∘ knotType = w := by
  refine ⟨fun hw => ?_, fun ⟨v, hv, e⟩ => e ▸ (isFiniteType_comp_knotType v).2 hv⟩
  obtain ⟨d, hd⟩ := hw
  have e : (w ∘ Function.surjInv knotType_surjective) ∘ knotType = w := funext fun K =>
    hd.1 _ _ (knotType_eq_iff.1 (Function.surjInv_eq knotType_surjective (knotType K)))
  exact ⟨_, (isFiniteType_comp_knotType _).1 (e.symm ▸ ⟨d, hd⟩), e⟩

end Published2.Links.Vassiliev
