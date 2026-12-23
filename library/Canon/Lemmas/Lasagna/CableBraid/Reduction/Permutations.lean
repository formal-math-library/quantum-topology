/-
Braids act on the homology of a cable through the symmetric groups when their permutations decide.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SymmetricAction

/-!
# Braids that act through their permutations

The action of the braids on the homology of a cable factors through the symmetric groups if and
only if two braids with the same permutation always act in the same way.

## Main results

* `Lasagna.Theory.factorsThroughSymmetricGroups_iff_forall_perm_eq`.
-/

open scoped DirectSum
open Metric

noncomputable section

namespace Lasagna.Theory

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **Factoring through the symmetric groups**: the braid action on the homology of a cable does so
exactly when braids with the same permutation of the copies act in the same way. -/
theorem factorsThroughSymmetricGroups_iff_forall_perm_eq (A : Theory.{v} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    A.FactorsThroughSymmetricGroups T k ↔
      ∀ (b b' : CableBraid k) (E E' : Diagram (fun _ : Unit => cable T k) (cable T k)),
        E.IsBraid T b → E'.IsBraid T b' → b.perm = b'.perm →
          ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
            DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
                (A.evaluate E (fun _ => d) fun _ => v) =
              DirectSum.of (fun p => A.space (cable T k) p) (E'.surface.degree N fun _ => d)
                (A.evaluate E' (fun _ => d) fun _ => v) := by
  refine ⟨fun ⟨act, h⟩ b b' E E' hE hE' e d v => ?_, fun h => ?_⟩
  · rw [h b E hE, h b' E' hE', e]
  refine factorsThroughSymmetricGroups_of_neighbourTwist fun l i d => ?_
  obtain ⟨γ, hγ, hq⟩ :=
    exists_isBraidPath_mk_eq (Path.Homotopic.Quotient.mk (neighbourTwist (k := k) l i))
  obtain ⟨γ', hγ', hq'⟩ :=
    exists_isBraidPath_mk_eq (Path.Homotopic.Quotient.refl (1 : CablePerm k).conf)
  obtain ⟨E, hE⟩ := hγ.exists_isBraidDiagram T
  obtain ⟨E', hE'⟩ := hγ'.exists_isBraidDiagram T
  rw [← classMap_refl (A := A) (T := T) d]
  refine LinearMap.ext fun v => DirectSum.of_injective (β := fun p => A.space (cable T k) p) d ?_
  exact (diagramValue_eq_classMap hγ hq hE d v).symm.trans
    ((h ⟨1, γ, hγ⟩ ⟨1, γ', hγ'⟩ E E' hE.isBraid hE'.isBraid rfl d v).trans
      (diagramValue_eq_classMap hγ' hq' hE' d v))

end Lasagna.Theory

end
