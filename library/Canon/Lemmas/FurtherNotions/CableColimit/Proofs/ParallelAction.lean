/-
The action of the permutations of equally directed parallels.
-/
import Canon.Models.FurtherNotions.ParallelBraids

/-!
# The action of the permutations of equally directed parallels

The cobordisms that braid the equally directed parallels of a framed link act on the homology of its
cables through the permutations of these parallels.

## Main results

* `FurtherNotions.isParallelAction_iff`: the action is the homomorphism through which they act.
-/

open scoped Manifold DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions

variable {R : Type} [CommRing R] {N m : ℕ}
  {K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **The action of the permutations of equally directed parallels** is the homomorphism `ρ` such
that every cobordism that braids equally directed parallels acts by the value of `ρ` at the
permutation of its braid. -/
theorem isParallelAction_iff
    {ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d} :
    IsParallelAction K T k ρ ↔ ∀ (b : CableBraid k)
      (E : Diagram (fun _ : Unit => cable T k) (cable T k)), IsParallelAction.KeepsSides b →
        E.IsBraid T b → ∀ (d : ℤ × ℤ) (v : K.1.space (cable T k) d),
          DirectSum.of (fun p => K.1.space (cable T k) p) (E.surface.degree N fun _ => d)
              (K.1.evaluate E (fun _ => d) fun _ => v) =
            DirectSum.of (fun p => K.1.space (cable T k) p) d (ρ b.perm d v) :=
  ⟨fun h b E hb hE d v => ((h b.perm).2 b hb rfl).2 E hE d v, fun h σ =>
    ⟨exists_keepsSides_perm σ, fun b hb hσ => ⟨exists_diagram_isBraid T b, fun E hE =>
      hσ ▸ h b E hb hE⟩⟩⟩

end FurtherNotions

end
