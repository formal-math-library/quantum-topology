/-
The invariants of the resolved conifold as sums over the numbered graphs of the fixed maps.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.ToricInvariant
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant

/-!
# The sum over the fixed maps

A torus acts on the line with the weights `t` and `-t` at its fixed points, and on two line bundles
of degree `-1` with the weights `a` and `b` at the first point.  The sum over the numbered graphs of
the fixed maps, with an integral over the moduli spaces at the vertices of each graph, is the
equivariant invariant of the resolved conifold.

## Main results

* `GromovWitten.sumFixedGraph_integral_eq_virtualIntegral`: any weights.
* `GromovWitten.sumFixedGraph_integral_eq_conifoldInvariant`: the weights of Faber and
  Pandharipande.
-/

noncomputable section

open Finset GromovWitten.TorusKnotBrane FurtherNotions FurtherNotions.TorusKnotBrane
open FurtherTheory.TorusKnotBrane StatementNotions.GromovWitten

namespace GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K] {g d p q e V : ℕ} (t a b : K)

/-- The term of a localisation graph is the product of the bipartite graph from which it comes, over
the number of numberings. -/
theorem conifoldTerm_toricGraph (φ : Fin p ⊕ Fin q ≃ Fin V) (Γ : FixedGraph g d 0 p q e)
    (he : 0 < e) (o : Fin e → Bool) : conifoldTerm t a b (toricGraph φ Γ he o) =
      Γ.weight (fun α => conifoldWeight t a b (triangle α)) ![] /
        ((V.factorial * e.factorial * 2 ^ e : ℕ) : K) := by
  rw [conifoldTerm, weight_eq, edgeProduct, ← φ.symm.prod_comp]
  refine congrArg (_ * · / _) (prod_congr rfl fun v _ => ?_)
  obtain ⟨f, hf⟩ := exists_flagsEquiv φ Γ he o v
  rw [vertexFactor_eq_flagVertex, flagVertex_eq _ _ _ f]
  simp only [hf]
  rfl

/-- The sum of the products of the bipartite graphs is the sum over the localisation graphs. -/
theorem sumFixedGraph_weight (g : ℕ) {d : ℕ} (hd : 0 < d) :
    sumFixedGraph g d 0 (fun Γ => Γ.weight (fun α => conifoldWeight t a b (triangle α)) ![]) =
      conifoldSum t g d a b :=
  (finsum_localizationGraph hd _ (conifoldTerm_toricGraph t a b)).symm

/-- **The sum over the fixed maps** of the resolved conifold, for a torus with any weights. -/
theorem sumFixedGraph_integral_eq_virtualIntegral {t : ℂ} (ht : t ≠ 0) (g : ℕ) {d : ℕ} (hd : 0 < d)
    (a b : ℂ) : sumFixedGraph g d 0 (fun Γ =>
      FixedLocus.integral (fun i => Γ.genus (finSumFinEquiv.symm i))
        (fun i => conifoldWeight t a b (triangle (vertexPlace (finSumFinEquiv.symm i))))
        (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
        (fun _ => ![2, -1, -1]) (fun j => Γ.degree j) fun _ => []) =
      virtualIntegral t g d a b := by
  rw [virtualIntegral_eq_conifoldSum ht g hd, ← sumFixedGraph_weight t a b g hd]
  exact sum_congr rfl fun e _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    congrArg (· / _) (sum_congr rfl fun Γ _ => FixedGraph.fixedLocus_integral_eq
      (w := fun α => conifoldWeight t a b (triangle α)) (x := ![])
      (fun α => conifoldWeight_zero_ne_zero ht a b _) (fun j => j.elim0) Γ fun _ => [])

/-- **The sum over the fixed maps** of the resolved conifold, for the weights of Faber and
Pandharipande: on the fibres of the two line bundles the torus has the weight `0` at one of the
fixed points. -/
theorem sumFixedGraph_integral_eq_conifoldInvariant {t : ℂ} (ht : t ≠ 0) (g : ℕ) {d : ℕ}
    (hd : 0 < d) : sumFixedGraph g d 0 (fun Γ =>
      FixedLocus.integral (fun i => Γ.genus (finSumFinEquiv.symm i))
        (fun i => conifoldWeight t 0 (-t) (triangle (vertexPlace (finSumFinEquiv.symm i))))
        (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
        (fun _ => ![2, -1, -1]) (fun j => Γ.degree j) fun _ => []) = conifoldInvariant g d := by
  rw [sumFixedGraph_integral_eq_virtualIntegral ht g hd,
    ratCast_conifoldInvariant_eq_virtualIntegral, ← virtualIntegral_smul ht 1 g hd, mul_one,
    mul_zero, mul_neg_one]

end GromovWitten
