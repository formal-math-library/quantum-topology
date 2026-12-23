/-
The domain and the values of the shifted Hessian.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# The shifted Hessian of a connection

At a connection of a closed 3-manifold the shifted Hessian is the operator `L_A - δ` whose domain
is the space of all smooth pairs of a 0-form and a 1-form.

## Main result

* `InstantonFloer.Closed.mem_graph_shiftedHessian_iff`
-/

open scoped Manifold ContDiff

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The shifted Hessian takes the value `L_A u - δ u` at every smooth pair `u`, and it is defined at
no other pair. -/
theorem mem_graph_shiftedHessian_iff (P : PerturbationFamily e) (π : P.Element) (δ : ℝ) {A : Form M}
    (hA : IsConnection A) (u v : Pair M) :
    (u, v) ∈ (shiftedHessian P π δ A).graph ↔ IsSmoothPair u ∧ v = hessian P π A u - δ • u := by
  have hz : hessian P π A 0 = 0 := by
    simpa using hessian_smul P π hA (isSmoothPair_zero (M := M)) 0
  have key : ∀ p ∈ Submodule.span ℝ {q : Pair M × Pair M |
      IsSmoothPair q.1 ∧ q.2 = hessian P π A q.1 - δ • q.1},
      IsSmoothPair p.1 ∧ p.2 = hessian P π A p.1 - δ • p.1 := fun p hp => by
    induction hp using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨isSmoothPair_zero, by simp [hz]⟩
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add hy.1, ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, hx.2, hy.2, hessian_add P π hA hx.1 hy.1, smul_add]
      abel
    | smul c x _ h =>
      refine ⟨h.1.smul c, ?_⟩
      simp only [Prod.smul_fst, Prod.smul_snd, h.2, hessian_smul P π hA h.1, smul_sub,
        smul_comm c δ]
  rw [shiftedHessian, Submodule.toLinearPMap_graph_eq _ fun x hx h0 => by
    rw [(key x hx).2, h0, hz, smul_zero, sub_zero]]
  exact ⟨key (u, v), fun h => Submodule.subset_span h⟩

end InstantonFloer.Closed
