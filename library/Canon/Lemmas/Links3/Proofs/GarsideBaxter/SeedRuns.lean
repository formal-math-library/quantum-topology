import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedRun
import Canon.Published3.Cluster.SeedTransformation

/-!
# Runs of mutations between seeds of triangulations as cluster transformations

The proofs about Donaldson–Thomas transformations join the seeds of two `m`-triangulations by
mutations at inner vertices and a bijection of all the vertices that extends a given bijection of
the inner ones. This is an official cluster transformation, with the inner vertices as the
exchangeable ones.

## Main results

* `Published3.Links.SeedRuns.isSeedRunWith_iff`
-/

open Cluster GarsideBaxter.DonaldsonThomas

namespace Published3.Links.SeedRuns

variable {F F' E E' : Type*} [Fintype F] [Fintype F'] {side : F → Fin 3 → E}
  {side' : F' → Fin 3 → E'} {m : ℕ}

open Classical in
/-- **Runs of mutations are cluster transformations.** The mutations `ks` are a run with the
condition `C` and the bijection `σ` of the inner vertices exactly when they form an official cluster
transformation with the inverse of some bijection of all vertices that extends `σ` and has the
property `C`. -/
theorem isSeedRunWith_iff (C : Quot (VertexGlued side' m) ≃ Quot (VertexGlued side m) → Prop)
    (ks : List (InnerVertex side m)) (σ : InnerVertex side' m ≃ InnerVertex side m) :
    IsSeedRunWith side side' m C ks σ ↔ ∃ τ, C τ ∧ (∀ v, τ v.1 = (σ v).1) ∧
      IsSeedTransformation (innerVertices side m) (vertexExchange side m)
        (innerVertices side' m) (vertexExchange side' m) (ks.map fun v => v.1) τ.symm := by
  refine exists_congr fun τ => and_congr_right fun _ => and_congr_right fun hτ => ?_
  have h (a) : τ.symm a ∈ innerVertices side' m ↔ a ∈ innerVertices side m := by
    rw [← IsSeedRunWith.mem_iff hτ, τ.apply_symm_apply]
  refine ⟨fun H => ⟨by simp [innerVertices], h, fun a b hab => ?_⟩, fun H a b hab => ?_⟩
  · rw [← H _ _ (hab.imp (h a).2 (h b).2), τ.apply_symm_apply, τ.apply_symm_apply]
  · have hτ' (a) := IsSeedRunWith.mem_iff hτ a
    rw [← H.2.2 _ _ (hab.imp (hτ' a).2 (hτ' b).2), τ.symm_apply_apply, τ.symm_apply_apply]

end Published3.Links.SeedRuns
