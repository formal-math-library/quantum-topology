import Canon.HomologyTheories.Proofs.Model.Category

/-!
# Vertices of the ∞-category of disks

The proofs single out the vertices of the ∞-category of finitary manifolds all of whose members are
disjoint unions of disks. These are the vertices of the official ∞-category of disks.

## Main results

* `Published2.Links.FactorizationHomology.isDiskVertex_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HomologyTheories FactorizationHomology

namespace Published2.Links.FactorizationHomology

/-- **Vertices of disks**: for every dimension `n`, a vertex of the ∞-category of finitary
`n`-manifolds satisfies the condition of the proofs exactly when it lies in the official ∞-category
of `n`-disks. -/
theorem isDiskVertex_iff (n : ℕ) (v : (MfldOp.{u} n) _⦋0⦌) :
    IsDiskVertex n v ↔ v ∈ (DiskOp.{u} n).obj (op ⦋0⦌) := by
  have h (w : ⦋0⦌ ⟶ ⦋0⦌) : (MfldOp.{u} n).map w.op v = v := by
    rw [Subsingleton.elim w (𝟙 _), op_id, Functor.map_id_apply]
  refine ⟨fun hv w => ?_, fun hv => ?_⟩
  · rw [h]
    exact hv
  · exact h (𝟙 _) ▸ hv (𝟙 _)

end Published2.Links.FactorizationHomology
