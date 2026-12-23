/-
The energy of strings in Walker–Wang models.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.BulkStrings
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEnergy
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathPlaquettes
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathVertices

/-!
# The energy of strings

A string just above the surface, or one in the bulk whose label is transparent, costs energy at its
ends only, however long it is.

## Main results

* `FurtherNotions.BoundaryStrings.SurfacePath.inner_hamiltonian_op_le`
* `FurtherTheorems.WalkerWang.BulkPath.inner_hamiltonian_op_le`
-/

open LatticeConjectures FurtherTheorems.WalkerWang FurtherNotions.BoundaryStrings

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P Q : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] {T : FusionTheory M}
  {B : T.Braiding} {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
  {K : PlaquetteCurves Γ Q} {i : P → Q} {b : {dir : E → D // Γ.IsBranching dir}} {s : M}
  {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
include hΩ

/-- **Strings just above the surface cost energy at their ends only**: at most one for each term
there. -/
theorem FurtherNotions.BoundaryStrings.SurfacePath.inner_hamiltonian_op_le {X : Type*}
    [TopologicalSpace X] {S : LatticeIn L X} {q : Q} (C : SurfacePath S K i q) :
    (inner ℂ (C.op T B b s Ω) (L.hamiltonian T B b (C.op T B b s Ω))).re ≤
      ((2 + {p | C.source ∈ L.plaquetteVertices p ∨ C.target ∈ L.plaquetteVertices p}.ncard : ℝ) -
        (Fintype.card V + Fintype.card P)) * ‖C.op T B b s Ω‖ ^ 2 :=
  inner_hamiltonian_le L B b (fun _ h h' => C.commute_op_vertexProj T B b s h h') (fun p hp =>
    SurfacePath.commute_op_plaquetteOp T B b S.once s
      ((C.mem_sourceCells p).not.2 fun h => hp (Or.inl h))
      ((C.mem_targetCells p).not.2 fun h => hp (Or.inr h))) hΩ

/-- **Transparent strings cost energy at their ends only.** -/
theorem FurtherTheorems.WalkerWang.BulkPath.inner_hamiltonian_op_le (C : BulkPath L K i)
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y) (hs : IsTransparent B s) :
    (inner ℂ (C.op T B b s Ω) (L.hamiltonian T B b (C.op T B b s Ω))).re ≤
      ((2 + {p | C.source ∈ L.plaquetteVertices p ∨ C.target ∈ L.plaquetteVertices p}.ncard : ℝ) -
        (Fintype.card V + Fintype.card P)) * ‖C.op T B b s Ω‖ ^ 2 :=
  inner_hamiltonian_le L B b (fun _ h h' => C.commute_op_vertexProj T B b s h h') (fun p hp =>
    C.commute_op_plaquetteOp once hs ((C.mem_sourceCells p).not.2 fun h => hp (Or.inl h))
      ((C.mem_targetCells p).not.2 fun h => hp (Or.inr h))) hΩ
