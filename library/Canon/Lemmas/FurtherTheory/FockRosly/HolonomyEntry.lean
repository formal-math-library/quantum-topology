/-
The entries of the holonomy of an edge in the graph algebra.
-/
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.DefectTQFT.FockRosly.Crossing
import Canon.Lemmas.FurtherTheory.FockRosly.HandleExchange
import Canon.Lemmas.FurtherTheory.FockRosly.InverseEntries

/-!
# The entries of a holonomy

The entries `φ (U v)` of the holonomy `U` of an edge are natural in the representation, and scalars
in the trivial one: they are the canonical maps to the coend of the spaces `W* ⊗ W`.  They generate
the graph algebra, the matrix of a holonomy is invertible, and the entries of edges without a common
vertex commute.

## Main results

* `Combinatorics.CiliatedGraph.holonomyEntry_natural`: the entries are natural.
* `Combinatorics.CiliatedGraph.holonomyEntry_trivial`: in the trivial representation `U = 1`.
* `Combinatorics.CiliatedGraph.adjoin_holonomyEntry`: the entries generate the graph algebra.
* `Combinatorics.CiliatedGraph.holonomyEntry_commute`: edges without a common vertex.
* `Combinatorics.CiliatedGraph.isUnit_holonomyEntry`: the matrix of a holonomy is invertible.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep DefectTQFT.FockRosly FurtherTheory FurtherTheory.FockRosly FurtherNotions

noncomputable section

namespace Combinatorics.CiliatedGraph

attribute [local instance] rMatrixBraided

variable {V H : Type*} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}
  {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The entries of a holonomy are natural in the representation. -/
theorem holonomyEntry_natural (hS : Γ.IsOrientation S) (e : S) {W W' : HadicWeightRep Λ B α}
    (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    Γ.holonomyEntry hS e W (φ ∘ₗ g.hom) v = Γ.holonomyEntry hS e W' φ (g.hom v) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ (.inl ⟨e, W, W', g, φ, v, rfl, rfl⟩)

/-- In the trivial representation the entries of a holonomy are those of the identity. -/
theorem holonomyEntry_trivial (hS : Γ.IsOrientation S) (e : S)
    (φ : Module.Dual ℂ⟦X⟧ (trivial Λ B α).M) (v : (trivial Λ B α).M) :
    Γ.holonomyEntry hS e (trivial Λ B α) φ v = algebraMap ℂ⟦X⟧ _ (φ v) :=
  (RingQuot.mkAlgHom_rel ℂ⟦X⟧ (.inr (.inl ⟨e, φ, v, rfl, rfl⟩))).trans (AlgHom.commutes _ _)

/-- Edges without a common vertex: the entries of their holonomies commute. -/
theorem holonomyEntry_commute (hS : Γ.IsOrientation S) {e f : S}
    (h : ∀ a b, Γ.vert (Γ.edgeEnd e.1 a) ≠ Γ.vert (Γ.edgeEnd f.1 b)) (W W' : HadicWeightRep Λ B α)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    Commute (Γ.holonomyEntry hS e W φ v) (Γ.holonomyEntry hS f W' ψ w) := by
  have hl {e f : S} (h : ∀ a b, Γ.vert (Γ.edgeEnd e.1 a) ≠ Γ.vert (Γ.edgeEnd f.1 b))
      (W W' : HadicWeightRep Λ B α) : Γ.reorder e.1 f.1 W W' = 1 := by
    have h₁ (a b) : ¬Γ.Before (Γ.edgeEnd f.1 b) (Γ.edgeEnd e.1 a) := fun i => h a b i.1.symm
    have h₂ (a b) : Γ.edgeEnd f.1 b ≠ Γ.edgeEnd e.1 a := fun i => h a b (congrArg Γ.vert i.symm)
    have h₃ : Γ.crossingList e.1 f.1 = [] := by simp [crossingList, h₁, h₂]
    simp [reorder, h₃]
  have key := mk_freeProduct_reorder (Γ := Γ) (e := e) (f := f)
    (fun i => h true true (i ▸ rfl)) W W' ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w))
  rw [hl h, hl fun a b => (h b a).symm] at key
  exact (map_mul (RelationAlgebra.mk Γ S) _ _).symm.trans (key.trans (map_mul _ _ _))

/-- The entries of the holonomies of all edges generate the graph algebra. -/
theorem adjoin_holonomyEntry (hS : Γ.IsOrientation S) :
    Algebra.adjoin ℂ⟦X⟧ {a : graphAlgebra Γ hS Λ B α | ∃ e W φ v,
      Γ.holonomyEntry hS e W φ v = a} = ⊤ := by
  let T : Subalgebra ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) := Algebra.adjoin ℂ⟦X⟧ {a | ∃ e W φ v,
    Γ.holonomyEntry hS e W φ v = a}
  have h (e : S) (W : HadicWeightRep Λ B α) (z : EntrySpace W) :
      (RelationAlgebra.mk Γ S).toLinearMap (freeEntry S e W z) ∈ T := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem T
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul φ v => exact Algebra.subset_adjoin ⟨e, W, φ, v, rfl⟩
  refine eq_top_iff.2 ((adjoin_entries (Γ := Γ) (S := S)).ge.trans (Algebra.adjoin_le ?_ : _ ≤ T))
  rintro _ ⟨e, W, z, rfl⟩
  exact h e W z

section Inverse

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H}
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The matrix of the holonomy of an edge in a basis is invertible over the completed algebra. -/
theorem isUnit_holonomyEntry {S : Set H} (hS : Γ.IsOrientation S) (e : S) (W : HadicWeightRep Λ B α)
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℂ⟦X⟧ W.M) :
    IsUnit (Matrix.of fun i j => Hadic.toCompletion ℂ (graphAlgebra Γ hS Λ B α)
      (Γ.holonomyEntry hS e W (b.coord i) (b j))) :=
  isUnit_entryArray (fun X Y z => (crossingOp_sub_mem (isRMatrixBraiding_braiding Λ B α X Y) z).imp
    fun _ hw => eq_add_of_sub_eq' hw.symm) e W b

end Inverse

end Combinatorics.CiliatedGraph

end
