import Canon.InfinityCat.StronglyInitial

/-!
# A strongly initial vertex with several edges to itself

The simplicial set with one vertex whose simplices choose a truth value for every pair of
increasing vertices has two edges and a strongly initial vertex: a boundary in dimension `2` or
more determines the simplex, and in dimension `1` both edges extend it.

## Main results

* `InfinityCat.isStronglyInitial_orientedPairs`: the vertex is strongly initial.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The simplicial set with one vertex whose `m`-simplices assign a truth value to every pair
`i < j` of vertices, with no condition on triangles. -/
def orientedPairs : SSet.{0} where
  obj m := {f : Fin (m.unop.len + 1) → Fin (m.unop.len + 1) → Bool //
    ∀ i j, j ≤ i → f i j = false}
  map θ := ↾fun f => ⟨fun i j => f.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
    fun _ _ h => f.2 _ _ (θ.unop.toOrderHom.monotone h)⟩

/-- The vertex of `orientedPairs`. -/
def orientedPairs.vertex : orientedPairs _⦋0⦌ := ⟨fun _ _ => false, fun _ _ _ => rfl⟩

/-- Every vertex of `orientedPairs` is `orientedPairs.vertex`. -/
theorem orientedPairs.eq_vertex (x : orientedPairs _⦋0⦌) : x = orientedPairs.vertex :=
  Subtype.ext (funext fun i => funext fun j =>
    x.2 i j (le_of_eq (Subsingleton.elim (α := Fin 1) j i)))

/-- The vertex is strongly initial: a boundary determines the values on its edges. -/
theorem isStronglyInitial_orientedPairs :
    IsStronglyInitial (X := orientedPairs) orientedPairs.vertex := by
  classical
  intro n σ _
  let pr : Fin (n + 2) → Fin (n + 2) → Bool := fun i j =>
    if h : i < j ∧ (stdSimplex.edge.{0} (n + 1) (min i j) (max i j) min_le_max) ∈
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj _ then
      (σ.app _ ⟨_, h.2⟩).1 0 1 else false
  refine ⟨SSet.yonedaEquiv.symm ⟨pr, fun i j h => dif_neg fun h' => (not_le.2 h'.1) h⟩, ?_⟩
  ext ⟨⟨m⟩⟩ ⟨x, hx⟩
  refine Subtype.ext (funext fun a => funext fun b => ?_)
  change pr (x a) (x b) = (σ.app _ ⟨x, hx⟩).1 a b
  rcases le_total b a with hba | hab
  · rw [(σ.app _ ⟨x, hx⟩).2 a b hba]
    exact dif_neg fun h => (not_le.2 h.1) (stdSimplex.monotone_apply x hba)
  let ε : ⦋1⦌ ⟶ ⦋m⦌ := SimplexCategory.mkOfLe a b hab
  have hnat := congrArg (fun f => f.1 0 1)
    (NatTrans.naturality_apply σ ε.op ⟨x, hx⟩)
  refine Eq.trans ?_ hnat
  rcases eq_or_lt_of_le (stdSimplex.monotone_apply x hab) with heq | hlt
  · rw [show pr (x a) (x b) = false from dif_neg fun h => h.1.ne heq]
    have hdeg : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet.{0}).map ε.op ⟨x, hx⟩ =
        ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet.{0}).map
          (SimplexCategory.σ (0 : Fin 1)).op
          ⟨stdSimplex.obj₀Equiv.symm (x a), by simp [boundary_obj_eq_univ]⟩ := by
      refine Subtype.ext (stdSimplex.ext _ _ fun i => ?_)
      fin_cases i
      · rfl
      · exact heq.symm
    rw [hdeg]
    refine Eq.trans ?_ (congrArg (fun f => f.1 0 1) (NatTrans.naturality_apply σ
      (SimplexCategory.σ (0 : Fin 1)).op _).symm)
    exact (congrArg (fun f => f.1 0 0) (orientedPairs.eq_vertex _)).symm
  · have hmem := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).map ε.op hx
    have heq : stdSimplex.edge.{0} (n + 1) (min (x a) (x b)) (max (x a) (x b)) min_le_max =
        (Δ[n + 1] : SSet.{0}).map ε.op x := by
      refine stdSimplex.ext _ _ fun i => ?_
      fin_cases i
      · exact min_eq_left hlt.le
      · exact max_eq_right hlt.le
    rw [show pr (x a) (x b) = _ from dif_pos ⟨hlt, heq ▸ hmem⟩]
    exact congrArg (fun y => (σ.app _ y).1 0 1) (Subtype.ext heq)

end InfinityCat
