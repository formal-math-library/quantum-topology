/-
The state sum of an H-triangulation is a scalar state sum.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankFree
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.StateSumContraction

/-!
# The state sum as a scalar state sum

Directions of the edges are tails on the complex of an H-triangulation, so the state sum is the
tail sum there, which does not depend on the tails or the representatives and is the scalar state
sum of the symbols of the basic data at any order of the vertices.

## Main results

* `SpineCalculus.stateSum_eq_rankedSum`.
-/

open CategoryTheory MonoidalCategory TuraevViro PivotalCategoryB
open scoped Manifold Classical

universe w₁ w v u

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L : Set M}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}

/-- The state sum with any directions, numberings, representatives and dual bases is the scalar
state sum of the complex at any order of its vertices and any representatives. -/
theorem stateSum_eq_rankedSum [DecidableEq C] (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)
    (hb : RelativeModular.IsStateSumWeight k 𝒞 X b) (H : HTriangulation M L) (Φ : H.Colouring G)
    (hΦ : Φ.IsAdmissible X) (ε : H.EdgeDirection) {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (A A' : RelativeModular.RepresentativeSystem k 𝒞 X)
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π)
    (rk : (toTetComplex H hπ).Vertex ↪ ℕ) :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 hb =
      (toTetComplex H hπ).rankedSum rk (symbolSystem hC hb A') (toColouring H Φ hπ) := by
  have hΦ' := toColouring_isAdmissible H Φ hπ hΦ
  rw [(toTetComplex H hπ).rankedSum_eq_tailSum hC _ A' hb hΦ' rk,
    ← (toTetComplex H hπ).tailSum_eq hC _ hb hΦ' (tail := tailVertex H ε) (A := A)
      (tailVertex_mem H ε)]
  let F : (H.tri.Edge → C) → k := fun c =>
    if hc : c ∈ (toTetComplex H hπ).tailStates (toColouring H Φ hπ) A (tailVertex H ε) then
      TetComplex.labelledContraction hC
        (L := (toTetComplex H hπ).labelling (tailVertex H ε) (tailVertex_mem H ε) c)
        (fun _ _ _ _ => (toTetComplex H hπ).isGenericSimple_tailStates _ A _ hc _)
        ((toTetComplex H hπ).isCoherent_labelling _ _ c) else 0
  rw [stateSum_eq_sum_labelledContraction H ε hπ hC A hb hΦ B F fun c hc hgen =>
      dif_pos (Fintype.mem_piFinset.2 ((mem_states_iff H ε hπ A hΦ c).1 hc)),
    TetComplex.tailSum]
  refine (Finset.sum_attach _ _).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
  exact congrArg (_ * ·) (dif_pos c.2)

end SpineCalculus
