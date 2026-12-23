/-
Closed decorated manifolds as bordisms between empty manifolds.
-/
import Canon.DefectTQFT.Bord.Monoidal
import Canon.Lemmas.DefectTQFT.Bord.StructureMaps
import Canon.Lemmas.DefectTQFT.Bord.Disjoint

/-!
# Closed decorated manifolds

* `DefectTQFT.FurtherTheory.closedBordism`: a closed complex modelled on the data, as a bordism
  from the empty manifold to itself.
* `DefectTQFT.FurtherTheory.closedUnion`: the union of two of them without common vertices.
-/

noncomputable section

universe u

namespace DefectTQFT.FurtherTheory

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- A closed decorated manifold of dimension `n`: a complex modelled on the data at each vertex. -/
abbrev ClosedDecorated (D : DefectData.{u} n) :=
  {K : StratifiedComplex D.Label 0 // ∀ v ∈ K.vertices, IsModelledAt D.adjacency K v}

theorem notMem_empty_vertices (v : ℕ) : v ∉ (DefectObj.empty D).complex.vertices := by
  rw [DefectObj.vertices_empty_eq]
  exact Set.notMem_empty v

theorem notMem_empty_faces (s : Finset ℕ) : s ∉ (DefectObj.empty D).complex.faces := fun hs => by
  simp [DefectObj.empty, mem_faces, StratifiedComplex.empty] at hs

/-- A closed decorated manifold as a bordism from the empty manifold to itself. -/
def closedBordism (K : ClosedDecorated D) :
    DefectBordism (DefectObj.empty D) (DefectObj.empty D) where
  complex := K.1
  inMap := id
  outMap := id
  injOn_in := Set.injOn_id _
  injOn_out := Set.injOn_id _
  label_in s hs := absurd hs (notMem_empty_faces s)
  label_out s hs := absurd hs (notMem_empty_faces s)
  disjoint_ends := by simp [DefectObj.vertices_empty_eq]
  isModelled v hv _ _ := K.2 v hv
  cone_in v hv := absurd hv (notMem_empty_vertices v)
  cone_out v hv := absurd hv (notMem_empty_vertices v)

/-- The union of two closed decorated manifolds renamed without common vertices. -/
def closedUnion (K L : ClosedDecorated D) {r r' : ℕ → ℕ} (hr : Set.InjOn r K.1.vertices)
    (hr' : Set.InjOn r' L.1.vertices)
    (hd : Disjoint (r '' K.1.vertices) (r' '' L.1.vertices)) : ClosedDecorated D :=
  ⟨(K.1.map r).union (L.1.map r'), by
    refine isModelledAt_union_of_disjoint (fun p hp => ?_) (fun p hp => ?_)
      (by rwa [vertices_map hr, vertices_map hr'])
    · rw [vertices_map hr] at hp
      obtain ⟨v, hv, rfl⟩ := hp
      exact (K.2 v hv).map hr hv
    · rw [vertices_map hr'] at hp
      obtain ⟨v, hv, rfl⟩ := hp
      exact (L.2 v hv).map hr' hv⟩

end DefectTQFT.FurtherTheory

end
