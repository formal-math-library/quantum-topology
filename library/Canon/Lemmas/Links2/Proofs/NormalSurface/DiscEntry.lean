import Canon.Bridge.Proofs.NormalSurface.Coordinates
import Canon.Bridge.Proofs.NormalSurface.VertexSolution
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscMembers
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.VertexVector

/-!
# Normal coordinates written in lists

The search for odd discs keeps the coordinates of a normal surface in a list `l` of numbers, seven
for each member of a list `ts` of the tetrahedra; `NormalSurfaces.Haken.discEntry l i j` reads the
coordinate of the disc type `j` in the tetrahedron `i`. These are the official normal coordinates
`TriangulationB.normalCoord`: the disc types are numbered in the same way, and the entry is the
number of elementary discs of this type in which the surface meets the tetrahedron.

## Main results

* `Published2.Links.NormalSurface.memberPart_eq_discCut`
* `Published2.Links.NormalSurface.normalCoord_eq_discEntry`
* `Published2.Links.NormalSurface.discEntry_normalCoordList`
* `Published2.Links.NormalSurface.isMatchedList_iff_isMatching`
-/

open NormalSurfaces.Haken Canon.Triangulation

namespace Published2.Links.NormalSurface

/-- The sides of the seven disc types of a tetrahedron with the vertices `a < b < c < d`. -/
theorem discCut_four {n : ℕ} {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (j : Fin 7) : NormalSurface.discCut {a, b, c, d} j =
      [{a}, {b}, {c}, {d}, {a, b}, {a, c}, {a, d}].getD j (∅ : Finset (Fin n)) := by
  have hmono : StrictMono ![a, b, c, d] := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exacts [hab, hbc, hcd]
  have hs : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    simp [hab.ne, hac.ne, (hac.trans hcd).ne, hbc.ne, hbd.ne, hcd.ne]
  have hf := Finset.orderEmbOfFin_unique hs (fun i => by fin_cases i <;> simp) hmono
  rw [NormalSurface.discCut_eq_map hs]
  ext v
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, ← hf]
  fin_cases j <;> simp [NormalSurface.cutRanks, Fin.exists_fin_succ, eq_comm]

variable {X : Type*} [TopologicalSpace X]

/-- The tetrahedra of every triangulation can be listed, each once and by its vertices in
increasing order. -/
theorem exists_isMemberList (T : TriangulationB X) :
    ∃ ts, IsMemberList ts (T.toOther (Homeomorph.refl X)).tetraComplex := by
  classical
  set K := (T.toOther (Homeomorph.refl X)).tetraComplex with hK
  let f : Finset (Fin T.numVertices) → List ℕ := fun s => (s.sort (· ≤ ·)).map Fin.val
  have hf : ∀ s (v : Fin T.numVertices), (v : ℕ) ∈ f s ↔ v ∈ s := fun s v => by
    simp [f, Fin.val_inj]
  have hinj : Function.Injective f := fun s t e => Finset.ext fun v => by rw [← hf s, e, hf t]
  refine ⟨K.tets.toList.map f, ?_, ?_, ?_, K.tets.nodup_toList.map hinj, fun q => ?_⟩
  · simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp]
    rintro _ s hs rfl
    simpa [f] using ((T.mem_simplicesOfDim_toOther (Homeomorph.refl X)).1 hs).2
  · simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp]
    rintro _ s hs rfl
    exact List.pairwise_map.2 s.sortedLT_sort.pairwise
  · simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp]
    rintro _ s hs rfl v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
    exact w.isLt
  · have hq : ∀ s, (Finset.univ.filter fun v : Fin T.numVertices => (v : ℕ) ∈ f s) = s := fun s =>
      Finset.ext fun v => by simp [hf]
    constructor
    · exact fun h => ⟨f q, List.mem_map_of_mem (Finset.mem_toList.2 h), (hq q).symm⟩
    · rintro ⟨_, hm, rfl⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
      exact (hq s).symm ▸ Finset.mem_toList.1 hs

variable {T : TriangulationB X} {ts : List (List ℕ)}
  (h : IsMemberList ts (T.toOther (Homeomorph.refl X)).tetraComplex)

include h in
/-- A member of a list of the tetrahedra of a triangulation is one of its tetrahedra. -/
theorem memberSet_mem_complex (i : Fin ts.length) :
    memberSet T.numVertices ts i ∈ T.complex ∧ (memberSet T.numVertices ts i).card = 4 :=
  (T.mem_simplicesOfDim_toOther (Homeomorph.refl X)).1 (h.memberSet_mem i.isLt)

/-- The tetrahedron with the number `i` in a list `ts` of the tetrahedra of a triangulation. -/
def listedTetrahedron (i : Fin ts.length) :
    {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} :=
  ⟨memberSet T.numVertices ts i, memberSet_mem_complex h i⟩

/-- Every tetrahedron has exactly one number in the list. -/
theorem bijective_listedTetrahedron : Function.Bijective (listedTetrahedron h) := by
  refine ⟨fun i k e => Fin.ext (h.memberSet_inj i.isLt k.isLt (congrArg Subtype.val e)), fun s => ?_⟩
  obtain ⟨i, hi, e⟩ := h.mem_tets.1 ((T.mem_simplicesOfDim_toOther (Homeomorph.refl X)).2 s.2)
  exact ⟨⟨i, hi⟩, Subtype.ext e⟩

/-- **The disc types are numbered alike.** A disc of the type `j` in the tetrahedron `i` separates
the same vertices from the others in the two versions. -/
theorem memberPart_eq_discCut (i : Fin ts.length) (j : Fin 7) :
    memberPart T.numVertices ts i j = NormalSurface.discCut (listedTetrahedron h i).1 j := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hs, -, hp⟩ := h.exists_parts i.isLt
  exact (hp j j.isLt).trans ((discCut_four hab hbc hcd j).symm.trans
    (congrArg (fun s => NormalSurface.discCut s j) hs.symm))

/-- **The entries of a list are normal coordinates.** Let `ts` list the tetrahedra of a
triangulation `T`, each once and by its vertices in increasing order, and let `S` be a normal
surface whose coordinates are written in the list `l`. Then `discEntry l i j` is the official normal
coordinate of `S` for the disc type `j` in the tetrahedron `i`. -/
theorem normalCoord_eq_discEntry {S : Set X} {l : List ℕ}
    (hS : (T.toOther (Homeomorph.refl X)).IsNormalSurfaceWithCoordinates S
      (onDiscTypes (vectorOfList T.numVertices ts l))) (i : Fin ts.length) (j : Fin 7) :
    T.normalCoord S (listedTetrahedron h i, j) = discEntry l i j := by
  refine ((TriangulationB.pieces_of_toOther hS (listedTetrahedron h i)).2.2 j).trans ?_
  rw [← h.vectorOfList_apply i.isLt j.isLt]
  exact congrArg (vectorOfList T.numVertices ts l _) (memberPart_eq_discCut h i j).symm

/-- The list of the official normal coordinates of a set `S`, seven for each tetrahedron of the
list `ts`. -/
noncomputable def normalCoordList (S : Set X) : List ℕ :=
  (List.finRange ts.length).flatMap fun i =>
    List.ofFn fun j => T.normalCoord S (listedTetrahedron h i, j)

/-- For every set `S` the list of its official normal coordinates is read by `discEntry`. -/
theorem discEntry_normalCoordList (S : Set X) (i : Fin ts.length) (j : Fin 7) :
    discEntry (normalCoordList h S) i j = T.normalCoord S (listedTetrahedron h i, j) := by
  rw [discEntry, normalCoordList, NormalSurface.getD_flatMap_block _ 7 (fun a => by simp) _ i
    (by simp) j j.isLt, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp

/-- The vector of coordinates, indexed as the official ones, that is written in the list `l`. -/
def listedVector (T : TriangulationB X) (ts : List (List ℕ)) (l : List ℕ)
    (p : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) : ℕ :=
  vectorOfList T.numVertices ts l p.1.1 (NormalSurface.discCut p.1.1 p.2)

/-- The coordinate of the disc type `j` in the tetrahedron `i` is the entry that `discEntry`
reads. -/
theorem listedVector_listedTetrahedron (l : List ℕ) (i : Fin ts.length) (j : Fin 7) :
    listedVector T ts l (listedTetrahedron h i, j) = discEntry l i j := by
  rw [← h.vectorOfList_apply i.isLt j.isLt]
  exact congrArg (vectorOfList T.numVertices ts l _) (memberPart_eq_discCut h i j).symm

include h in
/-- **The matching equations agree.** The check `isMatchedList` of the search succeeds for a list
`l` exactly when the vector of its entries satisfies the official matching equations. -/
theorem isMatchedList_iff_isMatching (l : List ℕ) :
    isMatchedList ts l = true ↔ NormalSurface.IsMatching T.complex (listedVector T ts l) := by
  have harc : ∀ (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4})
      (F : Finset (Fin T.numVertices)), ∀ u ∈ F,
      NormalSurface.arcCount T.complex (listedVector T ts l) s F u =
        Canon.TetraComplex.arcCount (vectorOfList T.numVertices ts l) s.1 F u := fun s F u hu =>
    (T.arcCount_discTypeEquiv (Homeomorph.refl X)
      (onDiscTypes (vectorOfList T.numVertices ts l)) s F hu).trans
      (arcCount_onDiscTypes _ ((T.mem_simplicesOfDim_toOther (Homeomorph.refl X)).2 s.2) F u)
  rw [h.isMatchedList_iff]
  constructor
  · intro H s t F hF hs ht u hu
    rw [harc s F u hu, harc t F u hu]
    exact H s.1 ((T.mem_simplicesOfDim_toOther (Homeomorph.refl X)).2 s.2) t.1
      ((T.mem_simplicesOfDim_toOther (Homeomorph.refl X)).2 t.2) F hF hs ht u hu
  · intro H s hs t ht F hF hFs hFt u hu
    have := H ⟨s, (T.mem_simplicesOfDim_toOther (Homeomorph.refl X)).1 hs⟩
      ⟨t, (T.mem_simplicesOfDim_toOther (Homeomorph.refl X)).1 ht⟩ F hF hFs hFt u hu
    rwa [harc _ F u hu, harc _ F u hu] at this

end Published2.Links.NormalSurface
