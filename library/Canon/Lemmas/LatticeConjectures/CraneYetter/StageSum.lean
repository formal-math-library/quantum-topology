/-
The stage of a vertex of the prism as a sum on the triangulation alone.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageEntry
import Canon.Lemmas.LatticeConjectures.CraneYetter.SlabTriangles
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismFaces

/-!
# The stage of a vertex

A state of the slab of a vertex `v` over a pair of states of its two levels is a choice of a label
on each triangle over an edge at `v` and of an index on each tetrahedron over a triangle at `v`;
there is one only for states that agree off `v`. So the state sum of the slab is `stageEntry`.

## Main results

* `LatticeConjectures.slabFibre_bijective`: the states of the slab over two states of its levels.
* `LatticeConjectures.slabMatrix_apply`: the entry of the state sum of a slab.
* `LatticeConjectures.stageMatrix_apply`: the entry of a stage.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex TriangulationB
  CraneYetter

universe w v u

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {v : Fin T.numVertices}
  {I : Type*} {ι : I → I → I → I → Type*} {γ β : CraneYetter.State T ι}

variable (v) in
/-- The level above lies in the slab of `v`. -/
theorem stageTop_mem : ∀ s ∈ T.complex.toPreAbstractSimplicialComplex.faces,
    s.map (sectionEmb T v).toEmbedding ∈ (prismSlab T v (v + 1)).faces :=
  map_sectionEmb_mem_prismSlab le_rfl (Nat.le_succ v)

variable (v) in
/-- The level below lies in the slab of `v`. -/
theorem stageBot_mem : ∀ s ∈ T.complex.toPreAbstractSimplicialComplex.faces,
    s.map (sectionEmb T ((v : ℕ) + 1)).toEmbedding ∈ (prismSlab T v (v + 1)).faces :=
  map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl

section Faces

/-- A copy of a triangle in the section at `v` is its copy in the level above. -/
theorem sectionTriangle_val_top (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    {a : Fin T.numVertices} (h : a = v) :
    (sectionTriangle T a t).1 = (triangleMap _ (stageTop_mem v) t).1 := by
  subst h
  rfl

/-- A copy of a triangle in the section after `v` is its copy in the level below. -/
theorem sectionTriangle_val_bot (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    {a : Fin T.numVertices} (h : a = v) :
    (sectionTriangle T ((a : ℕ) + 1) t).1 = (triangleMap _ (stageBot_mem v) t).1 := by
  subst h
  rfl

/-- A copy of a tetrahedron in the section at `v` is its copy in the level above. -/
theorem sectionTetrahedron_val_top
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) {a : Fin T.numVertices}
    (h : a = v) : (sectionTetrahedron T a τ).1 = (tetrahedronMap _ (stageTop_mem v) τ).1 := by
  subst h
  rfl

/-- A copy of a tetrahedron in the section after `v` is its copy in the level below. -/
theorem sectionTetrahedron_val_bot
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) {a : Fin T.numVertices}
    (h : a = v) :
    (sectionTetrahedron T ((a : ℕ) + 1) τ).1 = (tetrahedronMap _ (stageBot_mem v) τ).1 := by
  subst h
  rfl

/-- The tetrahedron of the slab over a triangle whose first vertex is `v`. -/
abbrev upright₀ (t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.1 = v}) :
    (prismSlab T v (v + 1)).OrdTetrahedron :=
  slabUpright ⟨(t.1, 0), t.2⟩

/-- The tetrahedron of the slab over a triangle whose middle vertex is `v`. -/
abbrev upright₁ (t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.1 = v}) :
    (prismSlab T v (v + 1)).OrdTetrahedron :=
  slabUpright ⟨(t.1, 1), t.2⟩

/-- The tetrahedron of the slab over a triangle whose last vertex is `v`. -/
abbrev upright₂ (t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.2 = v}) :
    (prismSlab T v (v + 1)).OrdTetrahedron :=
  slabUpright ⟨(t.1, 2), t.2⟩

/-- The faces of the tetrahedron over a triangle with first vertex `v`. -/
theorem faces_upright₀
    (t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.1 = v}) :
    (upright₀ t).face0 = triangleMap _ (stageTop_mem v) t.1 ∧
      (upright₀ t).face1 = triangleMap _ (stageBot_mem v) t.1 ∧
      (upright₀ t).face2 = slabLoop v ⟨t.1.edge1, Or.inl t.2⟩ ∧
      (upright₀ t).face3 = slabLoop v ⟨t.1.edge2, Or.inl t.2⟩ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (faces_uprightTetrahedron T t.1).1
  exact ⟨Subtype.ext ((congrArg Subtype.val h₀).trans (sectionTriangle_val_top _ t.2)),
    Subtype.ext ((congrArg Subtype.val h₁).trans (sectionTriangle_val_bot _ t.2)),
    Subtype.ext ((congrArg Subtype.val h₂).trans
      (slabLoop_of_left ⟨t.1.edge1, Or.inl t.2⟩ t.2).symm),
    Subtype.ext ((congrArg Subtype.val h₃).trans
      (slabLoop_of_left ⟨t.1.edge2, Or.inl t.2⟩ t.2).symm)⟩

/-- The faces of the tetrahedron over a triangle with middle vertex `v`. -/
theorem faces_upright₁
    (t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.1 = v}) :
    (upright₁ t).face0 = slabLoop v ⟨t.1.edge0, Or.inl t.2⟩ ∧
      (upright₁ t).face1 = triangleMap _ (stageTop_mem v) t.1 ∧
      (upright₁ t).face2 = triangleMap _ (stageBot_mem v) t.1 ∧
      (upright₁ t).face3 = slabLoop v ⟨t.1.edge2, Or.inr t.2⟩ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (faces_uprightTetrahedron T t.1).2.1
  exact ⟨Subtype.ext ((congrArg Subtype.val h₀).trans
      (slabLoop_of_left ⟨t.1.edge0, Or.inl t.2⟩ t.2).symm),
    Subtype.ext ((congrArg Subtype.val h₁).trans (sectionTriangle_val_top _ t.2)),
    Subtype.ext ((congrArg Subtype.val h₂).trans (sectionTriangle_val_bot _ t.2)),
    Subtype.ext ((congrArg Subtype.val h₃).trans
      (slabLoop_of_right ⟨t.1.edge2, Or.inr t.2⟩ t.2).symm)⟩

/-- The faces of the tetrahedron over a triangle with last vertex `v`. -/
theorem faces_upright₂
    (t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.2 = v}) :
    (upright₂ t).face0 = slabLoop v ⟨t.1.edge0, Or.inr t.2⟩ ∧
      (upright₂ t).face1 = slabLoop v ⟨t.1.edge1, Or.inr t.2⟩ ∧
      (upright₂ t).face2 = triangleMap _ (stageTop_mem v) t.1 ∧
      (upright₂ t).face3 = triangleMap _ (stageBot_mem v) t.1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (faces_uprightTetrahedron T t.1).2.2
  exact ⟨Subtype.ext ((congrArg Subtype.val h₀).trans
      (slabLoop_of_right ⟨t.1.edge0, Or.inr t.2⟩ t.2).symm),
    Subtype.ext ((congrArg Subtype.val h₁).trans
      (slabLoop_of_right ⟨t.1.edge1, Or.inr t.2⟩ t.2).symm),
    Subtype.ext ((congrArg Subtype.val h₂).trans (sectionTriangle_val_top _ t.2)),
    Subtype.ext ((congrArg Subtype.val h₃).trans (sectionTriangle_val_bot _ t.2))⟩

/-- A tetrahedron at `v` in the level below is not in the level above. -/
theorem stageBot_tetrahedron_notMem_range
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) {i : Fin 4}
    (hi : τ.toFun i = v) :
    tetrahedronMap _ (stageBot_mem v) τ ∉ Set.range (tetrahedronMap _ (stageTop_mem v)) := by
  rintro ⟨u, hu⟩
  have hm : Fin.castAdd T.numVertices v ∈
      ({τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2} : Finset _).map
        (sectionEmb T ((v : ℕ) + 1)).toEmbedding :=
    Finset.mem_map.2 ⟨v, by subst hi; fin_cases i <;> simp [OrdTetrahedron.toFun],
      sectionEmb_of_lt T (Nat.lt_succ_self _)⟩
  simp only [Finset.map_insert, Finset.map_singleton] at hm
  change Fin.castAdd T.numVertices v ∈
    ({(tetrahedronMap _ (stageBot_mem v) τ).1.1, (tetrahedronMap _ (stageBot_mem v) τ).1.2.1,
      (tetrahedronMap _ (stageBot_mem v) τ).1.2.2.1,
      (tetrahedronMap _ (stageBot_mem v) τ).1.2.2.2} : Finset _) at hm
  rw [← hu] at hm
  refine lt_irrefl _ (castAdd_mem_map_sectionEmb (j := v)
    (s := {u.1.1, u.1.2.1, u.1.2.2.1, u.1.2.2.2}) ?_).2
  simp only [Finset.map_insert, Finset.map_singleton]
  exact hm

end Faces

section Fibre

/-- States of the two levels that extend to the slab agree off `v`. -/
theorem agreeOff_of_restrict (s : ComplexState (prismSlab T v (v + 1)) ι)
    (hγ : s.restrict _ (stageTop_mem v) = γ) (hβ : s.restrict _ (stageBot_mem v) = β) :
    AgreeOff v γ β := by
  subst hγ hβ
  exact ⟨fun t h₁ h₂ h₃ => congrArg s.1 (triangleMap_succ_eq t fun i => by
      fin_cases i <;> simpa [triangleVertex]).symm,
    fun τ h₁ h₂ h₃ h₄ => congrArg s.index (tetrahedronMap_succ_eq τ fun i => by
      fin_cases i <;> simpa [OrdTetrahedron.toFun]).symm⟩

/-- The states of the slab over two states of its levels. -/
abbrev SlabFibre (v : Fin T.numVertices) (γ β : CraneYetter.State T ι) : Type _ :=
  {s : ComplexState (prismSlab T v (v + 1)) ι //
    s.restrict _ (stageTop_mem v) = γ ∧ s.restrict _ (stageBot_mem v) = β}

/-- The labels of the new triangles and the indices of the new tetrahedra of a state of the
slab. -/
def slabFibreMap (s : SlabFibre v γ β) :
    Σ j : EdgeAt v → I, UprightIndices v γ β j :=
  ⟨fun e => s.1.1 (slabLoop v e),
    fun t => castIndex (congrArg s.1.1 (faces_upright₀ t).2.2.2)
      ((congrArg s.1.1 (faces_upright₀ t).2.1).trans
        (congrArg (fun r : ComplexState _ ι => r.1 t.1) s.2.2))
      (congrArg s.1.1 (faces_upright₀ t).2.2.1)
      ((congrArg s.1.1 (faces_upright₀ t).1).trans
        (congrArg (fun r : ComplexState _ ι => r.1 t.1) s.2.1)) (s.1.2 (upright₀ t)),
    fun t => castIndex (congrArg s.1.1 (faces_upright₁ t).2.2.2)
      ((congrArg s.1.1 (faces_upright₁ t).2.1).trans
        (congrArg (fun r : ComplexState _ ι => r.1 t.1) s.2.1))
      ((congrArg s.1.1 (faces_upright₁ t).2.2.1).trans
        (congrArg (fun r : ComplexState _ ι => r.1 t.1) s.2.2))
      (congrArg s.1.1 (faces_upright₁ t).1) (s.1.2 (upright₁ t)),
    fun t => castIndex ((congrArg s.1.1 (faces_upright₂ t).2.2.2).trans
        (congrArg (fun r : ComplexState _ ι => r.1 t.1) s.2.2))
      (congrArg s.1.1 (faces_upright₂ t).2.1)
      ((congrArg s.1.1 (faces_upright₂ t).2.2.1).trans
        (congrArg (fun r : ComplexState _ ι => r.1 t.1) s.2.1))
      (congrArg s.1.1 (faces_upright₂ t).1) (s.1.2 (upright₂ t))⟩

/-- The index, with its labels, at a tetrahedron over a triangle at `v`. -/
def uprightIndex (q : Σ j : EdgeAt v → I, UprightIndices v γ β j) :
    {p : T.complex.toPreAbstractSimplicialComplex.OrdTriangle × Fin 3 //
      triangleVertex p.1 p.2 = v} → Σ a b c d, ι a b c d
  | ⟨(t, 0), h⟩ => ⟨_, _, _, _, q.2.1 ⟨t, h⟩⟩
  | ⟨(t, 1), h⟩ => ⟨_, _, _, _, q.2.2.1 ⟨t, h⟩⟩
  | ⟨(t, 2), h⟩ => ⟨_, _, _, _, q.2.2.2 ⟨t, h⟩⟩

/-- The indices of a state of the slab over the triangles at `v` are those of its image. -/
theorem index_slabUpright (s : SlabFibre v γ β)
    (p : {p : T.complex.toPreAbstractSimplicialComplex.OrdTriangle × Fin 3 //
      triangleVertex p.1 p.2 = v}) :
    s.1.index (slabUpright p) = uprightIndex (slabFibreMap s) p := by
  obtain ⟨⟨t, i⟩, h⟩ := p
  fin_cases i <;> simp only [uprightIndex, slabFibreMap, sigma_castIndex] <;> rfl

/-- Labels and indices are determined by the indices with their labels. -/
theorem slabFibre_ext {q q' : Σ j : EdgeAt v → I, UprightIndices v γ β j} (hj : q.1 = q'.1)
    (hw : ∀ p, uprightIndex q p = uprightIndex q' p) : q = q' := by
  obtain ⟨j, w₀, w₁, w₂⟩ := q
  obtain ⟨j', w₀', w₁', w₂'⟩ := q'
  obtain rfl : j = j' := hj
  congr 1
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
  · simpa [uprightIndex] using hw ⟨(t.1, 0), t.2⟩
  · simpa [uprightIndex] using hw ⟨(t.1, 1), t.2⟩
  · simpa [uprightIndex] using hw ⟨(t.1, 2), t.2⟩

/-- A state of the slab is determined by its levels and its new labels and indices. -/
theorem slabFibreMap_injective :
    Function.Injective (slabFibreMap (v := v) (γ := γ) (β := β)) := by
  intro s s' e
  refine Subtype.ext (ComplexState.ext' (funext fun x => ?_) fun τ => ?_)
  · rcases mem_range_or_exists_slabLoop_eq x with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨a, rfl⟩
    · exact congrArg (fun r : ComplexState _ ι => r.1 u) (s.2.1.trans s'.2.1.symm)
    · exact congrArg (fun r : ComplexState _ ι => r.1 u) (s.2.2.trans s'.2.2.symm)
    · exact congrArg (fun q : Σ j : EdgeAt v → I, UprightIndices v γ β j => q.1 a) e
  · rcases mem_range_or_exists_slabUpright_eq τ with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨p, rfl⟩
    · exact congrArg (fun r : ComplexState _ ι => r.index u) (s.2.1.trans s'.2.1.symm)
    · exact congrArg (fun r : ComplexState _ ι => r.index u) (s.2.2.trans s'.2.2.symm)
    · rw [index_slabUpright, index_slabUpright, e]

open Classical in
/-- Prescribed labels on the triangles of the slab. -/
theorem exists_slabLabels (h : AgreeOff v γ β) (j : EdgeAt v → I) :
    ∃ l : (prismSlab T v (v + 1)).OrdTriangle → I,
      (∀ t, l (triangleMap _ (stageTop_mem v) t) = γ.1 t) ∧
      (∀ t, l (triangleMap _ (stageBot_mem v) t) = β.1 t) ∧ ∀ e, l (slabLoop v e) = j e := by
  let e := Equiv.ofBijective _ (bijective_slabTriangle (T := T) (v := v))
  refine ⟨fun x => if hx : x ∈ Set.range (triangleMap _ (stageTop_mem v)) then γ.1 hx.choose
    else Sum.elim (fun t => β.1 t.1) j (e.symm ⟨x, hx⟩), ?_⟩
  have top : ∀ t hx, γ.1 (Exists.choose (hx : triangleMap _ (stageTop_mem v) t ∈
      Set.range (triangleMap _ (stageTop_mem v)))) = γ.1 t := fun t hx =>
    congrArg γ.1 (triangleMap_injective _ _ hx.choose_spec)
  refine ⟨fun t => (dif_pos ⟨t, rfl⟩).trans (top t _), fun t => ?_, fun a => ?_⟩
  · by_cases ht : ∃ i, triangleVertex t i = v
    · exact (dif_neg (slabLower_notMem_range ⟨t, ht⟩)).trans
        (congrArg (Sum.elim (fun t => β.1 t.1) j) (e.symm_apply_apply (Sum.inl ⟨t, ht⟩)))
    · have hne := not_exists.1 ht
      rw [triangleMap_succ_eq t hne]
      exact (dif_pos ⟨t, rfl⟩).trans ((top t _).trans (h.label t (hne 0) (hne 1) (hne 2)))
  · exact (dif_neg (slabLoop_notMem_range a _)).trans
      (congrArg (Sum.elim (fun t => β.1 t.1) j) (e.symm_apply_apply (Sum.inr a)))

open Classical in
/-- Prescribed indices on the tetrahedra of the slab. -/
theorem exists_slabIndices (h : AgreeOff v γ β) (q : Σ j : EdgeAt v → I, UprightIndices v γ β j) :
    ∃ f : (prismSlab T v (v + 1)).OrdTetrahedron → Σ a b c d, ι a b c d,
      (∀ τ, f (tetrahedronMap _ (stageTop_mem v) τ) = ComplexState.index γ τ) ∧
      (∀ τ, f (tetrahedronMap _ (stageBot_mem v) τ) = ComplexState.index β τ) ∧
      ∀ p, f (slabUpright p) = uprightIndex q p := by
  refine ⟨fun x => if hx : x ∈ Set.range (tetrahedronMap _ (stageTop_mem v))
    then ComplexState.index γ hx.choose
    else if hx' : x ∈ Set.range (tetrahedronMap _ (stageBot_mem v))
    then ComplexState.index β hx'.choose
    else uprightIndex q ((mem_range_or_exists_slabUpright_eq x).resolve_left hx
      |>.resolve_left hx').choose, ?_⟩
  have top : ∀ τ hx, ComplexState.index γ (Exists.choose (hx : tetrahedronMap _ (stageTop_mem v) τ
      ∈ Set.range (tetrahedronMap _ (stageTop_mem v)))) = ComplexState.index γ τ := fun τ hx =>
    congrArg _ (tetrahedronMap_injective _ _ hx.choose_spec)
  have bot : ∀ τ hx, ComplexState.index β (Exists.choose (hx : tetrahedronMap _ (stageBot_mem v) τ
      ∈ Set.range (tetrahedronMap _ (stageBot_mem v)))) = ComplexState.index β τ := fun τ hx =>
    congrArg _ (tetrahedronMap_injective _ _ hx.choose_spec)
  refine ⟨fun τ => (dif_pos ⟨τ, rfl⟩).trans (top τ _), fun τ => ?_, fun p => ?_⟩
  · by_cases ht : ∃ i, τ.toFun i = v
    · obtain ⟨i, hi⟩ := ht
      refine (dif_neg (stageBot_tetrahedron_notMem_range τ hi)).trans ?_
      exact (dif_pos ⟨τ, rfl⟩).trans (bot τ _)
    · have hne := not_exists.1 ht
      rw [tetrahedronMap_succ_eq τ hne]
      exact (dif_pos ⟨τ, rfl⟩).trans
        ((top τ _).trans (h.index τ (hne 0) (hne 1) (hne 2) (hne 3)))
  · refine (dif_neg (slabUpright_notMem_range p _)).trans ?_
    refine (dif_neg (slabUpright_notMem_range p _)).trans (congrArg _ (slabUpright_injective ?_))
    exact Exists.choose_spec (p := fun p' => slabUpright p' = slabUpright p) _

/-- The states of the slab over two states that agree off `v` are the choices of labels on the
new triangles and indices on the new tetrahedra. -/
theorem slabFibre_bijective (h : AgreeOff v γ β) :
    Function.Bijective (slabFibreMap (v := v) (γ := γ) (β := β)) := by
  refine ⟨slabFibreMap_injective, fun q => ?_⟩
  obtain ⟨l, lt, lb, le⟩ := exists_slabLabels h q.1
  obtain ⟨f, ft, fb, fu⟩ := exists_slabIndices h q
  obtain ⟨s, rfl, hs⟩ := ComplexState.exists_of_index l f (by
    intro τ
    rcases mem_range_or_exists_slabUpright_eq τ with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨⟨⟨t, i⟩, hp⟩, rfl⟩
    · rw [ft]
      exact ⟨(lt u.face3).symm, (lt u.face1).symm, (lt u.face2).symm, (lt u.face0).symm⟩
    · rw [fb]
      exact ⟨(lb u.face3).symm, (lb u.face1).symm, (lb u.face2).symm, (lb u.face0).symm⟩
    · rw [fu]
      fin_cases i
      · obtain ⟨e₀, e₁, e₂, e₃⟩ := faces_upright₀ ⟨t, hp⟩
        exact ⟨((congrArg l e₃).trans (le _)).symm, ((congrArg l e₁).trans (lb t)).symm,
          ((congrArg l e₂).trans (le _)).symm, ((congrArg l e₀).trans (lt t)).symm⟩
      · obtain ⟨e₀, e₁, e₂, e₃⟩ := faces_upright₁ ⟨t, hp⟩
        exact ⟨((congrArg l e₃).trans (le _)).symm, ((congrArg l e₁).trans (lt t)).symm,
          ((congrArg l e₂).trans (lb t)).symm, ((congrArg l e₀).trans (le _)).symm⟩
      · obtain ⟨e₀, e₁, e₂, e₃⟩ := faces_upright₂ ⟨t, hp⟩
        exact ⟨((congrArg l e₃).trans (lb t)).symm, ((congrArg l e₁).trans (le _)).symm,
          ((congrArg l e₂).trans (lt t)).symm, ((congrArg l e₀).trans (le _)).symm⟩)
  refine ⟨⟨s, ComplexState.ext' (funext lt) fun τ => (hs _).trans (ft τ),
    ComplexState.ext' (funext lb) fun τ => (hs _).trans (fb τ)⟩, ?_⟩
  exact slabFibre_ext (funext le) fun p =>
    (index_slabUpright _ p).symm.trans ((hs _).trans (fu p))

end Fibre

section Sum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
  (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
  {o : T.Orientation 3} (ε : T.prism.Orientation o)

/-- Equal signs and equal indices with their labels give equal symbols. -/
theorem simplexSymbol_eq_of_index {p q : Prop} (hpq : p ↔ q)
    {x₀₁₂ x₀₂₃ x₀₁₃ x₁₂₃ x₀₃₄ x₀₁₄ x₁₃₄ x₁₂₄ x₂₃₄ x₀₂₄ : I}
    {y₀₁₂ y₀₂₃ y₀₁₃ y₁₂₃ y₀₃₄ y₀₁₄ y₁₃₄ y₁₂₄ y₂₃₄ y₀₂₄ : I}
    {b₄ : ι x₀₁₂ x₀₂₃ x₀₁₃ x₁₂₃} {b₂ : ι x₀₁₃ x₀₃₄ x₀₁₄ x₁₃₄} {b₀ : ι x₁₂₃ x₁₃₄ x₁₂₄ x₂₃₄}
    {b₃ : ι x₀₁₂ x₀₂₄ x₀₁₄ x₁₂₄} {b₁ : ι x₀₂₃ x₀₃₄ x₀₂₄ x₂₃₄}
    {c₄ : ι y₀₁₂ y₀₂₃ y₀₁₃ y₁₂₃} {c₂ : ι y₀₁₃ y₀₃₄ y₀₁₄ y₁₃₄} {c₀ : ι y₁₂₃ y₁₃₄ y₁₂₄ y₂₃₄}
    {c₃ : ι y₀₁₂ y₀₂₄ y₀₁₄ y₁₂₄} {c₁ : ι y₀₂₃ y₀₃₄ y₀₂₄ y₂₃₄}
    (h₄ : (⟨_, _, _, _, b₄⟩ : Σ a b c d, ι a b c d) = ⟨_, _, _, _, c₄⟩)
    (h₂ : (⟨_, _, _, _, b₂⟩ : Σ a b c d, ι a b c d) = ⟨_, _, _, _, c₂⟩)
    (h₀ : (⟨_, _, _, _, b₀⟩ : Σ a b c d, ι a b c d) = ⟨_, _, _, _, c₀⟩)
    (h₃ : (⟨_, _, _, _, b₃⟩ : Σ a b c d, ι a b c d) = ⟨_, _, _, _, c₃⟩)
    (h₁ : (⟨_, _, _, _, b₁⟩ : Σ a b c d, ι a b c d) = ⟨_, _, _, _, c₁⟩) :
    simplexSymbol k θ S B p b₄ b₂ b₀ b₃ b₁ = simplexSymbol k θ S B q c₄ c₂ c₀ c₃ c₁ := by
  cases h₄; cases h₂; cases h₀; cases h₃; cases h₁
  exact simplexSymbol_congr k hpq _ _ _ _ _

/-- The symbols of the slab are the symbols of the stage. -/
theorem finprod_symbol_slab (hT : ∀ s ∈ T.faces, s.card ≤ 4) (h : AgreeOff v γ β)
    (s : SlabFibre v γ β) :
    ∏ᶠ ξ : (prismSlab T v (v + 1)).OrdFourSimplex,
      IsInvariantValue.symbol k θ S (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0))
        s.1.1 s.1.2 ξ (prismPositive ε ξ.toFun) =
      stageSymbols k θ S B o h (slabFibreMap s).2 := by
  obtain ⟨s, hγ, hβ⟩ := s
  have up : ∀ {σ : (prismSlab T v (v + 1)).OrdTetrahedron} {p},
      σ = slabUpright p → s.index σ = uprightIndex (slabFibreMap ⟨s, hγ, hβ⟩) p :=
    fun e => (congrArg s.index e).trans (index_slabUpright ⟨s, hγ, hβ⟩ _)
  have top : ∀ (σ : (prismSlab T v (v + 1)).OrdTetrahedron) {τ},
      σ.1 = (tetrahedronMap _ (stageTop_mem v) τ).1 → s.index σ = ComplexState.index γ τ :=
    fun σ {τ} e => (congrArg s.index (Subtype.ext e)).trans
      (congrArg (fun r : ComplexState _ ι => r.index τ) hγ)
  have bot : ∀ (σ : (prismSlab T v (v + 1)).OrdTetrahedron) {τ},
      σ.1 = (tetrahedronMap _ (stageBot_mem v) τ).1 → s.index σ = ComplexState.index β τ :=
    fun σ {τ} e => (congrArg s.index (Subtype.ext e)).trans
      (congrArg (fun r : ComplexState _ ι => r.index τ) hβ)
  rw [finprod_slabFourSimplex hT, stageSymbols]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
    refine finprod_congr fun σ => ?_ <;> rw [symbol_eq_simplexSymbol]
  · unfold firstStageSymbol
    obtain ⟨⟨f₀, f₁, f₂, f₃, f₄⟩, -⟩ := faces_prismFourSimplex T σ.1
    refine simplexSymbol_eq_of_index k θ S B
      ((exists_sign_prismFourSimplex_iff ε hT σ.1 0).trans (by simp))
      (up (p := ⟨(σ.1.face3, 0), σ.2⟩) rfl) (up (p := ⟨(σ.1.face1, 0), σ.2⟩) rfl)
      (top (slabFourSimplex ⟨(σ.1, 0), σ.2⟩).face0
        ((congrArg Subtype.val f₀).trans (sectionTetrahedron_val_top _ σ.2)))
      (up (p := ⟨(σ.1.face2, 0), σ.2⟩) rfl)
      ((bot (slabFourSimplex ⟨(σ.1, 0), σ.2⟩).face1
        ((congrArg Subtype.val f₁).trans (sectionTetrahedron_val_bot _ σ.2))).trans
        (sigma_castIndex _ _ _ _ _).symm)
  · unfold secondStageSymbol
    obtain ⟨-, ⟨f₀, f₁, f₂, f₃, f₄⟩, -⟩ := faces_prismFourSimplex T σ.1
    refine simplexSymbol_eq_of_index k θ S B
      ((exists_sign_prismFourSimplex_iff ε hT σ.1 1).trans (by simp))
      (up (p := ⟨(σ.1.face3, 1), σ.2⟩) rfl)
      ((bot (slabFourSimplex ⟨(σ.1, 1), σ.2⟩).face2
        ((congrArg Subtype.val f₂).trans (sectionTetrahedron_val_bot _ σ.2))).trans
        (sigma_castIndex _ _ _ _ _).symm)
      (up (p := ⟨(σ.1.face0, 0), σ.2⟩) rfl) (up (p := ⟨(σ.1.face2, 1), σ.2⟩) rfl)
      (top (slabFourSimplex ⟨(σ.1, 1), σ.2⟩).face1
        ((congrArg Subtype.val f₁).trans (sectionTetrahedron_val_top _ σ.2)))
  · unfold thirdStageSymbol
    obtain ⟨-, -, ⟨f₀, f₁, f₂, f₃, f₄⟩, -⟩ := faces_prismFourSimplex T σ.1
    refine simplexSymbol_eq_of_index k θ S B
      ((exists_sign_prismFourSimplex_iff ε hT σ.1 2).trans (by simp))
      (up (p := ⟨(σ.1.face3, 2), σ.2⟩) rfl)
      (top (slabFourSimplex ⟨(σ.1, 2), σ.2⟩).face2
        ((congrArg Subtype.val f₂).trans (sectionTetrahedron_val_top _ σ.2)))
      (up (p := ⟨(σ.1.face0, 1), σ.2⟩) rfl)
      ((bot (slabFourSimplex ⟨(σ.1, 2), σ.2⟩).face3
        ((congrArg Subtype.val f₃).trans (sectionTetrahedron_val_bot _ σ.2))).trans
        (sigma_castIndex _ _ _ _ _).symm)
      (up (p := ⟨(σ.1.face1, 1), σ.2⟩) rfl)
  · unfold fourthStageSymbol
    obtain ⟨-, -, -, f₀, f₁, f₂, f₃, f₄⟩ := faces_prismFourSimplex T σ.1
    refine simplexSymbol_eq_of_index k θ S B
      ((exists_sign_prismFourSimplex_iff ε hT σ.1 3).trans (by simp [pow_succ]))
      ((bot (slabFourSimplex ⟨(σ.1, 3), σ.2⟩).face4
        ((congrArg Subtype.val f₄).trans (sectionTetrahedron_val_bot _ σ.2))).trans
        (sigma_castIndex _ _ _ _ _).symm)
      (up (p := ⟨(σ.1.face2, 2), σ.2⟩) rfl) (up (p := ⟨(σ.1.face0, 2), σ.2⟩) rfl)
      (top (slabFourSimplex ⟨(σ.1, 3), σ.2⟩).face3
        ((congrArg Subtype.val f₃).trans (sectionTetrahedron_val_top _ σ.2)))
      (up (p := ⟨(σ.1.face1, 2), σ.2⟩) rfl)

open Classical in
/-- The weight of a state of the slab over two states that agree off `v`. -/
theorem relWeight_slab (hT : ∀ s ∈ T.faces, s.card ≤ 4) (h : AgreeOff v γ β)
    (s : SlabFibre v γ β) :
    relWeight k θ S B (prismPositive ε) (sectionEmb T v) (stageTop_mem v) s.1 =
      (∏ᶠ t : TriangleAt v, ribbonScalarDim k θ (S (β.1 t.1))) *
        ((∏ᶠ e, ribbonScalarDim k θ (S ((slabFibreMap s).1 e))) *
          stageSymbols k θ S B o h (slabFibreMap s).2) := by
  rw [relWeight, finprod_symbol_slab k θ S B ε hT h s,
    finprod_slab_triangles fun x => ribbonScalarDim k θ (S (s.1.1 x)), mul_assoc]
  congr 1
  let e : TriangleAt v ≃ {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle //
      ∃ i, triangleVertex t i = v} :=
    Equiv.subtypeEquivRight fun t => by simp [triangleVertex, Fin.exists_fin_succ]
  rw [← finprod_comp_equiv e]
  refine finprod_congr fun t => congrArg (fun a => ribbonScalarDim k θ (S a)) ?_
  exact congrArg (fun r : ComplexState _ ι => r.1 t.1) s.2.2

variable [Finite I] [∀ a b c d, Finite (ι a b c d)]

open Classical in
/-- The entry of the state sum of the slab of `v`. -/
theorem slabMatrix_apply (hT : ∀ s ∈ T.faces, s.card ≤ 4) (γ β : CraneYetter.State T ι) :
    slabMatrix k θ S B ε v γ β = stageEntry k θ S B o v γ β := by
  rw [slabMatrix, relStateSum, Matrix.of_apply, stageEntry, finsum_eq_sum_of_fintype]
  by_cases h : AgreeOff v γ β
  · let _ := Fintype.ofFinite (SlabFibre v γ β)
    rw [dif_pos h, ← Finset.sum_filter,
      Finset.sum_subtype (p := fun s => s.restrict _ (stageTop_mem v) = γ ∧
        s.restrict _ (stageBot_mem v) = β) (F := Fintype.ofFinite (SlabFibre v γ β)) _
        fun s => by simp]
    have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
    have : Finite T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
    let _ := Fintype.ofFinite (EdgeAt v → I)
    let _ := fun j : EdgeAt v → I => Fintype.ofFinite (UprightIndices v γ β j)
    simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
    rw [← Fintype.sum_sigma' fun (j : EdgeAt v → I) (w : UprightIndices v γ β j) =>
        (∏ᶠ t : TriangleAt v, ribbonScalarDim k θ (S (β.1 t.1))) *
          ((∏ᶠ e, ribbonScalarDim k θ (S (j e))) * stageSymbols k θ S B o h w),
      ← (slabFibre_bijective h).sum_comp]
    exact Finset.sum_congr rfl fun s _ => relWeight_slab k θ S B ε hT h s
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun s _ => if_neg fun hs => h (agreeOff_of_restrict s hs.1 hs.2)

/-- The entry of the stage of `v`: its power of `D` times the entry on the triangulation. -/
theorem stageMatrix_apply (hT : ∀ s ∈ T.faces, s.card ≤ 4) (γ β : CraneYetter.State T ι) :
    stageMatrix k θ S B ε v γ β =
      (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^ (-(vertexDegree T v : ℤ)) *
        stageEntry k θ S B o v γ β := by
  rw [stageMatrix, Matrix.smul_apply, slabMatrix_apply k θ S B ε hT, smul_eq_mul]

end Sum

end LatticeConjectures
