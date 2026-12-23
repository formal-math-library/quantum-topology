/-
The state sum of the prism as a product of stages, one for each vertex.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.RelativeStateSum
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismCount
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismSimplices

/-!
# The stages of the prism

Level `j` of the prism over `T` is the copy of `T` with the vertices below `j` at the bottom and
the others at the top. The slab between the levels `lo ≤ hi` consists of the simplices with
every bottom vertex below `hi` and every top vertex at least `lo`; two adjacent slabs meet in
the level between them. So the prism state sum is the product of the stages of the vertices, the
stage of `v` lifting `v` from level `v + 1` to level `v`.

## Main results

* `LatticeConjectures.prismSlab`, `LatticeConjectures.stageMatrix`: the slabs and the stages.
* `LatticeConjectures.relStateSum_prismSlab`: the product over a range of levels.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex TriangulationB

universe w v u

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The slab between the levels `lo` and `hi`: the simplices of the prism with every bottom
vertex below `hi` and every top vertex at least `lo`. -/
def prismSlab (lo hi : ℕ) :
    PreAbstractSimplicialComplex (Fin (T.numVertices + T.numVertices)) where
  faces := {s | s ∈ T.prismFaces ∧ (∀ a, Fin.castAdd T.numVertices a ∈ s → (a : ℕ) < hi) ∧
    ∀ a, Fin.natAdd T.numVertices a ∈ s → lo ≤ (a : ℕ)}
  isRelLowerSet_faces := fun {s} hs =>
    ⟨T.prism.toTriangulationB.nonempty_of_mem s hs.1, fun t hts ht =>
      ⟨T.prism.toTriangulationB.down_closed s hs.1 t hts ht, fun a ha => hs.2.1 a (hts ha),
        fun a ha => hs.2.2 a (hts ha)⟩⟩

/-- The simplices of the slab between two levels. -/
theorem mem_prismSlab_iff {lo hi : ℕ} {s : Finset (Fin (T.numVertices + T.numVertices))} :
    s ∈ (prismSlab T lo hi).faces ↔ s ∈ T.prismFaces ∧
      (∀ a, Fin.castAdd T.numVertices a ∈ s → (a : ℕ) < hi) ∧
      ∀ a, Fin.natAdd T.numVertices a ∈ s → lo ≤ (a : ℕ) :=
  Iff.rfl

variable {T}

/-- A bottom vertex of a level is below it. -/
theorem castAdd_mem_map_sectionEmb {j : ℕ} {s : Finset (Fin T.numVertices)}
    {a : Fin T.numVertices}
    (h : Fin.castAdd T.numVertices a ∈ s.map (sectionEmb T j).toEmbedding) :
    a ∈ s ∧ (a : ℕ) < j := by
  obtain ⟨b, hb, e⟩ := Finset.mem_map.1 h
  replace e : sectionEmb T j b = Fin.castAdd T.numVertices a := e
  rw [sectionEmb_apply] at e
  split at e
  · rename_i hbj
    obtain rfl := Fin.castAdd_injective _ _ e
    exact ⟨hb, hbj⟩
  · exact absurd e.symm (castAdd_lt_natAdd a b).ne

/-- A top vertex of a level is at least the level. -/
theorem natAdd_mem_map_sectionEmb {j : ℕ} {s : Finset (Fin T.numVertices)}
    {a : Fin T.numVertices}
    (h : Fin.natAdd T.numVertices a ∈ s.map (sectionEmb T j).toEmbedding) :
    a ∈ s ∧ j ≤ (a : ℕ) := by
  obtain ⟨b, hb, e⟩ := Finset.mem_map.1 h
  replace e : sectionEmb T j b = Fin.natAdd T.numVertices a := e
  rw [sectionEmb_apply] at e
  split at e
  · exact absurd e (castAdd_lt_natAdd b a).ne
  · rename_i hbj
    obtain rfl := Fin.natAdd_injective _ _ e
    exact ⟨hb, not_lt.1 hbj⟩

/-- Each level between `lo` and `hi` lies in the slab. -/
theorem map_sectionEmb_mem_prismSlab {lo j hi : ℕ} (hlo : lo ≤ j) (hhi : j ≤ hi) :
    ∀ s ∈ T.complex.toPreAbstractSimplicialComplex.faces,
      s.map (sectionEmb T j).toEmbedding ∈ (prismSlab T lo hi).faces := by
  intro s hs
  exact (mem_prismSlab_iff T).2 ⟨map_sectionEmb_mem T j hs,
    fun a ha => (castAdd_mem_map_sectionEmb ha).2.trans_le hhi,
    fun a ha => hlo.trans (natAdd_mem_map_sectionEmb ha).2⟩

/-- A simplex of the prism with its bottom vertices below `j` and its top vertices at least `j`
is a simplex of level `j`. -/
theorem exists_map_sectionEmb_eq {j : ℕ} {s : Finset (Fin (T.numVertices + T.numVertices))}
    (hs : s ∈ T.prismFaces) (hb : ∀ a, Fin.castAdd T.numVertices a ∈ s → (a : ℕ) < j)
    (ht : ∀ a, Fin.natAdd T.numVertices a ∈ s → j ≤ (a : ℕ)) :
    ∃ t ∈ T.complex.toPreAbstractSimplicialComplex.faces,
      t.map (sectionEmb T j).toEmbedding = s := by
  refine ⟨s.image (prismProj T.numVertices), hs.1, ?_⟩
  rw [Finset.map_eq_image, Finset.image_image]
  refine (Finset.image_congr fun x hx => ?_).trans Finset.image_id
  induction x using Fin.addCases with
  | left a =>
    simp only [Function.comp_apply, prismProj_castAdd, id]
    exact sectionEmb_of_lt T (hb a hx)
  | right a =>
    simp only [Function.comp_apply, prismProj_natAdd, id]
    exact sectionEmb_of_le T (ht a hx)

/-- A slab is covered by the two slabs on the sides of a level in it. -/
theorem mem_prismSlab_or {lo j hi : ℕ} {s : Finset (Fin (T.numVertices + T.numVertices))}
    (hs : s ∈ (prismSlab T lo hi).faces) :
    s ∈ (prismSlab T lo j).faces ∨ s ∈ (prismSlab T j hi).faces := by
  by_cases h : ∀ a, Fin.castAdd T.numVertices a ∈ s → (a : ℕ) < j
  · exact Or.inl ⟨hs.1, h, hs.2.2⟩
  · push Not at h
    obtain ⟨b, hb, hjb⟩ := h
    exact Or.inr ⟨hs.1, hs.2.1, fun a ha => hjb.trans (Fin.le_def.1 (hs.1.2 a b ha hb))⟩

/-- Slabs grow with their interval of levels. -/
theorem mem_prismSlab_mono {lo lo' hi hi' : ℕ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    ∀ s ∈ (prismSlab T lo hi).faces, s ∈ (prismSlab T lo' hi').faces :=
  fun _ hs => ⟨hs.1, fun a ha => (hs.2.1 a ha).trans_le hhi,
    fun a ha => hlo.trans (hs.2.2 a ha)⟩

section StateSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C) {ι : I → I → I → I → Type*}
  (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))

/-- The vertices of a prism that span a positive four-simplex, in their order. -/
def prismPositive {o : T.Orientation 3} (ε : T.prism.Orientation o)
    (f : Fin 5 → Fin (T.numVertices + T.numVertices)) : Prop :=
  ∃ t : T.prism.toTriangulationB.Simplex 4, (∀ i, t.vertex i = f i) ∧ ε.sign t = 1

/-- The state sum of the slab between the levels `j` and `j + 1`: from the states of level
`j + 1` (columns) to those of level `j` (rows). -/
noncomputable def slabMatrix {o : T.Orientation 3} (ε : T.prism.Orientation o) (j : ℕ) :
    Matrix (CraneYetter.State T ι) (CraneYetter.State T ι) k :=
  relStateSum (K := prismSlab T j (j + 1)) k θ S B (prismPositive ε) (sectionEmb T (j + 1))
    (sectionEmb T j) (map_sectionEmb_mem_prismSlab j.le_succ le_rfl)
    (map_sectionEmb_mem_prismSlab le_rfl j.le_succ)

variable (T) in
/-- The number of edges at a vertex. -/
noncomputable def vertexDegree (v : Fin T.numVertices) : ℕ :=
  Nat.card {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge // e.1.1 = v ∨ e.1.2 = v}

/-- The stage of the vertex `v`: the state sum of its slab times the power of `D` that falls to
it, one inverse for each edge at `v`. -/
noncomputable def stageMatrix {o : T.Orientation 3} (ε : T.prism.Orientation o)
    (v : Fin T.numVertices) : Matrix (CraneYetter.State T ι) (CraneYetter.State T ι) k :=
  (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^ (-(vertexDegree T v : ℤ)) •
    slabMatrix k θ S B ε v

variable {k θ S B}

open Classical in
/-- The state sum between the levels `lo` and `lo + m` is the product of the slabs between. -/
theorem relStateSum_prismSlab [Finite I] [∀ a b c d, Finite (ι a b c d)]
    [IsEmpty T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex] {o : T.Orientation 3}
    (ε : T.prism.Orientation o) (m lo hi : ℕ) (h : lo + m = hi) :
    relStateSum (L := T.complex.toPreAbstractSimplicialComplex) (K := prismSlab T lo hi) k θ S B
        (prismPositive ε) (sectionEmb T hi) (sectionEmb T lo)
        (map_sectionEmb_mem_prismSlab (by omega) le_rfl)
        (map_sectionEmb_mem_prismSlab le_rfl (by omega)) =
      ((List.range' lo m).map (slabMatrix k θ S B ε)).prod := by
  induction m generalizing lo with
  | zero =>
    obtain rfl : lo = hi := by omega
    rw [List.range'_zero, List.map_nil, List.prod_nil]
    exact relStateSum_level _ _ fun s hs => exists_map_sectionEmb_eq hs.1 hs.2.1 hs.2.2
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.prod_cons, ← ih (lo + 1) (by omega)]
    exact relStateSum_mul (mem_prismSlab_mono le_rfl (by omega))
      (mem_prismSlab_mono (by omega) le_rfl) (fun s hs => mem_prismSlab_or hs)
      (map_sectionEmb_mem_prismSlab (by omega) le_rfl)
      (map_sectionEmb_mem_prismSlab (by omega) le_rfl)
      (map_sectionEmb_mem_prismSlab le_rfl (by omega))
      (map_sectionEmb_mem_prismSlab le_rfl (by omega))
      (fun s hs hs' => exists_map_sectionEmb_eq hs.1 hs.2.1 hs'.2.2) _ _

end StateSum

end LatticeConjectures
