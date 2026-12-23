import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Published2.Triangulation.TruncatedGluing
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# The cells of glued tetrahedra

A triangulation by glued tetrahedra lists the two sides of each face. It is also a gluing of
truncated tetrahedra, in which every side has its partner. The two have the same edges, faces and
vertices.

## Main results

* `Published2.Links.PairedGluing.edgeEquiv`, `Published2.Links.PairedGluing.faceEquiv`: the edges
  and the faces.
* `Published2.Links.PairedGluing.card_vertex`: the number of vertices that are not ideal.
-/

noncomputable section

namespace Published2.Links.PairedGluing

open TuraevViro SpineCalculus

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- Glued tetrahedra as a gluing of truncated tetrahedra. -/
def truncatedGluing : TruncatedTetrahedralGluing where
  ι := T.Tet
  finite := inferInstance
  toTetrahedralGluing := pairedGluing T
  truncated := T.ideal
  truncated_glue f k hk := ideal_sideGluing T f k hk

/-! ### Edges -/

/-- The two ends of an edge of a tetrahedron, as a set. -/
def ends : TetrahedronEdge ≃ TetEdge :=
  Equiv.ofBijective (fun e => ⟨e.1.toFinset, Sym2.card_toFinset_of_not_isDiag _ e.2⟩) (by decide)

theorem mem_ends {e : TetrahedronEdge} {a : Fin 4} : a ∈ (ends e).1 ↔ a ∈ (e : Sym2 (Fin 4)) :=
  Sym2.mem_toFinset

/-- A gluing takes the ends of an edge to the ends of its partner. -/
theorem coe_eq_map_iff {e e' : TetrahedronEdge} {σ : Equiv.Perm (Fin 4)} :
    (e' : Sym2 (Fin 4)) = (e : Sym2 (Fin 4)).map σ ↔ (ends e').1 = (ends e).1.image σ := by
  simp only [Finset.ext_iff, mem_ends, Finset.mem_image, ← Sym2.mem_map]
  exact ⟨fun h a => by rw [h], fun h => Sym2.ext h⟩

/-- The edges are the same. -/
def edgeEquiv : (pairedGluing T).Edge ≃ T.Edge where
  toFun := Quot.lift (fun x => T.edge x.1 (ends x.2)) <| by
    rintro ⟨t, e⟩ ⟨t', e'⟩ ⟨a, ha, h1, h2⟩
    obtain ⟨f, h | h⟩ := exists_eq_side T (t, a)
    · refine Quot.sound ⟨f, congrArg Prod.fst h, ?_, ?_, ?_⟩
      · rw [← h]
        exact fun h' => ha (mem_ends.1 h')
      · rw [← otherSide_first, ← h]
        exact h1.symm
      · rw [← sideGluing_first, ← h]
        exact coe_eq_map_iff.1 h2
    · have h3 : (ends e').1 = (ends e).1.image (T.perm f).symm := by
        rw [← sideGluing_second, ← h]
        exact coe_eq_map_iff.1 h2
      refine (Quot.sound ⟨f, ?_, ?_, congrArg Prod.fst h, ?_⟩).symm
      · rw [← otherSide_second, ← h]
        exact h1.symm
      · rw [h3, ← (T.perm f).symm_apply_apply (T.side (f, false)).2, T.perm_apex, ← h,
          (T.perm f).symm.injective.mem_finset_image]
        exact fun h' => ha (mem_ends.1 h')
      · rw [h3, Finset.image_image]
        simp
  invFun := Quot.lift (fun x => Quot.mk _ (x.1, ends.symm x.2)) <| by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, h1, h2, h3, h4⟩
    have h : (t, (T.side (f, false)).2) = T.side (f, false) := Prod.ext h1 rfl
    refine Quot.sound ⟨(T.side (f, false)).2, fun h' => h2 ?_, ?_, coe_eq_map_iff.2 ?_⟩
    · rw [← mem_ends, Equiv.apply_symm_apply] at h'
      exact h'
    · rw [h]
      exact (congrArg Prod.fst (otherSide_first T f)).trans h3.symm
    · rw [h, ends.apply_symm_apply, ends.apply_symm_apply,
        show (pairedGluing T).vertexMap (T.side (f, false)) = T.perm f from sideGluing_first T f]
      exact h4
  left_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (Prod.ext rfl (ends.symm_apply_apply _))
  right_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (Prod.ext rfl (ends.apply_symm_apply _))

/-! ### Faces -/

/-- The faces are the same. -/
def faceEquiv : T.Face ≃ (pairedGluing T).Face where
  toFun f := Quot.mk _ (T.side (f, false))
  invFun := Quot.lift (fun s => (T.side.symm s).1) <| by
    rintro s _ rfl
    change _ = (T.side.symm (otherSide T s)).1
    rw [otherSide, Equiv.symm_apply_apply]
  left_inv f := by simp
  right_inv := by
    rintro ⟨s⟩
    obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s
    · simp only [Equiv.symm_apply_apply]
      rfl
    · simp only [Equiv.symm_apply_apply]
      exact Quot.sound (otherSide_first T f)

/-! ### Vertices -/

/-- The vertices of a triangulation that a point of a tetrahedron is: none or one. -/
def verticesAt (p : Σ _ : T.Tet, stdSimplex ℝ (Fin 4)) : Set T.Vertex :=
  {v | ∃ (a : Fin 4) (h : ¬ T.ideal p.1 a), (p.2 : Fin 4 → ℝ) = Pi.single a 1 ∧
    Quot.mk _ ⟨(p.1, a), h⟩ = v}

theorem verticesAt_subset {p q : Σ _ : T.Tet, stdSimplex ℝ (Fin 4)}
    (h : (pairedGluing T).Glued p q) : verticesAt T p ⊆ verticesAt T q := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨b, hb, h1, h2⟩ := h
  rintro _ ⟨a, ha, hx, rfl⟩
  have hab : a ≠ b := fun hab => by
    rw [hx, hab, Pi.single_eq_same] at hb
    exact one_ne_zero hb
  have hi : ¬ T.ideal t' (sideGluing T (t, b) a) := fun hi =>
    ha ((ideal_sideGluing T (t, b) a hab).2 (by rwa [show (otherSide T (t, b)).1 = t' from h1]))
  refine ⟨sideGluing T (t, b) a, hi, funext fun c => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := (sideGluing T (t, b)).surjective c
    refine (h2 c).trans ?_
    rw [hx]
    by_cases hc : c = a
    · rw [hc, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne ((sideGluing T (t, b)).injective.ne hc)]
  · obtain ⟨f, h | h⟩ := exists_eq_side T (t, b)
    · have h3 : (T.side (f, false)).2 = b := (congrArg Prod.snd h).symm
      refine (Quot.sound ⟨f, (congrArg Prod.fst h : _), h3 ▸ hab, Prod.ext ?_ ?_⟩).symm
      · rw [← otherSide_first, ← h]
        exact h1.symm
      · rw [← sideGluing_first, ← h]
    · have h3 : (T.side (f, true)).2 = b := (congrArg Prod.snd h).symm
      refine Quot.sound ⟨f, ?_, ?_, Prod.ext (congrArg Prod.fst h : _) ?_⟩
      · rw [← otherSide_second, ← h]
        exact h1.symm
      · change sideGluing T (t, b) a ≠ _
        rw [h, sideGluing_second, ne_eq, Equiv.symm_apply_eq, T.perm_apex, h3]
        exact hab
      · change a = T.perm f (sideGluing T (t, b) a)
        rw [h, sideGluing_second, Equiv.apply_symm_apply]

/-- Corners that are glued in one step are one vertex. -/
theorem vertex_eq_of_vertexStep {x y : T.Tet × Fin 4} (h : T.VertexStep x y) :
    (pairedGluing T).vertex x.1 x.2 = (pairedGluing T).vertex y.1 y.2 := by
  obtain ⟨t, a⟩ := x
  obtain ⟨f, h1, h2, rfl⟩ := h
  have h : (t, (T.side (f, false)).2) = T.side (f, false) := Prod.ext h1 rfl
  refine Quot.sound ⟨(T.side (f, false)).2, Pi.single_eq_of_ne h2.symm _, ?_, fun c => ?_⟩
  · rw [h]
    exact congrArg Prod.fst (otherSide_first T f)
  · rw [h, show (pairedGluing T).vertexMap (T.side (f, false)) = T.perm f from sideGluing_first T f]
    change (Pi.single (T.perm f a) 1 : Fin 4 → ℝ) (T.perm f c) = (Pi.single a 1 : Fin 4 → ℝ) c
    by_cases hc : c = a
    · rw [hc, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne ((T.perm f).injective.ne hc)]

/-- The number of vertices that are not ideal is the same. -/
theorem card_vertex : Nat.card {v : (pairedGluing T).space //
    (∃ t a, (pairedGluing T).vertex t a = v) ∧
      ¬ Triangulation.IsIdealVertex (truncatedGluing T) v} = Nat.card T.Vertex := by
  let k : (pairedGluing T).space → Set T.Vertex := Quot.lift (verticesAt T) fun p q h =>
    (verticesAt_subset T h).antisymm (verticesAt_subset T h.symm)
  have hk : ∀ (t : T.Tet) (a : Fin 4) (v : T.Vertex), v ∈ k ((pairedGluing T).vertex t a) ↔
      ∃ h : ¬ T.ideal t a, Quot.mk _ ⟨(t, a), h⟩ = v := fun t a v => by
    constructor
    · rintro ⟨b, hb, hab, rfl⟩
      obtain rfl : a = b := by
        by_contra hne
        have := congrFun (show (Pi.single a 1 : Fin 4 → ℝ) = Pi.single b 1 from hab) a
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
        exact one_ne_zero this
      exact ⟨hb, rfl⟩
    · exact fun ⟨h, h'⟩ => ⟨a, h, rfl, h'⟩
  have hi : ∀ x : {x : T.Tet × Fin 4 // ¬ T.ideal x.1 x.2}, ¬ Triangulation.IsIdealVertex
      (truncatedGluing T) ((pairedGluing T).vertex x.1.1 x.1.2) := fun x ⟨t, a, h1, h2⟩ =>
    ((hk t a _).1 (h2 ▸ (hk _ _ _).2 ⟨x.2, rfl⟩)).1 h1
  let F : T.Vertex → {v : (pairedGluing T).space // (∃ t a, (pairedGluing T).vertex t a = v) ∧
      ¬ Triangulation.IsIdealVertex (truncatedGluing T) v} :=
    Quot.lift (fun x => ⟨(pairedGluing T).vertex x.1.1 x.1.2, ⟨_, _, rfl⟩, hi x⟩)
      fun x y h => Subtype.ext (vertex_eq_of_vertexStep T h)
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)).symm
  · rintro ⟨x⟩ ⟨y⟩ h
    have h' : (pairedGluing T).vertex x.1.1 x.1.2 = (pairedGluing T).vertex y.1.1 y.1.2 :=
      congrArg Subtype.val h
    exact ((hk _ _ _).1 (h' ▸ (hk x.1.1 x.1.2 _).2 ⟨x.2, rfl⟩)).2.symm
  · rintro ⟨_, ⟨t, a, rfl⟩, h⟩
    exact ⟨Quot.mk _ ⟨(t, a), fun h' => h ⟨t, a, h', rfl⟩⟩, rfl⟩

end Published2.Links.PairedGluing
