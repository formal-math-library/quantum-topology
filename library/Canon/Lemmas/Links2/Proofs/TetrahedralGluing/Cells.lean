import Canon.Lemmas.Links2.EdgeDegree
import Canon.Lemmas.Topology.TetrahedralGluing.Cells

/-!
# The vertices and edges of a gluing of tetrahedra as sets of points

The proofs form the vertices and edges of a gluing of tetrahedra as classes
`TetrahedralGluing.Cell` of pairs of corners of one tetrahedron, equal ones allowed. Officially the
simplices of the glued space are sets of points, `Published2.EdgeDegree.simplex`.

## Main results

* `Published2.Links.GluingCells.cellEquiv`: the classes are the official simplices with at most two
  vertices, and the class of two corners is the simplex that they span
  (`Published2.Links.GluingCells.cellEquiv_cell`).
* `Published2.Links.GluingCells.cell_diag_eq_iff`: the classes of equal corners are the vertices.
-/

noncomputable section

namespace Published2.Links.GluingCells

open EdgeDegree TetrahedralGluing

variable {τ : Type} (K : TetrahedralGluing τ)

private theorem toFinset_map (z : Sym2 (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    (z.map σ).toFinset = z.toFinset.map σ.toEmbedding := by
  ext b
  rw [Sym2.mem_toFinset, Sym2.mem_map, Finset.mem_map_equiv, Sym2.mem_toFinset]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ (σ.symm_apply_apply a).symm ▸ ha, fun h => ⟨_, h, by simp⟩⟩

/-- The set of points that a class of pairs of corners is: the simplex spanned by the corners. -/
private def cellSimplex : K.Cell → Set K.space :=
  Quot.lift (fun x => simplex K x.1 x.2.toFinset) <| by
    rintro x _ ⟨a, ha, rfl⟩
    exact simplex_eq_of_eqvGen (.rel (x.1, x.2.toFinset) (_, _)
      ⟨a, by simpa using ha, rfl, toFinset_map _ _⟩)

private theorem cellSimplex_injective : Function.Injective (cellSimplex K) := by
  rintro ⟨x⟩ ⟨y⟩ h
  let P (u : τ × Finset (Fin 4)) : Prop :=
    ∃ w : Sym2 (Fin 4), w.toFinset = u.2 ∧ K.cell (u.1, w) = K.cell x
  have step {u v : τ × Finset (Fin 4)} (h : FaceGlued K u v) : P u → P v := by
    obtain ⟨a, ha, h1, h2⟩ := h
    rintro ⟨w, hw, hc⟩
    refine ⟨w.map (K.vertexMap (u.1, a)), by rw [toFinset_map, hw, h2], hc ▸ ?_⟩
    exact (Quot.sound ⟨a, by simpa [← hw] using ha, Prod.ext h1 rfl⟩).symm
  have hP {u v : τ × Finset (Fin 4)} (h : Relation.EqvGen (FaceGlued K) u v) : P u ↔ P v := by
    induction h with
    | rel u v h => exact ⟨step h, step h.symm⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hne (z : Sym2 (Fin 4)) : z.toFinset.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 z.toFinset_ne_empty
  obtain ⟨w, hw, hc⟩ := (hP ((simplex_eq_simplex_iff (x := (x.1, x.2.toFinset))
    (y := (y.1, y.2.toFinset)) (hne _) (hne _)).1 h)).1 ⟨x.2, rfl, rfl⟩
  obtain rfl : w = y.2 := Sym2.ext fun i => by
    rw [← Sym2.mem_toFinset, hw, Sym2.mem_toFinset]
  exact hc.symm

/-- **Vertices and edges of a gluing agree**: the classes of pairs of corners of one tetrahedron,
equal ones allowed, are the official simplices of the glued space with at most two vertices, for
every gluing. -/
def cellEquiv :
    K.Cell ≃ {c : Set K.space // ∃ t s, s.Nonempty ∧ s.card ≤ 2 ∧ simplex K t s = c} :=
  Equiv.ofBijective (fun c => ⟨cellSimplex K c, by
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    refine ⟨x.1, x.2.toFinset, Finset.nonempty_iff_ne_empty.2 x.2.toFinset_ne_empty, ?_, rfl⟩
    rw [Sym2.card_toFinset]
    split_ifs <;> decide⟩) <| by
    refine ⟨fun c d h => cellSimplex_injective K (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, t, s, hs, hs2, rfl⟩
    obtain ⟨i, j, rfl⟩ : ∃ i j, s = {i, j} := by
      rcases Nat.le_succ_iff.1 hs2 with h | h
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (le_antisymm h hs.card_pos)
        exact ⟨i, i, by simp⟩
      · obtain ⟨i, j, -, rfl⟩ := Finset.card_eq_two.1 h
        exact ⟨i, j, rfl⟩
    exact ⟨K.cell (t, s(i, j)), Subtype.ext (congrArg (simplex K t) Sym2.toFinset_mk_eq)⟩

/-- The class of two corners of a tetrahedron is the simplex that they span. -/
theorem cellEquiv_cell (t : τ) (i j : Fin 4) :
    (cellEquiv K (K.cell (t, s(i, j))) : Set K.space) = simplex K t {i, j} :=
  congrArg (simplex K t) Sym2.toFinset_mk_eq

/-- The simplex spanned by one corner is the vertex at this corner. -/
theorem simplex_singleton (t : τ) (a : Fin 4) : simplex K t {a} = {K.vertex t a} := by
  have h : {x : stdSimplex ℝ (Fin 4) | ∀ b ∉ ({a} : Finset (Fin 4)), x b = 0} =
      {⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩} := by
    refine Set.Subset.antisymm (fun x h => Subtype.ext (funext fun b => ?_)) ?_
    · have h' (c : Fin 4) (hc : c ≠ a) : x.1 c = 0 := h c (by simpa using hc)
      change x.1 b = (Pi.single a 1 : Fin 4 → ℝ) b
      by_cases hb : b = a
      · rw [hb, Pi.single_eq_same, ← x.2.2, Fintype.sum_eq_single a h']
      · rw [h' b hb, Pi.single_eq_of_ne hb]
    · rintro _ rfl b hb
      exact Pi.single_eq_of_ne (by simpa using hb) 1
  rw [simplex, h, Set.image_singleton]
  rfl

/-- The classes of equal corners are the vertices: two of them agree exactly if the corners become
one point of the glued space. -/
theorem cell_diag_eq_iff (t t' : τ) (a b : Fin 4) :
    K.cell (t, s(a, a)) = K.cell (t', s(b, b)) ↔ K.vertex t a = K.vertex t' b := by
  rw [← (cellEquiv K).injective.eq_iff, Subtype.ext_iff, cellEquiv_cell, cellEquiv_cell,
    Finset.pair_eq_singleton, Finset.pair_eq_singleton, simplex_singleton, simplex_singleton,
    Set.singleton_eq_singleton_iff]

end Published2.Links.GluingCells
