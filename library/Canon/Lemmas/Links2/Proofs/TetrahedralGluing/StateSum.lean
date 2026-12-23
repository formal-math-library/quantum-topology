import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Cells
import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Edges
import Canon.Published2.TuraevViro.StateSum

/-!
# State sums over the colourings of a gluing with marked corners

The proofs form the state sum `TetrahedralGluing.MarkedGluing.colouringSum` of a gluing of
tetrahedra some of whose corners are marked. Officially the marked corners are truncated, all of
those at one vertex together, and `Published2.TuraevViro.stateSum` is the state sum. The weights are
the same functions; officially they have the symmetries of the tetrahedron.

## Main results

* `Published2.Links.GluingCells.tetTerm_eq`, `Published2.Links.GluingCells.faceTerm_eq`,
  `Published2.Links.GluingCells.colouringWeight_eq`: the weights of the tetrahedra, of the triangles
  and of the colourings.
* `Published2.Links.GluingCells.colouringSum_eq_stateSum`: the state sums of all gluings of finitely
  many tetrahedra with marked corners.
* `Published2.Links.GluingCells.truncate_eq`: every official gluing of truncated tetrahedra arises
  from a marked one.
-/

noncomputable section

namespace Published2.Links.GluingCells

open TetrahedralGluing Published2.TuraevViro

variable {τ C R : Type}

section

variable {K : TetrahedralGluing τ} (w : Weights C R) (c : K.Edge → C)

private theorem colourAt_eq (t : τ) {i j : Fin 4} (h : i ≠ j) :
    K.colourAt (c ∘ edgeCellEquiv K) t i j = c (K.edge t i j h) := by
  rw [colourAt, dif_neg h]
  exact congrArg c (edgeCellEquiv_cell K t i j h)

/-- **The weights of a tetrahedron agree**, for every colouring of the edges. -/
theorem tetTerm_eq (t : τ) :
    tetTerm w.tetrahedron (K.colourAt (c ∘ edgeCellEquiv K) t) = tetrahedronWeight w c t := by
  simp only [tetTerm, ne_eq, Fin.reduceEq, not_false_eq_true, colourAt_eq]
  rfl

/-- **The weights of a triangle agree**, for every colouring of the edges. -/
theorem faceTerm_eq (t : τ) (a : Fin 4) :
    faceTerm w.triangle (K.colourAt (c ∘ edgeCellEquiv K) t) a = triangleWeight w c t a := by
  have h (i j : Fin 3) (hij : i ≠ j) := colourAt_eq c t (a.succAbove_right_injective.ne hij)
  rw [faceTerm, h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide), w.triangle_swap_right]
  rfl

end

variable [CommRing R] (w : Weights C R)

/-- **The weights of a colouring agree**, for every gluing of tetrahedra. -/
theorem colouringWeight_eq {K : TetrahedralGluing τ} (c : K.Edge → C) :
    K.colouringWeight w.edge w.triangle w.tetrahedron (c ∘ edgeCellEquiv K) =
      TuraevViro.colouringWeight w c := by
  rw [TetrahedralGluing.colouringWeight, TuraevViro.colouringWeight, mul_right_comm]
  simp only [tetTerm_eq, faceTerm_eq]
  exact congrArg (· * _ * _) (finprod_comp_equiv (edgeCellEquiv K) (f := fun e => w.edge (c e)))

/-- A corner and the corner to which it is glued are one vertex. -/
private theorem vertex_glue (K : TetrahedralGluing τ) (f : τ × Fin 4) {k : Fin 4} (hk : k ≠ f.2) :
    K.vertex f.1 k = K.vertex (K.partner f).1 (K.vertexMap f k) :=
  (cell_diag_eq_iff K _ _ _ _).1 (Quot.sound ⟨f.2, by simpa using hk.symm, rfl⟩)

/-- A gluing with marked corners, as a gluing of truncated tetrahedra: the corners at all vertices
with a marked corner are cut off. -/
def truncate (X : MarkedGluing) [Finite X.index] : TruncatedTetrahedralGluing where
  ι := X.index
  finite := inferInstance
  toTetrahedralGluing := X.gluing
  truncated t a := ∃ c, X.mark c ∧ X.gluing.vertex c.1 c.2 = X.gluing.vertex t a
  truncated_glue f k hk := by rw [vertex_glue X.gluing f hk]

/-- Every gluing of truncated tetrahedra is the one in which the truncated corners are marked. -/
theorem truncate_eq (G : TruncatedTetrahedralGluing) :
    haveI := G.finite
    truncate ⟨G.toTetrahedralGluing, fun c => G.truncated c.1 c.2⟩ = G := by
  let P : G.toTetrahedralGluing.Cell → Prop :=
    Quot.lift (fun x => ∀ i ∈ x.2, G.truncated x.1 i) <| by
      rintro x _ ⟨a, ha, rfl⟩
      simp only [Sym2.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact propext (forall₂_congr fun i hi =>
        G.truncated_glue (x.1, a) i fun (h : i = a) => ha (h ▸ hi))
  have hP (t : G.ι) (a : Fin 4) :
      P (G.toTetrahedralGluing.cell (t, s(a, a))) ↔ G.truncated t a := by
    simp [P, cell]
  have h : (fun t a => ∃ c : G.ι × Fin 4, G.truncated c.1 c.2 ∧
      G.toTetrahedralGluing.vertex c.1 c.2 = G.toTetrahedralGluing.vertex t a) = G.truncated := by
    funext t a
    refine propext ⟨?_, fun h => ⟨(t, a), h, rfl⟩⟩
    rintro ⟨c, hc, h⟩
    rwa [← hP, ← (cell_diag_eq_iff _ _ _ _ _).2 h, hP]
  obtain ⟨ι, _, K, m, hm⟩ := G
  simp only [truncate, TruncatedTetrahedralGluing.mk.injEq, heq_eq_eq, true_and]
  exact h

/-- The vertices without a marked corner are as many as the points of the glued space that they
are. -/
private theorem card_unmarkedVertex (K : TetrahedralGluing τ) (m : τ × Fin 4 → Prop) :
    Nat.card (K.UnmarkedVertex m) = Nat.card {v : K.space //
      (∃ t a, K.vertex t a = v) ∧ ¬ ∃ c, m c ∧ K.vertex c.1 c.2 = v} := by
  have h : (Subtype.val ∘ cellEquiv K) ''
        {v | K.IsVertexCell v ∧ ∀ c, m c → K.cell (c.1, s(c.2, c.2)) ≠ v} =
      singleton '' {v | (∃ t a, K.vertex t a = v) ∧ ¬ ∃ c, m c ∧ K.vertex c.1 c.2 = v} := by
    have hs (t : τ) (a : Fin 4) :
        (cellEquiv K (K.cell (t, s(a, a))) : Set K.space) = {K.vertex t a} := by
      rw [cellEquiv_cell, Finset.pair_eq_singleton, simplex_singleton]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, ⟨i, j⟩⟩, ⟨hv, hm⟩, rfl⟩
      obtain rfl : i = j := hv
      exact ⟨K.vertex t i, ⟨⟨t, i, rfl⟩, fun ⟨c, hc, h⟩ =>
        hm c hc ((cell_diag_eq_iff K _ _ _ _).2 h)⟩, (hs t i).symm⟩
    · rintro _ ⟨_, ⟨⟨t, a, rfl⟩, hn⟩, rfl⟩
      exact ⟨K.cell (t, s(a, a)), ⟨rfl, fun c hc h =>
        hn ⟨c, hc, (cell_diag_eq_iff K _ _ _ _).1 h⟩⟩, hs t a⟩
  have h' := congrArg Set.ncard h
  rwa [Set.ncard_image_of_injective _ Set.singleton_injective,
    Set.ncard_image_of_injective _ (Subtype.val_injective.comp (cellEquiv K).injective)] at h'

/-- **State sums agree**: for weights with the symmetries of the tetrahedron the state sum of a
gluing of finitely many tetrahedra with marked corners is the official state sum of the gluing in
which the vertices with marked corners are truncated. -/
theorem colouringSum_eq_stateSum (X : MarkedGluing) [Finite X.index] :
    MarkedGluing.colouringSum w.edge w.triangle w.tetrahedron w.vertex X =
      stateSum w (truncate X) := by
  have h (v : X.gluing.space) : Triangulation.IsIdealVertex (truncate X) v ↔
      ∃ c, X.mark c ∧ X.gluing.vertex c.1 c.2 = v :=
    ⟨fun ⟨_, _, ⟨c, hc, h⟩, hv⟩ => ⟨c, hc, h.trans hv⟩,
      fun ⟨c, hc, hv⟩ => ⟨c.1, c.2, ⟨c, hc, rfl⟩, hv⟩⟩
  rw [MarkedGluing.colouringSum, stateSum, card_unmarkedVertex]
  refine congrArg₂ (fun (n : ℕ) (r : R) => w.vertex ^ n * r) (Nat.card_congr
    (Equiv.subtypeEquivRight fun v => and_congr_right fun _ => not_congr (h v).symm)) ?_
  simp only [← colouringWeight_eq]
  exact (finsum_comp_equiv ((edgeCellEquiv X.gluing).arrowCongr (Equiv.refl C)).symm).symm

end Published2.Links.GluingCells
