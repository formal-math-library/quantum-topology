import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Edges
import Canon.Lemmas.NormalSurface.Gluing.CoordinateWeight

/-!
# The points of a surface on an edge and its weight

For a surface with the piece coordinates `x` in a glued space, `TetrahedralGluing.edgeCount x o` is
the number of its points on the edge `o` of a tetrahedron.  The official weight
`TetrahedralGluing.surfaceWeight` is the number of its points on all edges.  So the weight is the
sum of the numbers `edgeCount`, one for each edge of the glued space, when no edge is glued to
itself reversed.

## Main results

* `Published2.Links.GluingCells.encard_inter_simplexSet`: the number of points on one edge.
* `Published2.Links.GluingCells.surfaceWeight_eq_sum_edgeCount`: the weight is the sum over
  the edges.
-/

open Set

noncomputable section

namespace Published2.Links.GluingCells

open TetrahedralGluing NormalSurface TuraevViro

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ}

variable (g) in
/-- The class of unordered pairs of corners of an end pair. -/
private def unorient : g.EndPair → g.Cell :=
  Quot.lift (fun x => g.cell (x.1, s(x.2.1, x.2.2))) <| by
    rintro x _ ⟨a, hi, hj, rfl⟩
    exact Quot.sound ⟨a, by simp [hi, hj], rfl⟩

/-- Edges of tetrahedra that are glued together with their orientations give one edge. -/
theorem edge_eq_of_edgeClass_eq {o o' : OrientedEdge τ} (h : g.edgeClass o = g.edgeClass o') :
    g.edge o.1.1 o.1.2.1 o.1.2.2 o.2 = g.edge o'.1.1 o'.1.2.1 o'.1.2.2 o'.2 := by
  rw [← edgeCellEquiv_cell, ← edgeCellEquiv_cell]
  exact congrArg _ (Subtype.ext (congrArg (unorient g) (congrArg Subtype.val h)))

/-- The points of the surface on an edge of a tetrahedron are inside the edge. -/
theorem inter_simplexSet_eq (h : g.HasPieceCoordinates S x) (o : OrientedEdge τ) :
    S ∩ g.simplexSet o.1.1 {o.1.2.1, o.1.2.2} =
      g.classPoint (g.edgeClass o) '' g.classTrace S (g.edgeClass o) := by
  ext z
  constructor
  · rintro ⟨hz, y, hy, rfl⟩
    have hye : y ∈ edgeOf o.1.2.1 o.1.2.2 := fun i hia hib => hy i (by simp [hia, hib])
    have h0 : (y : Fin 4 → ℝ) o.1.2.1 ≠ 0 := fun h0 => h.cornerPoint_notMem o.1.1 o.1.2.2 <| by
      rwa [← (eq_cornerPoint_iff o.1.2.2 y).2 fun i hi => ?_]
      rcases eq_or_ne i o.1.2.1 with rfl | hia
      exacts [h0, hye i hia hi]
    have h1 : (y : Fin 4 → ℝ) o.1.2.1 ≠ 1 := fun h1 => h.cornerPoint_notMem o.1.1 o.1.2.1 <| by
      rwa [← (eq_cornerPoint_iff o.1.2.1 y).2 fun i hi => ?_]
      rcases eq_or_ne i o.1.2.2 with rfl | hib
      · rw [coord_right_of_mem_edgeOf o.2 hye, h1, sub_self]
      · exact hye i hi hib
    have he : Quot.mk g.Glued ⟨o.1.1, y⟩ = g.classPoint (g.edgeClass o) ⟨(y : Fin 4 → ℝ) o.1.2.1,
        lt_of_le_of_ne (coord_nonneg y _) (Ne.symm h0), lt_of_le_of_ne (coord_le_one y _) h1⟩ :=
      congrArg (fun w => Quot.mk g.Glued ⟨o.1.1, w⟩) (eq_edgePoint_of_mem o.2 hye)
    exact ⟨_, show g.classPoint _ _ ∈ S from he ▸ hz, he.symm⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨hs, _, fun i hi => ?_, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact edgePoint_mem _ _ (s : ℝ) s.2.1.le s.2.2.le i hi.1 hi.2

/-- For a surface with the piece coordinates `x`, `edgeCount x` is the number of points on an edge,
unless that edge is glued to itself reversed. -/
theorem encard_inter_simplexSet (h : g.HasPieceCoordinates S x) (o : OrientedEdge τ)
    (ho : g.endPair o.1 ≠ g.endPair o.reverse.1) :
    (S ∩ g.simplexSet o.1.1 {o.1.2.1, o.1.2.2}).encard = edgeCount x o := by
  rw [inter_simplexSet_eq h, InjOn.encard_image, encard_classTrace g h.cornerPoint_notMem,
    encard_tetrahedronPart_inter_edgeOf g h o.1.1 (thirdCorner_ne _ _).1 (thirdCorner_ne _ _).2 o.2]
  · rfl
  · intro s _ s' _ e
    have hs : (g.edgeClass o, s') ∈ g.edgeAddresses (g.classPoint (g.edgeClass o) s) := by
      rw [e, edgeAddresses_classPoint]
      exact Or.inl rfl
    rw [edgeAddresses_classPoint] at hs
    rcases hs with hs | hs
    · exact (Prod.ext_iff.1 hs).2.symm
    · exact absurd (congrArg Subtype.val (Prod.ext_iff.1 hs).1) ho

/-- Edges of tetrahedra that are one edge of the gluing cover the same points of the glued space. -/
theorem simplexSet_eq_of_edge_eq {o o' : OrientedEdge τ}
    (h : g.edge o.1.1 o.1.2.1 o.1.2.2 o.2 = g.edge o'.1.1 o'.1.2.1 o'.1.2.2 o'.2) :
    g.simplexSet o.1.1 {o.1.2.1, o.1.2.2} = g.simplexSet o'.1.1 {o'.1.2.1, o'.1.2.2} := by
  let F : τ × TetrahedronEdge → Set g.space := fun p =>
    (fun y => Quot.mk g.Glued ⟨p.1, y⟩) '' {y | ∀ i ∉ (p.2 : Sym2 (Fin 4)), (y : Fin 4 → ℝ) i = 0}
  have hF : ∀ p p', g.EdgeGlued p p' → F p = F p' := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ ⟨a, ha, rfl, hp⟩
    set σ := g.vertexMap (t, a)
    have hmem : ∀ i, σ i ∈ (p' : Sym2 (Fin 4)) ↔ i ∈ (p : Sym2 (Fin 4)) := fun i => by
      rw [hp, Sym2.mem_map]
      exact ⟨fun ⟨j, hj, e⟩ => σ.injective e ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨fun i => (y : Fin 4 → ℝ) (σ.symm i), fun i => y.2.1 _,
        (Equiv.sum_comp σ.symm _).trans y.2.2⟩, fun i hi => hy _ ?_, (Quot.sound ?_).symm⟩
      · rwa [← hmem, Equiv.apply_symm_apply]
      · exact ⟨a, hy a ha, rfl, fun c => congrArg (y : Fin 4 → ℝ) (σ.symm_apply_apply c)⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨fun i => (y : Fin 4 → ℝ) (σ i), fun i => y.2.1 _,
        (Equiv.sum_comp σ _).trans y.2.2⟩, fun i hi => hy _ ((hmem i).not.2 hi), Quot.sound ?_⟩
      exact ⟨a, hy _ ((hmem a).not.2 ha), rfl, fun c => rfl⟩
  have key : ∀ o : OrientedEdge τ, Quot.lift F hF (g.edge o.1.1 o.1.2.1 o.1.2.2 o.2) =
      g.simplexSet o.1.1 {o.1.2.1, o.1.2.2} := fun o => by
    change F _ = _
    simp only [F, simplexSet, tetrahedronEdge, Sym2.mem_iff, Finset.mem_insert,
      Finset.mem_singleton]
  rw [← key, ← key, h]

/-- The official weight of a surface with the piece coordinates `x` is the sum of the numbers
`edgeCount x` over the edges of the glued space, where any edge of a tetrahedron may stand for its
class, for every gluing of finitely many tetrahedra in which no edge is glued to itself reversed. -/
theorem surfaceWeight_eq_sum_edgeCount [Finite τ] (hg : g.HasNoReversedEdge)
    (h : g.HasPieceCoordinates S x) (r : g.Edge → OrientedEdge τ)
    (hr : ∀ e, g.edge (r e).1.1 (r e).1.2.1 (r e).1.2.2 (r e).2 = e) :
    g.surfaceWeight S = ∑ᶠ e, (edgeCount x (r e) : ℕ∞) := by
  have : Finite g.Edge := inferInstanceAs (Finite (Quot g.EdgeGlued))
  have hrev : ∀ o : OrientedEdge τ, g.endPair o.1 ≠ g.endPair o.reverse.1 := fun o =>
    hg o.1.1 o.1.2.1 o.1.2.2 o.2
  have hunion : S ∩ ⋃ (t : τ) (F : Finset (Fin 4)) (_ : F.card = 2), g.simplexSet t F =
      ⋃ e, S ∩ g.simplexSet (r e).1.1 {(r e).1.2.1, (r e).1.2.2} := by
    rw [← inter_iUnion]
    refine congrArg (S ∩ ·) (Subset.antisymm ?_ ?_)
    · simp only [iUnion_subset_iff]
      intro t F hF
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hF
      rw [simplexSet_eq_of_edge_eq (o := ⟨(t, a, b), hab⟩) (o' := r (g.edge t a b hab)) (hr _).symm]
      exact subset_iUnion (fun e => g.simplexSet (r e).1.1 {(r e).1.2.1, (r e).1.2.2}) _
    · refine iUnion_subset fun e => ?_
      exact subset_iUnion_of_subset (r e).1.1 (subset_iUnion₂_of_subset _ (Finset.card_pair (r e).2)
        Subset.rfl)
  rw [surfaceWeight, hunion, encard_iUnion_of_finite]
  · exact finsum_congr fun e => encard_inter_simplexSet h _ (hrev _)
  · intro e e' hne
    refine disjoint_left.2 fun z hz hz' => hne ?_
    beta_reduce at hz hz'
    rw [inter_simplexSet_eq h] at hz hz'
    obtain ⟨s, -, rfl⟩ := hz
    obtain ⟨s', -, hs'⟩ := hz'
    have hs : (g.edgeClass (r e'), s') ∈ g.edgeAddresses (g.classPoint (g.edgeClass (r e)) s) := by
      rw [← hs', edgeAddresses_classPoint]
      exact Or.inl rfl
    rw [edgeAddresses_classPoint] at hs
    rw [← hr e, ← hr e']
    rcases hs with hs | hs
    · exact (edge_eq_of_edgeClass_eq (Prod.ext_iff.1 hs).1).symm
    · rw [edge_eq_of_edgeClass_eq (o := r e') (o' := (r e).reverse) (Prod.ext_iff.1 hs).1]
      exact congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext Sym2.eq_swap))

end Published2.Links.GluingCells
