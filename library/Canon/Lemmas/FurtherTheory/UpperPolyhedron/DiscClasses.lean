/-
Product discs up to isotopy and parabolic compression, from their ideal vertices.
-/
import Canon.Diagram.UpperPolyhedron
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.DrawnDiscs
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.SimpleCurve

/-!
# Product discs up to isotopy and compression

A product disc of a polyhedron drawn on the ball is known up to isotopy from its two ideal vertices.
A parabolic compression replaces this pair by two pairs with a common ideal vertex.  So a disc
compresses into a family of discs when edges of the family lead from one of its ideal vertices to
the other.

## Main definitions

* `FurtherTheory.IdealPolyhedron.ProductDisc.curve`: the boundary curve of a product disc.
* `FurtherTheory.IdealPolyhedron.edgeGraph`: the edges of a family of product discs.

## Main results

* `FurtherTheory.IdealPolyhedron.compressesInto_iff`: discs that compress into a family.
* `FurtherTheory.IdealPolyhedron.isSimple_iff`, `FurtherTheory.IdealPolyhedron.isComplex_iff`: the
  simple and the complex discs.
-/

open Set FurtherTheory.TameDisc FurtherTheory.MapSurface

namespace FurtherTheory.IdealPolyhedron

section Map

variable {Dart IdealVertex IdealEdge WhiteFace ShadedFace : Type*} [Finite Dart]
  {P : CombinatorialMapB Dart IdealVertex IdealEdge (WhiteFace ⊕ ShadedFace)} {e : Drawing P}

/-- The boundary curve of a product disc. -/
def ProductDisc.curve (D : ProductDisc e) : Set (Surface P) := e ⁻¹' rim D.1

/-- Product discs are bounded by product curves. -/
theorem ProductDisc.isProductCurve (D : ProductDisc e) : IsProductCurve D.curve :=
  (isProductCurve_iff D.2.1).2 ⟨D.2.2.1, D.2.2.2.1, fun x hx => D.2.2.2.2 _ ⟨x, hx, rfl⟩⟩

/-- Tame discs that are bounded by product curves are product discs. -/
theorem exists_productDisc {D : Set Ball} (hD : IsTame D) (h : IsProductCurve (e ⁻¹' rim D)) :
    ∃ D' : ProductDisc e, D'.1 = D :=
  have h := (isProductCurve_iff hD).1 h
  ⟨⟨D, hD, h.1, h.2.1, fun _ ⟨x, hx, hU⟩ => hU ▸ h.2.2 x hx⟩, rfl⟩

/-- The cone over a product curve is a product disc. -/
theorem exists_eq_cone (e : Drawing P) {c : Set (Surface P)} (hc : IsProductCurve c) :
    ∃ D : ProductDisc e, D.1 = cone (e '' c) ∧ D.curve = c := by
  have h := preimage_cone_image e c
  obtain ⟨D, hD⟩ := exists_productDisc (isTame_cone_image e hc) (h.symm ▸ hc)
  exact ⟨D, hD, by rw [ProductDisc.curve, hD, h]⟩

/-- Every product disc joins a pair of ideal vertices. -/
theorem exists_forall_joins (e : Drawing P) :
    ∃ g : ProductDisc e → Sym2 IdealVertex, ∀ D, Joins D.curve (g D) := by
  choose u v _ h using fun D : ProductDisc e => D.isProductCurve.exists_ne_joins
  exact ⟨_, h⟩

/-- A parabolic compression replaces the ideal vertices `u` and `v` of a disc by `u` and `w` and by
`w` and `v`. -/
theorem exists_joins_of_compresses {D D₁ D₂ : ProductDisc e} (h : Compresses D D₁ D₂) :
    ∃ u v w, Joins D.curve s(u, v) ∧ Joins D₁.curve s(u, w) ∧ Joins D₂.curve s(w, v) := by
  obtain ⟨K, -, -, -, hK, hun, hin⟩ := h
  exact exists_joins_of_union D.isProductCurve D₁.isProductCurve D₂.isProductCurve
    ((ncard_inter_corners e _).symm.trans hK) (congrArg (e ⁻¹' rim ·) hun)
    (congrArg (e ⁻¹' rim ·) hin)

/-- The graph with an edge between the two ideal vertices of every disc of a family. -/
def edgeGraph (E : Set (ProductDisc e)) : SimpleGraph IdealVertex :=
  .fromEdgeSet {s | ∃ D ∈ E, Joins D.curve s}

theorem edgeGraph_adj {E : Set (ProductDisc e)} {u v : IdealVertex} :
    (edgeGraph E).Adj u v ↔ (∃ D ∈ E, Joins D.curve s(u, v)) ∧ u ≠ v :=
  SimpleGraph.fromEdgeSet_adj _

end Map

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}

variable (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
include hne

/-- Discs join the edges of the graph of discs. -/
theorem exists_joins_of_adj (e : Drawing (medialMap Q)) {u v : IdealVertex}
    (h : (discGraph Q).Adj u v) : ∃ D : ProductDisc e, Joins D.curve s(u, v) := by
  obtain ⟨c, hc, h'⟩ := exists_isProductCurve hne e ((discGraph Q).mem_edgeSet.2 h)
  obtain ⟨D, -, rfl⟩ := exists_eq_cone e hc
  exact ⟨D, h'⟩

/-- Between the same two shaded faces, a disc compresses at every other ideal vertex. -/
theorem exists_compresses (e : Drawing (medialMap Q)) {u v w : IdealVertex}
    (huv : (discGraph Q).Adj u v) (huw : (discGraph Q).Adj u w) (hwv : (discGraph Q).Adj w v) :
    ∃ D D₁ D₂ : ProductDisc e, Compresses D D₁ D₂ ∧ Joins D.curve s(u, v) ∧
      Joins D₁.curve s(u, w) ∧ Joins D₂.curve s(w, v) := by
  obtain ⟨c, c₁, c₂, K, ⟨h, h'⟩, ⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩, hK⟩ :=
    exists_halfDisc_of_adj hne e huv huw hwv
  obtain ⟨D, hD, rfl⟩ := exists_eq_cone e h
  obtain ⟨D₁, hD₁, rfl⟩ := exists_eq_cone e h₁
  obtain ⟨D₂, hD₂, rfl⟩ := exists_eq_cone e h₂
  rw [← hD, ← hD₁, ← hD₂] at hK
  exact ⟨D, D₁, D₂, ⟨K, hK⟩, h', h₁', h₂'⟩

variable {e : Drawing (medialMap Q)} {D : ProductDisc e} {u v : IdealVertex}

/-- Discs join edges of the graph of discs. -/
theorem adj_of_joins (h : Joins D.curve s(u, v)) : (discGraph Q).Adj u v := by
  obtain ⟨s, hs, h'⟩ := D.isProductCurve.exists_joins hne
  rwa [h'.unique h] at hs

/-- **A disc compresses into a family** when discs of the family lead from one of its ideal vertices
to the other. -/
theorem compressesInto_iff {E : Set (ProductDisc e)} (h : Joins D.curve s(u, v)) :
    CompressesInto E D ↔ (edgeGraph E).Reachable u v := by
  constructor
  · intro hD
    refine hD {D | ∀ u v, Joins D.curve s(u, v) → (edgeGraph E).Reachable u v}
      (fun D hD u v h => ?_) (fun D₁ D₂ hi hD₂ u v h => ?_)
      (fun D' D₁ D₂ hc h₁ h₂ u v h => ?_) u v h
    · exact SimpleGraph.Adj.reachable (edgeGraph_adj.2 ⟨⟨D, hD, h⟩, (adj_of_joins hne h).ne⟩)
    · obtain ⟨a, b, -, hab⟩ := D₂.isProductCurve.exists_ne_joins
      exact hD₂ u v ((joins_of_isIsotopicInto D₁.isProductCurve D₂.isProductCurve hi hab).unique h ▸
        hab)
    · obtain ⟨a, b, w, h', ha, hb⟩ := exists_joins_of_compresses hc
      have := (h₁ _ _ ha).trans (h₂ _ _ hb)
      rcases Sym2.eq_iff.1 (h.unique h') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, this.symm]
  · intro hr T hE hi hc
    have hiso : ∀ {D D' : ProductDisc e} {s : Sym2 IdealVertex}, Joins D.curve s →
        Joins D'.curve s → D' ∈ T → D ∈ T := fun {D D'} _ h h' => hi D D'
      (isIsotopicInto_of_joins hne D.2.1 D'.2.1 D.isProductCurve D'.isProductCurve h h')
    -- follow the discs of the family
    suffices key : ∀ y, (edgeGraph E).Reachable u y → y ≠ u →
        (discGraph Q).Adj u y ∧ ∀ D : ProductDisc e, Joins D.curve s(u, y) → D ∈ T from
      (key v hr (adj_of_joins hne h).ne').2 D h
    intro y hy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact fun h => (h rfl).elim
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨⟨D', hD', hj⟩, -⟩ := edgeGraph_adj.1 hyz
      by_cases hyu : y = u
      · subst hyu
        exact ⟨adj_of_joins hne hj, fun D hD => hiso hD hj (hE hD')⟩
      · obtain ⟨huy, hT⟩ := ih hyu
        have huz := discGraph_adj_trans huy (adj_of_joins hne hj) hz.symm
        obtain ⟨D₀, D₁, D₂, hD, h₀, h₁, h₂⟩ :=
          exists_compresses hne e huz huy (adj_of_joins hne hj)
        exact ⟨huz, fun D h => hiso h h₀ (hc D₀ D₁ D₂ hD (hT D₁ h₁) (hiso h₂ hj (hE hD')))⟩

/-- **The simple discs** join the corners of the white bigons. -/
theorem isSimple_iff (h : Joins D.curve s(u, v)) : IsSimple D ↔ (simpleDiscGraph Q).Adj u v := by
  rw [← SimpleGraph.mem_edgeSet, ← D.isProductCurve.exists_bigon_iff hne e h]
  simp only [IsSimple, exists_and_left]
  refine exists_congr fun W => and_congr_right fun _ => ?_
  rw [ProductDisc.curve, ← exists_side_iff D.2.1
    (p := fun s => ∀ W', (s ∩ openFace (medialMap Q) (.inl W')).Nonempty ↔ W' = W)]
  exact ⟨fun ⟨_, ⟨x, hx, hU⟩, h⟩ => ⟨x, hx, hU ▸ h⟩, fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩⟩

/-- The edges of the simple discs. -/
theorem edgeGraph_isSimple : edgeGraph {D : ProductDisc e | IsSimple D} = simpleDiscGraph Q := by
  ext u v
  rw [edgeGraph_adj]
  constructor
  · rintro ⟨⟨D, hD, h⟩, -⟩
    exact (isSimple_iff hne h).1 hD
  · intro h
    obtain ⟨D, hD⟩ := exists_joins_of_adj hne e h.1
    exact ⟨⟨D, (isSimple_iff hne hD).2 h, hD⟩, h.1.ne⟩

/-- **The complex discs** join ideal vertices between which no chain of simple discs leads. -/
theorem isComplex_iff (h : Joins D.curve s(u, v)) : IsComplex D ↔ (complexDiscGraph Q).Adj u v := by
  have hc := compressesInto_iff hne (E := {D | IsSimple D}) h
  rw [edgeGraph_isSimple hne] at hc
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨adj_of_joins hne h, fun hr => h₂ ⟨h₁, hc.2 hr⟩⟩
  · rintro ⟨-, h'⟩
    exact ⟨fun hs => h' ((isSimple_iff hne h).1 hs).reachable, fun hs => h' (hc.1 hs.2)⟩

end FurtherTheory.IdealPolyhedron
