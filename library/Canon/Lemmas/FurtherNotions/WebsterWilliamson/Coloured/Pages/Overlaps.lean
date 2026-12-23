import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelCells
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.NestedCorners
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.AffineBundles
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.VanishingClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.CoordinateImage

/-!
# Overlaps of the open cells of two webs

Let two webs differ in the strand of one index. Both arise from open substacks of a web in which all
strands have the colour one, by block elimination. On an open substack of the first one, the index
can also be eliminated. This substack lies in the second one, and it has two maps to the second web.
They have the same inverse image.

## Main definitions

* `WebsterWilliamson.Web.Move.overlap`: the open substack.
* `WebsterWilliamson.Web.Move.fromOverlap`: the map to the open substack of the move.
* `WebsterWilliamson.Web.Move.toNextCell`: the inclusion in the open substack of the second web.

## Main results

* `WebsterWilliamson.Web.Move.pullSum_toNextCell_eq`: the two maps to the second web.
-/

open CategoryTheory Matrix FurtherNotions.WebsterWilliamson

noncomputable section

universe w

namespace WebsterWilliamson.Web.Move

open QuotientStack

variable {N : ℕ} {V W W' : Web N} (m : W.Move W') {D D' : V.Vertex → Set (Fin N)}
  {h : V.flags.IsCut D} {h' : V.flags.IsCut D'} (g : h.web.Hom W) (g' : h'.web.Hom W')

/-- The strands merge, except for the index that is moved. -/
@[simps]
def toMoveWeb : h.web.Hom m.web where
  vertex := g.vertex
  edge := g.edge
  left_vertex := g.left_vertex
  right_vertex := g.right_vertex
  vertex_eq := g.vertex_eq
  edge_eq x _ _ := congrArg (m.web.edge x)

/-- The index that is moved, as a pivot after the elimination. -/
abbrev cutPivot : h.web.Pivot :=
  m.pivot.pullback (m.toMoveWeb g)

variable [Fintype V.Vertex] (k : Type) [Field k]

/-- The open substack where the index that is moved can be eliminated, too. -/
def overlap : OpenPart (h.cell k) :=
  openPreimage (h.elimination k) ((m.cutPivot g).entry k).openPart

/-- The map to the open substack where the entry of the index that is moved is invertible. -/
def fromOverlap : Map (Weil.openSubstack (m.overlap g k)) (m.pivot.cell k) :=
  (Pivot.pullbackCell (m.toMoveWeb g) m.pivot k).comp (openMap (h.elimination k) _)

theorem toSource_comp_fromOverlap : (m.toSource k).comp (m.fromOverlap g k) =
    ((g.map k).comp (h.elimination k)).comp (m.overlap g k).inclusion :=
  Map.ext (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl

/-- The elimination of all entries between the parts of the blocks. -/
def overlapMap : Map (Weil.openSubstack (m.overlap g k)) ((m.cutPivot g).web.stack k) :=
  ((m.cutPivot g).elimination k).comp (openMap (h.elimination k) _)

/-- The inclusion in the quotient stack of the web. -/
def ofOverlap : Map (Weil.openSubstack (m.overlap g k)) (V.flags.stack k) :=
  (h.entry k).openPart.inclusion.comp (m.overlap g k).inclusion

omit [Fintype V.Vertex] in
theorem isBlockUnion_ne : V.flags.IsBlockUnion
    fun a ↦ {p | (m.cutPivot g).web.vertex a p.1 ≠ (m.cutPivot g).web.vertex a p.2} := by
  rintro _ _ _ _ _ h rfl rfl
  exact h

/-- The equations of the closed substack of block diagonal matrices. -/
def overlapEquations : Equations (Weil.openSubstack (m.overlap g k)) :=
  (entryEquations (m.isBlockUnion_ne g) k).comap (m.ofOverlap g k)

variable {k}

theorem isAffineBundle_overlapMap : (m.overlapMap g k).IsAffineBundle
    (IsCut.Rest V.flags D ⊕ ((m.cutPivot g).Rest ⊕ (m.cutPivot g).Rest)) :=
  ((m.cutPivot g).isAffineBundle_elimination k).comp (h.isAffineBundle_elimination.openMap _)

section Points

variable {A : Type} [CommRing A] [Algebra k A] {x : (Weil.openSubstack (m.overlap g k)).Points A}

theorem overlapEquations_eq_bot_iff : (m.overlapEquations g k).ideal x = ⊥ ↔
    ∀ a, (V.flags.points A ((m.ofOverlap g k).onPoints x) a).1 ∈
      blockSubgroup ((m.cutPivot g).web.vertex a) A := by
  refine Ideal.span_eq_bot.trans ⟨fun h a i j hij ↦ h _ ⟨a, (i, j), hij, rfl⟩, ?_⟩
  rintro h _ ⟨a, p, hp, rfl⟩
  exact h a p.1 p.2 hp

/-- The elimination does not change block diagonal matrices. -/
theorem points_overlapMap (hx : (m.overlapEquations g k).ideal x = ⊥) (a : V.Vertex) :
    ((m.cutPivot g).web.points A ((m.overlapMap g k).onPoints x) a).1 =
      (V.flags.points A ((m.ofOverlap g k).onPoints x) a).1 := by
  have ha := (m.overlapEquations_eq_bot_iff g).1 hx a
  have h₁ : (V.flags.points A x.1.1 a).1 ∈ blockSubgroup (h.web.vertex a) A :=
    fun i j hij ↦ ha i j fun h' ↦ hij ((m.cutPivot g).vertex_eq_of_web h')
  have h₂ := h.points_elimination x.1 h₁
  exact ((m.cutPivot g).points_elimination (k := k) ((openMap (h.elimination k) _).onPoints x)
    (h₂ ▸ ha)).trans h₂

end Points

/-- The closed substack of block diagonal matrices is a zero section. -/
theorem isEquivalence_overlapMap :
    ((m.overlapMap g k).comp (m.overlapEquations g k).inclusion).IsEquivalence := by
  refine .of_bijective (fun A _ _ ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩) fun _ ↦ Function.bijective_id
  · have key (a) := congr((($(hxy) : (m.cutPivot g).web.VertexMatrices A) a).1)
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun a ↦ Subtype.ext ?_)))
    exact (m.points_overlapMap g x.2 a).symm.trans ((key a).trans (m.points_overlapMap g y.2 a))
  · let p := m.cutPivot g
    let z (a : V.Vertex) : GL (Fin N) A := (p.web.points A y a).1
    have hz (a) : z a ∈ blockSubgroup (h.web.vertex a) A := fun i j hij ↦
      (p.web.points A y a).2 i j fun h' ↦ hij (p.vertex_eq_of_web h')
    let x : (h.cell k).Points A := ⟨(V.flags.points A).symm fun a ↦
      ⟨z a, (mem_blockSubgroup_refinedBlocks_iff.1 (hz a)).1⟩, IsUnit.prod_univ_iff.2 fun a ↦
        (isUnit_iff_isUnit_det _).1 (isUnit_corner coordinateProjector_mul_self
          (mem_blockSubgroup_refinedBlocks_iff.1 (hz a)).2)⟩
    have hx (a) : (h.web.points A ((h.elimination k).onPoints x) a).1 = z a :=
      h.points_elimination x (hz a)
    have hu : IsUnit ((h.web.points A ((h.elimination k).onPoints x) p.vertex).1.1 p.index
        p.index) := by
      rw [hx]
      exact p.isUnit_apply y
    let x' : (Weil.openSubstack (m.overlap g k)).Points A := ⟨x, hu⟩
    have hx' : (m.overlapEquations g k).ideal x' = ⊥ :=
      (m.overlapEquations_eq_bot_iff g).2 fun a ↦ (p.web.points A y a).2
    exact ⟨⟨x', hx'⟩, (p.web.points A).injective (funext fun a ↦ Subtype.ext
      (m.points_overlapMap g hx' a))⟩

section Flags

variable {g} (hg : g.IsFlag)

/-- The map from the web in which the blocks are cut to the web after the move. -/
def overlapWeb : (m.cutPivot g).web.Hom W' :=
  m.target.comp (m.pivot.webMap (f := m.toMoveWeb g) hg.bijective_vertex.1)

theorem elimination_comp_fromOverlap : (m.pivot.elimination k).comp (m.fromOverlap g k) =
    ((m.pivot.webMap (f := m.toMoveWeb g) hg.bijective_vertex.1).map k).comp (m.overlapMap g k) :=
  have key := Pivot.elimination_comp_pullbackCell (p := m.pivot) (f := m.toMoveWeb g) k
    hg.bijective_vertex.1
  Map.ext (fun _ _ _ _ ↦ rfl) fun _ _ _ x ↦
    congr(($key).onPoints ((openMap (h.elimination k) _).onPoints x))

theorem toTarget_comp_fromOverlap : (m.toTarget k).comp (m.fromOverlap g k) =
    ((m.overlapWeb hg).map k).comp (m.overlapMap g k) :=
  have key := Pivot.elimination_comp_pullbackCell (p := m.pivot) (f := m.toMoveWeb g) k
    hg.bijective_vertex.1
  Map.ext (fun _ _ _ _ ↦ rfl) fun _ _ _ x ↦ congrArg (m.target.map k).onPoints
    congr(($key).onPoints ((openMap (h.elimination k) _).onPoints x))

omit [Fintype V.Vertex] in
theorem isSmooth_overlapWeb : ((m.overlapWeb hg).map k).IsSmooth := by
  rw [overlapWeb, ← Web.Hom.map_comp]
  exact Map.IsSmooth.comp m.isMerge_target.isSmooth (Pivot.isSmooth_webMap (f := m.toMoveWeb g)
    m.pivot hg.bijective_vertex.1 k hg.vertex_eq)

include hg in
theorem isSmooth_fromOverlap : (m.fromOverlap g k).IsSmooth :=
  Map.IsSmooth.comp (Map.IsSmooth.restrict ((m.toMoveWeb g).isSmooth_map k hg.bijective_vertex.1
    hg.vertex_eq) _) (h.isAffineBundle_elimination.openMap _).isSmooth

include hg in
theorem isSmooth_toTarget_comp_fromOverlap : ((m.toTarget k).comp (m.fromOverlap g k)).IsSmooth :=
  Map.IsSmooth.comp (m.isSmooth_toTarget k) (m.isSmooth_fromOverlap hg)

end Flags

section Next

variable (hc : m.index ∉ D (m.cutPivot g).vertex)
  (hD : ∀ a i, i ∈ D' a ↔ i ∈ D a ∨ a = (m.cutPivot g).vertex ∧ i = m.index)

include hD in
omit [Fintype V.Vertex] in
theorem vertex_eq_of_cutPivot {a : V.Vertex} {i j : Fin N}
    (hij : (m.cutPivot g).web.vertex a i = (m.cutPivot g).web.vertex a j) :
    h'.web.vertex a i = h'.web.vertex a j := by
  obtain ⟨h₁, h₂⟩ := (refinedBlocks_eq_iff _ _).1 ((m.cutPivot g).vertex_eq_of_web hij)
  refine (refinedBlocks_eq_iff _ _).2 ⟨h₁, ?_⟩
  rw [hD, hD, h₂]
  refine or_congr_right (and_congr_right fun ha ↦ ?_)
  subst ha
  obtain rfl | h := (m.cutPivot g).blocks_vertex_eq_iff.1 hij
  exacts [.rfl, iff_of_false h.1 h.2.1]

variable (h' k) in
/-- The inclusion in the open substack of the second web. -/
def toNextCell : Map (Weil.openSubstack (m.overlap g k)) (h'.cell k) :=
  (h.entry k).openPart.inclusion.restrict (U := m.overlap g k) (V := (h'.entry k).openPart)
    fun A _ _ x hx ↦ IsUnit.prod_univ_iff.2 fun a ↦ (isUnit_iff_isUnit_det _).1 <| by
      obtain rfl | ha := eq_or_ne a (m.cutPivot g).vertex
      · have e : D' (m.cutPivot g).vertex = insert m.index (D (m.cutPivot g).vertex) :=
          Set.ext fun i ↦ (hD _ i).trans ((or_congr_right (and_iff_right rfl)).trans or_comm)
        rw [e]
        exact isUnit_corner_insert hc (h.isUnit_corner x _) hx
      · have e : D' a = D a := Set.ext fun i ↦ (hD _ i).trans (or_iff_left fun h ↦ ha h.1)
        rw [e]
        exact h.isUnit_corner x a

theorem isSmooth_toNextCell : (m.toNextCell h' g k hc hD).IsSmooth :=
  Map.IsSmooth.restrict (h.entry k).openPart.isSmooth_inclusion _

variable {g} (hg : g.IsFlag) (hv : ∀ a, g.vertex (m.vertex a) = g'.vertex a)
  (he : ∀ x, g.edge (m.edge x) = g'.edge x)

include hg hv he in
/-- The two maps to the second web agree on block diagonal matrices. -/
theorem elimination_comp_inclusion :
    (((g'.map k).comp (h'.elimination k)).comp (m.toNextCell h' g k hc hD)).comp
        (m.overlapEquations g k).inclusion =
      ((m.toTarget k).comp (m.fromOverlap g k)).comp (m.overlapEquations g k).inclusion := by
  rw [m.toTarget_comp_fromOverlap hg]
  refine Map.ext (fun A _ _ t ↦ ?_) fun A _ _ x ↦ ?_
  · refine (W'.group A).injective (funext fun x ↦ Subtype.ext ?_)
    change (V.flags.group A t (g'.edge x)).1 = (V.flags.group A t (g.edge (m.edge x))).1
    rw [he]
  · refine (W'.points A).injective (funext fun a ↦ Subtype.ext ?_)
    have h₁ := (m.overlapEquations_eq_bot_iff g).1 x.2
    refine (h'.points_elimination ((m.toNextCell h' g k hc hD).onPoints x.1) fun i j hij ↦
      h₁ _ i j fun h ↦ hij (m.vertex_eq_of_cutPivot g hD h)).trans ?_
    refine Eq.trans ?_ (m.points_overlapMap g x.2 _).symm
    change _ = (V.flags.points A _ (g.vertex (m.vertex a))).1
    rw [hv]
    rfl

section Cohomology

open StatementNotions.WebsterWilliamson

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (hs : (((g'.map k).comp (h'.elimination k)).comp (m.toNextCell h' g k hc hD)).IsSmooth)

include hv he in
/-- **The two maps to the second web** have the same inverse image. -/
theorem pullSum_toNextCell_eq (b : ℤ) (ε : ℕ) : pullSum F ℓ hs b ε =
    pullSum F ℓ (m.isSmooth_toTarget_comp_fromOverlap hg) b ε := by
  refine (m.isAffineBundle_overlapMap g).pullSum_eq (m.isEquivalence_overlapMap g) hs _
    (m.elimination_comp_inclusion g' hc hD hg hv he) ?_
  rw [m.toTarget_comp_fromOverlap hg]
  exact Map.IsSmooth.comp (m.isSmooth_overlapWeb hg) (m.isEquivalence_overlapMap g).isSmooth

end Cohomology

end Next

end WebsterWilliamson.Web.Move
