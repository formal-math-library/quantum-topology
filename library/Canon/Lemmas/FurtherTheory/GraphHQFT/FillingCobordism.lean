/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CobordismFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.Composite

/-!
# Graphs that fill a surface, as coloured cobordisms

A coloured graph that fills a surface is a coloured `G`-cobordism from every empty surface.  If a
cobordism without graph is glued on, this gives a composite of coloured cobordisms, and disjoint
unions of such graphs are disjoint unions of cobordisms.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredFilling.cobordism`: the coloured cobordism.
* `FurtherTheory.GraphHQFT.ColouredFilling.Glued.composite`: composites.
* `FurtherTheory.GraphHQFT.ColouredFilling.Joined.disjointUnion`: disjoint unions.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_composite`,
  `FurtherTheory.GraphHQFT.ColouredCobordism.exists_disjointUnion`: composites and disjoint unions
  exist.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Injective maps with complementary ranges form a numbering. -/
theorem bijective_of_isCompl_range {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : IsCompl (range f) (range g)) :
    Function.Bijective (Sum.elim f g) :=
  ⟨hf.sumElim hg fun _ _ => h.disjoint.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩,
    range_eq_univ.1 ((Sum.elim_range f g).trans h.sup_eq_top)⟩

/-- Numberings with an empty second part. -/
theorem bijective_elim_of_isEmpty {α β γ : Type*} [IsEmpty β] {f : α → γ}
    (h : Function.Bijective f) (g : β → γ) : Function.Bijective (Sum.elim f g) :=
  bijective_of_isCompl_range h.1 (Function.injective_of_subsingleton g) (by
    rw [h.2.range_eq, range_eq_empty]
    exact isCompl_top_bot)

namespace ColouredFilling

variable {N : XManifold.{0} X x 2}

/-- A graph that fills a surface, as a coloured cobordism from an empty surface. -/
def cobordism (P : ColouredFilling S φ N) {L : XManifold.{0} X x 2} (hL : IsEmpty L.M) :
    ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N) where
  toColouredXGraph := P.toColouredXGraph
  source :=
    have h₀ := P.isFilling.1
    { toDiffeomorph :=
        { toEquiv := @Equiv.equivOfIsEmpty L.M P.space.base₀.M hL h₀
          contMDiff_toFun := fun m => hL.elim m
          contMDiff_invFun := fun m => h₀.elim m }
      isPreserving := fun m => hL.elim m
      image_basepoints := Set.ext fun m => h₀.elim m
      mem_marks := fun m => hL.elim m
      tip := fun a => a.2.elim
      apply_mark := fun a => a.2.elim
      direction_eq := fun a => a.2.elim
      sign_eq := fun a => a.2.elim
      mapClass_eq := ⟨⟨_, rfl⟩, P.exists_extends.choose, fun m => hL.elim m.1⟩
      colourIso := fun {_ _ a} => a.2.elim
      colourIso_comp := fun {_ _ a} => a.2.elim }
  target :=
    { toDiffeomorph := P.target.toDiffeomorph
      isPreserving := P.target.isPreserving
      image_basepoints := P.target.image_basepoints
      mem_marks := fun m => iff_of_false (GGraph.incl₁_mem P.isFilling.2.support_subset _)
        (notMem_empty m)
      tip := fun a => a.2.elim
      apply_mark := fun a => a.2.elim
      direction_eq := fun a => a.2.elim
      sign_eq := fun a => a.2.elim
      mapClass_eq :=
        have ⟨g, hg⟩ := P.exists_extends
        ⟨⟨_, rfl⟩, g, fun m _ h => (hg m.1).symm.trans (congrArg g.1.1 (Subtype.ext h.symm))⟩
      colourIso := fun {_ _ a} => a.2.elim
      colourIso_comp := fun {_ _ a} => a.2.elim }

/-- The cobordism fills its outgoing surface with the given graph. -/
theorem filling_cobordism (P : ColouredFilling S φ N) {L : XManifold.{0} X x 2} (hL : IsEmpty L.M) :
    (P.cobordism hL).filling hL P.isFilling.2 = P :=
  rfl

/-- An isomorphism of a surface without marked points onto an end is given by the diffeomorphism. -/
theorem _root_.FurtherTheory.GraphHQFT.ColouredSurface.EndIso.eq_of_toDiffeomorph_eq
    {P : ColouredXGraph S φ} {o : Bool} {f g : (ColouredSurface.ofXManifold S φ N).EndIso P o}
    (h : f.toDiffeomorph = g.toDiffeomorph) : f = g := by
  obtain ⟨f, _, _, _, t, _, _, _, _, c, _⟩ := f
  obtain ⟨g, _, _, _, t', _, _, _, _, c', _⟩ := g
  obtain rfl : f = g := h
  obtain rfl : t = t' := funext fun a => a.2.elim
  obtain rfl : @c = @c' := by
    funext _ _ a
    exact a.2.elim
  rfl

/-- An upright cobordism from an empty surface is that of the graph that fills its outgoing end. -/
theorem _root_.FurtherTheory.GraphHQFT.ColouredCobordism.cobordism_filling {L : XManifold.{0} X x 2}
    (P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N)) (hL : IsEmpty L.M)
    (hP : P.graph.IsUpright) : (P.filling hL hP).cobordism hL = P := by
  obtain ⟨P, s, t⟩ := P
  exact congrArg₂ (ColouredCobordism.mk P)
    (ColouredSurface.EndIso.eq_of_toDiffeomorph_eq (Diffeomorph.ext fun m => hL.elim m))
    (ColouredSurface.EndIso.eq_of_toDiffeomorph_eq rfl)

instance (W : XCobordism.{0} X x 2) :
    IsEmpty (Fin (ColouredXGraph.ofXCobordism S φ W).graph.arcs) :=
  inferInstanceAs (IsEmpty (Fin 0))

instance (W : XCobordism.{0} X x 2) :
    IsEmpty (Fin (ColouredXGraph.ofXCobordism S φ W).graph.coupons) :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- A cobordism without graph is a part of a graph to which it is carried with its map. -/
def _root_.FurtherTheory.GraphHQFT.ColouredXGraph.Part.ofXCobordism (W : XCobordism.{0} X x 2)
    {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : W.W → Q.space.W}
    (he : IsClosedEmbedding j) (hs : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (ho : W.orientation.IsPreserving Q.space.orientation j)
    (hb : KeepsBoundary (W := W.toCobordism) j)
    (hj : ∀ w (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = j w → h.1.1 w' = W.charMap w) :
    (ColouredXGraph.ofXCobordism S φ W).Part Q h j where
  isClosedEmbedding := he
  contMDiff := hs
  isPreserving := ho
  keepsBoundary := hb
  mapsTo_points := mapsTo_empty _ _
  map := ⟨_, rfl⟩
  arc := isEmptyElim
  coupon := isEmptyElim
  isPart := ⟨fun c => isEmptyElim c, fun c => isEmptyElim c, fun r => isEmptyElim r,
    fun w => hj w.1⟩
  colourIso {_ _} _ {_ r} := isEmptyElim r
  colourIso_detour {_ _ _} _ _ _ _ {_ r} := isEmptyElim r
  colourIso_detour' {_ _} _ {_ _ r} := isEmptyElim r
  hom_eq {_ _ c} := isEmptyElim c

/-- **A cobordism that is glued on gives a composite.** -/
def Glued.composite {W : XCobordism.{0} X x 2} {P : ColouredFilling S φ W.xBase₀}
    {Q : ColouredFilling S φ W.xBase₁} (D : Glued W P Q) {L : XManifold.{0} X x 2}
    (hL : IsEmpty L.M) :
    (P.cobordism hL).Composite (.ofXCobordism S φ W (.refl _) (.refl _)) (Q.cobordism hL) where
  toManifoldGluing := D.gluing
  gluedMap := D.map
  part₀ := D.embedding.part (keepsBoundary_gluing₀ D.gluing)
    fun w hw => let ⟨_, _, h⟩ := D.points_eq; h.ge (.inl ⟨w, hw, rfl⟩)
  part₁ := .ofXCobordism W D.gluing.isClosedEmbedding₁ D.gluing.contMDiff₁ D.gluing.isPreserving₁
    (keepsBoundary_gluing₁ D.gluing)
    fun w w' h => (congrArg D.map.1.1 (Subtype.ext h)).trans (D.map_eq w (h ▸ w'.2))
  map_eq w w' h := by
    obtain ⟨m, h₁, h₂⟩ := ColouredXGraph.exists_eq_of_gluing D.gluing h
    obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
    refine (congrArg D.map₀.1.1 (Subtype.ext h₁.symm)).trans ((D.extends₀ m).trans ?_)
    refine congrArg W.charMap (Eq.trans ?_ h₂)
    exact congrArg W.incl₀ (P.target.toDiffeomorph.symm_apply_apply m).symm
  junction a := a.2.elim
  bijective_arc :=
    bijective_elim_of_isEmpty (β := Fin (ColouredXGraph.ofXCobordism S φ W).graph.arcs)
      D.bijective_arc isEmptyElim
  bijective_coupon := by
    have : IsEmpty (ColouredSurface.ofXManifold S φ W.xBase₀).marks := ⟨fun a => a.2.elim⟩
    have h (g : (ColouredSurface.ofXManifold S φ W.xBase₀).marks → Fin Q.graph.coupons) :=
      (bijective_elim_of_isEmpty (bijective_elim_of_isEmpty
        (β := Fin (ColouredXGraph.ofXCobordism S φ W).graph.coupons) D.bijective_coupon isEmptyElim)
          g).comp (Equiv.sumComm _ _).bijective
    exact Sum.elim_swap ▸ h _
  points_eq := by
    obtain ⟨p, hp, hp'⟩ := D.points_eq
    refine ⟨p, hp.trans ?_, hp'.trans (congrArg (· ∪ p)
      ((union_empty _).symm.trans (congrArg (_ ∪ ·) (image_empty D.gluing.j₁).symm)))⟩
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨m, hm', rfl⟩ := P.target.image_basepoints.symm.subset hm
    exact ⟨m, hm', rfl⟩
  source_eq := ⟨fun m => hL.elim m, fun {_ a} => a.2.elim⟩
  target_eq := ⟨fun m => (congrArg Q.space.incl₁ (D.target_eq m)).trans
    (D.gluing.incl₁_comp m).symm, fun {_ a} => a.2.elim⟩

omit [RightRigidCategory C] in
/-- An isomorphism of surfaces without marked points is given by the map. -/
theorem _root_.FurtherTheory.GraphHQFT.ColouredSurface.IsoOnto.eq_of_toFun_eq
    {N' : XManifold.{0} X x 2} {U : Set N'.M}
    {f g : (ColouredSurface.ofXManifold S φ N).IsoOnto (.ofXManifold S φ N') U}
    (h : ∀ m, f.toFun m = g.toFun m) : f = g := by
  obtain ⟨⟨f, _, _, _, _, _, _, _, _, _⟩, c, _⟩ := f
  obtain ⟨⟨g, _, _, _, _, _, _, _, _, _⟩, c', _⟩ := g
  obtain rfl : f = g := funext h
  obtain rfl : @c = @c' := by
    funext _ a
    exact a.2.elim
  rfl

omit [RightRigidCategory C] in
/-- A disjoint union of surfaces without marked points is given by the inclusions. -/
theorem _root_.FurtherTheory.GraphHQFT.ColouredSurface.DisjointUnion.eq_ofXManifold
    {N' N'' : XManifold.{0} X x 2} {U : N.DisjointUnion N' N''}
    {V : (ColouredSurface.ofXManifold S φ N).DisjointUnion (.ofXManifold S φ N')
      (.ofXManifold S φ N'')} (hi : ∀ m, V.i.toFun m = U.i m) (hj : ∀ m, V.j.toFun m = U.j m) :
    V = .ofXManifold U := by
  obtain ⟨_, i, j⟩ := V
  obtain rfl := i.range_eq.symm.trans (congrArg range (funext hi))
  obtain rfl := j.range_eq.symm.trans (congrArg range (funext hj))
  obtain rfl : i = (ColouredSurface.DisjointUnion.ofXManifold U).i :=
    ColouredSurface.IsoOnto.eq_of_toFun_eq hi
  obtain rfl : j = (ColouredSurface.DisjointUnion.ofXManifold U).j :=
    ColouredSurface.IsoOnto.eq_of_toFun_eq hj
  rfl

/-- **Disjoint unions of graphs that fill surfaces** are disjoint unions of cobordisms. -/
def Joined.disjointUnion {N' N'' : XManifold.{0} X x 2} {U : N.DisjointUnion N' N''}
    {P : ColouredFilling S φ N} {P' : ColouredFilling S φ N'} {Q : ColouredFilling S φ N''}
    (D : Joined U P P' Q) {L L' L'' : XManifold.{0} X x 2} (hL : IsEmpty L.M) (hL' : IsEmpty L'.M)
    (hL'' : IsEmpty L''.M) (U₀) :
    ColouredCobordism.DisjointUnion U₀ (.ofXManifold U) (P.cobordism hL) (P'.cobordism hL')
      (Q.cobordism hL'') where
  toManifoldUnion := D.union
  unionMap := D.map
  part₀ := D.embedding₀.part
    (ColouredXGraph.keepsBoundary_disjointUnion D.union)
    fun w hw => D.points_eq.ge (.inl ⟨w, hw, rfl⟩)
  part₁ := D.embedding₁.part
    (ColouredXGraph.keepsBoundary_disjointUnion D.union.symm)
    fun w hw => D.points_eq.ge (.inr ⟨w, hw, rfl⟩)
  bijective_arc :=
    bijective_of_isCompl_range D.embedding₀.injective_arc D.embedding₁.injective_arc D.isCompl_arc
  bijective_coupon := bijective_of_isCompl_range D.embedding₀.injective_coupon
    D.embedding₁.injective_coupon D.isCompl_coupon
  points_eq := D.points_eq
  source_i := ⟨fun m => hL.elim m, fun {_ a} => a.2.elim⟩
  source_j := ⟨fun m => hL'.elim m, fun {_ a} => a.2.elim⟩
  target_i := ⟨fun m => (congrArg Q.space.incl₁ (D.target_i m)).trans (D.union.incl₁_i _).symm,
    fun {_ a} => a.2.elim⟩
  target_j := ⟨fun m => (congrArg Q.space.incl₁ (D.target_j m)).trans (D.union.incl₁_j _).symm,
    fun {_ a} => a.2.elim⟩

end ColouredFilling

namespace ColouredCobordism

variable {L N : XManifold.{0} X x 2}

/-- **Composites exist**: an upright coloured cobordism from an empty surface can be composed with
every cobordism without graph. -/
theorem exists_composite {W : XCobordism.{0} X x 2} (hL : IsEmpty L.M)
    (P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ W.xBase₀))
    (hP : P.graph.IsUpright) :
    ∃ Q : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ W.xBase₁), Q.graph.IsUpright ∧
      Nonempty (P.Composite (.ofXCobordism S φ W (.refl _) (.refl _)) Q) := by
  obtain ⟨Q, ⟨D⟩⟩ := (P.filling hL hP).exists_glued W
  exact ⟨Q.cobordism hL, Q.isFilling.2, ⟨P.cobordism_filling hL hP ▸ D.composite hL⟩⟩

/-- **Disjoint unions exist** of upright coloured cobordisms from empty surfaces. -/
theorem exists_disjointUnion {L' L'' N' N'' : XManifold.{0} X x 2} (hL : IsEmpty L.M)
    (hL' : IsEmpty L'.M) (hL'' : IsEmpty L''.M) (U₀) (U : N.DisjointUnion N' N'')
    (P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N)) (hP : P.graph.IsUpright)
    (P' : ColouredCobordism (.ofXManifold S φ L') (.ofXManifold S φ N'))
    (hP' : P'.graph.IsUpright) :
    ∃ Q : ColouredCobordism (.ofXManifold S φ L'') (.ofXManifold S φ N''), Q.graph.IsUpright ∧
      Nonempty (DisjointUnion U₀ (.ofXManifold U) P P' Q) := by
  obtain ⟨Q, ⟨D⟩⟩ := ColouredFilling.exists_joined U (P.filling hL hP) (P'.filling hL' hP')
  have h := D.disjointUnion hL hL' hL'' U₀
  rw [P.cobordism_filling hL hP, P'.cobordism_filling hL' hP'] at h
  exact ⟨Q.cobordism hL'', Q.isFilling.2, ⟨h⟩⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT
