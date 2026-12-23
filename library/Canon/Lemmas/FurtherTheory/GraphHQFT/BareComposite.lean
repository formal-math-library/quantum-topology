/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# Composites and disjoint unions of cobordisms without graphs

## Main definitions and results

* `FurtherTheory.GraphHQFT.emptyGluing`, `FurtherTheory.GraphHQFT.emptyUnion`: the empty manifold is
  a unit for gluing and for disjoint unions.
* `FurtherTheory.GraphHQFT.ColouredCobordism.nonempty_composite_ofXCobordism`: X-cobordisms that are
  glued, up to a homotopy of the glued map relative to the boundary, are composed as coloured
  cobordisms.
* `FurtherTheory.GraphHQFT.ColouredCobordism.nonempty_disjointUnion_ofXCobordism`: disjoint unions
  of X-cobordisms are disjoint unions of coloured cobordisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT FieldTheoryResults
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Nothing changes when the empty manifold is glued on along an empty surface. -/
def emptyGluing (V W : XCobordism.{0} X x 2) (hV : IsEmpty V.W) (h : IsEmpty W.xBase₀.M) :
    XCobordism.Gluing V W W (SurgeryHQFT.emptyHomeo V.xBase₁ W.xBase₀
      ⟨fun m => hV.false (V.incl₁ m)⟩ h) where
  j₀ w := hV.elim w
  j₁ := id
  isClosedEmbedding₀ :=
    { eq_induced := Subsingleton.elim _ _
      injective := fun w => hV.elim w
      isClosed_range := by
        rw [Set.range_eq_empty]
        exact isClosed_empty }
  isClosedEmbedding₁ := Topology.IsClosedEmbedding.id
  contMDiff₀ w := hV.elim w
  contMDiff₁ := contMDiff_id
  isPreserving₀ w := hV.elim w
  isPreserving₁ := ManifoldOrientation.isPreserving_id _
  glue m := hV.elim (V.incl₁ m)
  range_inter := by
    have : IsEmpty V.base₁.M := ⟨fun m => hV.false (V.incl₁ m)⟩
    rw [Set.range_eq_empty, Set.empty_inter]
    exact (Set.range_eq_empty _).symm
  range_union := Set.eq_univ_of_forall fun y => Or.inr ⟨y, rfl⟩
  base₀ := SurgeryHQFT.emptyHomeo _ _ ⟨fun m => hV.false (V.incl₀ m)⟩ h
  base₁ := .refl _
  incl₀_comp m := hV.elim (V.incl₀ m)
  incl₁_comp _ := rfl
  charMap₀ w := hV.elim w
  charMap₁ _ := rfl

/-- A cobordism is its disjoint union with the empty manifold. -/
def emptyUnion (V W : XCobordism.{0} X x 2) (hV : IsEmpty V.W) : V.DisjointUnion W W where
  i w := hV.elim w
  j := id
  isLocalDiffeomorph_i w := hV.elim w
  isLocalDiffeomorph_j := (Diffeomorph.refl (𝓡∂ (2 + 1)) W.W ∞).isLocalDiffeomorph
  injective_i w := hV.elim w
  injective_j := Function.injective_id
  isPreserving_i w := hV.elim w
  isPreserving_j := W.orientation.isPreserving_id
  isCompl_range := by
    rw [Set.range_id, Set.range_eq_empty]
    exact isCompl_bot_top
  charMap_i w := hV.elim w
  charMap_j _ := rfl
  base₀ := (HQFTUnique.unionEmptyRight W.xBase₀ V.xBase₀ ⟨fun m => hV.elim (V.incl₀ m)⟩).symm
  base₁ := (HQFTUnique.unionEmptyRight W.xBase₁ V.xBase₁ ⟨fun m => hV.elim (V.incl₁ m)⟩).symm
  incl₀_i m := hV.elim (V.incl₀ m)
  incl₀_j _ := rfl
  incl₁_i m := hV.elim (V.incl₁ m)
  incl₁_j _ := rfl

/-- **Cobordisms without graphs** that are glued as X-cobordisms, up to a homotopy of the glued map
relative to the boundary, are composed as coloured cobordisms. -/
theorem ColouredCobordism.nonempty_composite_ofXCobordism {L M N : XManifold.{0} X x 2}
    {W₀ W₁ W : XCobordism.{0} X x 2} {h : W₀.xBase₁.XHomeomorph W₁.xBase₀} {u : C(W.W, X)}
    {h₀ : ∀ p ∈ W.base₀.basepoints, u (W.incl₀ p) = x}
    {h₁ : ∀ p ∈ W.base₁.basepoints, u (W.incl₁ p) = x}
    (g : XCobordism.Gluing W₀ W₁ (.mk W.toCobordism u h₀ h₁) h)
    (hu : u.HomotopicRel W.charMap ((𝓡∂ (2 + 1)).boundary W.W))
    (f₀ : L.XHomeomorph W₀.xBase₀) (e₀ : M.XHomeomorph W₀.xBase₁) (f₁ : M.XHomeomorph W₁.xBase₀)
    (e₁ : N.XHomeomorph W₁.xBase₁) (f : L.XHomeomorph W.xBase₀) (e : N.XHomeomorph W.xBase₁)
    (hm : ∀ m, h.toDiffeomorph (e₀.toDiffeomorph m) = f₁.toDiffeomorph m)
    (hf : ∀ m, f.toDiffeomorph m = g.base₀.toDiffeomorph (f₀.toDiffeomorph m))
    (he : ∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph (e₁.toDiffeomorph m)) :
    Nonempty ((ofXCobordism S φ W₀ f₀ e₀).Composite (ofXCobordism S φ W₁ f₁ e₁)
      (ofXCobordism S φ W f e)) := by
  let P := ofXCobordism S φ W₀ f₀ e₀
  let R := ofXCobordism S φ W₁ f₁ e₁
  let Q := ofXCobordism S φ W f e
  have hs : ∀ w, f₁.toDiffeomorph (e₀.toDiffeomorph.symm w) = h.toDiffeomorph w := fun w =>
    (hm (e₀.toDiffeomorph.symm w)).symm.trans
      (congrArg h.toDiffeomorph (e₀.toDiffeomorph.apply_symm_apply w))
  have hM : IsEmpty (ColouredSurface.ofXManifold S φ M).marks := ⟨fun a => a.2⟩
  have ha : IsEmpty (Fin Q.graph.arcs) := Fin.isEmpty
  have hc : IsEmpty (Fin Q.graph.coupons) := Fin.isEmpty
  let q : Q.mapClass.Rep := ⟨⟨u.comp ⟨Subtype.val, continuous_subtype_val⟩, by
      rintro ⟨p, hp'⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp)
      exacts [h₀ m hm, h₁ m hm, hp.elim]⟩, Quotient.sound (hu.map fun F =>
        ⟨F.toHomotopy.compContinuousMap _, fun t p hp => F.eq_fst t (by
          rcases hp with (⟨m, -, hm⟩ | ⟨m, -, hm⟩) | hp
          · exact W.range_union ▸ Or.inl ⟨m, hm⟩
          · exact W.range_union ▸ Or.inr ⟨m, hm⟩
          · exact hp.elim)⟩)⟩
  exact ⟨{
    j₀ := g.j₀
    j₁ := g.j₁
    isClosedEmbedding₀ := g.isClosedEmbedding₀
    isClosedEmbedding₁ := g.isClosedEmbedding₁
    contMDiff₀ := g.contMDiff₀
    contMDiff₁ := g.contMDiff₁
    isPreserving₀ := g.isPreserving₀
    isPreserving₁ := g.isPreserving₁
    glue := fun m => (g.glue m).trans (congrArg (fun z => g.j₁ (W₁.incl₀ z)) (hs m).symm)
    range_inter := g.range_inter
    range_union := g.range_union
    base₀ := ⟨g.base₀.toDiffeomorph, g.base₀.isPreserving, g.base₀.image_basepoints, fun _ => rfl⟩
    base₁ := ⟨g.base₁.toDiffeomorph, g.base₁.isPreserving, g.base₁.image_basepoints, fun _ => rfl⟩
    incl₀_comp := g.incl₀_comp
    incl₁_comp := g.incl₁_comp
    charMap₀ := fun _ => rfl
    charMap₁ := fun _ => rfl
    gluedMap := q
    part₀ := .ofXCobordism _ g.isClosedEmbedding₀ g.contMDiff₀ g.isPreserving₀
      (keepsBoundary_gluing₀ g) fun w w' hw => (congrArg u hw).trans (g.charMap₀ w)
    part₁ := .ofXCobordism _ g.isClosedEmbedding₁ g.contMDiff₁ g.isPreserving₁
      (keepsBoundary_gluing₁ g) fun w w' hw => (congrArg u hw).trans (g.charMap₁ w)
    map_eq := fun w w' hw => (g.charMap₀ _).symm.trans ((congrArg u hw).trans (g.charMap₁ _))
    junction := isEmptyElim
    bijective_arc := ⟨fun r => r.elim (fun r => r.elim0) fun r => r.elim0, isEmptyElim⟩
    bijective_coupon := ⟨fun c => c.elim (fun a => isEmptyElim a)
      fun c => c.elim (fun c => c.elim0) fun c => c.elim0, isEmptyElim⟩
    points_eq := ⟨∅, empty_subset _, by
      change (∅ : Set W.W) = g.j₀ '' ∅ ∪ g.j₁ '' ∅ ∪ ∅
      simp⟩
    source_eq := ⟨fun m => (congrArg W.incl₀ (hf m)).trans (g.incl₀_comp _).symm,
      fun {_ a} => a.2.elim⟩
    target_eq := ⟨fun m => (congrArg W.incl₁ (he m)).trans (g.incl₁_comp _).symm,
      fun {_ a} => a.2.elim⟩ }⟩

/-- **Disjoint unions of cobordisms without graphs** are disjoint unions of coloured cobordisms. -/
theorem ColouredCobordism.nonempty_disjointUnion_ofXCobordism
    {L M L' M' L'' M'' : XManifold.{0} X x 2} {W W' W'' : XCobordism.{0} X x 2}
    (D : W.DisjointUnion W' W'') (f : L.XHomeomorph W.xBase₀)
    (e : M.XHomeomorph W.xBase₁) (f' : L'.XHomeomorph W'.xBase₀) (e' : M'.XHomeomorph W'.xBase₁)
    (f'' : L''.XHomeomorph W''.xBase₀) (e'' : M''.XHomeomorph W''.xBase₁)
    (U₀ : (ColouredSurface.ofXManifold S φ L).DisjointUnion (.ofXManifold S φ L')
      (.ofXManifold S φ L''))
    (U₁ : (ColouredSurface.ofXManifold S φ M).DisjointUnion (.ofXManifold S φ M')
      (.ofXManifold S φ M''))
    (h₀ : ∀ m, f''.toDiffeomorph (U₀.i.toFun m) = D.base₀.i (f.toDiffeomorph m))
    (h₀' : ∀ m, f''.toDiffeomorph (U₀.j.toFun m) = D.base₀.j (f'.toDiffeomorph m))
    (h₁ : ∀ m, e''.toDiffeomorph (U₁.i.toFun m) = D.base₁.i (e.toDiffeomorph m))
    (h₁' : ∀ m, e''.toDiffeomorph (U₁.j.toFun m) = D.base₁.j (e'.toDiffeomorph m)) :
    Nonempty (DisjointUnion U₀ U₁ (ofXCobordism S φ W f e) (ofXCobordism S φ W' f' e')
      (ofXCobordism S φ W'' f'' e'')) := by
  let Q := ofXCobordism S φ W'' f'' e''
  have ha : IsEmpty (Fin Q.graph.arcs) := Fin.isEmpty
  have hc : IsEmpty (Fin Q.graph.coupons) := Fin.isEmpty
  exact ⟨{
    i := D.i
    j := D.j
    isLocalDiffeomorph_i := D.isLocalDiffeomorph_i
    isLocalDiffeomorph_j := D.isLocalDiffeomorph_j
    injective_i := D.injective_i
    injective_j := D.injective_j
    isPreserving_i := D.isPreserving_i
    isPreserving_j := D.isPreserving_j
    isCompl_range := D.isCompl_range
    charMap_i := fun _ => rfl
    charMap_j := fun _ => rfl
    base₀ := { D.base₀ with charMap_i := fun _ => rfl, charMap_j := fun _ => rfl }
    base₁ := { D.base₁ with charMap_i := fun _ => rfl, charMap_j := fun _ => rfl }
    incl₀_i := D.incl₀_i
    incl₀_j := D.incl₀_j
    incl₁_i := D.incl₁_i
    incl₁_j := D.incl₁_j
    unionMap := ⟨_, rfl⟩
    part₀ := .ofXCobordism _
      (D.isLocalDiffeomorph_i.contMDiff.continuous.isClosedEmbedding D.injective_i)
      D.isLocalDiffeomorph_i.contMDiff D.isPreserving_i
      (ColouredXGraph.keepsBoundary_disjointUnion D)
      fun w w' hw => (congrArg W''.charMap hw).trans (D.charMap_i w)
    part₁ := .ofXCobordism _
      (D.isLocalDiffeomorph_j.contMDiff.continuous.isClosedEmbedding D.injective_j)
      D.isLocalDiffeomorph_j.contMDiff D.isPreserving_j
      (ColouredXGraph.keepsBoundary_disjointUnion D.symm)
      fun w w' hw => (congrArg W''.charMap hw).trans (D.charMap_j w)
    bijective_arc := ⟨fun r => r.elim (fun r => r.elim0) fun r => r.elim0, isEmptyElim⟩
    bijective_coupon := ⟨fun r => r.elim (fun r => r.elim0) fun r => r.elim0, isEmptyElim⟩
    points_eq := by
      change (∅ : Set W''.W) = D.i '' ∅ ∪ D.j '' ∅
      simp
    source_i := ⟨fun m => (congrArg W''.incl₀ (h₀ m)).trans (D.incl₀_i _).symm,
      fun {_ a} => a.2.elim⟩
    source_j := ⟨fun m => (congrArg W''.incl₀ (h₀' m)).trans (D.incl₀_j _).symm,
      fun {_ a} => a.2.elim⟩
    target_i := ⟨fun m => (congrArg W''.incl₁ (h₁ m)).trans (D.incl₁_i _).symm,
      fun {_ a} => a.2.elim⟩
    target_j := ⟨fun m => (congrArg W''.incl₁ (h₁' m)).trans (D.incl₁_j _).symm,
      fun {_ a} => a.2.elim⟩ }⟩

end FurtherTheory.GraphHQFT

end
