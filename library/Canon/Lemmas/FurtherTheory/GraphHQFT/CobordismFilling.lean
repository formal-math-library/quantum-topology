/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheory.GraphHQFT.PasteMaps

/-!
# Coloured cobordisms that fill a surface

An upright coloured `G`-cobordism from the empty surface fills its outgoing surface.  If it is
composed with an X-cobordism without graph, the cobordism is glued on, and disjoint unions of such
cobordisms are disjoint unions of fillings.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.filling`: the graph that fills the outgoing surface.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.nonempty_glued`: composites.
* `FurtherTheory.GraphHQFT.ColouredCobordism.DisjointUnion.nonempty_joined`: disjoint unions.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The two parts of a numbering are complementary. -/
theorem isCompl_range_of_bijective {α β γ : Type*} {f : α → γ} {g : β → γ}
    (h : Function.Bijective (Sum.elim f g)) : IsCompl (range f) (range g) := by
  refine ⟨disjoint_left.2 ?_, codisjoint_iff.2 ((Sum.elim_range f g).symm.trans h.2.range_eq)⟩
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact Sum.inl_ne_inr (h.1 hb.symm)

/-- A numbering without second part. -/
theorem bijective_of_isEmpty {α β γ : Type*} [IsEmpty β] {f : α → γ} {g : β → γ}
    (h : Function.Bijective (Sum.elim f g)) : Function.Bijective f :=
  h.comp (Equiv.sumEmpty α β).symm.bijective

namespace ColouredCobordism

variable {L N : XManifold.{0} X x 2}

/-- An upright coloured cobordism from an empty surface, as a graph that fills the outgoing one. -/
def filling (P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N)) (hL : IsEmpty L.M)
    (hP : P.graph.IsUpright) : ColouredFilling S φ N where
  toColouredXGraph := P.toColouredXGraph
  isFilling := ⟨P.source.toDiffeomorph.symm.toEquiv.isEmpty (β := L.M), hP⟩
  target :=
    { toDiffeomorph := P.target.toDiffeomorph
      isPreserving := P.target.isPreserving
      image_basepoints := P.target.image_basepoints
      charClass_comp := by
        obtain ⟨g, h, e⟩ := P.target.mapClass_eq
        let i : C(N.M, ↥(∅ : Set N.M)ᶜ) := ⟨fun m => ⟨m, notMem_empty m⟩, by fun_prop⟩
        have hg := congrArg (BasedMap.HomotopyClass.comap (S := N.basepoints) i fun _ hp => hp) g.2
        refine Eq.trans ?_ hg
        show BasedMap.HomotopyClass.comap _ _ (BasedMap.HomotopyClass.comap _ _ P.mapClass) = _
        rw [← h.2]
        exact congrArg BasedMap.HomotopyClass.mk
          (Subtype.ext (ContinuousMap.ext fun m => (e (i m) _ rfl).symm)) }

/-- **A composite with a cobordism without graph** is this cobordism glued on. -/
theorem Composite.nonempty_glued {W : XCobordism.{0} X x 2}
    {P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ W.xBase₀)}
    {Q : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ W.xBase₁)}
    (D : P.Composite (.ofXCobordism S φ W (.refl _) (.refl _)) Q) (hL : IsEmpty L.M)
    (hP : P.graph.IsUpright) (hQ : Q.graph.IsUpright) :
    Nonempty (ColouredFilling.Glued W (P.filling hL hP) (Q.filling hL hQ)) := by
  let R := ofXCobordism S φ W (.refl _) (.refl _)
  have hW : R.toXGraph.IsInner :=
    (RibbonGraph.support_empty W.toCobordism).subset.trans (empty_subset _)
  have hi : P.toXGraph.IsInner := hP.support_subset
  let F₀ := D.part₀.embedding hi
  let F₁ := D.part₁.embedding hW
  -- the map off the graph of the cobordism is homotopic to its map
  let r : R.mapClass.Rep := ⟨⟨W.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩, _⟩, rfl⟩
  obtain ⟨H⟩ : D.part₁.map.1.1.HomotopicRel r.1.1
      (Subtype.val ⁻¹' (boundaryPoints R.space ∪ R.points)) := Quotient.exact D.part₁.map.2
  let s : C(P.space.base₁.M, ↥R.graph.supportᶜ) := (GGraph.surfaceIncl₀ hW).comp
    ⟨P.target.toDiffeomorph.symm, P.target.toDiffeomorph.symm.continuous⟩
  have hs : ∀ m, D.part₁.map.1.1 (s m) = D.part₀.map.1.1 (GGraph.surfaceIncl₁ hi m) := fun m =>
    (D.map_eq (GGraph.surfaceIncl₁ hi m) (s m) (D.glue m)).symm
  have hb : ∀ m ∈ P.space.base₁.basepoints, (s m : R.space.W) ∈ boundaryPoints R.space := by
    rintro m hm
    obtain ⟨m, hm', rfl⟩ := P.target.image_basepoints.symm.subset hm
    exact .inl ⟨m, hm', congrArg W.incl₀ (P.target.toDiffeomorph.symm_apply_apply m).symm⟩
  obtain ⟨g, K, hK⟩ := GGraph.exists_homotopyRel_outgoing hi D.part₀.map (f := r.1.1.comp s)
    { toHomotopy := (H.toHomotopy.compContinuousMap s).cast (ContinuousMap.ext hs) rfl
      prop' := fun t m hm => (H.eq_fst t (x := s m) (.inl (hb m hm))).trans (hs m) }
  obtain ⟨p, hp, hp'⟩ := D.points_eq
  have hp₁ : p ⊆ D.j₀ '' (P.space.incl₁ '' P.space.base₁.basepoints) := hp.trans (by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, ⟨_, P.target.image_basepoints.subset ⟨m, hm, rfl⟩, rfl⟩, rfl⟩)
  obtain ⟨g', F₀', F₁', ha, hc, -, -⟩ := exists_pasted F₀ F₁ D.range_union (by
      rw [hp']
      rintro _ (h | (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | h)
      · exact (ColouredXGraph.boundaryPoints_subset_of_gluing D.toManifoldGluing h).imp
          (image_mono subset_union_left ·) (image_mono subset_union_left ·)
      · exact .inl ⟨q, .inr hq, rfl⟩
      · exact .inr ⟨q, .inr hq, rfl⟩
      · exact .inl (image_mono (subset_union_right.trans subset_union_left) (hp₁ h)))
    ⟨K.toHomotopy, fun t w hw => K.eq_fst t (.inr hw)⟩ H (by
      intro t w v h
      obtain ⟨m, h₁, h₂⟩ := ColouredXGraph.exists_eq_of_gluing D.toManifoldGluing h
      obtain rfl : GGraph.surfaceIncl₁ hi m = w := Subtype.ext h₁
      obtain rfl : s m = v := Subtype.ext h₂
      exact hK t m)
  have : IsEmpty (Fin R.graph.arcs) := inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (Fin R.graph.coupons) := inferInstanceAs (IsEmpty (Fin 0))
  have hM : IsEmpty (ColouredSurface.ofXManifold S φ W.xBase₀).marks := ⟨fun a => a.2.elim⟩
  exact ⟨{
    gluing := D.toManifoldGluing
    target_eq := fun m => Q.space.isClosedEmbedding₁.injective
      ((D.target_eq.1 m).trans (D.incl₁_comp m))
    map₀ := g
    extends₀ := fun m => (K.apply_one _).symm.trans ((hK 1 _).trans ((H.apply_one _).trans
      (congrArg (fun m => W.charMap (W.incl₀ m)) (P.target.toDiffeomorph.symm_apply_apply m))))
    map := g'
    map_eq := fun w h =>
      F₁'.map_eq ⟨w, fun hw => (RibbonGraph.support_empty _).subset hw⟩ ⟨_, h⟩ rfl
    embedding := F₀'
    bijective_arc := ha ▸ bijective_of_isEmpty D.bijective_arc
    bijective_coupon := hc ▸ bijective_of_isEmpty
      (D.bijective_coupon.comp (Equiv.emptySum _ _).symm.bijective)
    points_eq := ⟨p, hp₁, hp'.trans (congrArg (· ∪ p)
      ((congrArg (_ ∪ ·) (image_empty D.j₁)).trans (union_empty _)))⟩ }⟩

/-- **Disjoint unions of cobordisms** from empty surfaces are disjoint unions of fillings. -/
theorem DisjointUnion.nonempty_joined {L' L'' N' N'' : XManifold.{0} X x 2} {U₀ U₁}
    {U : N.DisjointUnion N' N''} {P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N)}
    {P' : ColouredCobordism (.ofXManifold S φ L') (.ofXManifold S φ N')}
    {Q : ColouredCobordism (.ofXManifold S φ L'') (.ofXManifold S φ N'')}
    (D : DisjointUnion U₀ U₁ P P' Q) (hi : ∀ m, U₁.i.toFun m = U.i m)
    (hj : ∀ m, U₁.j.toFun m = U.j m) (hL : IsEmpty L.M) (hL' : IsEmpty L'.M)
    (hL'' : IsEmpty L''.M) (hP : P.graph.IsUpright) (hP' : P'.graph.IsUpright)
    (hQ : Q.graph.IsUpright) : Nonempty
      (ColouredFilling.Joined U (P.filling hL hP) (P'.filling hL' hP') (Q.filling hL'' hQ)) := by
  let F₀ := D.part₀.embedding hP.support_subset
  let F₁ := D.part₁.embedding hP'.support_subset
  obtain ⟨g, K, hg⟩ := GGraph.exists_exact₁ hP.support_subset (P.filling hL hP).target D.part₀.map
  obtain ⟨g', K', hg'⟩ :=
    GGraph.exists_exact₁ hP'.support_subset (P'.filling hL' hP').target D.part₁.map
  obtain ⟨q, F₀', F₁', ha, hc, ha', hc'⟩ := exists_pasted F₀ F₁ D.isCompl_range.sup_eq_top (by
      rw [D.points_eq]
      rintro _ (h | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact (ColouredXGraph.boundaryPoints_subset_of_disjointUnion D.toManifoldUnion h).imp
          (image_mono subset_union_left ·) (image_mono subset_union_left ·)
      · exact .inl ⟨q, .inr hq, rfl⟩
      · exact .inr ⟨q, .inr hq, rfl⟩)
    ⟨K.toHomotopy, fun t w hw => K.eq_fst t (.inr hw)⟩
    ⟨K'.toHomotopy, fun t w hw => K'.eq_fst t (.inr hw)⟩
    fun t w v h => (disjoint_left.1 D.isCompl_range.disjoint ⟨w.1, rfl⟩ ⟨v.1, h.symm⟩).elim
  exact ⟨{
    union := D.toManifoldUnion
    target_i := fun m => Q.space.isClosedEmbedding₁.injective ((congrArg Q.target.toFun
      (hi m).symm).trans ((D.target_i.1 m).trans (D.incl₁_i _)))
    target_j := fun m => Q.space.isClosedEmbedding₁.injective ((congrArg Q.target.toFun
      (hj m).symm).trans ((D.target_j.1 m).trans (D.incl₁_j _)))
    map₀ := g
    extends₀ := hg
    map₁ := g'
    extends₁ := hg'
    map := q
    embedding₀ := F₀'
    embedding₁ := F₁'
    isCompl_arc := by
      rw [ha, ha']
      exact isCompl_range_of_bijective D.bijective_arc
    isCompl_coupon := by
      rw [hc, hc']
      exact isCompl_range_of_bijective D.bijective_coupon
    points_eq := D.points_eq }⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT
