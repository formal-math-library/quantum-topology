/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Isomorphism

/-!
# The colours of embedded graphs

If a coloured `G`-graph is embedded in another one, then its tracks have the colours of their
images, up to isomorphisms that commute with those for detours and with the morphisms of the
coupons.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.toIsomorphism`: these isomorphisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Morphisms that correspond to each other over `1` correspond to each other. -/
theorem _root_.TensorCat.GroupAction.comp_hom_of_one {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] (T : GroupAction G C) {A A' B B' : C} {i : A ≅ B}
    {i' : A' ≅ B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (h : f ≫ (transIso (F := 𝟭 C) (T.F 1).rightUnitor i' (T.unitIso.app B').symm).hom =
      (transIso (F := 𝟭 C) (T.F 1).rightUnitor i (T.unitIso.app B).symm).hom ≫ (T.F 1).map g) :
    f ≫ i'.hom = i.hom ≫ g := by
  have hn := T.unitIso.inv.naturality g
  rw [Functor.id_map] at hn
  rw [← cancel_mono (T.unitIso.inv.app B')]
  simpa [transIso, ← hn] using h

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace MappedGraph.Embedding

variable {P Q : MappedGraph X x} {j : P.space.W → Q.space.W} (F : P.Embedding Q j)
  (hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support)
  (hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points)

/-- A track of an arc and its image differ by the unit. -/
theorem differsBy_track {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r))
    {r' : Fin Q.graph.arcs} (hr : r' = F.arc r) : DiffersBy φ (F.track hs hp γ hr) γ 1 := by
  have h := differsBy_quot (φ := φ) (F.track hs hp γ hr) γ (F.map_arc hr)
  rwa [F.image_track, quot_self] at h

/-- A track of a coupon and its image differ by the unit. -/
theorem differsBy_couponTrack {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    DiffersBy φ (F.couponTrack hs hp γ) γ 1 := by
  have h := differsBy_quot (φ := φ) (F.couponTrack hs hp γ) γ (F.map_coupon rfl)
  rwa [F.image_couponTrack, quot_self] at h

end MappedGraph.Embedding

variable [RightRigidCategory C] {S : BraidedGCrossed k G C} {P Q : ColouredMappedGraph S φ}
  {j : P.space.W → Q.space.W} (E : P.Embedding Q j)
  (hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support)
  (hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points)

namespace ColouredMappedGraph.Embedding

/-- The isomorphism of the colours of a track and of its image. -/
def isoTrack {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) :
    Q.colouring.colour (E.track hs hp γ rfl) ≅ P.colouring.colour γ :=
  E.iso _ γ rfl 1 (E.differsBy_track hs hp γ rfl) ≪≫ S.action.unitIso.app _

theorem isoAlong_isoTrack {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r))
    {r' : Fin Q.graph.arcs} (hr : r' = E.arc r) {γ' : Q.Track (E.point hs hp p) (.inl r')}
    (h : E.track hs hp γ hr = γ') (h₁) :
    isoAlong E.toGraphEmbedding hs hp (E.isoTrack hs hp) γ hr h =
      E.iso γ' γ hr 1 h₁ ≪≫ S.action.unitIso.app _ := by
  subst hr h
  rfl

theorem baseIso_one {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (h)
    (top : Bool) : E.baseIso E.iso (E.couponTrack hs hp γ) γ 1 h top =
      transIso (S.action.F 1).rightUnitor
        (isoBase E.toGraphEmbedding hs hp (E.isoTrack hs hp) γ top)
          (S.action.unitIso.app (P.colouring.base γ top)).symm := by
  have hl := E.length_eq c top
  refine Eq.trans ?_ (congrArg (transIso (S.action.F 1).rightUnitor _)
    (S.action.tensorIso_unitIso fun i => P.colouring.colour (GGraph.leg γ top i)))
  refine Eq.trans ?_ (tensorIso_transIso (S.action.F 1).rightUnitor hl rfl hl _ _)
  refine congrArg (tensorIso (S.action.F 1) hl) (funext fun i => ?_)
  have he : (((Q.graph.legs (E.coupon c) top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast hl)).2 != top) := by rw [E.get_eq]; rfl
  refine Eq.trans ?_ (signedIso_transIso (S.action.F 1).rightUnitor _ _ he rfl he)
  refine congrArg (signedIso (S.action.F 1) · _) ?_
  rw [E.isoAlong_isoTrack hs hp _ _ _ (h.leg E.toGraphEmbedding top i)]
  refine Eq.trans ?_ (transIso_rightUnitor _ _).symm
  rw [Iso.trans_assoc]
  exact ((congrArg (_ ≪≫ ·) (Iso.self_symm_id _)).trans (Iso.trans_refl _)).symm

/-- **An embedded coloured graph has the colours of the large one.** -/
def toIsomorphism : Isomorphism E.toGraphEmbedding hs hp where
  iso := E.isoTrack hs hp
  iso_natural {p p' r} β γ γ' hγ a ha hγ' ha' := by
    have h := (E.differsBy_track (φ := φ) hs hp γ' rfl).mul_elem β hγ
    rw [one_mul, ha] at h
    have h₁ := E.compIso_iso_left (E.detour hs hp β) (E.track hs hp γ rfl) (E.track hs hp γ' rfl)
      hγ' γ rfl (mul_one a) ha' (E.differsBy_track hs hp γ rfl) h
    have h₂ := E.compIso_iso_right (E.track hs hp γ' rfl) β γ γ' hγ rfl (one_mul a) ha
      (E.differsBy_track hs hp γ' rfl) h
    rw [S.action.compIso_one] at h₁
    rw [S.action.one_compIso] at h₂
    exact h₁.trans h₂.symm
  hom_natural {p c} γ := by
    have h := E.hom_natural (E.couponTrack hs hp γ) γ 1 (E.differsBy_couponTrack hs hp γ)
    rw [E.baseIso_one hs hp, E.baseIso_one hs hp] at h
    exact S.action.comp_hom_of_one h

end ColouredMappedGraph.Embedding

end FurtherTheory.GraphHQFT

end
