/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Embedding

/-!
# Embedded graphs and homotopies of their maps

The maps of an embedded `G`-graph and of the whole one can be moved together: the elements by which
tracks differ stay the same, so the colours are carried as before.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.image_eq_trans_evalAt`: the image of a track under the other map.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.moved`: the embedding for the other maps.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph

variable {P Q : GGraph X x} {g g' : P.mapClass.Rep} {h h' : Q.mapClass.Rep}

/-- A homotopy that is constant in the base points stays in the homotopy class. -/
def movedRep (g : P.mapClass.Rep) {f : C(↥P.graph.supportᶜ, X)} {A : Set ↥P.graph.supportᶜ}
    (L : g.1.1.HomotopyRel f A) (hA : Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points) ⊆ A) :
    P.mapClass.Rep :=
  ⟨⟨f, fun w hw => (L.fst_eq_snd (hA hw)).symm.trans (g.1.2 w hw)⟩,
    have h : f.HomotopicRel g.1.1 (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) :=
      ⟨L.symm.toHomotopy, fun t _ hw => L.symm.eq_fst t (hA hw)⟩
    (Quotient.sound h).trans g.2⟩

/-- A homotopy that fixes the start of a path carries it to the path followed by the homotopy. -/
theorem image_eq_trans_evalAt (H : g.1.1.Homotopy g'.1.1) {p : P.Point} (hp : ∀ t, H (t, p.1) = x)
    {w : ↥P.graph.supportᶜ} (γ : Path.Homotopic.Quotient p.1 w) :
    image g' γ = (image g γ).trans (.mk (H.evalAt w)) := by
  have key : ∀ {a a' b b' : X} (h : x = a) (h' : x = a') (e : Path a a') (_ : ∀ t, e t = x)
      (q : Path a b) (q' : Path a' b') (s : Path b b') (_ : (q.trans s).Homotopic (e.trans q')),
      (Path.Homotopic.Quotient.mk q').cast h' rfl =
        ((Path.Homotopic.Quotient.mk q).cast h rfl).trans (.mk s) := by
    rintro _ _ b b' rfl rfl e he q q' s hs
    obtain rfl : e = .refl x := Path.ext (funext he)
    exact (Path.Homotopic.Quotient.eq.2 (hs.trans ⟨Path.Homotopy.reflTrans q'⟩)).symm
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact key _ _ (H.evalAt p.1) hp _ _ _ (Path.Homotopic.map_trans_evalAt H γ)

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

/-- Tracks differ by the same element for other maps if the homotopies agree at their ends. -/
theorem DiffersBy.moved (K : g.1.1.HomotopyRel g'.1.1
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)))
    (H : h.1.1.HomotopyRel h'.1.1 (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)))
    {q : Q.Point} {w' : ↥Q.graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 w'} {p : P.Point}
    {w : ↥P.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w} (hw : ∀ t, H (t, w') = K (t, w))
    {a : G} (ha : DiffersBy φ h g γ' γ a) : DiffersBy φ h' g' γ' γ a := by
  have aux : ∀ {y y' z z' : X} (h : y = y') (α' : Path.Homotopic.Quotient x y')
      (α : Path.Homotopic.Quotient x y) (δ' : Path y' z') (δ : Path y z) (_ : ∀ s, δ' s = δ s)
      (hz : z = z'), (α'.trans (.mk δ')).trans ((α.trans (.mk δ)).symm.cast hz.symm rfl) =
        α'.trans (α.symm.cast h.symm rfl) := by
    rintro y _ z _ rfl α' α δ' δ hδ rfl
    obtain rfl : δ' = δ := Path.ext (funext hδ)
    have hs : (α.trans (.mk δ')).symm = (Path.Homotopic.Quotient.mk δ').symm.trans α.symm := by
      induction α using Path.Homotopic.Quotient.ind with | mk α =>
      exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm α δ')
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl, hs,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (.mk δ'),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨e, rfl⟩ := ha
  have hz : g'.1.1 w = h'.1.1 w' :=
    (K.apply_one w).symm.trans ((hw 1).symm.trans (H.apply_one w'))
  refine ⟨hz, congrArg (fun t => φ (.op (FundamentalGroup.fromPath t))) ?_⟩
  rw [image_eq_trans_evalAt K.toHomotopy fun t => (K.eq_fst t p.2).trans (g.1.2 _ p.2),
    image_eq_trans_evalAt H.toHomotopy fun t => (H.eq_fst t q.2).trans (h.1.2 _ q.2)]
  exact aux e _ _ (H.toHomotopy.evalAt w') (K.toHomotopy.evalAt w) hw hz

end GGraph

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Moved

variable {P Q : ColouredXGraph S φ} {g g' : P.mapClass.Rep} {h h' : Q.mapClass.Rep}
  {j : P.space.W → Q.space.W} (F : (P.withMap g).Embedding (Q.withMap h) j)
  (K : g.1.1.HomotopyRel g'.1.1 (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)))
  (H : h.1.1.HomotopyRel h'.1.1 (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)))
  (hj : ∀ t (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = j w →
    H (t, w') = K (t, w))

include F K H hj in
/-- Tracks of corresponding strata differ by the same element for both pairs of maps. -/
theorem ColouredMappedGraph.Embedding.differsBy_of_moved {e' : Q.graph.Stratum}
    {e : P.graph.Stratum} (he : e' = F.toGraphEmbedding.stratum e) {q : Q.Point}
    {γ' : Q.Track q e'} {p : P.Point} {γ : P.Track p e} {a : G}
    (ha : GGraph.DiffersBy φ h' g' γ' γ a) : GGraph.DiffersBy φ h g γ' γ a := by
  subst he
  exact ha.moved K.symm H.symm fun t => hj _ _ _ (F.toGraphEmbedding.copyPoint_eq e _)

/-- **An embedded graph is embedded for other maps**, too, if the homotopies to them agree. -/
def ColouredMappedGraph.Embedding.moved : (P.withMap g').Embedding (Q.withMap h') j where
  isClosedEmbedding := F.isClosedEmbedding
  contMDiff := F.contMDiff
  isPreserving := F.isPreserving
  arc := F.arc
  coupon := F.coupon
  legs_eq := F.legs_eq
  arc_eq := F.arc_eq
  coupon_eq := F.coupon_eq
  map_eq w w' hw := (H.apply_one w').symm.trans ((hj 1 w w' hw).trans (K.apply_one w))
  iso {_ _} γ' {_ _} γ hr a ha :=
    F.iso γ' γ hr a (F.differsBy_of_moved K H hj (congrArg Sum.inl hr) ha)
  iso_left {_ _ _} β γ' γ'' hγ {_ _} γ hr a b hb ha hba := F.iso_left β γ' γ'' hγ γ hr a b hb _ _
  iso_right {_ _} γ' {_ _ _} β γ γ'' hγ hr a b hb ha hab :=
    F.iso_right γ' β γ γ'' hγ hr a b hb _ _
  hom_natural {_ _ _} γ' γ a ha := F.hom_natural γ' γ a (F.differsBy_of_moved K H hj rfl ha)

end Moved

end FurtherTheory.GraphHQFT
