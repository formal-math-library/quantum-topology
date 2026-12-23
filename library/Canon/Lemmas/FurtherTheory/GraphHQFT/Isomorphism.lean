/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp

/-!
# Isomorphisms of coloured graphs

An embedding of `G`-graphs that keeps base points and complements carries the tracks and detours of
one graph into those of the other.  An isomorphism of coloured `G`-graphs consists of isomorphisms
of the colours along corresponding tracks, and it gives an embedding.

## Main definitions

* `FurtherTheory.GraphHQFT.MappedGraph.Embedding.track`, `couponTrack`, `detour`: images of tracks
  and detours.
* `FurtherTheory.GraphHQFT.Isomorphism`: isomorphisms of the colours along corresponding tracks.
* `FurtherTheory.GraphHQFT.Isomorphism.toEmbedding`: the embedding that they give.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace MappedGraph

variable {P Q : MappedGraph X x} {j : P.space.W → Q.space.W}

theorem DiffersBy.cast {q : Q.Point} {w' w'' : ↥Q.graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient q.1 w'} {p : P.Point} {w : ↥P.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 w} {a : G} (h : DiffersBy φ γ' γ a) (hw : w'' = w') :
    DiffersBy φ (γ'.cast rfl hw) γ a := by
  subst hw
  rwa [Path.Homotopic.Quotient.cast_rfl_rfl]

theorem image_cast {q : Q.Point} {w' w'' : ↥Q.graph.supportᶜ}
    (γ' : Path.Homotopic.Quotient q.1 w') (hw : w'' = w') :
    image (γ'.cast rfl hw) = (image γ').cast rfl (congrArg Q.map hw) := by
  subst hw
  simp

/-- A path is determined by its composite with another one. -/
theorem eq_trans_symm {Y : Type*} [TopologicalSpace Y] {y y' y'' : Y}
    {β : Path.Homotopic.Quotient y y'} {γ : Path.Homotopic.Quotient y' y''}
    {γ' : Path.Homotopic.Quotient y y''} (h : β.trans γ = γ') : β = γ'.trans γ.symm := by
  rw [← h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

theorem map_trans_cast {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y y' y'' : Y}
    (f : C(Y, Z)) (β : Path.Homotopic.Quotient y y') (γ : Path.Homotopic.Quotient y' y'') {z : Z}
    (h : z = f y'') : (β.map f).trans ((γ.map f).cast rfl h) = ((β.trans γ).map f).cast rfl h := by
  subst h
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact congrArg Path.Homotopic.Quotient.mk (β.map_trans γ f.continuous).symm

namespace Embedding

variable (F : P.Embedding Q j) (hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support)
  (hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points)

/-- The map of the complements. -/
def onComplement : C(↥P.graph.supportᶜ, ↥Q.graph.supportᶜ) where
  toFun w := ⟨j w, fun h => w.2 (hs _ h)⟩
  continuous_toFun :=
    (F.isClosedEmbedding.continuous.comp continuous_subtype_val).subtype_mk _

/-- The image of a base point. -/
def point (p : P.Point) : Q.Point :=
  ⟨F.onComplement hs p.1, hp _ p.2⟩

theorem copy_arc {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = F.arc r) :
    Q.graph.copy (.inl r') = F.onComplement hs (P.graph.copy (.inl r)) := by
  subst hr
  exact Subtype.ext (F.copyPoint_eq (.inl r) _)

/-- The image of a track of an arc. -/
def track {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) {r' : Fin Q.graph.arcs}
    (hr : r' = F.arc r) : Q.Track (F.point hs hp p) (.inl r') :=
  (γ.map (F.onComplement hs)).cast rfl (F.copy_arc hs hr)

/-- The image of a track of a coupon. -/
def couponTrack {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    Q.Track (F.point hs hp p) (.inr (F.coupon c)) :=
  (γ.map (F.onComplement hs)).cast rfl (Subtype.ext (F.copyPoint_eq (.inr c) _))

/-- The image of a detour. -/
def detour {p q : P.Point} (β : P.Detour p q) : Q.Detour (F.point hs hp p) (F.point hs hp q) :=
  β.map (F.onComplement hs)

theorem elem_detour {p q : P.Point} (β : P.Detour p q) :
    GGraph.elem φ (F.detour hs hp β) = GGraph.elem φ β := by
  rw [elem_eq, elem_eq]
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  exact congrArg (fun t => φ (.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk t))))
    (Path.ext (funext fun s => F.map_eq _ _ rfl))

theorem image_map {p : P.Point} {w : ↥P.graph.supportᶜ} (γ : Path.Homotopic.Quotient p.1 w) :
    image (p := F.point hs hp p) (γ.map (F.onComplement hs)) =
      (image γ).cast rfl (F.map_eq _ _ rfl) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => F.map_eq _ _ rfl))

theorem image_track {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r))
    {r' : Fin Q.graph.arcs} (hr : r' = F.arc r) :
    image (F.track hs hp γ hr) = (image γ).cast rfl (F.map_arc hr) := by
  refine (image_cast (q := F.point hs hp p) _ _).trans ?_
  rw [F.image_map hs hp, Path.Homotopic.Quotient.cast_cast]

theorem image_couponTrack {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    image (F.couponTrack hs hp γ) = (image γ).cast rfl (F.map_coupon rfl) := by
  refine (image_cast (q := F.point hs hp p) _ _).trans ?_
  rw [F.image_map hs hp, Path.Homotopic.Quotient.cast_cast]

theorem detour_trans_track {p p' : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p' p)
    (γ : P.Track p (.inl r)) {r' : Fin Q.graph.arcs} (hr : r' = F.arc r) :
    (F.detour hs hp β).trans (F.track hs hp γ hr) = F.track hs hp (p := p') (β.trans γ) hr :=
  map_trans_cast _ _ _ _

/-- The tracks of the arcs of a coupon are carried along with its track. -/
theorem leg_couponTrack {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))
    (top : Bool) (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    GGraph.leg (F.couponTrack hs hp γ) top i =
      F.track hs hp (GGraph.leg γ top (i.cast (F.length_eq c top)))
        (congrArg Prod.fst (F.get_eq c top i)) := by
  refine (cast_trans _ (F.copy_arc hs (congrArg Prod.fst (F.get_eq c top i)))
    (γ.map (F.onComplement hs))
    ((P.graph.legPath c top (i.cast (F.length_eq c top))).map (F.onComplement hs).continuous) _
    fun s => Subtype.ext (F.legPath_eq c top i s)).trans ?_
  refine congrArg (fun t => Path.Homotopic.Quotient.cast t _ _) ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ _).symm

end Embedding

end MappedGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C}

/-- The isomorphisms for composite detours, with any names of the data. -/
theorem Precolouring.compIso_iso {P : GGraph X x} (u : Precolouring S φ P) {p q q' : P.Point}
    {r : Fin P.graph.arcs} {β : P.Detour p q} {δ : P.Detour q q'} {η : P.Detour p q'}
    {γ : P.Track q' (.inl r)} {γ' : P.Track q (.inl r)} {γ'' : P.Track p (.inl r)} {a b c : G}
    (h : a * b = c) (hβ hδ hη ha hb hc) :
    S.action.compIso h (u.iso β γ' γ'' hβ a ha) (u.iso δ γ γ' hδ b hb) = u.iso η γ γ'' hη c hc := by
  subst h
  obtain rfl : β.trans δ = η := (MappedGraph.eq_trans_symm (by
    rw [Path.Homotopic.Quotient.trans_assoc, hδ, hβ])).trans (MappedGraph.eq_trans_symm hη).symm
  rw [S.action.compIso_rfl]
  exact (u.iso_trans _ _ _ _ _ _ _ hβ hδ hη ha hb hc).symm

variable [RightRigidCategory C] {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}
  (F : P.toMappedGraph.Embedding Q.toMappedGraph j)
  (hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support)
  (hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points)

section Family

variable (w : ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)),
    Q.colouring.colour (F.track hs hp γ rfl) ≅ P.colouring.colour γ)

/-- The isomorphism of the colours along a track `γ` and its image `γ'`. -/
def isoAlong {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) {r' : Fin Q.graph.arcs}
    (hr : r' = F.arc r) {γ' : Q.Track (F.point hs hp p) (.inl r')}
    (h : F.track hs hp γ hr = γ') : Q.colouring.colour γ' ≅ P.colouring.colour γ := by
  subst hr h
  exact w γ

/-- The isomorphism of the objects of corresponding bases of coupons. -/
def isoBase {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (top : Bool) :
    Q.colouring.base (F.couponTrack hs hp γ) top ≅ P.colouring.base γ top :=
  tensorIso (𝟭 C) (F.length_eq c top) fun i => signedIso (𝟭 C)
    (isoAlong F hs hp w _ (congrArg Prod.fst (F.get_eq c top i))
      (F.leg_couponTrack hs hp γ top i).symm) (by rw [F.get_eq]; rfl)

end Family

/-- An isomorphism of coloured graphs along a map `j` that carries the `G`-graph `P` into `Q`:
isomorphisms `u'_{j γ} ≅ u_γ` that commute with the isomorphisms for detours and with the morphisms
of the coupons. -/
structure Isomorphism where
  /-- The isomorphism of the colours along a track and its image. -/
  iso {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) :
    Q.colouring.colour (F.track hs hp γ rfl) ≅ P.colouring.colour γ
  iso_natural {p p' : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p' p) (γ : P.Track p (.inl r))
    (γ' : P.Track p' (.inl r)) (hγ : β.trans γ = γ') (a : G) (ha : GGraph.elem φ β = a) (hγ' ha') :
    Q.colouring.iso (F.detour hs hp β) (F.track hs hp γ rfl)
        (F.track hs hp γ' rfl) hγ' a ha' ≪≫ (S.action.F a).mapIso (iso γ) =
      iso γ' ≪≫ P.colouring.iso β γ γ' hγ a ha
  hom_natural {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    Q.colouring.hom (F.couponTrack hs hp γ) ≫ (isoBase F hs hp iso γ true).hom =
      (isoBase F hs hp iso γ false).hom ≫ P.colouring.hom γ

variable {F hs hp}

namespace Isomorphism

variable (w : Isomorphism F hs hp) {q : Q.Point}

/-- The isomorphism of the colours along tracks that differ by the element `a`. -/
def trackIso {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = F.arc r) (a : G)
    (ha : MappedGraph.DiffersBy φ γ' γ a) :
    Q.colouring.colour γ' ≅ (S.action.F a).obj (P.colouring.colour γ) :=
  transIso (Functor.leftUnitor _)
    (Q.colouring.iso (γ'.trans (F.track hs hp γ hr).symm) (F.track hs hp γ hr) γ'
      (MappedGraph.trans_symm_trans _ _) a (by
        rw [MappedGraph.elem_trans_symm, F.image_track, ← ha.mul_quot (F.map_arc hr), quot_self,
          mul_one]))
    (isoAlong F hs hp w.iso γ hr rfl)

theorem trackIso_eq {r' : Fin Q.graph.arcs} {γ' : Q.Track q (.inl r')} {p : P.Point}
    {r : Fin P.graph.arcs} {γ : P.Track p (.inl r)} {hr : r' = F.arc r} {a : G}
    (ha : MappedGraph.DiffersBy φ γ' γ a)
    {γ₁ : Q.Track (F.point hs hp p) (.inl r')} (h : F.track hs hp γ hr = γ₁)
    {β : Q.Detour q (F.point hs hp p)} (hβ : β.trans γ₁ = γ') (hβa) :
    w.trackIso γ' γ hr a ha = transIso (Functor.leftUnitor _)
      (Q.colouring.iso β γ₁ γ' hβ a hβa) (isoAlong F hs hp w.iso γ hr h) := by
  subst h
  obtain rfl := MappedGraph.eq_trans_symm hβ
  rfl

theorem baseIso_trackIso {p : P.Point} {c : Fin P.graph.coupons}
    (γ' : Q.Track q (.inr (F.coupon c))) (γ : P.Track p (.inr c)) (a : G)
    (ha : MappedGraph.DiffersBy φ γ' γ a) (hβ) (hβa) (top : Bool) :
    F.baseIso w.trackIso γ' γ a ha top = transIso (Functor.leftUnitor _)
      (Q.colouring.baseIso (γ'.trans (F.couponTrack hs hp γ).symm) (F.couponTrack hs hp γ) γ'
        hβ a hβa top) (isoBase F hs hp w.iso γ top) := by
  refine Eq.trans (congrArg (tensorIso _ (F.length_eq c top)) (funext fun i => ?_))
    (tensorIso_transIso (Functor.leftUnitor (S.action.F a)) rfl (F.length_eq c top)
      (F.length_eq c top) _ _)
  refine Eq.trans (congrArg (signedIso _ · _) ?_)
    (signedIso_transIso (Functor.leftUnitor (S.action.F a)) _ _ rfl (by rw [F.get_eq]; rfl) _)
  exact w.trackIso_eq _ _ _ _

/-- An isomorphism is an embedding. -/
def toEmbedding : ColouredMappedGraph.Embedding P Q j where
  toGraphEmbedding := F
  iso := w.trackIso
  iso_left {q q' r'} β γ' γ'' hγ p r γ hr a b hb ha hba := by
    rw [← S.action.compIso_rfl]
    unfold trackIso
    rw [S.action.compIso_transIso, Q.colouring.compIso_iso]
  iso_right {q r'} γ' {p p' r} β γ γ'' hγ hr a b hb ha hab := by
    subst hr
    have h := w.iso_natural β γ γ'' hγ b hb (by rw [F.detour_trans_track, hγ])
      (by rw [F.elem_detour, hb])
    rw [← S.action.compIso_rfl]
    unfold trackIso
    rw [S.action.transIso_compIso]
    refine Eq.trans ?_ (congrArg (S.action.compIso rfl _) h)
    rw [← transIso_leftUnitor, S.action.compIso_transIso, Q.colouring.compIso_iso]
    rfl
  hom_natural {q p c} γ' γ a ha := by
    have h : (γ'.trans (F.couponTrack hs hp γ).symm).trans (F.couponTrack hs hp γ) = γ' :=
      MappedGraph.trans_symm_trans _ _
    have hβa : GGraph.elem φ (p := q) (γ'.trans (F.couponTrack hs hp γ).symm) = a := by
      rw [MappedGraph.elem_trans_symm, F.image_couponTrack, ← ha.mul_quot (F.map_coupon rfl),
        quot_self,
        mul_one]
    rw [w.baseIso_trackIso γ' γ a ha h hβa, w.baseIso_trackIso γ' γ a ha h hβa]
    exact comp_transIso_hom _ (Q.colouring.hom_natural _ _ _ h a hβa) (w.hom_natural γ)

end Isomorphism

namespace ColouredMappedGraph.Embedding

variable (E : P.Embedding Q j)

theorem compIso_iso_left {q q' : Q.Point} {r' : Fin Q.graph.arcs} (β : Q.Detour q' q)
    (γ' : Q.Track q (.inl r')) (γ'' : Q.Track q' (.inl r')) (hγ : β.trans γ' = γ'') {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = E.arc r) {a b c : G}
    (h : b * a = c) (hb : GGraph.elem φ β = b) (ha hc) :
    S.action.compIso h (Q.colouring.iso β γ' γ'' hγ b hb) (E.iso γ' γ hr a ha) =
      E.iso γ'' γ hr c hc := by
  subst h
  rw [S.action.compIso_rfl, E.iso_left β γ' γ'' hγ γ hr a b hb ha hc]

theorem compIso_iso_right {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r'))
    {p p' : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p' p) (γ : P.Track p (.inl r))
    (γ'' : P.Track p' (.inl r)) (hγ : β.trans γ = γ'') (hr : r' = E.arc r) {a b c : G}
    (h : a * b = c) (hb : GGraph.elem φ β = b) (ha hc) :
    S.action.compIso h (E.iso γ' γ'' hr a ha) (P.colouring.iso β γ γ'' hγ b hb) =
      E.iso γ' γ hr c hc := by
  subst h
  rw [S.action.compIso_rfl, E.iso_right γ' β γ γ'' hγ hr a b hb ha hc]

end ColouredMappedGraph.Embedding

end FurtherTheory.GraphHQFT
