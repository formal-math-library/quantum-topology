/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddedColours
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ChoiceIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Piece
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.RestrictIso

/-!
# Pieces of isomorphic cobordisms

An isomorphism of coloured cobordisms carries pieces to pieces.  Hence both parts of a disjoint
union are isomorphic to pieces of every isomorphic cobordism.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.IsPartOf`: an end of an embedded graph is a part
  of an end of the large graph.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Piece.exists_piece`: pieces are carried to pieces.
* `FurtherTheory.GraphHQFT.ColouredCobordism.DisjointUnion.exists_piece`: both parts of a disjoint
  union are pieces.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- An inclusion of components, followed by an isomorphism of `G`-graphs. -/
theorem IsInclusion.trans_iso {V : HQFT.Cobordism.{0} 2} {Q Q' : GGraph X x} {j : V.W → Q.space.W}
    (hj : IsInclusion j) (Φ : Q.Iso Q') : IsInclusion (Φ.toDiffeomorph ∘ j) where
  isLocalDiffeomorph v := (hj.isLocalDiffeomorph v).comp _ _ (Φ.toDiffeomorph.isLocalDiffeomorph _)
  injective := Φ.toDiffeomorph.injective.comp hj.injective
  isPreserving := Φ.isPreserving.comp hj.isPreserving
    (Φ.toDiffeomorph.mdifferentiable (by simp)) (hj.isLocalDiffeomorph.mdifferentiable (by simp))
  mem_boundaryPoints v := by
    rw [← hj.mem_boundaryPoints, ← Φ.image_boundaryPoints]
    exact Φ.toDiffeomorph.injective.mem_set_image

/-- The inclusion of the first part of a disjoint union. -/
theorem IsInclusion.of_disjointUnion {W₁ W₂ W : XCobordism.{0} X x 2} (D : W₁.DisjointUnion W₂ W) :
    IsInclusion (V := W₁.toCobordism) (W := W.toCobordism) D.i where
  isLocalDiffeomorph := D.isLocalDiffeomorph_i
  injective := D.injective_i
  isPreserving := D.isPreserving_i
  mem_boundaryPoints := ColouredXGraph.mem_boundaryPoints_disjointUnion D

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M L : ColouredSurface S φ} {U : Set L.M} {o : Bool} {P Q : ColouredXGraph S φ}

variable {g₀ : P.mapClass.Rep} {g : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {E : (P.withMap g₀).toMappedGraph.Embedding (Q.withMap g).toMappedGraph j}
  {hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support}
  {hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points}

/-- The end `r` of an embedded graph is **the part `i` of the end `s`** of the large graph. -/
def IsPartOf (r : M.EndIso P o) (s : L.EndIso Q o) (i : M.IsoOnto L U)
    (w : Isomorphism (P := P.withMap g₀) (Q := Q.withMap g) E hs hp) : Prop :=
  (∀ m, s.toFun (i.toFun m) = j (r.toFun m)) ∧ ∀ {p : M.Point} {a : M.marks} (γ : M.Track p a)
    (ha : (s.tip (i.mark a)).1 = E.arc (r.tip a).1) (hτ hτ'), i.colourIso γ _ rfl ≪≫
      s.colourIso (i.track γ) (E.track hs hp (r.track γ) ha) hτ' =
        r.colourIso γ (r.track γ) hτ ≪≫ (isoAlong E hs hp w.iso (r.track γ) ha rfl).symm

section

variable {r : M.EndIso P o} {s : L.EndIso Q o} {i : M.IsoOnto L U}
  (h : ∀ m, s.toFun (i.toFun m) = j (r.toFun m))

variable (E) in
include E h in
/-- The end of an arc at a marked point of an embedded graph. -/
theorem tip_mark (a : M.marks) : s.tip (i.mark a) = Prod.map E.arc id (r.tip a) :=
  Q.graph.end_injective ((s.toFun_mark (i.mark a)).symm.trans ((h a).trans
    ((congrArg j (r.toFun_mark a)).trans (E.arc_eq _ _ (RibbonGraph.end_mem_box _)).symm)))

include h in
/-- A track of a marked point determines tracks of arcs in an embedded graph and in the large
one. -/
theorem mapsTrack_embedding {p : M.Point} {a : M.marks} {γ : M.Track p a} {q : P.Point}
    {τ : P.Track q (.inl (r.tip a).1)} (hτ : MarkedSurface.MapsTrack r.toFun γ τ)
    (ha : (s.tip (i.mark a)).1 = E.arc (r.tip a).1) :
    MarkedSurface.MapsTrack s.toFun (i.track γ) (E.track hs hp τ ha) := by
  obtain ⟨δ, δ', t, ht, rfl, rfl, h₁, h₂⟩ := hτ
  have hm {w} (hw : w ∈ P.graph.above (.inl (r.tip a).1)) :
      j w ∈ Q.graph.above (.inl (s.tip (i.mark a)).1) := by
    rw [ha]
    exact E.mem_above hw
  exact ⟨i.arrival δ, (δ'.map (E.onComplement hs).continuous).cast rfl (E.copy_arc hs ha), t, ht,
    rfl, rfl, fun s hs => (congrArg j (h₁ s hs)).trans (h _).symm, fun s hs =>
      ⟨hm (h₂ s hs).1, fun hs' => mem_of_eq_of_mem (h _) (hm ((h₂ s hs).2 hs'))⟩⟩

end

/-- The ends of the graph on some components are parts of the ends. -/
theorem isPartOf_comap {V : HQFT.Cobordism.{0} 2} (g : Q.mapClass.Rep) {u : V.W → Q.space.W}
    (hu : IsInclusion u) (i : M.IsoOnto L U) (s : L.EndIso Q o)
    (e : EndMap M.toPointedClosedManifold V o) (h : ∀ m, u (e.toFun m) = s.toFun (i.toFun m)) :
    (EndIso.comap g hu i s e h).IsPartOf (P := Q.comap g hu)
      (g₀ := ((Q.withMap g).toMappedGraph.comap hu).rep) s i
        ((Q.inclusion g hu).isomorphismColouring ((Q.withMap g).mem_support_comap hu)
          ((Q.withMap g).mem_points_comap hu)) := by
  refine ⟨fun m => (h m).symm, fun γ ha hτ hτ' => ?_⟩
  have e := (Q.inclusion g hu).isoAlong_refl ((Q.withMap g).mem_support_comap hu)
    ((Q.withMap g).mem_points_comap hu) ((EndIso.comap g hu i s e h).track γ) ha rfl
  have aux : ∀ {A₀ A₁ A₂ A₃ : C} (a : A₀ ≅ A₁) (b : A₁ ≅ A₂) {c c' : A₂ ≅ A₃} (_ : c' = c),
      a ≪≫ b = (a ≪≫ b ≪≫ c) ≪≫ c'.symm := by
    rintro A₀ A₁ A₂ A₃ a b c _ rfl
    rw [Iso.trans_assoc, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  exact aux _ _ e

end ColouredSurface.EndIso

section Restrict

variable {P Q Q' : ColouredXGraph S φ} {g₀ : P.mapClass.Rep} {g : Q.mapClass.Rep}
  {j : P.space.W → Q.space.W}
  {E : (P.withMap g₀).toMappedGraph.Embedding (Q.withMap g).toMappedGraph j}
  {hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support}
  {hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points}
  (w : Isomorphism (P := P.withMap g₀) (Q := Q.withMap g) E hs hp) (g' : Q'.mapClass.Rep)
  {u : P.space.W → Q'.space.W} (hu : IsInclusion u) {Φ : Q.Iso Q'}
  (H : ∀ w, u w = Φ.toDiffeomorph (j w)) {f : P.toXGraph.Iso (Q'.comap g' hu).toXGraph}
  (hf : ∀ w, f.toDiffeomorph w = w)

/-- The isomorphism of an embedded graph with the graph on the components that it makes up. -/
def Isomorphism.isoComap : P.Iso (Q'.comap g' hu) :=
  w.restrict ((Q'.inclusion g' hu).isomorphismColouring ((Q'.withMap g').mem_support_comap hu)
    ((Q'.withMap g').mem_points_comap hu)) Φ (f := f) fun w => (congrArg u (hf w)).trans (H w)

variable {M L : ColouredSurface S φ} {U : Set L.M} {o : Bool}

/-- The isomorphism with the graph on the components carries the ends. -/
theorem ColouredSurface.EndIso.IsPartOf.carries_isoComap {r : M.EndIso P o} {s : L.EndIso Q o}
    {s' : L.EndIso Q' o} {i : M.IsoOnto L U} (h₁ : r.IsPartOf s i w)
    (h₂ : s.Carries s' (.refl L rfl) Φ.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = Φ.colourIso hr τ τ' h)
    {e : EndMap M.toPointedClosedManifold P.space o} (he : ∀ m, e.toFun m = r.toFun m)
    (h₃ : ∀ m, u (e.toFun m) = s'.toFun (i.toFun m)) :
    r.Carries (.comap g' hu i s' e h₃) (.refl M rfl) (w.isoComap g' hu H hf).toDiffeomorph
      fun _ _ _ _ τ τ' k => ∃ hr h, k = (w.isoComap g' hu H hf).colourIso hr τ τ' h := by
  refine carries_iff.2 ⟨fun m => (he m).trans (hf _).symm, fun {p a} γ hr hm => ?_⟩
  let F' := Q'.inclusion g' hu
  let hs' := (Q'.withMap g').mem_support_comap hu
  let hp' := (Q'.withMap g').mem_points_comap hu
  let s₁ : M.EndIso (Q'.comap g' hu) o := .comap g' hu i s' e h₃
  have ha : (s.tip (i.mark a)).1 = E.arc (r.tip a).1 := congrArg Prod.fst (tip_mark E h₁.1 a)
  have ha' := tip_eq_partArc g' hu i s' e h₃ a
  have hτ : MarkedSurface.MapsTrack r.toFun γ (r.track γ) := r.mapsTrack_iff.2 rfl
  have hτ' := mapsTrack_comap g' hu i s' e h₃ γ (s₁.track γ) (s₁.mapsTrack_iff.2 rfl)
  have hm' := E.mapsTrack_track F' hs hp hs' hp' (fun w => (congrArg u (hf w)).trans (H w)) hm ha
    ha'
  have hr' := (Sum.inl_injective (Φ.map_eq_of_mapsTrack hm')).symm
  have e₂ := Carries.colourIso_eq h₂ (i.track γ) (mapsTrack_embedding h₁.1 hτ ha) hτ' hr' hm'
  have e₃ := w.isoAlong_trans_restrictIso (F'.isomorphismColouring hs' hp') Φ
    (fun w => (congrArg u (hf w)).trans (H w)) hm ha ha' rfl rfl hr' hm'
  have e₄ := F'.isoAlong_refl hs' hp' (s₁.track γ) ha' rfl
  have aux : ∀ {A₀ A₁ A₂ A₃ B₀ B₁ : C} {a : A₀ ≅ A₁} {b : A₁ ≅ A₂} {b' : A₁ ≅ A₃} {c : A₂ ≅ A₃}
      {d : A₀ ≅ B₀} {k : A₂ ≅ B₀} {l : A₃ ≅ B₁} {m : B₀ ≅ B₁} (_ : a ≪≫ b = d ≪≫ k.symm)
      (_ : b' = b ≪≫ c) (_ : l ≪≫ m.symm = c.symm ≪≫ k), a ≪≫ b' ≪≫ l = d ≪≫ m := by
    rintro A₀ A₁ A₂ A₃ B₀ B₁ a b _ c d k l m h₁ rfl h₃
    have h₄ : l = c.symm ≪≫ k ≪≫ m := by
      rw [← Iso.trans_assoc, ← h₃, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
    rw [h₄, Iso.trans_assoc, Iso.self_symm_id_assoc, ← Iso.trans_assoc, h₁, Iso.trans_assoc,
      Iso.symm_self_id_assoc]
  exact aux (h₁.2 γ ha hτ _) e₂ ((congrArg (· ≪≫ _) e₄).symm.trans e₃)

end Restrict

namespace ColouredXGraph.Part

variable {P Q : ColouredXGraph S φ} {g : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  (F : P.Part Q g j) (hj : IsInclusion j)

/-- A part on some components is embedded: no arc is shortened. -/
def toEmbedding : (P.withMap F.map).Embedding (Q.withMap g) j where
  isClosedEmbedding := ⟨hj.isOpenEmbedding.isEmbedding, hj.isClopen_range.1⟩
  contMDiff := hj.isLocalDiffeomorph.contMDiff
  isPreserving := hj.isPreserving
  arc := F.arc
  coupon := F.coupon
  legs_eq := F.isPart.legs_eq
  arc_eq r p hp := by
    obtain ⟨t, -, e, rfl | ⟨e', h, h', -⟩⟩ := F.isPart.2.2.1 r p hp
    exacts [e, ((𝓡∂ (2 + 1)).disjoint_interior_boundary.ne_of_mem h'
      ((hj.mem_boundary_iff _).2 h) rfl).elim]
  coupon_eq c p hp := F.isPart.2.1 c hp
  map_eq := F.isPart.2.2.2
  iso := F.colourIso
  iso_left := F.colourIso_detour
  iso_right := F.colourIso_detour'
  hom_natural := F.hom_eq

/-- The ends of a part on some components are parts of the ends. -/
theorem isPartOf (hs hp) {M L : ColouredSurface S φ} {U : Set L.M} {o : Bool} {r : M.EndIso P o}
    {s : L.EndIso Q o} {i : M.IsoOnto L U} (H : r.Carries s i j F.Keeps) :
    r.IsPartOf s i ((F.toEmbedding hj).toIsomorphism hs hp) := by
  refine ⟨H.1, fun γ ha hτ hτ' => ?_⟩
  let E := F.toEmbedding hj
  exact H.2 γ (r.track γ) hτ _ hτ'
    (isoAlong E.toGraphEmbedding hs hp (E.isoTrack hs hp) (r.track γ) ha rfl).symm
      ⟨ha, E.differsBy_track hs hp (r.track γ) ha, (E.isoAlong_isoTrack hs hp _ ha rfl _).symm⟩

end ColouredXGraph.Part

namespace ColouredCobordism

variable {M M' N N' L L' : ColouredSurface S φ} {P : ColouredCobordism M M'}
  {P' : ColouredCobordism N N'} {Q Q' : ColouredCobordism L L'}

section Piece

variable {U : Set L.M} {U' : Set L'.M} {i : M.IsoOnto L U} {i' : M'.IsoOnto L' U'}
  {Φ : Q.toColouredXGraph.Iso Q'.toColouredXGraph} (H : Q.CarriesEnds Q' Φ.toDiffeomorph
    fun _ _ _ _ τ τ' g => ∃ hr h, g = Φ.colourIso hr τ τ' h)

include H

/-- A cobordism that makes up some components of another one is isomorphic to a piece of every
isomorphic one. -/
theorem exists_piece_of_isPartOf {g₀ : P.mapClass.Rep} {g : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} (hj : IsInclusion j)
    {E : (P.withMap g₀).toMappedGraph.Embedding (Q.withMap g).toMappedGraph j}
    (hs : ∀ e, Q.graph.InPart (range j) e → ∃ e', E.stratum e' = e) (hp : j ⁻¹' Q.points = P.points)
    {w : Isomorphism (P := P.withMap g₀) (Q := Q.withMap g) E (E.mem_support_of_inPart hj hs)
      (hj.mem_points (P := (P.withMap g₀).toMappedGraph) (Q := (Q.withMap g).toMappedGraph) hp)}
    (h₀ : P.source.IsPartOf Q.source i w) (h₁ : P.target.IsPartOf Q.target i' w) :
    ∃ A : Q'.Piece i i', range A.map = Φ.toDiffeomorph '' range j ∧
      ∀ g, ∃ F : P.toColouredXGraph.Iso (A.cob g).toColouredXGraph,
        P.CarriesEnds (A.cob g) F.toDiffeomorph
          fun _ _ _ _ τ τ' k => ∃ hr h, k = F.colourIso hr τ τ' h := by
  have hu := hj.trans_iso Φ.toGraphIso
  let A : Q'.Piece i i' :=
    { space := P.space
      map := Φ.toDiffeomorph ∘ j
      isInclusion := hu
      source := ⟨P.source.toDiffeomorph, P.source.isPreserving, P.source.image_basepoints⟩
      target := ⟨P.target.toDiffeomorph, P.target.isPreserving, P.target.image_basepoints⟩
      map_source := fun m =>
        (congrArg Φ.toDiffeomorph (h₀.1 m)).symm.trans (H.1.1 (i.toFun m)).symm
      map_target := fun m =>
        (congrArg Φ.toDiffeomorph (h₁.1 m)).symm.trans (H.2.1 (i'.toFun m)).symm }
  refine ⟨A, range_comp Φ.toDiffeomorph j, fun g => ?_⟩
  obtain ⟨f, hf⟩ := E.exists_isoComap (Q' := (Q'.withMap g).toMappedGraph) hj hs hp Φ.toGraphIso hu
    fun _ => rfl
  exact ⟨w.isoComap g hu (fun _ => rfl) hf,
    h₀.carries_isoComap w g hu _ hf H.1 (fun _ => rfl) A.map_source,
    h₁.carries_isoComap w g hu _ hf H.2 (fun _ => rfl) A.map_target⟩

/-- **A piece of a coloured cobordism** is isomorphic to one of every isomorphic cobordism. -/
theorem Piece.exists_piece (A : Q.Piece i i') (g : Q.mapClass.Rep) :
    ∃ B : Q'.Piece i i', range B.map = Φ.toDiffeomorph '' range A.map ∧
      ∀ g', ∃ F : (A.cob g).toColouredXGraph.Iso (B.cob g').toColouredXGraph,
        (A.cob g).CarriesEnds (B.cob g') F.toDiffeomorph
          fun _ _ _ _ τ τ' k => ∃ hr h, k = F.colourIso hr τ τ' h := by
  refine exists_piece_of_isPartOf H (P := A.cob g) (g := g)
    (g₀ := ((Q.withMap g).toMappedGraph.comap A.isInclusion).rep)
      (E := Q.inclusion g A.isInclusion) A.isInclusion (fun e he => ?_) rfl
        (ColouredSurface.EndIso.isPartOf_comap g A.isInclusion i Q.source A.source A.map_source)
          (ColouredSurface.EndIso.isPartOf_comap g A.isInclusion i' Q.target A.target A.map_target)
  obtain ⟨w, hw⟩ :=
    (Q.graph.thick_mem_iff A.isInclusion.isClopen_range RibbonGraph.mid_mem_box).2 he
  obtain ⟨e', he', -⟩ := Q.graph.exists_thick_eq A.isInclusion RibbonGraph.mid_mem_box hw.symm
  exact ⟨e', he'⟩

end Piece

namespace DisjointUnion

variable {D₀ : M.DisjointUnion N L} {D₁ : M'.DisjointUnion N' L'} (D : DisjointUnion D₀ D₁ P P' Q)

/-- The disjoint union of coloured cobordisms in the other order. -/
def symm : DisjointUnion D₀.symm D₁.symm P' P Q where
  toManifoldUnion := D.toManifoldUnion.symm
  unionMap := D.unionMap
  part₀ := D.part₁
  part₁ := D.part₀
  bijective_arc := Sum.elim_swap ▸ D.bijective_arc.comp (Equiv.sumComm _ _).bijective
  bijective_coupon := Sum.elim_swap ▸ D.bijective_coupon.comp (Equiv.sumComm _ _).bijective
  points_eq := D.points_eq.trans (union_comm _ _)
  source_i := D.source_j
  source_j := D.source_i
  target_i := D.target_j
  target_j := D.target_i

include D

/-- The strata on the components of the first part are those of the first part. -/
theorem exists_inPart {e : Q.graph.Stratum} (he : Q.graph.InPart (range D.i) e) :
    ∃ e', Sum.map D.part₀.arc D.part₀.coupon e' = e := by
  let E := (D.part₁.toEmbedding (.of_disjointUnion D.toManifoldUnion.symm)).toGraphEmbedding
  have h (e') (h' : e = E.stratum e') : False := by
    subst h'
    exact D.isCompl_range.disjoint.ne_of_mem he ⟨_, rfl⟩ (E.thick_eqOn e' RibbonGraph.mid_mem_box)
  cases e with
  | inl a =>
    obtain ⟨a₀ | a₁, rfl⟩ := D.bijective_arc.surjective a
    exacts [⟨.inl a₀, rfl⟩, (h (.inl a₁) rfl).elim]
  | inr c =>
    obtain ⟨c₀ | c₁, rfl⟩ := D.bijective_coupon.surjective c
    exacts [⟨.inr c₀, rfl⟩, (h (.inr c₁) rfl).elim]

theorem preimage_points : D.i ⁻¹' Q.points = P.points := by
  refine Subset.antisymm (fun p hp => ?_) fun p hp => D.points_eq.ge (.inl ⟨p, hp, rfl⟩)
  rcases D.points_eq.subset hp with ⟨q, hq, h⟩ | ⟨q, -, h⟩
  exacts [D.injective_i h ▸ hq, (D.isCompl_range.disjoint.ne_of_mem ⟨p, rfl⟩ ⟨q, h⟩ rfl).elim]

/-- The first part of a disjoint union is isomorphic to a piece of every isomorphic cobordism. -/
theorem exists_piece_left {Φ : Q.toColouredXGraph.Iso Q'.toColouredXGraph}
    (H : Q.CarriesEnds Q' Φ.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = Φ.colourIso hr τ τ' h) :
    ∃ A : Q'.Piece D₀.i D₁.i, range A.map = Φ.toDiffeomorph '' range D.i ∧
      ∀ g, ∃ F : P.toColouredXGraph.Iso (A.cob g).toColouredXGraph,
        P.CarriesEnds (A.cob g) F.toDiffeomorph
          fun _ _ _ _ τ τ' k => ∃ hr h, k = F.colourIso hr τ τ' h :=
  have hj : IsInclusion (V := P.space) (W := Q.space) D.i := .of_disjointUnion D.toManifoldUnion
  exists_piece_of_isPartOf H (E := (D.part₀.toEmbedding hj).toGraphEmbedding) hj
    (fun _ he => D.exists_inPart he) D.preimage_points (D.part₀.isPartOf hj _ _ D.source_i)
      (D.part₀.isPartOf hj _ _ D.target_i)

end DisjointUnion

end ColouredCobordism

/-- **Both parts of a disjoint union** are isomorphic to complementary pieces of every isomorphic
cobordism. -/
theorem ColouredCobordism.DisjointUnion.exists_piece {X : Type v'} [TopologicalSpace X] {x : X}
    {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C}
    [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
    {φ : FundamentalGroup.Concat X x ≃* G} {M M' N N' L L' : ColouredSurface S φ}
    {D₀ : M.DisjointUnion N L} {D₁ : M'.DisjointUnion N' L'} {P : ColouredCobordism M M'}
    {P' : ColouredCobordism N N'} {Q Q' : ColouredCobordism L L'} (D : DisjointUnion D₀ D₁ P P' Q)
    (h : Q.Same Q') :
    ∃ (A : Q'.Piece D₀.i D₁.i) (B : Q'.Piece D₀.j D₁.j), IsCompl (range A.map) (range B.map) ∧
      ∀ g, P.Same (A.cob g) ∧ P'.Same (B.cob g) := by
  obtain ⟨Φ, H⟩ := h
  obtain ⟨A, hA, H₁⟩ := D.exists_piece_left H
  obtain ⟨B, hB, H₂⟩ := D.symm.exists_piece_left H
  refine ⟨A, B, ?_, fun g => ⟨H₁ g, H₂ g⟩⟩
  rw [hA, hB, ← eq_compl_iff_isCompl]
  exact (congrArg (Φ.toDiffeomorph '' ·) D.isCompl_range.eq_compl).trans
    (image_compl_eq Φ.toDiffeomorph.toEquiv.bijective)

end FurtherTheory.GraphHQFT

end
