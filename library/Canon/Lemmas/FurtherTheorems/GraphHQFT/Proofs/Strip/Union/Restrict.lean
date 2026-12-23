/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Frames
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Piece
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Sheets

/-!
# Choices on pieces of coloured cobordisms

The choices for the matrix of a coloured cobordism give choices for its pieces.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Piece.choice`: these choices.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT HQFT.StateSum
open DefectTQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- A path that ends in the components is the image of a path. -/
theorem RibbonGraph.exists_lift {V W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {u : V.W → W.W}
    (hu : IsInclusion u) {q q' : ↥Γ.supportᶜ} (γ : Path q q') {w' : ↥(Γ.comap hu).supportᶜ}
    (h : q' = Γ.offGraph hu w') : ∃ (w : ↥(Γ.comap hu).supportᶜ) (γ' : Path w w')
      (h₀ : q = Γ.offGraph hu w), γ = (γ'.map (Γ.offGraph hu).continuous).cast h₀ h := by
  have hr : ∀ t, (γ t : W.W) ∈ range u := fun t => by
    have hc : IsPreconnected (range fun t => (γ t : W.W)) :=
      isPreconnected_range (continuous_subtype_val.comp γ.continuous)
    refine hc.subset_isClopen hu.isClopen_range ⟨_, ⟨1, rfl⟩, w', ?_⟩ ⟨t, rfl⟩
    exact congrArg Subtype.val (h.symm.trans γ.target.symm)
  choose δ hδ using hr
  have hs : ∀ t, δ t ∈ (Γ.comap hu).supportᶜ := fun t ht =>
    (γ t).2 (hδ t ▸ (Γ.mem_support_comap_iff hu _).1 ht)
  have hδ' : Continuous δ := hu.isOpenEmbedding.isEmbedding.continuous_iff.2 <| by
    rw [show u ∘ δ = fun t => (γ t : W.W) from funext hδ]
    exact continuous_subtype_val.comp γ.continuous
  have h₁ : (⟨δ 1, hs 1⟩ : ↥(Γ.comap hu).supportᶜ) = w' := Subtype.ext <| hu.injective <| by
    rw [hδ, γ.target, h]
    rfl
  refine ⟨⟨δ 0, hs 0⟩, ⟨⟨fun t => ⟨δ t, hs t⟩, hδ'.subtype_mk _⟩, rfl, h₁⟩, ?_, ?_⟩
  · exact Subtype.ext ((congrArg Subtype.val γ.source).symm.trans (hδ 0).symm)
  · exact Path.ext (funext fun t => Subtype.ext (hδ t).symm)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

section

variable [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : ColouredXGraph S φ} {g : P.mapClass.Rep} {V : HQFT.Cobordism.{0} 2} {u : V.W → P.space.W}
  {hu : IsInclusion u}

/-- The image of a class of paths from a base point. -/
def ColouredXGraph.push {p : (P.comap g hu).Point} {w' : ↥(P.comap g hu).graph.supportᶜ}
    (τ : Path.Homotopic.Quotient p.1 w') {w : ↥P.graph.supportᶜ} (h : w = P.graph.offGraph hu w') :
    Path.Homotopic.Quotient (point p).1 w :=
  (τ.map (P.graph.offGraph hu)).cast rfl h

theorem ColouredXGraph.image_push {p : (P.comap g hu).Point} {w' : ↥(P.comap g hu).graph.supportᶜ}
    (τ : Path.Homotopic.Quotient p.1 w') {w : ↥P.graph.supportᶜ} (h : w = P.graph.offGraph hu w') :
    GGraph.image g (push τ h) =
      (GGraph.image ((P.withMap g).toMappedGraph.comap hu).rep τ).cast rfl (congrArg g.1.1 h) := by
  subst h
  induction τ using Path.Homotopic.Quotient.ind with | mk τ => rfl

/-- Classes of paths from base points that end in the components are images. -/
theorem ColouredXGraph.exists_push {q : P.Point} {w : ↥P.graph.supportᶜ}
    (τ : Path.Homotopic.Quotient q.1 w) {w' : ↥(P.comap g hu).graph.supportᶜ}
    (h : w = P.graph.offGraph hu w') : ∃ (p : (P.comap g hu).Point)
      (τ' : Path.Homotopic.Quotient p.1 w'),
        (⟨_, push τ' h⟩ : Σ q : P.Point, Path.Homotopic.Quotient q.1 w) = ⟨q, τ⟩ := by
  induction τ using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨w₀, γ', h₀, hγ⟩ := P.graph.exists_lift hu γ h
  obtain ⟨q, hq⟩ := q
  dsimp only at γ h₀ hγ ⊢
  subst h₀ hγ
  exact ⟨⟨w₀, hq.imp (hu.mem_boundaryPoints _).1 id⟩, .mk γ', rfl⟩

end

variable [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C}
  [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G} {M M' L L' : ColouredSurface S φ} {U : Set L.M}
  {U' : Set L'.M} {i : M.IsoOnto L U} {i' : M'.IsoOnto L' U'}

/-- The choice at the end of a part. -/
def ColouredSurface.EndIso.Choice.comap {P : ColouredXGraph S φ} {o : Bool} {r : L.EndIso P o}
    {f : Frame L} {g : P.mapClass.Rep} {η : ∀ q, Path (g.1.1 q) x} (c : r.Choice f g η)
    {V : HQFT.Cobordism.{0} 2} {u : V.W → P.space.W} (hu : IsInclusion u)
    (e : EndMap M.toPointedClosedManifold V o) (h : ∀ m, u (e.toFun m) = r.toFun (i.toFun m))
    {a : Frame M} (ha : a.IsPart i f) : (EndIso.comap g hu i r e h).Choice a
      ((P.withMap g).toMappedGraph.comap hu).rep fun q => η (P.graph.offGraph hu q) where
  map_eq m w hw := (c.map_eq (i.offMarks m) (P.graph.offGraph hu w)
    ((congrArg u hw).trans (h m.1))).trans (ha.map_eq m)
  path_eq m w hw t := (c.path_eq (i.offMarks m) (P.graph.offGraph hu w)
    ((congrArg u hw).trans (h m.1)) t).trans (ha.path_eq m t)
  point m := (EndIso.comap g hu i r e h).point (a.point m)
  track m := (EndIso.comap g hu i r e h).track (a.track m)
  mapsTrack _ := (EndIso.comap g hu i r e h).mapsTrack_iff.2 rfl

namespace ColouredCobordism.Piece

variable {Q : ColouredCobordism L L'} (A : Q.Piece i i') {a : Frame M} {a' : Frame M'}
  {f : Frame L} {f' : Frame L'} (ha : a.IsPart i f) (ha' : a'.IsPart i' f') (d : Q.Choice f f')

/-- A stratum of the whole graph. -/
abbrev stratum {g : Q.mapClass.Rep} (e : (A.cob g).graph.Stratum) : Q.graph.Stratum :=
  Q.graph.stratum A.isInclusion e

theorem exists_track (e : (A.cob d.map).graph.Stratum) : ∃ (p : (A.cob d.map).Point)
    (τ : (A.cob d.map).Track p e), (⟨_, ColouredXGraph.push τ
      (Q.graph.offGraph_copy A.isInclusion e).symm⟩ : Σ q, Q.Track q (A.stratum e)) =
        ⟨_, d.track (A.stratum e)⟩ :=
  ColouredXGraph.exists_push _ _

/-- **The choices on a piece.** -/
def choice : (A.cob d.map).Choice a a' where
  map := ((Q.withMap d.map).toMappedGraph.comap A.isInclusion).rep
  path q := d.path (Q.graph.offGraph A.isInclusion q)
  source := d.source.comap A.isInclusion A.source A.map_source ha
  target := d.target.comap A.isInclusion A.target A.map_target ha'
  point e := (A.exists_track d e).choose
  track e := (A.exists_track d e).choose_spec.choose
  path_copy e := by
    have h := congrArg (fun s : Σ q, Q.Track q (A.stratum e) => GGraph.image d.map s.2)
      (A.exists_track d e).choose_spec.choose_spec
    have key : ∀ {q q' : ↥Q.graph.supportᶜ} (hq : q' = q)
        {τ : Path.Homotopic.Quotient x (d.map.1.1 q)}
        {τ' : Path.Homotopic.Quotient x (d.map.1.1 q')}
        (_ : τ'.cast rfl (congrArg d.map.1.1 hq.symm) = τ) (_ : .mk (d.path q) = τ.symm),
          .mk (d.path q') = τ'.symm := by
      rintro q _ rfl _ τ' rfl h
      simpa using h
    exact key (Q.graph.offGraph_copy A.isInclusion e)
      ((ColouredXGraph.image_push _ _).symm.trans h) (d.path_copy (A.stratum e))
  strips := .refl _
  strips_eq _ _ _ := rfl
  rises := d.rises ∘ RibbonGraph.mapFlank fun r => Q.graph.partArc _ r

end ColouredCobordism.Piece

end FurtherTheory.GraphHQFT

end
