/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Action

/-!
# Parts of isomorphic coloured graphs

If a coloured `G`-graph is a part of another one, then isomorphic coloured graphs are in the same
relation, if their boxes match.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.Iso.KeepsMiddle`: an isomorphism keeps the points above the middle
  of a stratum.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.Part.Matches.congr`: parts of isomorphic graphs.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph

/-- Only the image in the target of a path matters. -/
theorem DiffersBy.congr_left {P Q Q' : GGraph X x} {G : Type w'} [Group G]
    {φ : FundamentalGroup.Concat X x ≃* G} {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep}
    {g : P.mapClass.Rep} {p : P.Point} {v : ↥P.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 v}
    {q : Q.Point} {w : ↥Q.graph.supportᶜ} {δ : Path q.1 w} {q' : Q'.Point}
    {w' : ↥Q'.graph.supportᶜ} {δ' : Path q'.1 w'} {a : G} (ha : DiffersBy φ h g (.mk δ) γ a)
    (hδ : ∀ s, h'.1.1 (δ' s) = h.1.1 (δ s)) : DiffersBy φ h' g (.mk δ') γ a := by
  obtain ⟨e, rfl⟩ := ha
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have hw : h.1.1 w = h'.1.1 w' := by simpa using (hδ 1).symm
  refine ⟨e.trans hw, congrArg (fun t => φ (.op (FundamentalGroup.fromPath t))) ?_⟩
  exact congrArg Path.Homotopic.Quotient.mk (trans_congr
    (α := (δ'.map h'.1.1.continuous).cast (h'.1.2 q'.1 q'.2).symm rfl)
    (α' := (δ.map h.1.1.continuous).cast (h.1.2 q.1 q.2).symm rfl)
    (β := ((γ.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm rfl).symm.cast (e.trans hw).symm rfl)
    (β' := ((γ.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm rfl).symm.cast e.symm rfl)
    hδ fun _ => rfl)

/-- A part keeps the points above the middle of a stratum. -/
theorem IsPart.rise_mid {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : IsPart g h j arc coupon)
    (e : P.graph.Stratum) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Q.graph.rise (e.map arc coupon) (1 / 2, 1 / 2) z = j (P.graph.rise e (1 / 2, 1 / 2) z) := by
  cases e
  exacts [F.arc_eq_mid _ hz, F.2.1 _ ⟨by norm_num, by norm_num, hz⟩]

namespace Iso

variable {P Q : GGraph X x} (f : P.Iso Q)

/-- A map in the class of a `G`-graph as one in that of an isomorphic `G`-graph. -/
def carryRep (g : P.mapClass.Rep) : Q.mapClass.Rep :=
  ⟨g.1.comap f.symm.mapCompl f.symm.mapsTo_mapCompl, (congrArg (BasedMap.HomotopyClass.comap
    f.symm.mapCompl f.symm.mapsTo_mapCompl) g.2).trans f.symm.comap_mapClass⟩

theorem carryRep_apply (g : P.mapClass.Rep) (w : ↥P.graph.supportᶜ) :
    (f.carryRep g).1.1 (f.mapCompl w) = g.1.1 w :=
  congrArg g.1.1 (f.symmCompl_mapCompl w)

/-- The isomorphism keeps the points above the middle of a stratum. -/
def KeepsMiddle (e : P.graph.Stratum) : Prop :=
  ∀ z ∈ Icc (0 : ℝ) 1, f.toDiffeomorph (P.graph.rise e (1 / 2, 1 / 2) z) =
    Q.graph.rise (e.map f.arc f.coupon) (1 / 2, 1 / 2) z

/-- If an isomorphism keeps the points above the middle of a stratum, then the images of its tracks
are given by the images of paths. -/
theorem KeepsMiddle.exists_eq_mk {f : P.Iso Q} {e : P.graph.Stratum} {e' : Q.graph.Stratum}
    (hf : f.KeepsMiddle e) (he : e' = e.map f.arc f.coupon) {p : P.Point} {q : Q.Point}
    {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ') :
    ∃ (δ : Path p.1 (P.graph.copy e)) (δ' : Path q.1 (Q.graph.copy e')), γ = .mk δ ∧ γ' = .mk δ' ∧
      ∀ s, δ' s = f.mapCompl (δ s) := by
  subst he
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have h₁ : Q.graph.copy (e.map f.arc f.coupon) = f.mapCompl (P.graph.copy e) :=
    Subtype.ext (hf 1 (by norm_num)).symm
  let δ' : Path q.1 (Q.graph.copy (e.map f.arc f.coupon)) :=
    (δ.map f.mapCompl.continuous).cast (f.eq_of_mapsTrack h) h₁
  refine ⟨δ, δ', rfl, f.mapsTrack_unique h ?_, fun _ => rfl⟩
  refine ⟨_, _, δ, δ', .refl _, .refl _, by simp [Path.Homotopic.Quotient.mk_trans],
    by simp [Path.Homotopic.Quotient.mk_trans], fun _ => rfl, fun _ => ⟨P.graph.copy_mem_above e,
      Q.graph.copy_mem_above _⟩, (1 / 2, 1 / 2), P.graph.centre_mem_face e, 1, by norm_num,
    hf 0 (by norm_num), rfl, fun z hz => ?_⟩
  rw [hf z ⟨hz.1.le, hz.2⟩]
  exact ⟨_, ⟨⟨by norm_num, by norm_num, by constructor <;> linarith [hz.1, hz.2]⟩, hz.1⟩, rfl⟩

/-- Every track of a stratum is the image of one. -/
theorem exists_track {q : Q.Point} {e' : Q.graph.Stratum} (γ' : Q.Track q e') :
    ∃ (p : P.Point) (e : P.graph.Stratum) (γ : P.Track p e), e' = e.map f.arc f.coupon ∧
      f.MapsTrack γ γ' := by
  obtain ⟨p, hp⟩ := f.symm.exists_point q
  obtain ⟨γ, hγ⟩ := f.symm.exists_mapsTrack hp γ'
  have h := f.mapsTrack_symm_iff.1 hγ
  exact ⟨p, _, γ, (f.map_eq_of_mapsTrack h).symm, h⟩

/-- A track of an arc with the image `γ'`. -/
structure Preimage {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) where
  /-- The base point. -/
  point : P.Point
  /-- The arc. -/
  arc : Fin P.graph.arcs
  /-- The track. -/
  track : P.Track point (.inl arc)
  arc_eq : r' = f.arc arc
  mapsTrack : f.MapsTrack track γ'

variable {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r'))

instance : Nonempty (f.Preimage γ') := by
  obtain ⟨p, r | c, γ, he, h⟩ := f.exists_track γ'
  · exact ⟨⟨p, r, γ, Sum.inl_injective he, h⟩⟩
  · cases he

instance : Subsingleton (f.Preimage γ') := by
  refine ⟨?_⟩
  rintro ⟨p, r, γ, hr, h⟩ ⟨p', d, ρ, hd, h'⟩
  have h := f.mapsTrack_symm h
  have h' := f.mapsTrack_symm h'
  obtain rfl := Subtype.ext ((f.symm.eq_of_mapsTrack h).trans (f.symm.eq_of_mapsTrack h').symm)
  obtain rfl : r = d := f.arc.injective (hr.symm.trans hd)
  obtain rfl := f.symm.mapsTrack_unique h h'
  rfl

/-- Every detour is the image of one. -/
theorem exists_detour {p p' : P.Point} {q q' : Q.Point} (hp : q.1 = f.mapCompl p.1)
    (hp' : q'.1 = f.mapCompl p'.1) (β' : Q.Detour q q') :
    ∃ β : P.Detour p p', f.MapsDetour β β' := by
  have h : p.1 = f.symm.mapCompl q.1 := by rw [hp]; exact (f.symmCompl_mapCompl _).symm
  have h' : p'.1 = f.symm.mapCompl q'.1 := by rw [hp']; exact (f.symmCompl_mapCompl _).symm
  exact ⟨_, f.mapsDetour_symm_iff.1 ((f.symm.mapsDetour_iff h h').2 rfl)⟩

end Iso

end GGraph

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredXGraph.Part

variable {P P₁ Q Q₁ : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {F : P.Part Q h j} {f : P.Iso P₁} {g : Q.Iso Q₁} {j₁ : P₁.space.W → Q₁.space.W}

/-- The map `j₁` corresponds to `j` under the isomorphisms `f` and `g`, and it carries the boxes of
`P₁` to those of `Q₁` as in a part.  The isomorphism `f` keeps the middles of the strata. -/
structure Matches (F : P.Part Q h j) (f : P.Iso P₁) (g : Q.Iso Q₁)
    (j₁ : P₁.space.W → Q₁.space.W) : Prop where
  keepsMiddle : ∀ e, f.KeepsMiddle e
  apply_eq : ∀ w, j₁ (f.toDiffeomorph w) = g.toDiffeomorph (j w)
  coupon_eq : ∀ c, EqOn (Q₁.graph.coupon (g.coupon (F.coupon c)))
    (j₁ ∘ P₁.graph.coupon (f.coupon c)) box
  arc_eq : ∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1,
    Q₁.graph.arc (g.arc (F.arc r)) p = j₁ (P₁.graph.arc (f.arc r) (p.1, t, p.2.2)) ∧ (t = p.2.1 ∨
      ∃ e, P₁.graph.tip (f.arc r, e) ∈ (𝓡∂ (2 + 1)).boundary P₁.space.W ∧
        j₁ (P₁.graph.tip (f.arc r, e)) ∈ (𝓡∂ (2 + 1)).interior Q₁.space.W ∧
          |p.2.1 - level e| < 1 / 2 ∧ |t - level e| < 1 / 2)

variable (H : F.Matches f g j₁)

namespace Matches

include H

theorem eq_comp : j₁ = g.toDiffeomorph ∘ j ∘ f.toDiffeomorph.symm :=
  funext fun w => by
    rw [Function.comp_apply, Function.comp_apply, ← H.apply_eq, Diffeomorph.apply_symm_apply]

theorem image_points : g.toDiffeomorph '' (j '' P.points) = j₁ '' P₁.points := by
  rw [← f.image_points, image_image, image_image]
  exact image_congr fun w _ => (H.apply_eq w).symm

theorem isClosedEmbedding : IsClosedEmbedding j₁ := by
  rw [H.eq_comp]
  exact g.toDiffeomorph.toHomeomorph.isClosedEmbedding.comp
    (F.isClosedEmbedding.comp f.toDiffeomorph.symm.toHomeomorph.isClosedEmbedding)

theorem contMDiff : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ := by
  rw [H.eq_comp]
  exact g.toDiffeomorph.contMDiff.comp (F.contMDiff.comp f.toDiffeomorph.symm.contMDiff)

theorem isPreserving : P₁.space.orientation.IsPreserving Q₁.space.orientation j₁ := by
  rw [H.eq_comp]
  exact g.isPreserving.comp (F.isPreserving.comp (f.isPreserving.symm (by simp) _)
    (F.contMDiff.mdifferentiable (by simp)) (f.toDiffeomorph.symm.mdifferentiable (by simp)))
    (g.toDiffeomorph.mdifferentiable (by simp))
    ((F.contMDiff.comp f.toDiffeomorph.symm.contMDiff).mdifferentiable (by simp))

theorem keepsBoundary : KeepsBoundary j₁ := by
  intro w hw
  obtain ⟨w, rfl⟩ : ∃ v, f.toDiffeomorph v = w := f.toDiffeomorph.surjective w
  have hf := f.toDiffeomorph.preimage_boundary (by simp)
  have hg := g.toDiffeomorph.preimage_boundary (by simp)
  rw [H.apply_eq] at hw ⊢
  obtain ⟨h₁, h₂⟩ := F.keepsBoundary w (hg.le hw)
  refine ⟨fun v hv => ?_, ?_⟩
  · have hw : f.toDiffeomorph w ∈ (𝓡∂ (2 + 1)).boundary P₁.space.W :=
      connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩
    have h := f.toDiffeomorph.toHomeomorph.image_connectedComponentIn (hf.le hw)
    rw [← hf] at h h₁
    obtain ⟨v, hv', rfl⟩ := (h.trans (congrArg (connectedComponentIn · _)
      (image_preimage_eq _ f.toDiffeomorph.surjective))).ge hv
    exact mem_of_eq_of_mem (H.apply_eq v) (hg.ge (h₁ hv'))
  · rw [← f.image_boundaryPoints, ← g.image_boundaryPoints]
    exact g.toDiffeomorph.injective.mem_set_image.trans
      (h₂.trans f.toDiffeomorph.injective.mem_set_image.symm)

theorem mapsTo_points : MapsTo j₁ P₁.points Q₁.points := by
  rw [← f.image_points, ← g.image_points]
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨j w, F.mapsTo_points hw, (H.apply_eq w).symm⟩

theorem isPart : GGraph.IsPart (f.carryRep F.map) (g.carryRep h) j₁
    (g.arc ∘ F.arc ∘ f.arc.symm) (g.coupon ∘ F.coupon ∘ f.coupon.symm) := by
  refine ⟨fun c top => ?_, fun c => ?_, fun r => ?_, fun w w' hw => ?_⟩
  · obtain ⟨c, rfl⟩ := f.coupon.surjective c
    have he : Prod.map (g.arc ∘ F.arc ∘ f.arc.symm) id ∘ Prod.map f.arc id =
        Prod.map g.arc id ∘ (Prod.map F.arc id : _ × Bool → _) := by
      ext1 ⟨r, e⟩
      simp
    rw [f.legs_eq, List.map_map, he, ← List.map_map, ← F.isPart.legs_eq, ← g.legs_eq]
    simp
  · obtain ⟨c, rfl⟩ := f.coupon.surjective c
    simpa using H.coupon_eq c
  · obtain ⟨r, rfl⟩ := f.arc.surjective r
    simpa using H.arc_eq r
  · obtain ⟨w, rfl⟩ : ∃ v, w = f.mapCompl v := ⟨_, (f.mapCompl_symmCompl w).symm⟩
    obtain ⟨w', rfl⟩ : ∃ v, w' = g.mapCompl v := ⟨_, (g.mapCompl_symmCompl w').symm⟩
    rw [f.carryRep_apply, g.carryRep_apply]
    exact F.isPart.2.2.2 _ _ (g.toDiffeomorph.injective (hw.trans (H.apply_eq _)))

/-- The isomorphism of the larger graphs keeps the middles of the strata of the part. -/
theorem keepsMiddle_map (e : P.graph.Stratum) : g.KeepsMiddle (e.map F.arc F.coupon) := by
  intro z hz
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
  have he : (e.map F.arc F.coupon).map g.arc g.coupon = (e.map f.arc f.coupon).map
      (g.arc ∘ F.arc ∘ f.arc.symm) (g.coupon ∘ F.coupon ∘ f.coupon.symm) := by
    cases e <;> simp
  rw [he, H.isPart.rise_mid _ hz', F.isPart.rise_mid _ hz', ← H.keepsMiddle e z hz, H.apply_eq]

/-- The elements that belong to tracks are kept. -/
theorem differsBy {p : P.Point} {q : Q.Point} {p₁ : P₁.Point} {q₁ : Q₁.Point}
    {e : P.graph.Stratum} {e' : Q.graph.Stratum} {e₁ : P₁.graph.Stratum} {e₁' : Q₁.graph.Stratum}
    {γ : P.Track p e} {γ' : Q.Track q e'} {γ₁ : P₁.Track p₁ e₁} {γ₁' : Q₁.Track q₁ e₁'} {a : G}
    (he : e' = e.map F.arc F.coupon) (hγ : f.MapsTrack γ γ₁) (hγ' : g.MapsTrack γ' γ₁')
    (ha : GGraph.DiffersBy φ (g.carryRep h) (f.carryRep F.map) γ₁' γ₁ a) :
    GGraph.DiffersBy φ h F.map γ' γ a := by
  subst he
  obtain ⟨δ, δ₁, rfl, rfl, hδ⟩ :=
    (H.keepsMiddle e).exists_eq_mk (f.map_eq_of_mapsTrack hγ).symm hγ
  obtain ⟨δ', δ₁', rfl, rfl, hδ'⟩ :=
    (H.keepsMiddle_map e).exists_eq_mk (g.map_eq_of_mapsTrack hγ').symm hγ'
  refine (ha.congr_left fun s => ?_).congr fun s => ?_
  · rw [hδ', g.carryRep_apply]
  · rw [hδ, f.carryRep_apply]

end Matches

theorem arc_eq_of_preimage {r₁' : Fin Q₁.graph.arcs} {r₁ : Fin P₁.graph.arcs}
    (hr : r₁' = (g.arc ∘ F.arc ∘ f.arc.symm) r₁) {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs}
    (h' : r₁' = g.arc r') (h : r₁ = f.arc r) : r' = F.arc r :=
  g.arc.injective (h'.symm.trans (hr.trans (by simp [h])))

/-- The isomorphism of the colours of corresponding tracks. -/
def isoOf {q₁ : Q₁.Point} {r₁' : Fin Q₁.graph.arcs} {γ₁' : Q₁.Track q₁ (.inl r₁')} {p₁ : P₁.Point}
    {r₁ : Fin P₁.graph.arcs} {γ₁ : P₁.Track p₁ (.inl r₁)} (A : g.toGraphIso.Preimage γ₁')
    (B : f.toGraphIso.Preimage γ₁) (hr : r₁' = (g.arc ∘ F.arc ∘ f.arc.symm) r₁) (a : G)
    (ha : GGraph.DiffersBy φ (g.carryRep h) (f.carryRep F.map) γ₁' γ₁ a) :
    Q₁.colouring.colour γ₁' ≅ (S.action.F a).obj (P₁.colouring.colour γ₁) :=
  (g.colourIso A.arc_eq A.track γ₁' A.mapsTrack).symm ≪≫
    F.colourIso A.track B.track (arc_eq_of_preimage hr A.arc_eq B.arc_eq) a
      (H.differsBy (congrArg Sum.inl (arc_eq_of_preimage hr A.arc_eq B.arc_eq)) B.mapsTrack
        A.mapsTrack ha) ≪≫
      (S.action.F a).mapIso (f.colourIso B.arc_eq B.track γ₁ B.mapsTrack)

theorem isoOf_comp {q₁ : Q₁.Point} {r₁' : Fin Q₁.graph.arcs} {γ₁' : Q₁.Track q₁ (.inl r₁')}
    {p₁ : P₁.Point} {r₁ : Fin P₁.graph.arcs} {γ₁ : P₁.Track p₁ (.inl r₁)}
    (A : g.toGraphIso.Preimage γ₁') (B : f.toGraphIso.Preimage γ₁)
    (hr : r₁' = (g.arc ∘ F.arc ∘ f.arc.symm) r₁) (a : G) (ha)
    {q : Q.Point} {r' : Fin Q.graph.arcs} {γ' : Q.Track q (.inl r')} {p : P.Point}
    {r : Fin P.graph.arcs} {γ : P.Track p (.inl r)} (hg : r₁' = g.arc r') (hf : r₁ = f.arc r)
    (h' : g.MapsTrack γ' γ₁') (h'' : f.MapsTrack γ γ₁) (hr' : r' = F.arc r) (ha') :
    isoOf H A B hr a ha ≪≫ (S.action.F a).mapIso (f.colourIso hf γ γ₁ h'').symm =
      (g.colourIso hg γ' γ₁' h').symm ≪≫ F.colourIso γ' γ hr' a ha' := by
  obtain rfl : A = ⟨q, r', γ', hg, h'⟩ := Subsingleton.elim _ _
  obtain rfl : B = ⟨p, r, γ, hf, h''⟩ := Subsingleton.elim _ _
  ext
  simp [isoOf]

theorem isoOf_detour {q q' : Q₁.Point} {r' : Fin Q₁.graph.arcs} (β : Q₁.Detour q' q)
    {γ' : Q₁.Track q (.inl r')} {γ'' : Q₁.Track q' (.inl r')} (hγ : β.trans γ' = γ'') {p : P₁.Point}
    {r : Fin P₁.graph.arcs} {γ : P₁.Track p (.inl r)} (A' : g.toGraphIso.Preimage γ')
    (A'' : g.toGraphIso.Preimage γ'') (B : f.toGraphIso.Preimage γ)
    (hr : r' = (g.arc ∘ F.arc ∘ f.arc.symm) r) (a b : G) (hb : GGraph.elem φ β = b) (ha hba) :
    isoOf H A'' B hr (b * a) hba = Q₁.colouring.iso β γ' γ'' hγ b hb ≪≫
      (S.action.F b).mapIso (isoOf H A' B hr a ha) ≪≫
        (S.action.γ b a).app (P₁.colouring.colour γ) := by
  obtain ⟨q₀, hq₀⟩ := g.exists_point' q'
  obtain ⟨β₀, hβ₀⟩ := g.exists_detour hq₀ (g.eq_of_mapsTrack A'.mapsTrack) β
  have hm := hγ ▸ g.mapsTrack_of_mapsDetour hβ₀ A'.mapsTrack
  obtain rfl : A'' = ⟨q₀, A'.arc, β₀.trans A'.track, A'.arc_eq, hm⟩ := Subsingleton.elim _ _
  have h₀ : GGraph.elem φ β₀ = b := (g.elem_eq_of_mapsDetour φ hβ₀).symm.trans hb
  have h₁ := congrArg Iso.hom (g.colourIso_detour A'.arc_eq β₀ β hβ₀ A'.track γ' A'.mapsTrack _ γ''
    rfl hγ hm b h₀ hb)
  have hr' := arc_eq_of_preimage hr A'.arc_eq B.arc_eq
  have he := congrArg (Sum.inl : _ → Q.graph.Stratum) hr'
  have h₂ := congrArg Iso.hom (F.colourIso_detour β₀ A'.track _ rfl B.track hr' a b h₀
    (H.differsBy he B.mapsTrack A'.mapsTrack ha) (H.differsBy he B.mapsTrack hm hba))
  ext
  have hn := (S.action.γ b a).hom.naturality (f.colourIso B.arc_eq B.track γ B.mapsTrack).hom
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom] at h₁ h₂ hn
  simp only [isoOf, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc]
  rw [Iso.inv_comp_eq, h₂, reassoc_of% h₁, hn, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Category.assoc]

theorem isoOf_detour' {q : Q₁.Point} {r' : Fin Q₁.graph.arcs} {γ' : Q₁.Track q (.inl r')}
    {p p' : P₁.Point} {r : Fin P₁.graph.arcs} (β : P₁.Detour p' p) {γ : P₁.Track p (.inl r)}
    {γ'' : P₁.Track p' (.inl r)} (hγ : β.trans γ = γ'') (A : g.toGraphIso.Preimage γ')
    (B : f.toGraphIso.Preimage γ) (B'' : f.toGraphIso.Preimage γ'')
    (hr : r' = (g.arc ∘ F.arc ∘ f.arc.symm) r) (a b : G) (hb : GGraph.elem φ β = b) (ha hab) :
    isoOf H A B hr (a * b) hab = isoOf H A B'' hr a ha ≪≫
      (S.action.F a).mapIso (P₁.colouring.iso β γ γ'' hγ b hb) ≪≫
        (S.action.γ a b).app (P₁.colouring.colour γ) := by
  obtain ⟨p₀, hp₀⟩ := f.exists_point' p'
  obtain ⟨β₀, hβ₀⟩ := f.exists_detour hp₀ (f.eq_of_mapsTrack B.mapsTrack) β
  have hm := hγ ▸ f.mapsTrack_of_mapsDetour hβ₀ B.mapsTrack
  obtain rfl : B'' = ⟨p₀, B.arc, β₀.trans B.track, B.arc_eq, hm⟩ := Subsingleton.elim _ _
  have h₀ : GGraph.elem φ β₀ = b := (f.elem_eq_of_mapsDetour φ hβ₀).symm.trans hb
  have h₁ := congrArg Iso.hom (f.colourIso_detour B.arc_eq β₀ β hβ₀ B.track γ B.mapsTrack _ γ''
    rfl hγ hm b h₀ hb)
  have hr' := arc_eq_of_preimage hr A.arc_eq B.arc_eq
  have he := congrArg (Sum.inl : _ → Q.graph.Stratum) hr'
  have h₂ := congrArg Iso.hom (F.colourIso_detour' A.track β₀ B.track _ rfl hr' a b h₀
    (H.differsBy he hm A.mapsTrack ha) (H.differsBy he B.mapsTrack A.mapsTrack hab))
  ext
  have hn := (S.action.γ a b).hom.naturality (f.colourIso B.arc_eq B.track γ B.mapsTrack).hom
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom] at h₁ h₂ hn
  simp only [isoOf, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
  rw [h₂]
  simp only [Category.assoc]
  rw [← hn, ← Functor.map_comp_assoc (S.action.F a) (f.colourIso _ _ _ _).hom, h₁,
    Functor.map_comp_assoc]

theorem hom_isoOf {q : Q₁.Point} {p : P₁.Point} {c₁ : Fin P₁.graph.coupons}
    (γ' : Q₁.Track q (.inr ((g.coupon ∘ F.coupon ∘ f.coupon.symm) c₁))) (γ : P₁.Track p (.inr c₁))
    (a : G) (ha : GGraph.DiffersBy φ (g.carryRep h) (f.carryRep F.map) γ' γ a)
    (A : ∀ top l, g.toGraphIso.Preimage (GGraph.leg γ' top l))
    (B : ∀ top l, f.toGraphIso.Preimage (GGraph.leg γ top l)) :
    let E (top : Bool) : Q₁.colouring.base γ' top ≅
        (S.action.F a).obj (P₁.colouring.base γ top) :=
      tensorIso _ (RibbonGraph.length_of_eq_map (H.isPart.legs_eq c₁ top)) fun l => signedIso _
        (isoOf H (A top l) (B top _)
          (congrArg Prod.fst (RibbonGraph.get_of_eq_map (H.isPart.legs_eq c₁ top) l)) a
            (H.isPart.differsBy_leg ha top l))
        (by rw [RibbonGraph.get_of_eq_map (H.isPart.legs_eq c₁ top) l]; rfl)
    Q₁.colouring.hom γ' ≫ (E true).hom =
      (E false).hom ≫ (S.action.F a).map (P₁.colouring.hom γ) := by
  have hl := H.isPart.legs_eq c₁
  have hd := H.isPart.differsBy_leg ha
  generalize_proofs at *
  obtain ⟨c, rfl⟩ := f.coupon.surjective c₁
  generalize hc : (g.coupon ∘ F.coupon ∘ f.coupon.symm) (f.coupon c) = c' at *
  obtain rfl : c' = g.coupon (F.coupon c) := hc.symm.trans (by simp)
  intro E
  obtain ⟨p₀, r | d, γ₀, he, hγ₀⟩ := f.exists_track γ
  · cases he
  obtain rfl : c = d := f.coupon.injective (Sum.inr_injective he)
  obtain ⟨q₀, r | d, γ₀', he', hγ₀'⟩ := g.exists_track γ'
  · cases he'
  obtain rfl : F.coupon c = d := g.coupon.injective (Sum.inr_injective he')
  have h₀ := F.hom_eq γ₀' γ₀ a (H.differsBy rfl hγ₀ hγ₀' ha)
  have h₁ := f.hom_comp γ₀ γ hγ₀ fun top i => f.mapsTrack_leg hγ₀ top i
  have h₂ := g.hom_comp γ₀' γ' hγ₀' fun top i => g.mapsTrack_leg hγ₀' top i
  extract_lets E₀ at h₀
  extract_lets E₁ at h₁
  extract_lets E₂ at h₂
  have key (top : Bool) : E top ≪≫ (S.action.F a).mapIso (E₁ top) = E₂ top ≪≫ E₀ top := by
    refine (tensorIso_map _ _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _) (funext fun l => ?_))
      (tensorIso_trans _ _ _ _ _).symm)
    refine (signedIso_map _ _ _ _ _).trans (Eq.trans (congrArg (signedIso _ · _) ?_)
      (signedIso_trans _ _ _ _ _).symm)
    exact isoOf_comp H _ _ _ a _ _ _ _ _ _ _
  rw [← cancel_mono ((S.action.F a).map (E₁ true).hom)]
  have h₃ := congrArg Iso.hom (key true)
  have h₄ := congrArg Iso.hom (key false)
  simp only [Iso.trans_hom, Functor.mapIso_hom] at h₃ h₄
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← h₁, Functor.map_comp, reassoc_of% h₄,
    ← h₀, h₃, reassoc_of% h₂]

/-- **Parts of isomorphic graphs.** -/
def Matches.congr : P₁.Part Q₁ (g.carryRep h) j₁ where
  isClosedEmbedding := H.isClosedEmbedding
  contMDiff := H.contMDiff
  isPreserving := H.isPreserving
  keepsBoundary := H.keepsBoundary
  mapsTo_points := H.mapsTo_points
  map := f.carryRep F.map
  arc := g.arc ∘ F.arc ∘ f.arc.symm
  coupon := g.coupon ∘ F.coupon ∘ f.coupon.symm
  isPart := H.isPart
  colourIso _ _ _ _ hr a ha :=
    isoOf H (Classical.arbitrary _) (Classical.arbitrary _) hr a ha
  colourIso_detour β _ _ hγ _ _ _ hr a b hb ha hba := isoOf_detour H β hγ _ _ _ hr a b hb ha hba
  colourIso_detour' _ _ _ _ β _ _ hγ hr a b hb ha hab :=
    isoOf_detour' H β hγ _ _ _ hr a b hb ha hab
  hom_eq γ' γ a ha := hom_isoOf H γ' γ a ha (fun _ _ => Classical.arbitrary _)
    fun _ _ => Classical.arbitrary _

/-- The isomorphisms of colours of the new part agree with those of the given one. -/
theorem Matches.colourIso_comp {q₁ : Q₁.Point} {r₁' : Fin Q₁.graph.arcs}
    {γ₁' : Q₁.Track q₁ (.inl r₁')} {p₁ : P₁.Point} {r₁ : Fin P₁.graph.arcs}
    {γ₁ : P₁.Track p₁ (.inl r₁)} (hr) (a : G) (ha) {q : Q.Point} {r' : Fin Q.graph.arcs}
    {γ' : Q.Track q (.inl r')} {p : P.Point} {r : Fin P.graph.arcs} {γ : P.Track p (.inl r)}
    (hg hf h' h'' hr' ha') : H.congr.colourIso γ₁' γ₁ hr a ha ≪≫
      (S.action.F a).mapIso (f.colourIso hf γ γ₁ h'').symm =
        (g.colourIso hg γ' γ₁' h').symm ≪≫ F.colourIso γ' γ hr' a ha' :=
  isoOf_comp H _ _ hr a ha hg hf h' h'' hr' ha'

/-- The isomorphisms of colours that the element `1` gives agree, too. -/
theorem Matches.exists_keeps {q₁ : Q₁.Point} {r₁' : Fin Q₁.graph.arcs}
    {γ₁' : Q₁.Track q₁ (.inl r₁')} {p₁ : P₁.Point} {r₁ : Fin P₁.graph.arcs}
    {γ₁ : P₁.Track p₁ (.inl r₁)} {i} (hi : H.congr.Keeps p₁ q₁ r₁ r₁' γ₁ γ₁' i) {q : Q.Point}
    {r' : Fin Q.graph.arcs} {γ' : Q.Track q (.inl r')} {p : P.Point} {r : Fin P.graph.arcs}
    {γ : P.Track p (.inl r)} (hg hf h' h'') : ∃ i₀, F.Keeps p q r r' γ γ' i₀ ∧
      f.colourIso hf γ γ₁ h'' ≪≫ i = i₀ ≪≫ g.colourIso hg γ' γ₁' h' := by
  obtain ⟨hr, ha, hi⟩ := hi
  have hr' : r' = F.arc r := arc_eq_of_preimage hr hg hf
  have ha' := H.differsBy (congrArg Sum.inl hr') h'' h' ha
  refine ⟨(F.colourIso γ' γ hr' 1 ha' ≪≫ S.action.unitIso.app _).symm, ⟨hr', ha', rfl⟩, ?_⟩
  have h₁ := congrArg Iso.hom (H.colourIso_comp hr 1 ha hg hf h' h'' hr' ha')
  have h₂ := S.action.unitIso.hom.naturality (f.colourIso hf γ γ₁ h'').inv
  obtain rfl : i = (H.congr.colourIso γ₁' γ₁ hr 1 ha ≪≫ S.action.unitIso.app _).symm := by
    rw [hi]
    rfl
  refine Iso.ext_inv ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.id_map] at h₁ h₂
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [← h₂, reassoc_of% h₁]

end ColouredXGraph.Part

end FurtherTheory.GraphHQFT

end
