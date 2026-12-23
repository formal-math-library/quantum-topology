/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Compare
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Form

/-!
# Cylinders among coloured cobordisms

A coloured cobordism that is a cylinder refines the standard cylinder, as an upright graph between
coloured surfaces.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphCobordism.HasColours`: the condition on the colours of a cylinder.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.IsCylinder.exists_refinement`: the refinement.
* `FurtherTheorems.GraphHQFT.GraphCobordism.IsCylinder.straightened`: a cylinder stays one when its
  coupons are turned, as it has none.
-/

open Set Function CategoryTheory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)
open UprightCobordism (arc_arcAt between_mul_arcElem)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A map in the class of a `G`-graph as one in the class of the graph with turned coupons. -/
def backRep {P : MappedGraph X x} {T : Fin P.graph.coupons → Bool}
    {hT : ∀ c, T c = true → ∀ top, (P.graph.legs c top).length = 1} (g : P.mapClass.Rep) :
    (turnMapped P T hT).mapClass.Rep :=
  have h : MapsTo (backMap (P := P) (T := T) (hT := hT))
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) := fun _ h => h
  ⟨g.1.comap backMap h, congrArg (BasedMap.HomotopyClass.comap backMap h)
    (g.2.trans P.mk_map.symm)⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M : LabelledSurface S φ}

/-- A point of a surface that is off the graph is not marked. -/
theorem LabelledSurface.EndIso.ne_of_notMem {P : GGraph X x} {u : Colouring S φ P}
    {B : XManifold.{0} PUnit.{1} PUnit.unit 2} {i : B.M → P.space.W}
    {f : {m // i m ∉ P.graph.support} → X} {o : Bool} (E : M.EndIso u B i f o) {m : M.M}
    (h : i (E.toDiffeomorph m) ∉ P.graph.support) (a : Fin M.marks) : M.tile a (1 / 2, 0) ≠ m := by
  rintro rfl
  refine h ?_
  rw [E.tile_eq a _ ⟨by norm_num, by norm_num⟩]
  exact .inr (mem_iUnion.2 ⟨_, (1 / 2, _, 0), ⟨rfl, RibbonGraph.level_mem _, rfl⟩, rfl⟩)

namespace GraphCobordism

variable {W : GraphCobordism M M}

section Graph

variable {F : M.bare.Cylinder W.bare}
  (h₀ : ∀ m, F.base₀.toDiffeomorph m = W.source.toDiffeomorph m)
  (h₁ : ∀ m, F.base₁.toDiffeomorph m = W.target.toDiffeomorph m)

include h₀ in
/-- The incoming surface of a cylinder is the bottom. -/
theorem incl₀_source (m : M.M) :
    W.space.incl₀ (W.source.toDiffeomorph m) = F.toDiffeomorph (m, 0) :=
  (congrArg W.space.incl₀ (h₀ m).symm).trans (F.zero m).symm

include h₁ in
/-- The outgoing surface of a cylinder is the top. -/
theorem incl₁_target (m : M.M) :
    W.space.incl₁ (W.target.toDiffeomorph m) = F.toDiffeomorph (m, 1) :=
  (congrArg W.space.incl₁ (h₁ m).symm).trans (F.one m).symm

include h₀ h₁ in
/-- The map of a cylinder extends those of the surfaces. -/
theorem exists_rep (g : W.mapClass.Rep)
    (hg : ∀ (m : M.Off) t h, g.1.1 ⟨F.toDiffeomorph (m.1, t), h⟩ = M.charMap.1 m) :
    ∃ g' : W.Rep, g'.1 = g := by
  refine ⟨⟨g, fun ⟨m, h⟩ => ?_, fun ⟨m, h⟩ => ?_⟩, rfl⟩
  · obtain ⟨m, rfl⟩ := W.source.toDiffeomorph.surjective m
    refine Eq.trans ?_ (W.source.map_eq ⟨m, W.source.ne_of_notMem h⟩ h).symm
    have e := incl₀_source h₀ m
    exact (congrArg g.1.1 (Subtype.ext e)).trans (hg ⟨m, _⟩ 0 (e ▸ h))
  · obtain ⟨m, rfl⟩ := W.target.toDiffeomorph.surjective m
    refine Eq.trans ?_ (W.target.map_eq ⟨m, W.target.ne_of_notMem h⟩ h).symm
    have e := incl₁_target h₁ m
    exact (congrArg g.1.1 (Subtype.ext e)).trans (hg ⟨m, _⟩ 1 (e ▸ h))

include h₀ h₁ in
/-- The surfaces of a cylinder are those of the standard cylinder. -/
theorem diffeomorph_place (m : M.M ⊕ M.M) :
    F.diffeomorphOfStandard (M.cylinderGraph.place m) = W.place m := by
  rcases m with m | m
  exacts [(incl₀_source h₀ m).symm, (incl₁_target h₁ m).symm]

/-- An arc that runs over a marked point is a segment of the standard cylinder. -/
theorem eqOn_posts {r : Fin W.graph.arcs} {a : Fin M.marks} (ha : ∀ q ∈ unitTile,
    ∀ t : Icc (0 : ℝ) 1, W.graph.arc r (q.1, t, q.2) =
      F.toDiffeomorph (M.tile a q, bif M.sign a then t else σ t)) :
    EqOn (W.graph.arc r) (F.diffeomorphOfStandard ∘ M.posts.arc a) box := by
  intro p hp
  have key : ∀ ε, (bif ε then ⟨p.2.1, hp.2.1⟩ else σ ⟨p.2.1, hp.2.1⟩ : I) =
      projIcc 0 1 zero_le_one (turned ε p.2.1)
    | false => (projIcc_of_mem _ (turned_mem (ε := false) hp.2.1)).symm
    | true => (projIcc_of_mem _ hp.2.1).symm
  exact (ha (p.1, p.2.2) ⟨hp.1, hp.2.2⟩ ⟨p.2.1, hp.2.1⟩).trans
    (congrArg (fun t => F.toDiffeomorph (M.tile a (p.1, p.2.2), t)) (key _))

variable [IsEmpty (Fin W.graph.coupons)]

include h₀ h₁ in
/-- The graph of a cylinder refines that of the standard cylinder. -/
theorem exists_refines (h : ∀ c, IsUprightAt W.graph c) (g : W.Rep)
    (ha : ∀ r, ∃ a, ∀ q ∈ unitTile, ∀ t : Icc (0 : ℝ) 1, W.graph.arc r (q.1, t, q.2) =
      F.toDiffeomorph (M.tile a q, bif M.sign a then t else σ t)) :
    Nonempty ((markedForm h g).graph.Refinement M.uprightPosts F.diffeomorphOfStandard) := by
  choose a ha using fun r => (ha r).imp fun _ => eqOn_posts
  have hP (b) : a (W.freeEnds (.inl b)).1 = b := by
    have hb : ((1 / 2, level (markEnd (M := M) (N := M) (.inl b)), 0) : ℝ × ℝ × ℝ) ∈ box :=
      ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩
    have h₂ := (ha _ hb).symm.trans (((markedForm h g).tile_eq (.inl b) (1 / 2, 0)
      ⟨by norm_num, by norm_num⟩).symm.trans (diffeomorph_place h₀ h₁ _).symm)
    have h₃ := (F.diffeomorphOfStandard.injective h₂).trans (M.cylinderGraph.tile_eq (.inl b)
      (1 / 2, 0) ⟨by norm_num, by norm_num⟩)
    by_contra hr
    exact (M.posts.arc_disjoint _ _ hr).ne_of_mem ⟨_, hb, rfl⟩ ⟨_, hb, rfl⟩ h₃
  exact ⟨{
    continuous := F.diffeomorphOfStandard.continuous
    injective := F.diffeomorphOfStandard.injective
    mapsTo_boundary w hw := by
      obtain ⟨m, rfl⟩ := M.cylinderGraph.range_place.ge hw
      exact W.range_place.le ⟨m, (diffeomorph_place h₀ h₁ m).symm⟩
    mapsTo_support := by
      rintro w (hw | hw) <;> simp only [mem_iUnion, mem_image] at hw
      · exact hw.choose.elim0
      · obtain ⟨b, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := hw
        exact .inr (mem_iUnion.2 ⟨_, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩,
          (ha _ ⟨by norm_num, ht, by norm_num⟩).trans
            (congrArg (fun b => F.diffeomorphOfStandard (M.posts.arc b (1 / 2, t, 0))) (hP b))⟩)
    arc := a
    coupon c := c.elim0
    injective_coupon c := c.elim0
    size_eq c := c.elim0
    arc_leg _ c := c.elim0
    coupon_eq c := c.elim0
    arc_eq r q hq := ⟨q.2.1, hq.2.1, ha r hq⟩
    size_inserted c := isEmptyElim (α := Fin W.graph.coupons) c
    arc_inserted c := isEmptyElim (α := Fin W.graph.coupons) c
    coupon_inserted c := isEmptyElim (α := Fin W.graph.coupons) c }⟩

end Graph

/-- The isomorphisms of the colours of a marked point in both surfaces agree with that of `W` for a
detour between its tracks. -/
def HasColours (W : GraphCobordism M M) : Prop :=
  ∀ {a r e} {p : W.Point} (γ : W.TipTrack p (r, e)) (hγ : Carries _ (M.track a).2 γ) {p' : W.Point}
    (γ' : W.TipTrack p' (r, !e)) (hγ' : Carries _ (M.track a).2 γ') (β : W.Detour p p')
    (hβ : β.trans γ'.track = γ.track) (h₁ : GGraph.elem φ β = 1),
    W.source.colourIso γ hγ = W.colouring.iso β γ'.track γ.track hβ 1 h₁ ≪≫
      S.action.unitIso.app _ ≪≫ W.target.colourIso γ' hγ'

namespace HasColours

variable (hW : HasColours W)

include hW in
/-- The isomorphisms with the colour that is read along a system of tracks agree. -/
theorem iso_eq {g : W.Rep} (f : (W.withMap g).Reading) {a : Fin M.marks} {r : Fin W.graph.arcs}
    {e : Bool} {p p' : W.Point} (γ : W.TipTrack p (r, e)) (hγ : Carries _ (M.track a).2 γ)
    (γ' : W.TipTrack p' (r, !e)) (hγ' : Carries _ (M.track a).2 γ') {b : G}
    (hb : quot φ (MappedGraph.image (P := (W.withMap g).toMappedGraph) γ.track) (f.arcTrack r) = b)
    (hb' : quot φ (MappedGraph.image (P := (W.withMap g).toMappedGraph) γ'.track) (f.arcTrack r) =
      b) : (W.source.colourIso γ hγ).symm ≪≫ f.frame.iso γ.track b hb =
        (W.target.colourIso γ' hγ').symm ≪≫ f.frame.iso γ'.track b hb' := by
  have h₁ : GGraph.elem φ (p := p) (q := p') (γ.track.trans γ'.track.symm) = 1 :=
    (MappedGraph.elem_trans_symm φ (P := (W.withMap g).toMappedGraph) _ _).trans <|
      (quot_mul φ _ (f.arcTrack r) _).symm.trans <| (congrArg₂ (· * ·) hb
        ((quot_inv φ _ _).symm.trans (congrArg _ hb'))).trans (mul_inv_cancel b)
  rw [hW γ hγ γ' hγ' _ (MappedGraph.trans_symm_trans (P := (W.withMap g).toMappedGraph) _ _) h₁,
    ← f.frame.compIso_iso _ γ'.track γ.track (MappedGraph.trans_symm_trans _ _) 1 b b h₁ hb' hb
      (one_mul b), GroupAction.one_compIso]
  have key : ∀ {Y Z V T T' : C} (i : Y ≅ Z) (j : Z ≅ V) (k : V ≅ T) (l : V ≅ T'),
      (i ≪≫ j ≪≫ k).symm ≪≫ (i ≪≫ j) ≪≫ l = k.symm ≪≫ l := fun i j k l => by ext; simp
  exact key _ _ _ _

include hW in
/-- The condition on the colours is kept when coupons are turned. -/
theorem straightened (g : W.Rep) : HasColours (W.straightened g) := by
  intro a r e p γ hγ p' γ' hγ' β hβ h₁
  have key : ∀ {p q : W.Point} (β : W.Detour p q) {δ δ' : W.Track q (.inl r)}
      {γ γ' : W.Track p (.inl r)} (e : δ = δ') (e' : γ = γ') (hγ hγ' h₁)
      (l : W.colouring.colour δ ≅ M.colour a), eqToIso (congrArg W.colouring.colour e'.symm) ≪≫
        W.colouring.iso β δ γ hγ 1 h₁ ≪≫ S.action.unitIso.app _ ≪≫ l =
      W.colouring.iso β δ' γ' hγ' 1 h₁ ≪≫ S.action.unitIso.app _ ≪≫
        eqToIso (congrArg W.colouring.colour e.symm) ≪≫ l := by
    rintro _ _ _ _ _ _ _ rfl rfl _ _ _ _
    simp
  have h₂ := (backDetour_trans_backTrack (P := (W.withMap g).toMappedGraph) β γ'.track).trans
    (congrArg backTrack hβ)
  exact (congrArg (eqToIso _ ≪≫ ·) (hW (backTip (P := (W.withMap g).toMappedGraph) γ)
    (carries_backTip hγ) (backTip γ') (carries_backTip hγ') (backDetour β)
      ((congrArg _ (track_backTip γ')).trans (h₂.trans (track_backTip γ).symm))
        ((elem_backDetour φ β).trans h₁))).trans
          (key _ (track_backTip γ') (track_backTip γ) _ h₂ _ _)

end HasColours

section Colours

variable [IsEmpty (Fin W.graph.coupons)] (h : ∀ c, IsUprightAt W.graph c) {g : W.Rep}
  (f : (W.withMap g).Reading) {j : M.cylinderGraph.space.W → W.space.W}
  (R : (markedForm h g).graph.Refinement M.cylinderGraph.graph j)
  (hj : ∀ m, j (M.cylinderGraph.place m) = W.place m)

include hj in
/-- Both ends of an arc of a cylinder are at the same marked point. -/
theorem freeEnds_eq {r : Fin W.graph.arcs} {i : Marks M M}
    (hi : M.cylinderGraph.arcAt i = R.arc r) : W.freeEnds i = (r, markEnd i) := by
  obtain ⟨i', hr, he⟩ := (markedForm h g).exists_arcAt r (markEnd i) fun ⟨a, _⟩ =>
    isEmptyElim (α := Fin W.graph.coupons) a.1
  have h₁ : M.cylinderGraph.arcAt i' = M.cylinderGraph.arcAt i := by
    rw [hi, ← hr]
    exact (arc_arcAt R hj i').symm
  obtain rfl : i' = i := by
    rcases i with a | a <;> rcases i' with b | b <;> obtain rfl : b = a := h₁
    exacts [rfl, (Bool.not_ne_self _ he.symm).elim, (Bool.not_ne_self _ he).elim, rfl]
  exact Prod.ext hr (W.freeEnds_snd _)

variable (hg : UprightGraph.Refinement.Agree j (markedForm h g).map M.cylinderGraph.map)

include hj in
/-- The colours of a cylinder are those of the standard cylinder. -/
theorem HasColours.exists_colouringIso (hW : HasColours W) :
    ∃ c : R.ColouringIso hg (form h f).colouring M.uprightCylinder.colouring,
      ∀ i, S.action.compIso (between_mul_arcElem R hj hg i _ _) ((form h f).colourIso i)
        (R.arcIso hg c.iso (arc_arcAt R hj i)) = M.uprightCylinder.colourIso i := by
  let E {r' r} (hr : R.arc r' = r) := (form h f).colouring.colour r' ≅
    (S.action.F (R.arcElem hg φ hr ((form h f).colouring.track r')
      (M.uprightCylinder.colouring.track r))).obj (M.colour r)
  have hp : ∀ {r' r} (hr : R.arc r' = r) (l : E hr), ∃ p : E (r' := r') rfl,
      ∀ κ : ∀ r, E (r' := r) rfl, κ r' = p → R.arcIso hg κ hr = l := by
    rintro r' _ rfl l
    exact ⟨l, fun _ h => h⟩
  choose p hp using fun a => hp (arc_arcAt R hj (.inl a)) (S.action.leftDivIso
    (between_mul_arcElem R hj hg (.inl a) _ _) ((form h f).colourIso (.inl a))
      (M.uprightCylinder.colourIso (.inl a)))
  obtain ⟨κ, hκ, -⟩ := Injective.exists_extend (P := fun r => E (r' := r) rfl)
    (f := fun a => (markedForm h g).arcAt (.inl a)) (fun a b e => (arc_arcAt R hj
      (.inl a)).symm.trans ((congrArg R.arc e).trans (arc_arcAt R hj (.inl b)))) p
    fun r hr => (hr ⟨R.arc r, congrArg Prod.fst (freeEnds_eq h R hj rfl)⟩).elim
  refine ⟨⟨κ, fun c => c.elim0, fun c => isEmptyElim (α := Fin W.graph.coupons) c⟩, ?_⟩
  have h₀ (a) := (congrArg (S.action.compIso (between_mul_arcElem R hj hg (.inl a) _ _)
    ((form h f).colourIso (.inl a))) (hp a κ (hκ a))).trans (S.action.compIso_leftDivIso _ _ _)
  rintro (a | a)
  · exact h₀ a
  -- the isomorphism at the other end of the arc is the same
  have key : ∀ {s₀ s₁ : Fin W.graph.arcs × Bool} {p₀ p₁ : W.Point} (γ₀ : W.TipTrack p₀ s₀)
      (hγ₀ : Carries (W.space.incl₀ ∘ W.source.toDiffeomorph) (M.track a).2 γ₀)
      (γ₁ : W.TipTrack p₁ s₁)
      (hγ₁ : Carries (W.space.incl₁ ∘ W.target.toDiffeomorph) (M.track a).2 γ₁)
      (hs : s₁ = (s₀.1, !s₀.2)) {b₀ b₁ c₀ c₁ : G}
      (hb₀ : quot φ (MappedGraph.image (P := (W.withMap g).toMappedGraph) γ₀.track)
        (f.arcTrack s₀.1) = b₀)
      (hb₁ : quot φ (MappedGraph.image (P := (W.withMap g).toMappedGraph) γ₁.track)
        (f.arcTrack s₁.1) = b₁) (hr₀ : R.arc s₀.1 = a) (hr₁ : R.arc s₁.1 = a)
      (h₀ : b₀ * R.arcElem hg φ hr₀ ((form h f).colouring.track s₀.1)
        (M.uprightCylinder.colouring.track a) = c₀)
      (h₁ : b₁ * R.arcElem hg φ hr₁ ((form h f).colouring.track s₁.1)
        (M.uprightCylinder.colouring.track a) = c₁) (hc₀ : 1 = c₀) (hc₁ : 1 = c₁),
      S.action.compIso h₀ ((W.source.colourIso γ₀ hγ₀).symm ≪≫ f.frame.iso γ₀.track b₀ hb₀)
        (R.arcIso hg κ hr₀) = (S.action.unitIso.app _).symm ≪≫ (S.action.congrIso hc₀).app _ →
      S.action.compIso h₁ ((W.target.colourIso γ₁ hγ₁).symm ≪≫ f.frame.iso γ₁.track b₁ hb₁)
        (R.arcIso hg κ hr₁) = (S.action.unitIso.app _).symm ≪≫ (S.action.congrIso hc₁).app _ := by
    rintro ⟨r, e⟩ _ p₀ p₁ γ₀ hγ₀ γ₁ hγ₁ rfl b₀ b₁ _ _ hb₀ hb₁ hr₀ hr₁ h₀ h₁ rfl rfl H
    obtain rfl : b₀ = b₁ := mul_right_cancel (h₀.trans h₁.symm)
    rw [← hW.iso_eq f γ₀ hγ₀ γ₁ hγ₁ hb₀ hb₁]
    exact H
  exact key (W.source.tipTrack W.isEnd₀ (M.track a).2) (W.source.carries_tipTrack W.isEnd₀ _)
    (W.target.tipTrack W.isEnd₁ (M.track a).2) (W.target.carries_tipTrack W.isEnd₁ _)
    ((freeEnds_eq h R hj (i := .inr a) (arc_arcAt R hj (.inl a)).symm).trans (Prod.ext rfl
      ((congrArg not (W.freeEnds_snd (.inl a))).trans (Bool.not_not _)).symm)) _ _
    (arc_arcAt R hj (.inl a)) (arc_arcAt R hj (.inr a)) _ _ _ _ (h₀ a)

end Colours

namespace IsCylinder

/-- A cylinder has no coupons. -/
theorem isEmpty_coupons (hW : W.IsCylinder) : IsEmpty (Fin W.graph.coupons) := by
  obtain ⟨-, -, -, -, hc, -⟩ := hW
  rw [hc]
  infer_instance

/-- So it is straight. -/
theorem isStraight (hW : W.IsCylinder) : W.IsStraight :=
  hW.isEmpty_coupons.elim

/-- **A cylinder refines the standard cylinder**, as an upright graph between coloured surfaces, for
some map in its class and all systems of tracks. -/
theorem exists_refinement (hW : W.IsCylinder) (h : ∀ c, IsUprightAt W.graph c) :
    ∃ g : W.Rep, ∀ f : (W.withMap g).Reading,
      Nonempty ((form h f).Refinement M.uprightCylinder) := by
  have := hW.isEmpty_coupons
  obtain ⟨F, g, h₀, h₁, -, ha, hg, hW⟩ := hW
  obtain ⟨g, rfl⟩ := exists_rep h₀ h₁ g hg
  obtain ⟨R⟩ := exists_refines h₀ h₁ h g ha
  have hA : UprightGraph.Refinement.Agree F.diffeomorphOfStandard (markedForm h g).map
      M.cylinderGraph.map := fun w' w hw =>
    (congrArg g.1.1.1 (Subtype.ext hw)).trans (hg (M.postProj w) _ (hw ▸ w'.2))
  refine ⟨g, fun f => ?_⟩
  obtain ⟨c, hc⟩ := HasColours.exists_colouringIso h f R (diffeomorph_place h₀ h₁) hA hW
  exact ⟨⟨F.diffeomorphOfStandard, F.isPreserving_diffeomorphOfStandard, diffeomorph_place h₀ h₁,
    R, hA, c, hc⟩⟩

/-- A cylinder stays one when its coupons are turned, as it has none. -/
theorem straightened (hW : W.IsCylinder) (g : W.Rep) : (W.straightened g).IsCylinder := by
  obtain ⟨F, g', h₀, h₁, hc, ha, hg, hW⟩ := hW
  exact ⟨F, backRep (P := (W.withMap g).toMappedGraph) g', h₀, h₁, hc, ha, fun m t h => hg m t _,
    HasColours.straightened hW g⟩

end IsCylinder

end GraphCobordism

end FurtherTheorems.GraphHQFT

end
