/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutChoice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontStar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeDress
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Strip.StrandIso

/-!
# Degrees in front of the halves of arcs

The strand of an arc has one colour in the middle of the arc and others at its ends.  The degree of
the face between them is the degree of the half of the arc in front of it.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.endTrack`: the track of an end of an arc.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.deg_front`: the degree in front of half an arc.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.dress_pass`: the way of a strand behind a face.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.exists_gauge`: changes of the degrees of paths.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- **The path in front of half an arc** from a coupon to the middle of the arc. -/
theorem homotopic_legPath (l : Γ.Leg) (o : Bool)
    {p : Path (Γ.copy (.inr l.1)) (Γ.copy (.inl l.tip.1))}
    (hp : ∀ u, (p u : W.W) = block (l.tip, o) (1 - u, 0, 1)) :
    p.Homotopic (Γ.legPath l.1 l.2.1 l.2.2) := by
  have hq : ∀ u : I, (AffineMap.lineMap (1 / 2) (legPlace l.2.2 l.2.1).1.1 ((u : ℝ) * (2 - u)),
      AffineMap.lineMap (1 / 2) (level l.2.1) (u : ℝ)) ∈ unitSquare := fun u =>
    ⟨(convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (legPlace l.2.2 l.2.1).2.1
      ⟨by nlinarith [u.2.1, u.2.2], by nlinarith [sq_nonneg ((u : ℝ) - 1)]⟩,
      (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem _) u.2⟩
  let q : Path centre (legPlace l.2.2 l.2.1) :=
    { toFun u := ⟨_, hq u⟩
      source' := Subtype.ext (by simp [centre])
      target' := Subtype.ext (by norm_num [legPlace]) }
  have h : p = (q.map (Γ.continuous_copyPoint (.inr l.1))).trans
      ((Γ.copyPath (.inl l.tip.1) (endPlace l.tip.2) centre).cast
        (Γ.copyPoint_endPlace l.1 l.2.1 l.2.2) rfl) := by
    refine Path.ext (funext fun u => Subtype.ext ((hp u).trans ?_))
    rw [Path.trans_apply]
    split_ifs with hu
    · obtain ⟨q', rfl, e⟩ := block_zero_seat l o (s := 1 - u) (by linarith) (by linarith [u.2.1])
        (ζ := 1) (by norm_num)
      refine e.trans (congrArg (Γ.coupon l.1) (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · change AffineMap.lineMap (1 / 2) _ _ = AffineMap.lineMap (1 / 2) _ _
        exact congrArg (AffineMap.lineMap _ _) (by ring)
      · change AffineMap.lineMap (1 / 2) _ _ = AffineMap.lineMap (1 / 2) _ _
        exact congrArg (AffineMap.lineMap _ _) (by ring)
    · refine (block_zero_arm l o (by linarith) 1).trans
        (congrArg (Γ.arc l.tip.1) (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · simp [endPlace, centre, AffineMap.lineMap_apply]
      · simp [endPlace, centre, AffineMap.lineMap_apply]
        ring
  rw [h]
  exact (Path.Homotopic.Quotient.eq.1 (Γ.mk_map_copyPoint _ q)).hcomp (.refl _)

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

theorem quot_eq_one_iff {y : X} {γ τ : Path.Homotopic.Quotient x y} : quot φ γ τ = 1 ↔ γ = τ := by
  refine ⟨fun h => ?_, fun h => h ▸ quot_self φ γ⟩
  have h₁ := congrArg MulOpposite.unop ((map_eq_one_iff φ φ.injective).1 h)
  have h₂ : γ.trans τ.symm = .refl x := h₁
  rw [← Path.Homotopic.Quotient.trans_refl γ, ← Path.Homotopic.Quotient.symm_trans τ,
    ← Path.Homotopic.Quotient.trans_assoc, h₂, Path.Homotopic.Quotient.refl_trans]

/-- **The degree of a path between the ends of classes of paths** from base points, where a path of
the system runs back along the second class.  It is that of the detour if and only if one runs back
along the first class too. -/
theorem GGraph.deg_eq_elem_iff {P : GGraph X x} {g : P.mapClass.Rep} {η : ∀ q, Path (g.1.1 q) x}
    {p q : P.Point} {w v : ↥P.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w}
    {δ : Path.Homotopic.Quotient q.1 v} (hδ : .mk (η v) = (image g δ).symm) (κ : Path w v) :
    (pathsDegree φ g.1.1 η).deg κ = elem φ (p := p) (q := q) ((γ.trans (.mk κ)).trans δ.symm) ↔
      .mk (η w) = (image g γ).symm := by
  let Q : MappedGraph X x := { P with map := g.1.1, map_basepoint := g.1.2, mk_map := g.2 }
  have h₁ : elem φ (p := p) (q := q) ((γ.trans (.mk κ)).trans δ.symm) =
      quot φ ((image g γ).trans (.mk (κ.map g.1.1.continuous))) (image g δ) :=
    (MappedGraph.elem_trans_symm φ (P := Q) (γ.trans (.mk κ)) δ).trans
      (congrArg (quot φ · _) (image_trans g γ (.mk κ)))
  have h₂ : (pathsDegree φ g.1.1 η).deg κ =
      quot φ ((Path.Homotopic.Quotient.mk (η w)).symm.trans (.mk (κ.map g.1.1.continuous)))
        (image g δ) := by
    refine congrArg (fun t => φ (.op (FundamentalGroup.fromPath t))) ?_
    rw [Path.Homotopic.Quotient.mk_trans, hδ]
    rfl
  have h₃ : ∀ {a b : X} (r : Path.Homotopic.Quotient a b), r.symm.symm = r := fun r => by
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
    exact congrArg Path.Homotopic.Quotient.mk r.symm_symm
  rw [h₁, h₂, ← mul_inv_eq_one, quot_inv, quot_mul, quot_trans, quot_eq_one_iff]
  exact ⟨fun e => by rw [← e, h₃], fun e => by rw [e, h₃]⟩

/-- A path to the base point can be changed by any element. -/
theorem exists_holonomy_refl {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) {w : Y}
    (p : Path (g w) x) (u : G) : ∃ q : Path (g w) x, holonomy φ g q p (.refl w) = u := by
  obtain ⟨c, rfl⟩ := φ.surjective u
  obtain ⟨c, rfl⟩ : ∃ l : Path x x, FundamentalGroup.Concat.mk l = c := by
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath c.unop)
    exact ⟨l, congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) hl⟩
  refine ⟨p.trans c.symm, congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_))⟩
  change Path.Homotopic.Quotient.mk (((p.trans c.symm).symm.trans (.refl _)).trans p) = _
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans]

variable {φ} {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C}
  [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre} {M N : ColouredSurface S φ}

namespace ColouredSurface.EndIso

variable {P : ColouredXGraph S φ} {o : Bool} {f : M.EndIso P o} {a : Frame M} {g : P.mapClass.Rep}
  {η : ∀ q, Path (g.1.1 q) x}

/-- In front of a marked point the path runs back along the way of the frame. -/
theorem Choice.path_front (F : f.Choice a g η) (m : M.marks) :
    .mk (η (f.offMarks (a.front m))) =
      (GGraph.image g (p := f.point (a.point m)) ((a.way m).map f.offMarks)).symm := by
  have key : ∀ {y y' : X} (_ : y = y') (δ : Path x y) (δ' : Path x y') (ε : Path y x)
      (ε' : Path y' x) (_ : ∀ t, δ t = δ' t) (_ : ∀ t, ε t = ε' t),
      Path.Homotopic.Quotient.mk ε' = (Path.Homotopic.Quotient.mk δ').symm →
        Path.Homotopic.Quotient.mk ε = (Path.Homotopic.Quotient.mk δ).symm := by
    rintro y _ rfl δ δ' ε ε' hδ hε
    obtain rfl : δ = δ' := Path.ext (funext hδ)
    obtain rfl : ε = ε' := Path.ext (funext hε)
    exact id
  have h := a.path_front m
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (a.way m)
  rw [← hδ] at h ⊢
  exact key (F.map_eq _ _ rfl) _ _ _ _ (fun t => F.map_eq _ _ rfl) (F.path_eq _ _ rfl) h

/-- **The degree in front of the end of an arc** at a marked point, from this end to the middle of
the arc. -/
theorem Choice.deg_front (F : f.Choice a g η) (hf : f.Fits a) (m : M.marks) {q : P.Point}
    {δ : P.Track q (.inl (f.tip m).1)}
    (hδ : .mk (η (P.graph.copy (.inl (f.tip m).1))) = (GGraph.image g δ).symm) (r : Bool)
    {w : ↥P.graph.supportᶜ} {p : Path w (P.graph.copy (.inl (f.tip m).1))}
    (hp : ∀ u : I, (p u : P.space.W) = RibbonGraph.sheet (f.tip m, r) (1 - u, 1)) :
    (pathsDegree φ g.1.1 η).deg p = ColouredXGraph.passDegree δ (F.track m) := by
  suffices key : ∀ {q' : P.Point} {τ : P.Track q' (.inl (f.tip m).1)},
      MarkedSurface.MapsTrack f.toFun (a.track m) τ →
        (pathsDegree φ g.1.1 η).deg p = ColouredXGraph.passDegree δ τ from key (F.mapsTrack m)
  intro q' τ hτ
  obtain rfl := f.eq_point hτ
  obtain rfl := f.mapsTrack_iff.1 hτ
  have ht : ¬ ∃ l : P.graph.Leg, l.tip = f.tip m := by
    rintro ⟨l, hl⟩
    exact (f.isTiled fun a q hq => (hf a).self_of_nhdsSet q hq).notMem_legs m l.1 l.2.1
      (hl ▸ List.get_mem _ _)
  have hp' : ∀ u : I, p u = P.graph.copyPath (.inl (f.tip m).1) (RibbonGraph.endPlace (f.tip m).2)
      RibbonGraph.centre u := fun u => Subtype.ext ((hp u).trans
    ((RibbonGraph.sheet_outward _ _ true).trans (RibbonGraph.copyPath_eq_block ht r u).symm))
  obtain rfl : w = f.offMarks (a.front m) := by
    rw [hf.offMarks_front, ← p.source, hp' 0, Path.source]
  have h := (GGraph.deg_eq_elem_iff φ hδ p).2 (F.path_front m)
  obtain rfl : p = (P.graph.copyPath (.inl (f.tip m).1) (RibbonGraph.endPlace (f.tip m).2)
      RibbonGraph.centre).cast (hf.offMarks_front m) rfl := Path.ext (funext hp')
  rw [hf.track_eq]
  exact h

end ColouredSurface.EndIso

namespace ColouredCobordism.Choice

variable {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} (d : P.Choice a b)

/-- The base point at which the track of an end of an arc starts. -/
def endPoint : P.graph.Leg ⊕ M.marks ⊕ N.marks → P.Point
  | .inl l => d.point (.inr l.1)
  | .inr (.inl m) => d.source.point m
  | .inr (.inr n) => d.target.point n

/-- **The track of an end of an arc**: it is a track of the arc, and the strand has at this end the
colour along it. -/
def endTrack : ∀ h, P.Track (d.endPoint h) (.inl (endOf P.tip h).1)
  | .inl l => GGraph.leg (d.track (.inr l.1)) l.2.1 l.2.2
  | .inr (.inl m) => d.source.track m
  | .inr (.inr n) => d.target.track n

/-- **The degree in front of half an arc**, from its end to the middle of the arc. -/
theorem deg_front (ha : P.source.Fits a) (hb : P.target.Fits b)
    (h : P.graph.Leg ⊕ M.marks ⊕ N.marks) (o : Bool) {w v : ↥P.graph.supportᶜ} {p : Path w v}
    (hp : ∀ u : I, (p u : P.space.W) = RibbonGraph.sheet (endOf P.tip h, o) (1 - u, 1)) :
    (pathsDegree φ d.map.1.1 d.path).deg p =
      ColouredXGraph.passDegree (d.track (.inl (endOf P.tip h).1)) (d.endTrack h) := by
  obtain rfl : v = P.graph.copy (.inl (endOf P.tip h).1) := Subtype.ext (by
    have h₁ := hp 1
    rw [p.target] at h₁
    refine h₁.trans (Eq.trans ?_ (RibbonGraph.sheet_arc (endOf P.tip h, o) true))
    norm_num [outward])
  rcases h with l | m | n
  · obtain rfl : w = P.graph.copy (.inr l.1) := Subtype.ext (by
      have h₀ := hp 0
      rw [p.source] at h₀
      refine h₀.trans (Eq.trans ?_ (RibbonGraph.sheet_coupon l o true))
      norm_num [outward])
    have h₁ := (GGraph.deg_eq_elem_iff φ (d.path_copy (.inl l.tip.1)) p).2 (d.path_copy (.inr l.1))
    have h₂ : Path.Homotopic.Quotient.mk p = .mk (P.graph.legPath l.1 l.2.1 l.2.2) :=
      Path.Homotopic.Quotient.eq.2 (RibbonGraph.homotopic_legPath l o fun u => (hp u).trans
        (RibbonGraph.sheet_outward _ _ true))
    exact h₁.trans (congrArg (fun q => GGraph.elem φ (p := d.point (.inr l.1))
      (q := d.point (.inl l.tip.1)) (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.trans
        (d.track (.inr l.1)) q) (Path.Homotopic.Quotient.symm (d.track (.inl l.tip.1))))) h₂)
  · exact d.source.deg_front ha m (d.path_copy _) o hp
  · exact d.target.deg_front hb n (d.path_copy _) o hp

/-- **The degrees of paths can be changed** by elements at the points, away from the boundary and
from the copies of the strata. -/
theorem exists_gauge {u : ↥P.graph.supportᶜ → G} (hu : ∀ w : ↥P.graph.supportᶜ,
      (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∨ w ∈ range P.graph.copy → u w = 1) :
    ∃ η, pathsDegree φ d.map.1.1 (d.withPath η).path =
      (pathsDegree φ d.map.1.1 d.path).gauge u := by
  choose η hη using fun w => exists_holonomy_refl φ d.map.1.1 (d.path w) (u w)⁻¹
  have h : ∀ w, holonomy φ d.map.1.1 ((d.withPath η).path w) (d.path w) (.refl w) = (u w)⁻¹ :=
    fun w => by
      by_cases hw : (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∨ w ∈ range P.graph.copy
      · rw [hu w hw, inv_one, ← holonomy_refl φ d.map.1.1 (d.path w)]
        exact congrArg (holonomy φ _ · _ _) (if_pos hw)
      · rw [← hη]
        exact congrArg (holonomy φ _ · _ _) (if_neg hw)
  have key : ∀ {ψ ψ' : SurgeryHQFT.PathDegree ↥P.graph.supportᶜ G},
      (∀ {w v} (p : Path w v), ψ.deg p = ψ'.deg p) → ψ = ψ' := by
    rintro ⟨f, _, _⟩ ⟨f', _, _⟩ h
    obtain rfl : @f = @f' := by
      funext w v p
      exact h p
    rfl
  refine ⟨η, key fun {w v} p => ?_⟩
  rw [SurgeryHQFT.PathDegree.gauge_deg, ← h w, ← inv_inv (u v), ← h v]
  exact FurtherTheorems.GraphHQFT.holonomy_change φ _ _ _ _ _ p

variable [RightRigidCategory C] [PivotalCategoryB C] (hS : IsGCentreConstruction γ S)

/-- The isomorphism of the colours along the track of an end and at this end. -/
def endIso : ∀ h, P.colouring.colour (d.endTrack h) ≅ (d.dress hS).near h
  | .inl _ => .refl _
  | .inr (.inl m) => (P.source.colourIso (a.track m) (d.source.track m)
      (d.source.mapsTrack m)).symm ≪≫ a.objectIso m
  | .inr (.inr n) => (P.target.colourIso (b.track n) (d.target.track n)
      (d.target.mapsTrack n)).symm ≪≫ b.objectIso n

/-- The way of a strand behind a face, from that along the tracks. -/
theorem dress_pass (h : P.graph.Leg ⊕ M.marks ⊕ N.marks) (A : C) : (d.dress hS).pass h A =
    P.pass hS (d.track (.inl (endOf P.tip h).1)) (d.endTrack h) ((endOf P.tip h).2 != false) A ≫
      (signedIso (𝟭 _) (Y := (d.dress hS).near h) (d.endIso hS h)
        (rfl : ((endOf P.tip h).2 != false) = _)).hom.f ▷ A := by
  rcases h with l | m | n
  · have h : (signedIso (𝟭 γ.GCentre) (Y := (d.dress hS).near (.inl l)) (Iso.refl _)
        (rfl : (l.tip.2 != false) = _)).hom = 𝟙 _ := congrArg Iso.hom (signedIso_id_refl _ rfl)
    refine (Category.comp_id _).symm.trans (congrArg ((d.dress hS).pass (.inl l) A ≫ ·) ?_)
    exact (id_whiskerRight _ _).symm.trans
      (congrArg (fun f => (Grading.GCentre.forget γ).map f ▷ A) h.symm)
  · rfl
  · rfl

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
