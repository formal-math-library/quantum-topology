/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Pieces

/-!
# Composites of coloured cobordisms without coupons that carry no arcs

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Junction.tied`: the inserted coupons.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.nonempty_tied`: the reduced cobordism of a
  composite is a composite.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {T : PointedEilenbergMacLaneOne G X x}

namespace ColouredCobordism

variable {L M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism L M}
  {R : ColouredCobordism M N}

namespace Junction

variable {Q : ColouredXGraph S T.fundamentalGroupEquiv} {h : Q.mapClass.Rep}
  {g : HQFT.XCobordism.Gluing P.bare R.bare Q.bare _} {F₀ : P.toColouredXGraph.Part Q h g.j₀}
  {F₁ : R.toColouredXGraph.Part Q h g.j₁} {a : M.marks} (J : P.Junction R g F₀ F₁ a)

/-- The coupon of a junction has arcs. -/
theorem not_isLone : ¬Q.graph.IsLone J.coupon := fun h => by
  simpa [J.legs_bottom] using h false

/-- The number of the coupon in the reduced graph. -/
def tiedCoupon : Fin Q.tied.graph.coupons :=
  Q.graph.tied.symm ⟨J.coupon, J.not_isLone⟩

theorem tied_tiedCoupon : (Q.graph.tied J.tiedCoupon : Fin Q.graph.coupons) = J.coupon := by
  simp [tiedCoupon]

/-- The places of the coupon of the junction. -/
theorem places_eq {c : Fin Q.graph.coupons} (hc : c = J.coupon) :
    ∃ (hl : (Q.graph.legs c false).length = (Q.graph.legs c true).length),
      (∀ l, ((Q.graph.legs c false).get l).1 = F₀.arc (P.target.tip a).1) ∧
      (∀ l, ((Q.graph.legs c true).get l).1 = F₁.arc (R.source.tip a).1) ∧
      ∀ l, (((Q.graph.legs c false).get l).2 != false) =
        (((Q.graph.legs c true).get (l.cast hl)).2 != true) := by
  subst hc
  have h := (P.target.sign_eq a).symm.trans (R.source.sign_eq a)
  exact ⟨by simp [J.legs_bottom, J.legs_top], by simp [J.legs_bottom], by simp [J.legs_top],
    by simpa [J.legs_bottom, J.legs_top] using h⟩

/-- The morphism of a coupon that is known to be the one of the junction. -/
theorem hom_eq_of_eq {c : Fin Q.graph.coupons} (hc : c = J.coupon) {m : M.Point} (γ : M.Track m a)
    {p : P.Point} (γ₀ : P.Track p (.inl (P.target.tip a).1))
    (h₀ : MarkedSurface.MapsTrack P.target.toFun γ γ₀) {r : R.Point}
    (γ₁ : R.Track r (.inl (R.source.tip a).1))
    (h₁ : MarkedSurface.MapsTrack R.source.toFun γ γ₁) {q : Q.Point} (ρ : Q.Track q (.inr c))
    (b : G) (hl : (Q.graph.legs c false).length = (Q.graph.legs c true).length)
    (hr₀ : ∀ l, ((Q.graph.legs c false).get l).1 = F₀.arc (P.target.tip a).1)
    (hr₁ : ∀ l, ((Q.graph.legs c true).get l).1 = F₁.arc (R.source.tip a).1)
    (hb₀ : ∀ l, DiffersBy T.fundamentalGroupEquiv h F₀.map (leg ρ false l) γ₀ b)
    (hb₁ : ∀ l, DiffersBy T.fundamentalGroupEquiv h F₁.map (leg ρ true l) γ₁ b)
    (hs : ∀ l, (((Q.graph.legs c false).get l).2 != false) =
      (((Q.graph.legs c true).get (l.cast hl)).2 != true)) :
    let E : Q.colouring.base ρ false ≅ Q.colouring.base ρ true :=
      tensorIso (𝟭 C) hl fun l => signedIso (𝟭 C)
        (F₀.colourIso (leg ρ false l) γ₀ (hr₀ l) b (hb₀ l) ≪≫ (S.action.F b).mapIso
          ((P.target.colourIso γ γ₀ h₀).symm ≪≫ R.source.colourIso γ γ₁ h₁) ≪≫
            (F₁.colourIso (leg ρ true _) γ₁ (hr₁ _) b (hb₁ _)).symm) (hs l)
    Q.colouring.hom ρ = E.hom := by
  subst hc
  exact J.hom_eq γ γ₀ h₀ γ₁ h₁ ρ b hb₀ hb₁

omit J in
/-- The isomorphism at a place of the coupon, for equal tracks. -/
theorem signedIso_congr {q : Q.Point} {r r' : Fin Q.graph.arcs} {ρ ρ' : Q.Track q (.inl r)}
    (h : ρ = ρ') {τ τ' : Q.Track q (.inl r')} (h' : τ = τ') {p : P.Point} {s : Fin P.graph.arcs}
    {γ₀ : P.Track p (.inl s)} {p' : R.Point} {s' : Fin R.graph.arcs} {γ₁ : R.Track p' (.inl s')}
    {b : G} (Φ : P.colouring.colour γ₀ ≅ R.colouring.colour γ₁) {hr hb hb' hr₁ hb₁ hb₁'}
    {e e' : Bool} (he : e = e') :
    signedIso (𝟭 C) (F₀.colourIso ρ γ₀ hr b hb ≪≫ (S.action.F b).mapIso Φ ≪≫
      (F₁.colourIso τ γ₁ hr₁ b hb₁).symm) he ≍
    signedIso (𝟭 C) (F₀.colourIso ρ' γ₀ hr b hb' ≪≫ (S.action.F b).mapIso Φ ≪≫
      (F₁.colourIso τ' γ₁ hr₁ b hb₁').symm) he := by
  subst h h'
  rfl

variable {g₀ : P.tied.mapClass.Rep} {g₁ : R.tied.mapClass.Rep} {h' : Q.tied.mapClass.Rep}
  (K₀ : Extends F₀.map g₀) (K₁ : Extends F₁.map g₁) (H : Extends h h')
  (hm₀ : ∀ (w : ↥P.graph.dropLone.supportᶜ) (w' : ↥Q.graph.dropLone.supportᶜ),
    (w' : Q.space.W) = g.j₀ w.1 → h'.1.1 w' = g₀.1.1 w)
  (hm₁ : ∀ (w : ↥R.graph.dropLone.supportᶜ) (w' : ↥Q.graph.dropLone.supportᶜ),
    (w' : Q.space.W) = g.j₁ w.1 → h'.1.1 w' = g₁.1.1 w)

/-- A junction without the coupons that carry no arcs. -/
def tied : P.tied.Junction (Q := Q.tied) R.tied g (F₀.tied K₀ H hm₀) (F₁.tied K₁ H hm₁) a where
  coupon := J.tiedCoupon
  coupon_mid := (congrArg (Q.graph.coupon · _) J.tied_tiedCoupon).trans J.coupon_mid
  legs_bottom := (congrArg (Q.graph.legs · false) J.tied_tiedCoupon).trans J.legs_bottom
  legs_top := (congrArg (Q.graph.legs · true) J.tied_tiedCoupon).trans J.legs_top
  bottom_eq t ht := by
    have h := J.bottom_eq t ht
    rw [← J.tied_tiedCoupon] at h
    exact h
  top_eq t ht := by
    have h := J.top_eq t ht
    rw [← J.tied_tiedCoupon] at h
    exact h
  hom_eq {m} γ p γ₀ h₀ r γ₁ h₁ q ρ b hb₀ hb₁ := by
    intro Φ E
    obtain ⟨hl, hr₀, hr₁, hs⟩ := J.places_eq J.tied_tiedCoupon
    have hb₀' l := (hb₀ l).lift K₀ H (e' := .inl _) (e := .inl _)
    have hb₁' l := (hb₁ l).lift K₁ H (e' := .inl _) (e := .inl _)
    have hb₀'' : ∀ l, DiffersBy T.fundamentalGroupEquiv h F₀.map (leg (liftCoupon ρ) false l)
        (liftTrack γ₀) b := fun l => leg_liftCoupon ρ false l ▸ hb₀' l
    have hb₁'' : ∀ l, DiffersBy T.fundamentalGroupEquiv h F₁.map (leg (liftCoupon ρ) true l)
        (liftTrack γ₁) b := fun l => leg_liftCoupon ρ true l ▸ hb₁' l
    have key := J.hom_eq_of_eq J.tied_tiedCoupon γ (liftTrack γ₀)
      (.liftTrack (P := P.toXGraph) P.target.mem_boundary h₀) (liftTrack γ₁)
      (.liftTrack (P := R.toXGraph) R.source.mem_boundary h₁) (liftCoupon ρ) b hl hr₀ hr₁ hb₀''
        hb₁'' hs
    have h₂ := tensorIso_comp_eqToHom (𝟭 C) hl (funext (Q.colouring.signed_tied ρ false))
      (funext (Q.colouring.signed_tied ρ true)) fun l =>
      signedIso_congr (F₀ := F₀) (F₁ := F₁) (leg_liftCoupon ρ false l) (leg_liftCoupon ρ true _) Φ
        (hr := hr₀ l) (hb := hb₀' l) (hb' := hb₀'' l) (hr₁ := hr₁ _) (hb₁ := hb₁' _)
        (hb₁' := hb₁'' _) (hs l)
    refine (cancel_mono (eqToHom (Q.colouring.base_tied ρ true))).1
      (Eq.trans ?_ ((congrArg (eqToHom (Q.colouring.base_tied ρ false) ≫ ·) key).trans h₂.symm))
    simp [ColouredXGraph.tied, Colouring.tied]

end Junction

namespace Composite

variable {Q : ColouredCobordism L N} (D : P.Composite R Q)

/-- A coupon without arcs comes from a part. -/
theorem lone_mem_range (c : Fin Q.graph.coupons) (hc : Q.graph.IsLone c) :
    c ∈ range D.part₀.coupon ∨ c ∈ range D.part₁.coupon := by
  obtain ⟨a | c | c, rfl⟩ := D.bijective_coupon.2 c
  exacts [((D.junction a).not_isLone hc).elim, .inl ⟨c, rfl⟩, .inr ⟨c, rfl⟩]

/-- Every arc comes from a part. -/
theorem arc_mem_range (r : Fin Q.graph.arcs) :
    r ∈ range D.part₀.arc ∨ r ∈ range D.part₁.arc := by
  obtain ⟨r | r, rfl⟩ := D.bijective_arc.2 r
  exacts [.inl ⟨r, rfl⟩, .inr ⟨r, rfl⟩]

include D in
/-- **Composites without the coupons that carry no arcs.** -/
theorem nonempty_tied : Nonempty (P.tied.Composite R.tied Q.tied) := by
  obtain ⟨hd₀, hd₁⟩ := ColouredXGraph.disjoint_interior_of_gluing D.toManifoldGluing
  obtain ⟨h, g₀, g₁, H, K₀, K₁, hm₀, hm₁, he⟩ := D.part₀.isPart.exists_extends T D.part₁.isPart
    D.isClosedEmbedding₀ D.isClosedEmbedding₁ hd₀ hd₁ D.lone_mem_range
  exact ⟨{
    toManifoldGluing := D.toManifoldGluing
    gluedMap := h
    part₀ := D.part₀.tied K₀ H hm₀
    part₁ := D.part₁.tied K₁ H hm₁
    map_eq w w' h := by
      obtain ⟨m, hm, hm'⟩ := ColouredXGraph.exists_eq_of_gluing D.toManifoldGluing h
      have hP : w.1 ∉ P.graph.support := fun h =>
        w.2 ((P.graph.mem_support_dropLone_iff (P.space.range_union ▸ .inr ⟨m, hm⟩)).2 h)
      have hR : w'.1 ∉ R.graph.support := fun h =>
        w'.2 ((R.graph.mem_support_dropLone_iff (R.space.range_union ▸ .inl ⟨_, hm'⟩)).2 h)
      exact he ⟨w.1, hP⟩ ⟨w'.1, hR⟩ h (D.map_eq ⟨w.1, hP⟩ ⟨w'.1, hR⟩ h)
    junction a := (D.junction a).tied K₀ K₁ H hm₀ hm₁
    bijective_arc := D.bijective_arc
    bijective_coupon := Q.graph.bijective_tied D.bijective_coupon
      (e := Sum.map id (Sum.map (fun c => P.graph.tied c) fun c => R.graph.tied c))
      (Function.injective_id.sumMap ((Subtype.val_injective.comp P.graph.tied.injective).sumMap
        (Subtype.val_injective.comp R.graph.tied.injective)))
      (by
        rintro (a | c | c) hc
        · exact ⟨.inl a, rfl⟩
        · obtain ⟨c, rfl⟩ := D.part₀.isPart.exists_tied_eq hc
          exact ⟨.inr (.inl c), rfl⟩
        · obtain ⟨c, rfl⟩ := D.part₁.isPart.exists_tied_eq hc
          exact ⟨.inr (.inr c), rfl⟩)
      (by
        rintro (a | c | c)
        exacts [(D.junction a).tied_tiedCoupon, D.part₀.tied_tiedCoupon c,
          D.part₁.tied_tiedCoupon c])
    points_eq := by
      obtain ⟨p, hp, e⟩ := D.points_eq
      exact ⟨_, inter_subset_left.trans hp, D.part₀.isPart.tiedPoints_eq D.part₁.isPart
        D.contMDiff₀ D.contMDiff₁ D.isClosedEmbedding₀.injective D.isClosedEmbedding₁.injective
          D.isPreserving₀ D.isPreserving₁ hd₀ hd₁ D.arc_mem_range e⟩
    source_eq := D.source_eq.tied K₀ H hm₀
    target_eq := D.target_eq.tied K₁ H hm₁ }⟩

end Composite

end ColouredCobordism

end FurtherTheory.GraphHQFT
