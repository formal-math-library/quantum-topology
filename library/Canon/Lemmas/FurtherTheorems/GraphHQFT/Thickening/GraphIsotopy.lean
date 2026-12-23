/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingImage
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.FixedPoints
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Crossing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.MovedEnd

/-!
# Isotopies that keep a graph

A diffeomorphism that is isotopic to the identity off a coloured graph, and keeps its strata with
their framing, is an isomorphism of the coloured graph that carries every track to itself.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.exists_iso_of_homotopicRel`: the isomorphism.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

theorem _root_.ContinuousMap.HomotopicRel.mono {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {f g : C(Y, Z)} {S T : Set Y} (h : f.HomotopicRel g T) (hS : S ⊆ T) :
    f.HomotopicRel g S :=
  h.map fun H => ⟨H.toHomotopy, fun t _ hx => H.prop' t _ (hS hx)⟩

/-- An orientation preserving diffeomorphism that keeps the strata of a graph with their framing,
and is homotopic to the identity off the graph, is an automorphism. -/
theorem GGraph.exists_iso_of_homotopicRel (P : GGraph X x)
    {Φ : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P.space.W}
    (hΦ : P.space.orientation.IsPreserving P.space.orientation Φ)
    {h : C(↥P.graph.supportᶜ, ↥P.graph.supportᶜ)} (hh : ∀ w, (h w : P.space.W) = Φ w)
    (H : (ContinuousMap.id _).HomotopicRel h P.fixed)
    (hf : ∀ e, ∀ p ∈ P.graph.face e, Φ (P.graph.rise e p 0) = P.graph.rise e p 0 ∧
      SameRay ℝ (velocity (P.graph.rise e p)) (velocity fun z => Φ (P.graph.rise e p z))) :
    ∃ f : P.Iso P, f.toDiffeomorph = Φ ∧ f.arc = .refl _ ∧ f.coupon = .refl _ := by
  have hp : ∀ w ∈ boundaryPoints P.space ∪ P.points, Φ w = w := fun w hw => by
    by_cases hs : w ∈ P.graph.support
    · obtain ⟨e, p, hp, rfl⟩ := P.graph.mem_support_iff.1 hs
      exact (hf e p hp).1
    · exact ((hh ⟨w, hs⟩).symm.trans (congrArg Subtype.val (H.some.fst_eq_snd (.inl hw)).symm))
  refine ⟨{
    toDiffeomorph := Φ
    isPreserving := hΦ
    image_boundaryPoints := (image_congr fun w hw => hp w (.inl hw)).trans (image_id _)
    image_points := (image_congr fun w hw => hp w (.inr hw)).trans (image_id _)
    arc := .refl _
    coupon := .refl _
    legs_eq := (GGraph.Iso.refl P).legs_eq
    image_face := fun e => (image_congr ?_).trans ((GGraph.Iso.refl P).image_face e)
    framing_eq := ?_
    mapClass_eq := ?_ }, rfl, rfl, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hf e p hp).1
  · intro e p hp q hq h₁
    have key : ∀ e' : P.graph.Stratum, e' = e → q ∈ P.graph.face e' →
        P.graph.rise e p 0 = P.graph.rise e' q 0 → (∀ b, p.2 = level b ↔ q.2 = level b) ∧
          SameRay ℝ (velocity fun z => Φ (P.graph.rise e p z)) (velocity (P.graph.rise e' q)) := by
      rintro e' rfl hq h₁
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have h₂ := P.graph.injOn_thick e' (P.graph.face_subset e' hp h0)
        (P.graph.face_subset e' hq h0) h₁
      obtain rfl : p = q := Prod.ext (congrArg (·.1) h₂) (congrArg (·.2.1) h₂)
      exact ⟨fun _ => Iff.rfl, (hf e' p hp).2.symm⟩
    exact key _ (by simp) hq ((hf e p hp).1.symm.trans h₁)
  · obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
    have hS : MapsTo h (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))
        (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) := fun w hw => by
      show (h w : P.space.W) ∈ boundaryPoints P.space ∪ P.points
      rw [hh, hp w hw]
      exact hw
    exact ⟨⟨g.comap h hS, (mk_comap_of_homotopicRel (H.mono subset_union_left) hS g).trans hg⟩,
      ⟨g, hg⟩, fun w w' h₁ => congrArg g.1 (Subtype.ext (h₁.trans (hh w).symm))⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A diffeomorphism that is isotopic to the identity** off a coloured graph, and keeps the strata
with their framing and the lines above their middles, is an automorphism that carries every track to
itself. -/
theorem ColouredXGraph.exists_iso_of_homotopicRel (P : ColouredXGraph S φ)
    {Φ : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P.space.W}
    (hΦ : P.space.orientation.IsPreserving P.space.orientation Φ)
    {h : C(↥P.graph.supportᶜ, ↥P.graph.supportᶜ)} (hh : ∀ w, (h w : P.space.W) = Φ w)
    (H : (ContinuousMap.id _).HomotopicRel h P.fixed)
    (hf : ∀ e, ∀ p ∈ P.graph.face e, Φ (P.graph.rise e p 0) = P.graph.rise e p 0 ∧
      SameRay ℝ (velocity (P.graph.rise e p)) (velocity fun z => Φ (P.graph.rise e p z)))
    (hc : ∀ e, ∀ z ∈ Ioc (0 : ℝ) 1,
      Φ (P.graph.rise e (1 / 2, 1 / 2) z) = P.graph.rise e (1 / 2, 1 / 2) z) :
    ∃ F : P.Iso P, F.toDiffeomorph = Φ ∧ F.arc = .refl _ ∧ F.coupon = .refl _ ∧
      (∀ {p e} (γ : P.Track p e), F.MapsTrack γ γ) ∧
      ∀ {p q : P.Point} {r r' : Fin P.graph.arcs} (γ : P.Track p (.inl r))
        (γ' : P.Track q (.inl r')) hr h, ∃ e, F.colourIso hr γ γ' h = eqToIso e := by
  obtain ⟨f, rfl, ha, hc'⟩ := P.toXGraph.exists_iso_of_homotopicRel hΦ hh H hf
  obtain ⟨F₀, hF₀, hw⟩ := exists_iso_of_natural (S := S) (φ := φ) (u := P.colouring)
    (v := P.colouring) (fun γ => Iso.refl _) (fun β γ γ' hγ b hb => by simp) (fun γ => by
      intro E
      have hE : ∀ top, (E top).hom = 𝟙 _ := fun top => by
        exact congrArg Iso.hom ((congrArg (tensorIso (𝟭 C) rfl) (funext fun i =>
          signedIso_refl _ _)).trans (tensorIso_refl _))
      rw [hE, hE]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have hp : ∀ p : P.Point, f.toDiffeomorph p.1 = p.1 := fun p =>
    (hh p.1).symm.trans (congrArg Subtype.val (H.some.fst_eq_snd (.inl p.2)).symm)
  have hpq : ∀ {p q : P.Point} {e e' : P.graph.Stratum} {γ : P.Track p e} {γ' : P.Track q e'},
      f.MapsTrack γ γ' → q = p := fun {p q e e' γ γ'} h₁ =>
    Subtype.ext ((f.eq_of_mapsTrack h₁).trans (Subtype.ext (hp p)))
  have ht : ∀ {p : P.Point} {e : P.graph.Stratum} (γ : P.Track p e), f.MapsTrack γ γ := by
    intro p e γ
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    have hce : h (P.graph.copy e) = P.graph.copy e :=
      (H.some.fst_eq_snd (.inr (mem_range_self e))).symm
    have hcp : h p.1 = p.1 := (H.some.fst_eq_snd (.inl p.2)).symm
    let δ' : Path p.1 (P.graph.copy e) := (δ.map h.continuous).cast hcp.symm hce.symm
    have hδ : δ.Homotopic δ' :=
      homotopic_of_homotopicRel H (.inl p.2) (.inr (mem_range_self e)) fun _ => rfl
    refine ⟨_, _, δ, δ', .refl _, .refl _, ?_, ?_, fun s => hh _,
      fun _ => ⟨P.graph.copy_mem_above e, P.graph.copy_mem_above e⟩, (1 / 2, 1 / 2),
      P.graph.centre_mem_face e, 1, by norm_num, (hf e _ (P.graph.centre_mem_face e)).1, rfl,
      fun z hz => ?_⟩
    · simp [Path.Homotopic.Quotient.mk_trans]
    · rw [Path.Homotopic.Quotient.eq.2 hδ]
      simp [Path.Homotopic.Quotient.mk_trans]
    · rw [hc e z hz]
      exact P.graph.rise_mem_above e (P.graph.centre_mem_face e) hz
  have ht' : ∀ {p q : P.Point} {e e' : P.graph.Stratum} (_ : e' = e) {γ : P.Track p e}
      {γ' : P.Track q e'}, f.MapsTrack γ γ' → (GGraph.Iso.refl P.toXGraph).MapsTrack γ γ' := by
    rintro p q e e' rfl γ γ' h₁
    obtain rfl := hpq h₁
    rw [f.mapsTrack_unique (ht γ) h₁]
    exact GGraph.Iso.mapsTrack_refl _
  have hd : ∀ {p p' q q' : P.Point} {β : P.Detour p p'} {β' : P.Detour q q'},
      f.MapsDetour β β' → (GGraph.Iso.refl P.toXGraph).MapsDetour β β' := by
    rintro p p' q q' _ _ ⟨δ, δ', rfl, rfl, h₁⟩
    obtain rfl : q = p := Subtype.ext (Subtype.ext (by simpa [hp] using h₁ 0))
    obtain rfl : q' = p' := Subtype.ext (Subtype.ext (by simpa [hp] using h₁ 1))
    exact GGraph.Iso.mapsDetour_refl_iff.2 (Path.Homotopic.Quotient.eq.2
      (homotopic_of_homotopicRel H (.inl q.2) (.inl q'.2) fun s =>
        Subtype.ext ((h₁ s).trans (hh _).symm))).symm
  obtain ⟨F₁, cI, cD, cH⟩ := F₀
  obtain rfl : F₁ = .refl P.toXGraph := hF₀
  obtain ⟨Φ, f₁, f₂, f₃, arc, coupon, f₄, f₅, f₆, f₇⟩ := f
  obtain rfl : arc = .refl _ := ha
  obtain rfl : coupon = .refl _ := hc'
  refine ⟨⟨⟨Φ, f₁, f₂, f₃, .refl _, .refl _, f₄, f₅, f₆, f₇⟩, fun hr γ γ' h₁ =>
    cI hr γ γ' (ht' (congrArg _ hr) h₁), fun hr β β' hβ γ γ' h₁ ρ ρ' hρ hρ' h₂ => cD hr β β' (hd hβ)
      γ γ' (ht' (congrArg _ hr) h₁) ρ ρ' hρ hρ' (ht' (congrArg _ hr) h₂), fun γ γ' hγ h₁ =>
        cH γ γ' (ht' rfl hγ) fun top i => ht' rfl (h₁ top i)⟩, rfl, rfl, rfl, ht, ?_⟩
  rintro p q r r' γ γ' hr h₁
  obtain rfl := hpq h₁
  obtain rfl : r' = r := hr
  obtain rfl := GGraph.Iso.mapsTrack_refl_iff.1 (ht' rfl h₁)
  exact ⟨rfl, hw γ' rfl _⟩

end FurtherTheory.GraphHQFT

end
