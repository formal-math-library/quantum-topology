/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Stabilisation
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConjugateEnd
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageLeg
import Canon.Lemmas.FurtherTheory.GraphHQFT.Pieces

/-!
# The ends of a stabilised graph

A coupon is inserted in the middle of an arc, so the ends of a coloured `G`-graph are kept.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.stabilise`: the identification of an end with a
  coloured surface.
-/

open Set CategoryTheory MonoidalCategory TensorCat TopologicalSpace HQFT RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

theorem velocity_congr {W : HQFT.Cobordism.{0} 2} {c c' : ℝ → W.W}
    (h : ∀ z ∈ Icc (-1 : ℝ) 1, c z = c' z) : velocity c = velocity c' := by
  have hc : c =ᶠ[nhds 0] c' :=
    Filter.eventually_of_mem (Icc_mem_nhds neg_one_lt_zero one_pos) h
  have e : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) =
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c' 0 := hc.mfderiv_eq
  exact DFunLike.congr_fun e 1

namespace RibbonGraph.Insertion

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

include J

/-- An end of an arc on the boundary is the end of one of its pieces. -/
theorem exists_end {r : Fin Γ.arcs} {e : Bool}
    (h : Γ.arc r (1 / 2, level e, 0) ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    ∃ r', J.arc r' = r ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ'.arc r' (1 / 2, level e, z) = Γ.arc r (1 / 2, level e, z) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ box :=
    fun t ht z hz => ⟨by norm_num, ht, hz⟩
  obtain ⟨⟨r', e'⟩, -, h'⟩ := Γ'.support_inter_boundary.subset
    (J.support_inter_boundary.superset
      ⟨.inr (mem_iUnion.2 ⟨r, (1 / 2, level e, 0), ⟨rfl, level_mem e, rfl⟩, rfl⟩), h⟩)
  obtain ⟨f, hf, H⟩ := J.arc_eq r'
  have H' : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1 ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ'.arc r' (1 / 2, t, z) = Γ.arc (J.arc r') (1 / 2, f t, z) := fun t ht =>
    ⟨(H _ (hb t ht 0 (by norm_num))).1, fun z hz => by
      obtain ⟨-, w, -, h⟩ := H _ (hb t ht z hz)
      simpa using h⟩
  obtain ⟨hf', hz⟩ := H' _ (level_mem e')
  have h₁ := (hz 0 (by norm_num)).symm.trans h'
  obtain rfl : J.arc r' = r := by
    by_contra hr
    exact (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (hb _ hf' _ (by norm_num)))
      (mem_image_of_mem _ (hb _ (level_mem e) _ (by norm_num))) h₁
  have h₂ : f (level e') = level e := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
    (Γ.injOn_thick (.inl (J.arc r')) (hb _ hf' _ (by norm_num))
      (hb _ (level_mem e) _ (by norm_num)) h₁)
  obtain rfl : e' = e := by
    by_contra he
    have h₃ := (H' _ (level_mem e)).1
    have h₄ := hf (a := 0) (b := 1) (by norm_num) (by norm_num) one_pos
    cases e <;> cases e' <;> simp [level] at he h₂ h₃ <;> linarith
  exact ⟨r', rfl, fun z hz' => (hz z hz').trans (by rw [h₂])⟩

/-- The region above a piece is above the arc. -/
theorem above_subset (r : Fin Γ'.arcs) : Γ'.above (.inl r) ⊆ Γ.above (.inl (J.arc r)) := by
  rintro _ ⟨p, ⟨hp, hz⟩, rfl⟩
  obtain ⟨w, hw, t, ht, h⟩ := J.exists_arc r hp
  refine ⟨(1 / 2 + w * (p.1 - 1 / 2), t, p.2.2), ⟨⟨?_, ht, hp.2.2⟩, hz⟩, h.symm⟩
  have h₁ := hp.1.1
  have h₂ := hp.1.2
  have h₃ := hw.1
  have h₄ := hw.2
  constructor <;> nlinarith

end RibbonGraph.Insertion

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)

section Arc

variable {p : M.Point} {a : M.marks} {b : Fin P.graph.arcs} (hb : (r.tip a).1 = b)

/-- The isomorphism of the colours of the tracks of the arc at a marked point. -/
def arcIso {q : P.Point} (γ : M.Track p a) (τ : P.Track q (.inl b))
    (h : MarkedSurface.MapsTrack r.toFun γ τ) : M.colour γ ≅ P.colouring.colour τ := by
  subst hb
  exact r.colourIso γ τ h

include hb in
/-- A path that follows the image of a path to a marked point until this is finally above the arc
determines a track of the arc. -/
theorem mapsTrack_trans (γ : M.Arrival p a) {t : I} (ht : t < 1)
    (hγ : ∀ s ≥ t, s < 1 → r.toFun (γ.1 s) ∈ P.graph.above (.inl b)) {w : ↥P.graph.supportᶜ}
    {δ : Path (r.point p).1 w} (h : ∀ s ≤ t, (δ s : P.space.W) = r.toFun (γ.1 s))
    (h' : ∀ s ≥ t, (δ s : P.space.W) ∈ P.graph.above (.inl b)) (κ : Path w (P.graph.copy (.inl b)))
    (hκ : ∀ s, (κ s : P.space.W) ∈ P.graph.above (.inl b)) :
    MarkedSurface.MapsTrack r.toFun γ.track (.mk (δ.trans κ) : P.Track (r.point p) (.inl b)) := by
  subst hb
  obtain ⟨ρ, hρ⟩ := P.graph.exists_path_above (.inl (r.tip a).1)
    (x := r.offMarks ⟨γ.1 t, γ.2.1 t ht⟩) (y := w) (hγ t le_rfl ht)
    (κ.source ▸ hκ 0)
  refine r.mapsTrack_iff.2 ((r.track_eq γ ⟨ht, hγ⟩ (P.graph.trans_mem_above hρ hκ)).trans
    (Path.Homotopic.Quotient.eq.2 ?_))
  exact .trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
    ((r.homotopic_cut γ ht hρ h h').symm.hcomp (.refl κ))

theorem arcIso_comp {q : P.Point} (β : M.Loop p) (β' : P.Detour q q)
    (hβ : MarkedSurface.MapsLoop r.toFun β β') (γ γ' : M.Track p a) (τ τ' : P.Track q (.inl b))
    (hγ : γ.comp β = γ') (hτ : β'.trans τ = τ') (h h') (c : G) (hc : MarkedSurface.elem φ β = c)
    (hc' : GGraph.elem φ β' = c) :
    r.arcIso hb γ' τ' h' ≪≫ P.colouring.iso β' τ τ' hτ c hc' =
      M.iso β γ γ' hγ c hc ≪≫ (S.action.F c).mapIso (r.arcIso hb γ τ h) := by
  subst hb
  exact r.colourIso_comp β β' hβ γ γ' τ τ' hγ hτ h h' c hc hc'

theorem arcIso_eq {q q' : P.Point} {γ : M.Track p a} {τ : P.Track q (.inl (r.tip a).1)}
    {τ' : P.Track q' (.inl b)} (h : MarkedSurface.MapsTrack r.toFun γ τ)
    (h' : MarkedSurface.MapsTrack r.toFun γ τ') (e) :
    r.arcIso hb γ τ' h' = r.colourIso γ τ h ≪≫ eqToIso e := by
  subst hb
  obtain rfl := r.eq_point h
  obtain rfl := r.eq_point h'
  obtain rfl : τ = τ' := (r.mapsTrack_iff.1 h).symm.trans (r.mapsTrack_iff.1 h')
  exact (Iso.trans_refl _).symm

end Arc

variable {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ') (h : Disjoint P.points Γ'.support)

/-- The track of an old arc at a marked point is given by that of its piece. -/
theorem mapsTrack_arcTrack {p : M.Point} {a : M.marks} {q : (P.toXGraph.stabilise J h).Point}
    {r' : Fin Γ'.arcs} (hr : (r.tip a).1 = J.arc r') {γ : M.Track p a}
    {τ : (P.toXGraph.stabilise J h).Track q (.inl r')}
    (hτ : MarkedSurface.MapsTrack (P := P.toXGraph.stabilise J h) r.toFun γ τ) :
    MarkedSurface.MapsTrack r.toFun γ (GGraph.arcTrack J h τ) := by
  obtain ⟨δ, δ', t, ht, rfl, rfl, h₁, h₂⟩ := hτ
  have e := h₁ 0 unitInterval.nonneg'
  rw [δ'.source, δ.1.source] at e
  obtain ⟨⟨q, hn⟩, hq⟩ := q
  obtain rfl : q = r.toFun p.1 := e
  have key : ∀ {w w' v : ↥P.graph.supportᶜ} (e : w = w') (α : Path (r.point p).1 w) (κ : Path w' v),
      Path.Homotopic.Quotient.mk (α.trans (κ.cast e rfl)) =
        ((Path.Homotopic.Quotient.mk α).cast rfl e.symm).trans (.mk κ) := by
    rintro _ _ _ rfl _ _
    rfl
  exact (congrArg (MarkedSurface.MapsTrack r.toFun δ.track) (key _ _ _)).mp
    (r.mapsTrack_trans hr δ ht (fun s hs hs' => J.above_subset r' ((h₂ s hs).2 hs'))
      (δ := δ'.map J.incl.continuous) h₁ (fun s hs => J.above_subset r' (h₂ s hs).1)
      ((P.graph.copyPath _ (J.place r') RibbonGraph.centre).cast (J.incl_copy r') rfl)
      fun s => P.graph.copyPoint_mem_above _ _)

theorem exists_piece (a : M.marks) : ∃ r', (r.tip a).1 = J.arc r' ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
    P.graph.arc (r.tip a).1 (1 / 2, level (r.tip a).2, z) =
      Γ'.arc r' (1 / 2, level (r.tip a).2, z) := by
  obtain ⟨r', hr, h⟩ := J.exists_end (r := (r.tip a).1) (e := (r.tip a).2)
    ((congrArg (· ∈ (𝓡∂ (2 + 1)).boundary P.space.W) (r.apply_mark a)).mp
      (r.mem_boundary a))
  exact ⟨r', hr.symm, fun z hz => (h z hz).symm⟩

/-- A coupon is inserted away from the ends. -/
def stabilise : M.EndIso (P.stabilise J h) o where
  toDiffeomorph := r.toDiffeomorph
  isPreserving := r.isPreserving
  image_basepoints := r.image_basepoints
  mem_marks m := by
    have e := Set.ext_iff.1 J.support_inter_boundary (r.toFun m)
    have hm := r.mem_boundary m
    exact ((and_iff_left hm).symm.trans (e.trans (and_iff_left hm))).trans (r.mem_marks m)
  tip a := ((r.exists_piece J a).choose, (r.tip a).2)
  apply_mark a := (r.apply_mark a).trans
    ((r.exists_piece J a).choose_spec.2 0 (by norm_num))
  direction_eq a := by
    exact (velocity_congr (r.exists_piece J a).choose_spec.2) ▸ r.direction_eq a
  sign_eq := r.sign_eq
  mapClass_eq := r.mapClass_eq.imp fun _ ⟨f, e⟩ =>
    ⟨⟨⟨f.1.1.comp J.incl, fun w hw => f.1.2 _ hw⟩,
      congrArg (BasedMap.HomotopyClass.comap J.incl fun _ hp => hp) f.2⟩,
        fun m w hw => e m (J.incl w) hw⟩
  colourIso γ τ hτ := r.arcIso (r.exists_piece J _).choose_spec.1 γ (GGraph.arcTrack J h τ)
    (r.mapsTrack_arcTrack J h (r.exists_piece J _).choose_spec.1 hτ)
  colourIso_comp {p q a} β β' hβ γ γ' τ τ' hγ hτ h₁ h₂ c hc hc' := by
    have hβ' : MarkedSurface.MapsLoop (q := GGraph.oldPoint J h q) r.toFun β (β'.map J.incl) := by
      obtain ⟨δ, δ', rfl, rfl, e⟩ := hβ
      exact ⟨δ, δ'.map J.incl.continuous, rfl, rfl, e⟩
    exact r.arcIso_comp (r.exists_piece J _).choose_spec.1 β (β'.map J.incl) hβ' γ γ'
      (GGraph.arcTrack J h τ) (GGraph.arcTrack J h τ') hγ (hτ ▸ GGraph.trans_arcTrack J h β' τ)
      (r.mapsTrack_arcTrack J h (r.exists_piece J _).choose_spec.1 h₁)
      (r.mapsTrack_arcTrack J h (r.exists_piece J _).choose_spec.1 h₂) c hc
      ((GGraph.elem_stabilise φ J h β').trans hc')

theorem carries_stabilise : r.Carries (r.stabilise J h) (.refl M rfl) id
    fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro m b γ p q τ hτ τ' h' _ ⟨e, rfl⟩
  have key : ∀ (γ' : M.Track m b) (hγ : γ = γ') (h'), eqToIso (congrArg M.colour hγ) ≪≫
      (r.stabilise J h).colourIso γ' τ' h' = r.colourIso γ τ hτ ≪≫ eqToIso e := by
    rintro _ rfl h'
    exact (Iso.refl_trans _).trans (r.arcIso_eq _ hτ _ e)
  exact key _ (MarkedSurface.IsoOnto.track_refl rfl γ).symm h'

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
