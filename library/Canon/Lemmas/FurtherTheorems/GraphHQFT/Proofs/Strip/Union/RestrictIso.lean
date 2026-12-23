/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.RestrictedIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Components.Ends

/-!
# Restriction of isomorphisms to components

An isomorphism of `G`-graphs restricts to one of the graphs on some components.

## Main definitions

* `FurtherTheory.GraphHQFT.MappedGraph.Embedding.isomorphismColouring`: the graph on some components
  has the colours of the whole graph.

## Main results

* `FurtherTheory.GraphHQFT.MappedGraph.exists_isoComap`: graphs that are carried onto the strata on
  some components.
* `FurtherTheory.GraphHQFT.MappedGraph.Embedding.exists_isoComap`: isomorphisms restrict to
  components.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Curves have the same direction if their images under an inclusion of components have. -/
theorem IsInclusion.sameRay_of_comp {V W : HQFT.Cobordism.{0} 2} {u : V.W → W.W}
    (hu : IsInclusion u) {c c' : ℝ → V.W} (hc : velocity c ≠ 0) (hc' : velocity c' ≠ 0)
    (h₀ : c 0 = c' 0) (h : SameRay ℝ (velocity (u ∘ c)) (velocity (u ∘ c'))) :
    SameRay ℝ (velocity c) (velocity c') := by
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) u (c 0)
  have hD : Function.Injective D := by
    rw [show D = _ from (hu.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) _).symm]
    exact (hu.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (c 0)).injective
  have h₁ : D (velocity c) = velocity (u ∘ c) := hu.mfderiv_velocity hc
  have h₂ : D (velocity c') = velocity (u ∘ c') := by
    have h₂ := hu.mfderiv_velocity hc'
    rwa [← h₀] at h₂
  exact hD.sameRay_map_iff.1 ((congrArg₂ (SameRay ℝ) h₁ h₂).mpr h)

namespace MappedGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : MappedGraph X x}
  {u : P.space.W → Q.space.W} (hu : IsInclusion u) {α : Fin P.graph.arcs → Fin Q.graph.arcs}
  {κ : Fin P.graph.coupons → Fin Q.graph.coupons}

/-- The class of maps of the graph on some components. -/
theorem comap_mapClass : (Q.comap hu).mapClass =
    Q.mapClass.comap (Q.graph.offGraph hu) fun _ hp => hp.imp (hu.mem_boundaryPoints _).2 id := by
  rw [← Q.mk_map]
  rfl

/-- **A graph that is carried onto the strata on some components** is isomorphic to the graph on
these components. -/
theorem exists_isoComap (hp : u ⁻¹' Q.points = P.points)
    (hl : ∀ c top, Q.graph.legs (κ c) top = (P.graph.legs c top).map (Prod.map α id))
    (hf : ∀ e : P.graph.Stratum, u '' ((P.graph.rise e · 0) '' P.graph.face e) =
      (Q.graph.rise (e.map α κ) · 0) '' Q.graph.face (e.map α κ))
    (hr : ∀ e : P.graph.Stratum, ∀ p ∈ P.graph.face e, ∀ q ∈ Q.graph.face (e.map α κ),
      u (P.graph.rise e p 0) = Q.graph.rise (e.map α κ) q 0 → (∀ b, p.2 = level b ↔ q.2 = level b) ∧
        SameRay ℝ (velocity (u ∘ P.graph.rise e p)) (velocity (Q.graph.rise (e.map α κ) q)))
    (hs : ∀ e, Q.graph.InPart (range u) e → ∃ e', Sum.map α κ e' = e)
    (hm : ∃ (g : P.mapClass.Rep) (h : Q.mapClass.Rep), ∀ (w : ↥P.graph.supportᶜ)
      (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = u w → h.1.1 w' = g.1.1 w) :
    ∃ f : P.Iso (Q.comap hu).toGGraph, ∀ w, f.toDiffeomorph w = w := by
  have h₀ : ∀ e, Q.graph.InPart (range u) (Sum.map α κ e) := fun e => by
    obtain ⟨q, hq, h⟩ := (hf e).subset ⟨_, ⟨_, P.graph.centre_mem_face e, rfl⟩, rfl⟩
    exact (Q.graph.thick_mem_iff hu.isClopen_range
      (Q.graph.face_subset _ hq (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))).1 ⟨_, h.symm⟩
  have hi : Function.Injective (Sum.map α κ) := fun e e' he => by
    obtain ⟨q, hq, h⟩ := (hf e).subset ⟨_, ⟨_, P.graph.centre_mem_face e, rfl⟩, rfl⟩
    obtain ⟨_, ⟨q', hq', rfl⟩, h'⟩ := (hf e').ge ⟨q, he ▸ hq, rfl⟩
    refine (P.graph.eq_of_rise_eq hq' (P.graph.centre_mem_face e) (by norm_num) (hu.injective
      (h'.trans (Eq.trans ?_ h)))).symm
    exact congrArg (fun e => Q.graph.rise e q 0) he.symm
  have ha : Bijective fun a => (⟨α a, h₀ (.inl a)⟩ : {a // Q.graph.InPart (range u) (.inl a)}) := by
    refine ⟨fun a a' h => Sum.inl_injective (hi (congrArg Sum.inl (congrArg Subtype.val h))), ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨a' | c, h⟩ := hs _ ha
    exacts [⟨a', Subtype.ext (Sum.inl_injective h)⟩, (Sum.inr_ne_inl h).elim]
  have hc : Bijective fun c => (⟨κ c, h₀ (.inr c)⟩ : {c // Q.graph.InPart (range u) (.inr c)}) := by
    refine ⟨fun a a' h => Sum.inr_injective (hi (congrArg Sum.inr (congrArg Subtype.val h))), ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨a' | c, h⟩ := hs _ hc
    exacts [(Sum.inl_ne_inr h).elim, ⟨_, Subtype.ext (Sum.inr_injective h)⟩]
  let arc : Fin P.graph.arcs ≃ Fin (Q.comap hu).graph.arcs :=
    (Equiv.ofBijective _ ha).trans (Q.graph.partArc (range u)).symm
  let coupon : Fin P.graph.coupons ≃ Fin (Q.comap hu).graph.coupons :=
    (Equiv.ofBijective _ hc).trans (Q.graph.partCoupon (range u)).symm
  have h₁ : ∀ a, (Q.graph.partArc (range u) (arc a)).1 = α a := fun a =>
    congrArg Subtype.val ((Q.graph.partArc (range u)).apply_symm_apply _)
  have h₂ : ∀ c, (Q.graph.partCoupon (range u) (coupon c)).1 = κ c := fun c =>
    congrArg Subtype.val ((Q.graph.partCoupon (range u)).apply_symm_apply _)
  let F := Q.comapEmbedding hu
  have he : ∀ e : P.graph.Stratum, F.stratum (e.map arc coupon) = e.map α κ := by
    rintro (a | c)
    exacts [congrArg Sum.inl (h₁ a), congrArg Sum.inr (h₂ c)]
  refine ⟨{
    toDiffeomorph := Diffeomorph.refl _ _ _
    isPreserving := ManifoldOrientation.isPreserving_id _
    image_boundaryPoints := image_id _
    image_points := (image_id _).trans hp.symm
    arc := arc
    coupon := coupon
    legs_eq := fun c top => ?_
    image_face := fun e => ?_
    framing_eq := fun e p hp q hq h => ?_
    mapClass_eq := ?_ }, fun _ => rfl⟩
  · refine List.map_injective_iff.2 ((Subtype.val_injective.comp
      (Q.graph.partArc (range u)).injective).prodMap injective_id) ?_
    refine ((Q.graph.map_partLegs hu.isClopen_range (Q.graph.partCoupon (range u) (coupon c))
      top).trans ((congrArg (Q.graph.legs · top) (h₂ c)).trans (hl c top))).trans
        (Eq.trans ?_ List.map_map.symm)
    exact congrArg (List.map · _) (funext fun a => Prod.ext (h₁ a.1).symm rfl)
  · exact hu.injective.image_injective ((congrArg (u '' ·) (image_id _)).trans
      ((hf e).trans (F.image_face (he e)).symm))
  · have h₃ := hr e p hp q (F.face_eq (he e) ▸ hq)
      ((congrArg u h).trans (F.apply_rise (he e) hq (by norm_num)))
    refine ⟨h₃.1, hu.sameRay_of_comp (P.graph.velocity_rise_ne_zero e hp)
      ((Q.comap hu).graph.velocity_rise_ne_zero _ hq) h ?_⟩
    exact (congrArg (SameRay ℝ _) (velocity_congr fun z hz => F.apply_rise (he e) hq hz)).mpr h₃.2
  · obtain ⟨g, h, H⟩ := hm
    exact ⟨g, ⟨h.1.comap (Q.graph.offGraph hu) fun _ hp => hp.imp (hu.mem_boundaryPoints _).2 id,
      (comap_mapClass hu).symm ▸ congrArg (BasedMap.HomotopyClass.comap _ _) h.2⟩,
        fun w w' hw => H w (Q.graph.offGraph hu w') (congrArg u hw)⟩

end MappedGraph

section Restrict

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q Q' : MappedGraph X x}
  {j : P.space.W → Q.space.W} {u : P.space.W → Q'.space.W}

/-- An inclusion of components that carries the inner base points to inner base points carries all
base points to base points. -/
theorem IsInclusion.mem_points (hj : IsInclusion j) (hp : j ⁻¹' Q.points = P.points) (p : P.space.W)
    (h : p ∈ boundaryPoints P.space ∪ P.points) : j p ∈ boundaryPoints Q.space ∪ Q.points :=
  h.imp (hj.mem_boundaryPoints p).2 fun h => hp.ge h

namespace MappedGraph.Embedding

variable (F : P.Embedding Q j)

/-- The class of maps of an embedded graph. -/
theorem comap_mapClass (hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support)
    (hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points) :
    Q.mapClass.comap (F.onComplement hs) (fun p h => hp p h) = P.mapClass := by
  rw [← Q.mk_map, ← P.mk_map]
  exact congrArg BasedMap.HomotopyClass.mk
    (Subtype.ext (ContinuousMap.ext fun w => F.map_eq _ _ rfl))

variable (hj : IsInclusion j) (hs : ∀ e, Q.graph.InPart (range j) e → ∃ e', F.stratum e' = e)
  (hp : j ⁻¹' Q.points = P.points)

include hj hs in
/-- An embedding that reaches all strata on some components reaches all points of the graph
there. -/
theorem mem_support_of_inPart (w : P.space.W) (hw : j w ∈ Q.graph.support) :
    w ∈ P.graph.support := by
  obtain ⟨e, p, hp, he⟩ := Q.graph.mem_support_iff.1 hw
  obtain ⟨e, rfl⟩ := hs e ((Q.graph.thick_mem_iff hj.isClopen_range
    (Q.graph.face_subset e hp (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))).1 ⟨w, he.symm⟩)
  have hp := (F.face_eq rfl).le hp
  exact P.graph.mem_support_iff.2
    ⟨e, p, hp, hj.injective ((F.apply_rise rfl hp (by norm_num)).trans he)⟩

include F hj hs hp in
/-- **An isomorphism restricts to components.** -/
theorem exists_isoComap (Φ : Q.toGGraph.Iso Q'.toGGraph) (hu : IsInclusion u)
    (h : ∀ w, u w = Φ.toDiffeomorph (j w)) :
    ∃ f : P.toGGraph.Iso (Q'.comap hu).toGGraph, ∀ w, f.toDiffeomorph w = w := by
  have hE (e : P.graph.Stratum) : e.map (Φ.arc ∘ F.arc) (Φ.coupon ∘ F.coupon) =
      (F.stratum e).map Φ.arc Φ.coupon := by
    cases e <;> rfl
  have h₁ : u ⁻¹' Q'.points = P.points := by
    rw [← hp, ← Φ.image_points]
    ext w
    rw [mem_preimage, h]
    exact Φ.toDiffeomorph.injective.mem_set_image
  have h₂ (c) (top) : Q'.graph.legs (Φ.coupon (F.coupon c)) top =
      (P.graph.legs c top).map (Prod.map (Φ.arc ∘ F.arc) id) := by
    rw [Φ.legs_eq, F.legs_eq, List.map_map]
    rfl
  have h₃ (e : P.graph.Stratum) : u '' ((P.graph.rise e · 0) '' P.graph.face e) =
      (Q'.graph.rise (e.map (Φ.arc ∘ F.arc) (Φ.coupon ∘ F.coupon)) · 0) ''
        Q'.graph.face (e.map (Φ.arc ∘ F.arc) (Φ.coupon ∘ F.coupon)) := by
    rw [hE, ← Φ.image_face, ← F.image_face rfl]
    exact (image_congr fun w _ => h w).trans (image_comp _ _ _)
  have h₄ (e : P.graph.Stratum) (p) (hp : p ∈ P.graph.face e) (q)
      (hq : q ∈ Q'.graph.face (e.map (Φ.arc ∘ F.arc) (Φ.coupon ∘ F.coupon)))
      (hpq : u (P.graph.rise e p 0) =
        Q'.graph.rise (e.map (Φ.arc ∘ F.arc) (Φ.coupon ∘ F.coupon)) q 0) :
      (∀ b, p.2 = level b ↔ q.2 = level b) ∧ SameRay ℝ (velocity (u ∘ P.graph.rise e p))
        (velocity (Q'.graph.rise (e.map (Φ.arc ∘ F.arc) (Φ.coupon ∘ F.coupon)) q)) := by
    rw [hE] at hq hpq ⊢
    have hr : ∀ z ∈ Icc (-1 : ℝ) 1, u (P.graph.rise e p z) =
        Φ.toDiffeomorph (Q.graph.rise (F.stratum e) p z) :=
      fun z hz => (h _).trans (congrArg Φ.toDiffeomorph (F.apply_rise rfl hp hz))
    obtain ⟨h₅, h₆⟩ := Φ.framing_eq (F.stratum e) p ((F.face_eq rfl).ge hp) q hq
      ((hr 0 (by norm_num)).symm.trans hpq)
    exact ⟨h₅, (congrArg (SameRay ℝ · _) (velocity_congr hr)).mpr h₆⟩
  have h₅ (e) (he : Q'.graph.InPart (range u) e) :
      ∃ e' : P.graph.Stratum, e'.map (Φ.arc ∘ F.arc) (Φ.coupon ∘ F.coupon) = e := by
    obtain ⟨e, rfl⟩ := (Equiv.sumCongr Φ.arc Φ.coupon).surjective e
    obtain ⟨q, hq, hq'⟩ := (Φ.image_face e).subset ⟨_, ⟨_, Q.graph.centre_mem_face e, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := (Q'.graph.thick_mem_iff hu.isClopen_range
      (Q'.graph.face_subset _ hq (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))).2 he
    obtain ⟨e', rfl⟩ := hs e ⟨w, Φ.toDiffeomorph.injective ((h w).symm.trans (hw.trans hq'))⟩
    exact ⟨e', hE e'⟩
  obtain ⟨g, k, H⟩ := Φ.mapClass_eq
  have hs' := F.mem_support_of_inPart hj hs
  have hp' := hj.mem_points hp
  exact MappedGraph.exists_isoComap (P := P.toGGraph) hu h₁ h₂ h₃ h₄ h₅
    ⟨⟨g.1.comap (F.onComplement hs') fun p h => hp' p h, (congrArg (BasedMap.HomotopyClass.comap
      (F.onComplement hs') fun p h => hp' p h) g.2).trans (F.comap_mapClass hs' hp')⟩, k,
        fun w w' hw => H (F.onComplement hs' w) w' (hw.trans (h _))⟩

end MappedGraph.Embedding

end Restrict

namespace MappedGraph.Embedding

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : MappedGraph X x} {Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}
  (F : P.Embedding Q.toMappedGraph j)
  (hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support)
  (hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points)

/-- The coloured graph with the colours of the whole graph. -/
abbrev coloured : ColouredMappedGraph S φ :=
  ⟨P, F.colouring hs hp Q.colouring⟩

/-- The isomorphisms of colours, for any name of the arc. -/
theorem isoAlong_refl {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r))
    {r' : Fin Q.graph.arcs} (hr : r' = F.arc r) {τ : Q.Track (F.point hs hp p) (.inl r')}
    (hτ : F.track hs hp γ hr = τ) :
    isoAlong (P := F.coloured hs hp) F hs hp (fun _ => Iso.refl _) γ hr hτ =
      eqToIso (F.colour_track hs hp Q.colouring.toPrecolouring γ hr hτ.symm) := by
  subst hr hτ
  rfl

/-- The isomorphisms of the bases of coupons. -/
theorem isoBase_refl {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (top : Bool) :
    isoBase (P := F.coloured hs hp) F hs hp (fun _ => Iso.refl _) γ top =
      F.baseEq hs hp Q.colouring.toPrecolouring γ top :=
  congrArg (tensorIso (𝟭 C) (F.length_eq c top)) (funext fun _ => congrArg (signedIso (𝟭 C) · _)
    (F.isoAlong_refl hs hp _ _ _))

/-- **The colours of a part** are those of the whole graph. -/
def isomorphismColouring : Isomorphism (P := F.coloured hs hp) F hs hp where
  iso γ := Iso.refl _
  iso_natural β γ γ' hγ a ha hγ' ha' :=
    ((congrArg (_ ≪≫ ·) (Functor.mapIso_refl _ _)).trans (Iso.trans_refl _)).trans
      (Iso.refl_trans _).symm
  hom_natural γ := by
    rw [F.isoBase_refl hs hp, F.isoBase_refl hs hp]
    exact (Iso.hom_inv_id_assoc _ _).symm

end MappedGraph.Embedding

end FurtherTheory.GraphHQFT

end
