/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Part
import Canon.Lemmas.FurtherTheorems.GraphHQFT.ImageGraph
import Canon.Lemmas.FurtherNotions.LensSkein.GlueAlong

/-!
# Ribbon graphs on components

The strata of a ribbon graph on some components of a manifold form a ribbon graph.

## Main definitions

* `FurtherTheory.GraphHQFT.IsInclusion`: inclusions of components of cobordisms.
* `FurtherTheory.GraphHQFT.RibbonGraph.comap`: the ribbon graph on these components.
-/

open Set Function RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {V W : HQFT.Cobordism.{0} 2}

/-- **An inclusion of components**: an injective local diffeomorphism that preserves the orientation
and the base points of the boundary. -/
structure IsInclusion (u : V.W → W.W) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ u
  injective : Injective u
  isPreserving : V.orientation.IsPreserving W.orientation u
  mem_boundaryPoints : ∀ v, u v ∈ boundaryPoints W ↔ v ∈ boundaryPoints V

namespace IsInclusion

variable {u : V.W → W.W} (hu : IsInclusion u)

include hu

theorem isOpenEmbedding : Topology.IsOpenEmbedding u :=
  .of_continuous_injective_isOpenMap hu.isLocalDiffeomorph.contMDiff.continuous hu.injective
    hu.isLocalDiffeomorph.isOpenMap

theorem isClopen_range : IsClopen (range u) :=
  ⟨(isCompact_range hu.isOpenEmbedding.continuous).isClosed, hu.isOpenEmbedding.isOpen_range⟩

theorem mem_boundary_iff (v : V.W) :
    u v ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ v ∈ (𝓡∂ (2 + 1)).boundary V.W :=
  Set.ext_iff.1 (hu.isLocalDiffeomorph.preimage_boundary (by simp)) v

theorem keepsBoundary : KeepsBoundary u :=
  .of_mapsTo (fun v => (hu.mem_boundary_iff v).2) hu.mem_boundaryPoints

/-- The inverse of an inclusion carries thickened strata to thickened strata. -/
theorem isThick_invFun [Nonempty V.W] {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W F f)
    (h : MapsTo f box (range u)) : IsThick V F (invFun u ∘ f) := by
  have hinv := leftInverse_invFun hu.injective
  have hs : ∀ v, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (invFun u) (u v) := fun v => by
    obtain ⟨Φ, hv, he⟩ := hu.isLocalDiffeomorph v
    have hm : u v ∈ Φ.target := by
      rw [he hv]
      exact Φ.map_source' hv
    refine (Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds hm)).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hm] with y hy
    have h : u (Φ.invFun y) = y := (he (Φ.map_target' hy)).trans (Φ.right_inv' hy)
    exact (congrArg (invFun u) h).symm.trans (hinv _)
  refine FurtherTheorems.GraphHQFT.isThick_comp hf hu.isClopen_range.2 ?_ ?_ ?_ ?_ h
  · rintro _ ⟨v, rfl⟩
    exact (hs v).contMDiffWithinAt
  · rintro _ ⟨v, rfl⟩
    refine Manifold.Orientation.PreservesAt.of_comp_right
      ((V.orientation.preservesAt_toOrientation_iff W.orientation v).2 (hu.isPreserving v)) ?_
      ((hs v).mdifferentiableAt (by simp))
      ((hu.isLocalDiffeomorph.contMDiff v).mdifferentiableAt (by simp))
    rw [invFun_comp hu.injective]
    exact V.orientation.toOrientation.preservesAt_id v
  · rintro _ ⟨v, rfl⟩ _ ⟨v', rfl⟩ e
    rw [hinv, hinv] at e
    rw [e]
  · rintro _ ⟨v, rfl⟩
    rw [hinv, hu.mem_boundary_iff]

end IsInclusion

namespace RibbonGraph

variable (Γ : RibbonGraph W) {u : V.W → W.W} (hu : IsInclusion u)

variable (u) in
/-- The inverse of an inclusion on the components of a stratum. -/
def back {e : Γ.Stratum} (he : Γ.InPart (range u) e) : W.W → V.W :=
  @invFun _ _ ⟨he.choose⟩ u

theorem apply_back {e e' : Γ.Stratum} (he : Γ.InPart (range u) e) (hO : IsClopen (range u))
    (he' : Γ.InPart (range u) e') {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    u (Γ.back u he (Γ.thick e' p)) = Γ.thick e' p :=
  @invFun_eq _ _ ⟨he.choose⟩ u _ ((Γ.thick_mem_iff hO hp).2 he')

/-- The inverse of an inclusion is injective on the thickened strata. -/
theorem eq_of_back_eq {e e' : Γ.Stratum} (he : Γ.InPart (range u) e) (he' : Γ.InPart (range u) e')
    (hO : IsClopen (range u)) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : Γ.back u he (Γ.thick e p) = Γ.back u he' (Γ.thick e' q)) :
    Γ.thick e p = Γ.thick e' q := by
  rw [← Γ.apply_back he hO he hp, h, Γ.apply_back he' hO he' hq]

/-- The numbers of the ends on a base of a coupon. -/
theorem mem_partLegs_iff {O : Set W.W} (hO : IsClopen O) (c : {c // Γ.InPart O (.inr c)})
    (top : Bool) (r : Fin (Nat.card {a // Γ.InPart O (.inl a)})) (e : Bool) :
    (r, e) ∈ Γ.partLegs hO c top ↔ ((Γ.partArc O r).1, e) ∈ Γ.legs c.1 top := by
  rw [← Γ.map_partLegs hO c top, List.mem_map]
  refine ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
  rintro ⟨⟨r', e'⟩, h, h'⟩
  obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h'
  rwa [(Γ.partArc O).injective (Subtype.ext h₁.symm)]

/-- An end of an arc in a part is on a coupon if it is on one in the part. -/
theorem forall_notMem_partLegs_iff {O : Set W.W} (hO : IsClopen O)
    (r : Fin (Nat.card {a // Γ.InPart O (.inl a)})) (e : Bool) :
    (∀ c top, (r, e) ∉ Γ.partLegs hO (Γ.partCoupon O c) top) ↔
      ∀ c top, ((Γ.partArc O r).1, e) ∉ Γ.legs c top := by
  simp only [Γ.mem_partLegs_iff]
  refine ⟨fun h c top hm => ?_, fun h c => h _⟩
  have := h ((Γ.partCoupon O).symm ⟨c, (Γ.inPart_arc_iff hO hm).1 (Γ.partArc O r).2⟩) top
  rw [Equiv.apply_symm_apply] at this
  exact this hm

include hu in
/-- **The ribbon graph on some components.** -/
def comap : RibbonGraph V where
  arcs := Nat.card {a // Γ.InPart (range u) (.inl a)}
  coupons := Nat.card {c // Γ.InPart (range u) (.inr c)}
  legs c := Γ.partLegs hu.isClopen_range (Γ.partCoupon (range u) c)
  arc a := Γ.back u (Γ.partArc (range u) a).2 ∘ Γ.arc (Γ.partArc (range u) a)
  coupon c := Γ.back u (Γ.partCoupon (range u) c).2 ∘ Γ.coupon (Γ.partCoupon (range u) c)
  isThick_arc a := by
    simp only [Γ.forall_notMem_partLegs_iff]
    have ha := (Γ.partArc (range u) a).2
    have : Nonempty V.W := ⟨ha.choose⟩
    exact hu.isThick_invFun (Γ.isThick_arc _) fun p hp =>
      (Γ.thick_mem_iff hu.isClopen_range (e := .inl _) hp).2 ha
  isThick_coupon c := by
    have hc := (Γ.partCoupon (range u) c).2
    have : Nonempty V.W := ⟨hc.choose⟩
    exact hu.isThick_invFun (Γ.isThick_coupon _) fun p hp =>
      (Γ.thick_mem_iff hu.isClopen_range (e := .inr _) hp).2 hc
  arc_eq_coupon c top i := by
    let d := Γ.partCoupon (range u) c
    have hl : (Γ.partLegs hu.isClopen_range d top).length = (Γ.legs d.1 top).length :=
      List.length_pmap
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon d.1 top (i.cast hl)
    have hi := Γ.get_partLegs hu.isClopen_range d top i (i.cast hl).2
    refine ⟨δ, hδ, fun s hs z hz t ht => congrArg (Γ.back u d.2) ?_⟩
    have := H s hs z hz t ht
    rw [show (Γ.legs d.1 top).get (i.cast hl) = _ from hi] at this
    exact this.trans (congrArg (fun n => Γ.coupon d.1 (joint n i _ top s t z)) hl.symm)
  coupon_disjoint c c' hc := disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact (Γ.coupon_disjoint _ _ fun h => hc ((Γ.partCoupon _).injective (Subtype.ext h))).ne_of_mem
      (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (Γ.eq_of_back_eq (e := .inr _) (e' := .inr _)
        (Γ.partCoupon _ c').2 (Γ.partCoupon _ c).2 hu.isClopen_range hq hp h).symm
  arc_disjoint a a' ha := disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact (Γ.arc_disjoint _ _ fun h => ha ((Γ.partArc _).injective (Subtype.ext h))).ne_of_mem
      (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (Γ.eq_of_back_eq (e := .inl _) (e' := .inl _)
        (Γ.partArc _ a').2 (Γ.partArc _ a).2 hu.isClopen_range hq hp h).symm
  arc_coupon a c p hp q hq h := by
    obtain ⟨e, top, hm, hl⟩ := Γ.arc_coupon _ _ p hp q hq (Γ.eq_of_back_eq (e := .inl _)
      (e' := .inr _) (Γ.partArc _ a).2 (Γ.partCoupon _ c).2 hu.isClopen_range hp hq h)
    exact ⟨e, top, (Γ.mem_partLegs_iff ..).2 hm, hl⟩
  end_notMem a e ha h := by
    refine Γ.end_notMem _ e ((Γ.forall_notMem_partLegs_iff hu.isClopen_range a e).1 ha) ?_
    exact mem_of_eq_of_mem (Γ.apply_back (e' := .inl _) (Γ.partArc _ a).2 hu.isClopen_range
      (Γ.partArc _ a).2 ⟨by norm_num, level_mem e, by norm_num⟩).symm
        ((hu.mem_boundaryPoints _).2 h)

end RibbonGraph

end FurtherTheory.GraphHQFT

end
