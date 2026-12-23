/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.Primitive
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.Fold
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.PartialPullback
import Canon.Lemmas.GordonLitherland.Branched.EmbeddedLoop
import Canon.Lemmas.Knot.HalfSolvable.LinkingMove

/-!
# Classes of pushed curves in the sphere

A band of a cut surface in the exterior of a knot pushes the curves of the surface.  A curve pushed
to a positive height has a class with compact support in the band near this height, and the class
has a primitive whose values are linking numbers.  The pull back of the class by the fold of the
band is the coboundary of a cochain that is supported below.

## Main definitions and results

* `FurtherTheory.RhoInvariant.seamLayer β p q`: the part of the open seam between two heights.
* `FurtherTheory.RhoInvariant.IsFoldedClass`: the class, its primitive and that of the fold.
* `FurtherTheory.RhoInvariant.exists_isFoldedClass`: existence.
-/

open Set Topology AlgebraicTopology FarTopology.Rank.Base Knot Knot.HalfSolvable
open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier StandardCut.level)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  (β : C(StandardCut.carrier g × ℝ, T.exterior))

/-- The open seam in the sphere. -/
def seamSphere : C(seamInterior g, Sphere₃) := (bandSphere β).restrict (seamInterior g)

/-- The part of the open seam between two heights, in the sphere. -/
def seamLayer (p q : ℝ) : Set Sphere₃ :=
  bandSphere β '' {y | (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧ y.2 ∈ Ioo p q}

/-- The cochain `l` is a primitive of a class dual to the closed curve `γ`, with support in the part
`C` of the band between the heights `p` and `q`, and `m` is a primitive of its pull back by the
fold. -/
structure IsFoldedClass (O : singularChain Sphere₃ 3 → Sphere₃ → Prop)
    (e : C(EuclideanSpace ℝ (Fin 3), Sphere₃)) (κ : ℚ) (γ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (p q : ℝ) (C : Set (StandardCut.carrier g × ℝ)) (l m : singularCochain Sphere₃ ℚ 1) :
    Prop where
  /-- The support is compact. -/
  isCompact : IsCompact C
  /-- The support lies between the heights. -/
  mem : ∀ y ∈ C, (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧ y.2 ∈ Ioo p q
  /-- The class vanishes off the support. -/
  support : IsVanishingOn (singularCoboundary ℚ Sphere₃ ℚ 1 l) (bandSphere β '' C)ᶜ
  /-- The folded class vanishes off the folded support. -/
  support_fold : IsVanishingOn (singularCoboundary ℚ Sphere₃ ℚ 1 m) (bandSphere β '' folded C)ᶜ
  /-- The primitive of the folded class is supported below. -/
  support_below : IsVanishingOn m (bandSphere β '' below C)ᶜ
  /-- On the open seam the one class is the pull back of the other. -/
  fold : singularCochainMap ℚ ℚ 2 (seamSphere β) (singularCoboundary ℚ Sphere₃ ℚ 1 m) =
    singularCochainMap ℚ ℚ 2 (seamFold g)
      (singularCochainMap ℚ ℚ 2 (seamSphere β) (singularCoboundary ℚ Sphere₃ ℚ 1 l))
  /-- The values of the primitive are linking numbers. -/
  value : ∀ c : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => c (Circle.exp t)) →
    (∀ w, e (c w) ∉ seamLayer β p q) → Finsupp.linearCombination ℤ l (loopChain (e.comp c)) =
      (curveLinkingNumber (fun t => γ (Circle.exp t)) (fun t => c (Circle.exp t)) : ℚ)
  /-- The class is dual to the curve. -/
  pairing : ∀ x ∈ cocyclesOn (seamLayer β p q) 1,
    Oriented.cupPairing O (seamLayer β p q) x (singularCoboundary ℚ Sphere₃ ℚ 1 l) =
      κ * Finsupp.linearCombination ℤ x (loopChain (e.comp γ))

variable {β}

/-- On the open seam the band is injective. -/
theorem mem_of_seamSphere_mem (hb : IsOpenEmbedding (seamSphere β))
    {C : Set (StandardCut.carrier g × ℝ)} (hC : C ⊆ seamInterior g) {y : seamInterior g}
    (h : seamSphere β y ∈ bandSphere β '' C) : y.1 ∈ C := by
  obtain ⟨z, hz, hzy⟩ := h
  have h' : seamSphere β ⟨z, hC hz⟩ = seamSphere β y := hzy
  rw [← hb.injective h']
  exact hz

/-- A part of the open seam is open in the sphere. -/
theorem isOpen_seamLayer (hb : IsOpenEmbedding (seamSphere β)) {p q : ℝ} (hp : -1 ≤ p)
    (hq : q ≤ 1) : IsOpen (seamLayer β p q) := by
  have h : seamLayer β p q = seamSphere β '' {y | y.1.2 ∈ Ioo p q} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy.1, Ioo_subset_Ioo hp hq hy.2⟩, hy.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, ⟨y.2.1, hy⟩, rfl⟩
  rw [h]
  exact hb.isOpenMap _ (isOpen_Ioo.preimage (by fun_prop))

/-- The segments between two closed curves, parameter by parameter. -/
def segmentHomotopy (γ c : C(Circle, EuclideanSpace ℝ (Fin 3))) :
    C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun y => (1 - (y.1 : ℝ)) • γ y.2 + (y.1 : ℝ) • c y.2, by fun_prop⟩

/-- A primitive of a class with compact support in the open seam of positive heights has with it a
primitive of the fold. -/
theorem exists_fold (hb : IsOpenEmbedding (seamSphere β)) {C : Set (StandardCut.carrier g × ℝ)}
    (hC : IsCompact C) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hCt : ∀ y ∈ C, (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧ y.2 ∈ Ioo 0 t)
    {u : singularCochain Sphere₃ ℚ 2} (hu : singularCoboundary ℚ Sphere₃ ℚ 2 u = 0)
    (huC : IsVanishingOn u (bandSphere β '' C)ᶜ) :
    ∃ m : singularCochain Sphere₃ ℚ 1,
      IsVanishingOn (singularCoboundary ℚ Sphere₃ ℚ 1 m) (bandSphere β '' folded C)ᶜ ∧
      IsVanishingOn m (bandSphere β '' below C)ᶜ ∧
      singularCochainMap ℚ ℚ 2 (seamSphere β) (singularCoboundary ℚ Sphere₃ ℚ 1 m) =
        singularCochainMap ℚ ℚ 2 (seamFold g) (singularCochainMap ℚ ℚ 2 (seamSphere β) u) := by
  have hbelow : ∀ z ∈ below C, z ∈ seamInterior g := fun z ⟨s, hs, hz⟩ =>
    ⟨(hCt _ hz).1, abs_lt.1 (hs.trans_lt ((hCt _ hz).2.2.trans ht.2))⟩
  have hfolded : ∀ z ∈ folded C, z ∈ seamInterior g := fun z hz =>
    hbelow z (folded_subset_below C hz)
  have hCi : ∀ z ∈ C, z ∈ seamInterior g := fun z hz => ⟨(hCt z hz).1,
    by linarith [(hCt z hz).2.1], (hCt z hz).2.2.trans ht.2⟩
  have hrange : ∀ D : Set (StandardCut.carrier g × ℝ), (∀ z ∈ D, z ∈ seamInterior g) →
      bandSphere β '' D ⊆ range (seamSphere β) := by
    rintro D hD _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hD z hz⟩, rfl⟩
  set v := singularCochainMap ℚ ℚ 2 (seamSphere β) u with hv
  have hv0 : singularCoboundary ℚ (seamInterior g) ℚ 2 v = 0 := by
    rw [hv, ← singularCochainMap_singularCoboundary, hu, map_zero]
  have hvC : IsVanishingOn v (Subtype.val ⁻¹' C)ᶜ :=
    (huC.singularCochainMap ℚ (seamSphere β)).mono fun y hy h =>
      hy (mem_of_seamSphere_mem hb hCi h)
  obtain ⟨τ, hτ, hτK, hτv⟩ := exists_extended_pullback hb
    ((isCompact_folded hC).image (bandSphere β).continuous).isClosed (hrange _ hfolded)
    (seamFold g) hv0 hvC fun y hy => ⟨y.1, hy, rfl⟩
  obtain ⟨ζ, hζ, hζC⟩ := exists_fold_primitive ht (fun y hy => (hCt y hy).2.2) hv0 hvC
  obtain ⟨m, hm, hmK⟩ := exists_extended_primitive hb
    ((isCompact_below hC).image (bandSphere β).continuous).isClosed (hrange _ hbelow) hτ
    (hτK.mono (compl_subset_compl.2 (image_mono (folded_subset_below C)))) (hζ.trans hτv.symm)
    (hζC.mono fun y hy h => hy ⟨y.1, h, rfl⟩)
  exact ⟨m, hm ▸ hτK, hmK, hm ▸ hτv⟩

/-- **Folded classes exist**, with one nonzero factor for all curves and heights. -/
theorem exists_isFoldedClass (hb : IsOpenEmbedding (seamSphere β))
    [Subsingleton (singularCohomologyB ℚ Sphere₃ ℚ 1)]
    {O : singularChain Sphere₃ 3 → Sphere₃ → Prop}
    (hO : IsOrientation O) (e : C(EuclideanSpace ℝ (Fin 3), Sphere₃)) (he : IsOpenEmbedding e) :
    ∃ κ : ℚ, κ ≠ 0 ∧ ∀ (γ : C(Circle, EuclideanSpace ℝ (Fin 3))) (p q : ℝ),
      ContDiff ℝ 1 (fun t => γ (Circle.exp t)) → 0 ≤ p → p < q → q < 1 →
      (∀ w, e (γ w) ∈ seamLayer β p q) → ∃ C l m, IsFoldedClass β O e κ γ p q C l m := by
  obtain ⟨κ, hκ, key⟩ := exists_knotPrimitive hO e he
  refine ⟨κ, hκ, fun γ p q hγ hp hpq hq hγB => ?_⟩
  set B := seamLayer β p q with hBdef
  have hB : IsOpen B := isOpen_seamLayer hb (by linarith) hq.le
  obtain ⟨K, hK⟩ := GordonLitherland.exists_link_segment_subset (hB.preimage e.continuous)
    hγ.continuous (fun t => congrArg γ (Circle.periodic_exp t)) fun t => hγB (Circle.exp t)
  obtain ⟨d, hd⟩ := exists_circleMap_of_periodic ((K.contDiff 0).continuous) (K.periodic 0)
  have hseg : ∀ y, e (segmentHomotopy γ d y) ∈ B := by
    rintro ⟨τ, w⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact hK t ⟨1 - τ, τ, sub_nonneg.2 τ.2.2, τ.2.1, by ring, by rw [← hd]; rfl⟩
  have hs0 : ∀ w, segmentHomotopy γ d (0, w) = γ w := fun w => by simp [segmentHomotopy]
  have hs1 : ∀ w, segmentHomotopy γ d (1, w) = d w := fun w => by simp [segmentHomotopy]
  obtain ⟨l, hl⟩ := key K B hB fun t => hK t (right_mem_segment ℝ _ _)
  obtain ⟨⟨L, hL, hLB, hlL⟩, hcl⟩ := mem_compactSupportCocycles.1 hl.support
  have hLr : L ⊆ range (seamSphere β) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hLB hx
    exact ⟨⟨y, hy.1, by linarith [hy.2.1], hy.2.2.trans hq⟩, rfl⟩
  set C : Set (StandardCut.carrier g × ℝ) := Subtype.val '' (seamSphere β ⁻¹' L) with hCdef
  have hCL : bandSphere β '' C = L := by
    rw [hCdef, image_image]
    exact image_preimage_eq_of_subset hLr
  have hC : IsCompact C :=
    (hb.isEmbedding.isInducing.isCompact_preimage' hL hLr).image continuous_subtype_val
  have hmem : ∀ y ∈ C, (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧
      y.2 ∈ Ioo p q := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, h⟩ := hLB hy
    have h' : seamSphere β ⟨z, hz.1, by linarith [hz.2.1], hz.2.2.trans hq⟩ = seamSphere β y := h
    rw [← hb.injective h']
    exact hz
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_fold hb hC ⟨hp.trans_lt hpq, hq⟩
    (fun y hy => ⟨(hmem y hy).1, hp.trans_lt (hmem y hy).2.1, (hmem y hy).2.2⟩) hcl
    (hCL.symm ▸ hlL)
  refine ⟨C, l, m, hC, hmem, hCL.symm ▸ hlL, hm1, hm2, hm3, fun c hc hcB => ?_, fun x hx => ?_⟩
  · have hK1 : ContDiff ℝ 1 (K 0) := (K.contDiff 0).of_le ENat.LEInfty.out
    have hmiss : ∀ y, segmentHomotopy γ d y ∉ range fun t => c (Circle.exp t) := by
      rintro y ⟨t, ht⟩
      exact hcB (Circle.exp t) ((show c (Circle.exp t) = _ from ht) ▸ hseg y)
    rw [hl.value c hc fun w ⟨s, hs⟩ => hcB w (hs ▸ hK s (right_mem_segment ℝ _ _)),
      curveLinkingNumber_symm hK1 hc fun s t h => hcB _ (h ▸ hK s (right_mem_segment ℝ _ _)),
      ← curveLinkingNumber_eq_of_homotopy hc (fun t => congrArg c (Circle.periodic_exp t)) hγ hK1
        (segmentHomotopy γ d) hmiss (fun t => hs0 _) (fun t => (hs1 _).trans (hd t)),
      curveLinkingNumber_symm hc hγ fun s t h => hcB (Circle.exp s) (h ▸ hγB _)]
  · rw [hl.pairing d hd x hx, linearCombination_loopChain_eq_rat hx (e.comp (segmentHomotopy γ d))
      hseg (e.comp γ) (e.comp d) (fun w => congrArg e (hs0 w)) fun w => congrArg e (hs1 w)]

end FurtherTheory.RhoInvariant
