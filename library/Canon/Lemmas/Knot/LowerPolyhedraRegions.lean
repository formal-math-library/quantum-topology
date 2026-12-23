/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.LowerPolyhedra
import Canon.Lemmas.SkeinStructure.StateSurface.RegionsUnder

/-!
# The lower regions and the components of the plane off the state circles

The lower regions of an all-`A` state surface, from which undercrossings are seen, correspond
one-to-one to the components of the projection plane off the state circles that contain a crossing
of the diagram: under each point of such a component lies its lower region.

## Main results

* `Knot.mem_lowerRegions_iff`
* `Knot.exists_lowerRegions_equiv`
-/

open Set Topology Metric
open scoped Manifold

namespace Knot

open Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The inverse stereographic projection keeps closures. -/
theorem stereoInv_mem_closure_image {q : EuclideanSpace ℝ (Fin 3)}
    {A : Set (EuclideanSpace ℝ (Fin 3))} :
    stereoInv q ∈ closure (stereoInv '' A) ↔ q ∈ closure A := by
  rw [isOpenEmbedding_stereoInv.isEmbedding.closure_eq_preimage_closure_image]
  rfl

/-- The lower regions are the images of regions of space. -/
theorem mem_lowerRegions_iff {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    C ∈ lowerRegions L F ↔ ∃ p ∈ {q | q 2 < 0} \ F,
      (∃ q ∈ L.carrier, q 2 < 0 ∧ q ∈ closure (connectedComponentIn ({q | q 2 < 0} \ F) p)) ∧
      C = stereoInv '' connectedComponentIn ({q | q 2 < 0} \ F) p := by
  have key : ∀ p, connectedComponentIn (stereoInv '' {q | q 2 < 0} \ stereoInv '' F)
      (stereoInv p) = stereoInv '' connectedComponentIn ({q | q 2 < 0} \ F) p := fun p => by
    rw [isOpenEmbedding_stereoInv.isEmbedding.image_connectedComponentIn_eq,
      image_sdiff stereoInv_injective]
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hpF⟩, ⟨q, hqL, hq, hqp⟩, rfl⟩
    rw [key] at hqp ⊢
    exact ⟨p, ⟨hp, fun h => hpF (mem_image_of_mem _ h)⟩,
      ⟨q, hqL, hq, stereoInv_mem_closure_image.1 hqp⟩, rfl⟩
  · rintro ⟨p, hp, ⟨q, hqL, hq, hqp⟩, rfl⟩
    refine ⟨stereoInv p, ⟨mem_image_of_mem _ hp.1, fun ⟨r, hr, e⟩ =>
      hp.2 (stereoInv_injective e ▸ hr)⟩, ⟨q, hqL, hq, ?_⟩, (key p).symm⟩
    rw [key]
    exact stereoInv_mem_closure_image.2 hqp

/-- **The lower regions correspond to the components of the plane off the state circles that
contain a crossing.**  Under each point of such a component lies one region, and it is the same for
all of them. -/
theorem exists_lowerRegions_equiv (hF : D.IsAllAStateSurface L F) :
    ∃ (φ : D.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : D.crossings → ℝ → ℝ)
      (s : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ x : D.crossings, IsCrossingBox L.carrier x (φ x) (a x) (b x)) ∧
      (Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square)) ∧
      s = ((⋃ i, range (D i)) \ ⋃ x, φ x '' square) ∪ ⋃ x, φ x '' cornerSegments ∧
      ∃ e : {R // ∃ x : D.crossings, R = connectedComponentIn sᶜ x} ≃ lowerRegions L F,
        ∀ R, ∀ q ∈ R.1, ∀ C, stereoInv (lift q 0) ∈ closure C.1 ↔ C = e R := by
  obtain ⟨-, φ, a, b, hbox, hdis, hplane, m, Δ, hemb, hflat, hΔd, hlow, hcirc, hmeet, rfl⟩ := hF
  have : Finite D.crossings := D.finite_crossings.to_subtype
  let S : LowerSystem D.crossings m := ⟨φ, a, b, Δ, fun x => by
    obtain ⟨-, hc, hi, hd, ha, hb, h1, h2, h3, h4, hab, -⟩ := hbox x
    exact ⟨hc, hi, fun p hp => (hd p hp).ne', ha, hb, h1, h2, h3, h4, hab⟩, hdis, hemb, hflat, hΔd,
    hlow, fun j x p hp => by
      obtain ⟨q, -, rfl⟩ := hmeet j x hp
      simp [lift]⟩
  set s := ((⋃ i, range (D i)) \ ⋃ x, φ x '' square) ∪ ⋃ x, φ x '' cornerSegments with hs
  refine ⟨φ, a, b, s, hbox, hdis, rfl, ?_⟩
  change ∃ e : _ ≃ lowerRegions L S.surface, _
  have hlift2 : ∀ q t, lift q t 2 = t := fun q t => by simp [lift]
  -- the state circles are the rims of the discs
  have hrims : {r | ∀ j, lift r 0 ∉ range (S.Δ j)} = sᶜ := by
    ext r
    refine ⟨fun hr hrs => ?_, fun hr j ⟨z, hz⟩ => hr ?_⟩
    · obtain ⟨j, z, -, hz⟩ := mem_iUnion.1 (hcirc.superset (mem_image_of_mem _ hrs))
      exact hr j ⟨z, hz⟩
    · have hz1 : ‖(z : ℂ)‖ = 1 := (hlow j z).2.1 ((congrArg (· 2) hz).trans (hlift2 _ _))
      obtain ⟨r', hr', e⟩ := hcirc.subset (mem_iUnion.2 ⟨j, z, hz1, hz⟩)
      have := congrArg vertProj e
      rw [vertProj_lift, vertProj_lift] at this
      exact this ▸ hr'
  obtain ⟨N, hN⟩ := S.exists_regionsUnder
  rw [hrims] at hN
  -- the crossings are off the state circles
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ square := ⟨by norm_num, by norm_num⟩
  have hx : ∀ x : D.crossings, (x : EuclideanSpace ℝ (Fin 2)) ∈ sᶜ := by
    rintro x (h | h)
    · exact h.2 (mem_iUnion.2 ⟨x, (0, 0), h0, (hbox x).1⟩)
    · obtain ⟨y, _, ⟨σ, w, hσ, hw, rfl⟩, e⟩ := mem_iUnion.1 h
      have hsq : ((1 - w) * σ, -(w * σ)) ∈ square :=
        model_mem_square (by rcases hσ with rfl | rfl <;> norm_num) hw
      obtain rfl : y = x := by
        by_contra hne
        exact disjoint_left.1 (hdis hne) ⟨_, hsq, e⟩ ⟨(0, 0), h0, (hbox x).1⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj ((hbox y).2.2.1 hsq h0 (e.trans (hbox y).1.symm))
      rcases hσ with rfl | rfl <;> linarith
  have hmem : ∀ x : D.crossings, stereoInv '' N x ∈ lowerRegions L S.surface := fun x => by
    obtain ⟨⟨p, hp, e⟩, -, hNp⟩ := hN x (hx x)
    obtain ⟨hφ0, -, -, -, -, -, -, -, -, -, hab, hL⟩ := hbox x
    rw [e]
    exact mem_lowerRegions_iff.2 ⟨p, hp, ⟨_, (hL.ge (Or.inr ⟨0, by norm_num, rfl⟩)).1,
      (hlift2 _ _).trans_lt (hab 0 (by norm_num)).2,
      ((hNp p hp).2 x hφ0 0 (by norm_num)).2 e.symm⟩, rfl⟩
  have hsurj : ∀ C ∈ lowerRegions L S.surface, ∃ x : D.crossings, C = stereoInv '' N x := by
    intro C hC
    obtain ⟨p, hp, ⟨q, hqL, hq, hqp⟩, rfl⟩ := mem_lowerRegions_iff.1 hC
    obtain ⟨x, hqx⟩ : ∃ x, vertProj q ∈ φ x '' square := by
      by_contra hn
      push Not at hn
      exact hq.ne (hplane q hqL hn)
    obtain ⟨hφ0, -, -, -, -, -, ha1, ha2, hb1, hb2, hab, hL⟩ := hbox x
    have hends : ∀ {t : ℝ} {h : ℝ → ℝ}, t ∈ Icc (-1 : ℝ) 1 → h (-1) = 0 → h 1 = 0 → h t < 0 →
        t ∈ Ioo (-1 : ℝ) 1 := fun {t h} ht h1 h2 hlt =>
      ⟨ht.1.lt_of_ne fun e => hlt.ne (e ▸ h1), ht.2.lt_of_ne fun e => hlt.ne (e ▸ h2)⟩
    rcases hL.subset ⟨hqL, hqx⟩ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have hat : a x t < 0 := (hlift2 _ _).symm.trans_lt hq
      exact absurd (hab t (hends ht ha1 ha2 hat)).1 hat.not_gt
    · have hbt : b x t < 0 := (hlift2 _ _).symm.trans_lt hq
      exact ⟨x, congrArg _ ((((hN x (hx x)).2.2 p hp).2 x hφ0 t (hends ht hb1 hb2 hbt)).1 hqp)⟩
  refine ⟨Equiv.ofBijective (fun R => ⟨stereoInv '' N R.2.choose, hmem _⟩)
    ⟨fun R R' h => ?_, fun C => ?_⟩, fun R q hq C => ?_⟩
  · have h' := ((hN _ (hx _)).2.1 _ (hx _)).1
      (image_injective.2 stereoInv_injective (congrArg Subtype.val h))
    exact Subtype.ext (R.2.choose_spec.trans
      ((connectedComponentIn_eq h').trans R'.2.choose_spec.symm))
  · obtain ⟨x, hC⟩ := hsurj C.1 C.2
    have hR : ∃ y : D.crossings, connectedComponentIn sᶜ x = connectedComponentIn sᶜ y := ⟨x, rfl⟩
    refine ⟨⟨_, hR⟩, Subtype.ext (Eq.trans ?_ hC.symm)⟩
    exact congrArg (stereoInv '' ·) (((hN x (hx x)).2.1 _ (hx _)).2
      (hR.choose_spec.symm.subset (mem_connectedComponentIn (hx _)))).symm
  · rw [R.2.choose_spec] at hq
    have hqs := connectedComponentIn_subset _ _ hq
    obtain ⟨p, hp, -, hC⟩ := mem_lowerRegions_iff.1 C.2
    refine Iff.trans ?_ Subtype.ext_iff.symm
    change _ ↔ C.1 = stereoInv '' N R.2.choose
    rw [((hN _ (hx _)).2.1 q hqs).2 hq, hC, stereoInv_mem_closure_image]
    exact ((hN q hqs).2.2 p hp).1.trans (image_injective.2 stereoInv_injective).eq_iff.symm

end Knot
