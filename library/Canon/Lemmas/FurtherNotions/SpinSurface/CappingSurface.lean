/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.GordonLitherland.SeifertFraming
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.FurtherNotions.SpinSurface.Setting

/-!
# Every link of the 3-sphere bounds a surface in the ball

A link of the 3-sphere, with any number of components, is the boundary of a compact orientable
smooth surface that is properly embedded in the closed unit ball and has no closed component: a
Seifert surface of the link, pushed into the ball.

## Main results

* `FurtherNotions.SpinSurface.exists_cappingSurface`: the surface of a link.
* `FurtherNotions.SpinSurface.exists_isCappingSurface`: the surface of some of its components.
-/

open scoped Manifold ContDiff
open Knot Metric Set

noncomputable section

namespace FurtherNotions.SpinSurface

/-- A homeomorphism of two sets carries the type of a connected component to the corresponding
component. -/
theorem exists_isOfType_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {F : Set Y} (e : S ≃ₜ F)
    (h : ∀ q ∈ F, ∃ g b : ℕ, 0 < b ∧ Surface.IsOfType (connectedComponentIn F q) g b 0)
    {p : X} (hp : p ∈ S) :
    ∃ g b : ℕ, 0 < b ∧ Surface.IsOfType (connectedComponentIn S p) g b 0 := by
  obtain ⟨g, b, hb, ht⟩ := h _ (e ⟨p, hp⟩).2
  refine ⟨g, b, hb, ht.of_homeomorph ?_⟩
  have h1 : e '' connectedComponent (⟨p, hp⟩ : S) = connectedComponent (e ⟨p, hp⟩) := by
    rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
      e.image_connectedComponentIn (mem_univ _), image_univ, e.range_coe]
  rw [connectedComponentIn_eq_image hp, connectedComponentIn_eq_image (e ⟨p, hp⟩).2]
  exact ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
    ((Homeomorph.setCongr h1.symm).trans (e.image _).symm)).trans
      (Topology.IsEmbedding.subtypeVal.homeomorphImage _)

/-- **Every link of the 3-sphere bounds a surface in the ball**: a compact orientable smooth
surface, properly embedded and transverse to the sphere, without closed components. -/
theorem exists_cappingSurface {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ S : Set (EuclideanSpace ℝ (Fin 4)), IsCompact S ∧
      (∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
        p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
        φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) ∧
      S ∩ sphere 0 1 = Subtype.val '' L.carrier ∧
      ∀ p ∈ S, ∃ g b : ℕ, 0 < b ∧ Surface.IsOfType (connectedComponentIn S p) g b 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, isCompact_empty, by simp, ?_, by simp⟩
    simp [Link.carrier]
  obtain ⟨k, A, hk, -⟩ := L.exists_rotate_eq_toSphere
  obtain ⟨F, -, ⟨hF, hint, hedge, htype⟩, -⟩ := exists_isOrientedSurface hn k
  set ψ := Manifold.sphereDiffeomorph (n := 3) A.symm with hψ
  have hcar : L.carrier = ψ '' (stereoInv '' k.carrier) := by
    conv_lhs => rw [← L.rotate_rotate_symm A]
    rw [← Link.carrier_toSphere, ← hk]
    exact Link.carrier_rotate _ _
  have hC : IsCompact L.carrier := by
    refine isCompact_iUnion fun i => ?_
    rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (L.contMDiff i).continuous
  obtain ⟨S, hchart, hS, ⟨e⟩⟩ := Manifold.PushIn.exists_pushed_surface
    (F := ψ '' (stereoInv '' F)) hC
    (by
      rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hxL⟩
      refine ((hint x ⟨hx, fun h => hxL ?_⟩).stereoInv_image).image ψ (by simp)
      rw [hcar]
      exact mem_image_of_mem _ (mem_image_of_mem _ h))
    (fun p hp => isSurfaceWithEdgeAt_iff_exists_isEdgeChart.1 <| by
      rw [hcar] at hp ⊢
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp
      exact ((hedge x hx).stereoInv_image).image ψ (by simp))
  have e' : S ≃ₜ F := (e.trans (ψ.toHomeomorph.image _).symm).trans
    (isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage F).symm
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  exact ⟨S, isCompact_iff_compactSpace.2 e'.symm.compactSpace, hchart, hS,
    fun p hp => exists_isOfType_of_homeomorph e' htype hp⟩

/-- **Some components of a link of the 3-sphere bound a surface in the ball**, orientable and
without closed components. -/
theorem exists_isCappingSurface {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (C : Finset (Fin n)) :
    ∃ S, IsCappingSurface L C S ∧
      ∀ p ∈ S, ∃ g b : ℕ, 0 < b ∧ Surface.IsOfType (connectedComponentIn S p) g b 0 := by
  obtain ⟨S, h1, h2, h3, h4⟩ := exists_cappingSurface
    (L.sublink (C.orderEmbOfFin rfl).toEmbedding)
  refine ⟨S, ⟨h1, h2, h3.trans ?_⟩, h4⟩
  ext x
  simp only [Link.carrier, Link.sublink, mem_image, mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro ⟨_, ⟨j, t, rfl⟩, rfl⟩
    exact ⟨_, C.orderEmbOfFin_mem rfl j, t, rfl⟩
  · rintro ⟨i, hi, t, rfl⟩
    obtain ⟨j, rfl⟩ : i ∈ range (C.orderEmbOfFin rfl) := by
      rw [C.range_orderEmbOfFin rfl]
      exact hi
    exact ⟨_, ⟨j, t, rfl⟩, rfl⟩

end FurtherNotions.SpinSurface
