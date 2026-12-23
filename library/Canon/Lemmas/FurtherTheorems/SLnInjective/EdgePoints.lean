/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopDegree

/-!
# The points of a web on the edges of a triangulation

The end points of a lift of a web to a face correspond to the points of the web on the three sides
of the face.

## Main definitions

* `FurtherTheorems.SLnInjective.sidePoints lam W`: the number of points of the web on all the sides.

## Main results

* `FurtherTheorems.SLnInjective.sum_ncard_boundary_eq`: the number of end points of the lifts.
-/

open scoped Manifold ContDiff
open Set Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {F E : Type*} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)} {lam : IdealTriangulation S F E} {χ : F → D → S}

/-- The number of points of a web on all the sides of the faces: a point on an interior edge counts
for both sides. -/
def sidePoints [Fintype F] (lam : IdealTriangulation S F E) (W : FramedWeb (𝓡∂ 2) S n) : ℕ :=
  ∑ f : F, ∑ k : Fin 3, {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side f k)}.ncard

/-- The points of a lift to the faces are those over the points of the web. -/
theorem mem_carrier_iff_of_mem_faceLifts (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily τ χ) {W : FramedWeb (𝓡∂ 2) S n}
    {L : F → FramedWeb (𝓡∂ 2) D n} (hL : L ∈ W.faceLifts χ) {f : F} {p : D × ℝ} :
    p ∈ (L f).carrier ↔ (χ f p.1, p.2) ∈ W.carrier := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [(hL.1 f).1] at hv
    exact ⟨_, hv, rfl⟩
  · rintro ⟨⟨q, a, b⟩, hv, hq⟩
    obtain rfl : q = Prod.map (χ f) id p := hq
    have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (χ f) p.1 :=
      (hχ.contMDiff hτ hlam f).mdifferentiableAt (by simp)
    let T : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map (χ f) (id : ℝ → ℝ)) p
    have hinj : Function.Injective T := by
      intro u u' huu
      have h := huu
      simp only [T] at h
      rw [mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id] at h
      exact Prod.ext (injective_mfderiv_of_preservesAt (hχ.preserves hτ hlam f p.1)
        (congrArg Prod.fst h :))
        (congrArg Prod.snd h :)
    have hsurj := (LinearMap.injective_iff_surjective (f := T.toLinearMap)).1 hinj
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    exact ⟨⟨p, a', b'⟩, by rw [(hL.1 f).1]; exact hv, rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [IsManifold (𝓡∂ 2) ∞ D] in
/-- The face maps are injective on every side. -/
theorem injOn_edgeSet (hχ : lam.IsFaceMapFamily τ χ) (f : F) (k : Fin 3) :
    InjOn (χ f) (τ.edgeSet (τ.side () k)) := by
  have hk : ∀ {x : idealTriangle} {l : Fin 3}, τ.faceMap () x ∈ τ.edgeSet (τ.side () k) →
      (x : Fin 3 → ℝ) (l + 2) = 0 → l = k := fun {x l} hx hl => by
    have hb : τ.faceMap () x ∈ (𝓡∂ 2).boundary D :=
      (IdealTriangulation.mem_boundary_unit_iff τ).2 ⟨l, x, hl, rfl⟩
    exact (existsUnique_mem_edgeSet hb).unique (τ.faceMap_mem_edgeSet hl) hx
  intro d hd d' hd' he
  obtain ⟨x, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective d
  obtain ⟨y, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective d'
  rw [hχ, hχ] at he
  rcases lam.faceMap_eq_faceMap_iff.1 he with ⟨-, rfl⟩ | ⟨l, l', hne, -, hl, hl', -⟩
  · rfl
  · exact absurd (Prod.ext rfl ((hk hd hl).trans (hk hd' hl').symm) : (f, l) = (f, l')) hne

/-- **The end points of the lifts are the points on the sides.** -/
theorem sum_ncard_boundary_eq [Fintype F] (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily τ χ) {W : FramedWeb (𝓡∂ 2) S n}
    {L : F → FramedWeb (𝓡∂ 2) D n} (hL : L ∈ W.faceLifts χ) :
    ∑ f, {p ∈ (L f).carrier | p.1 ∈ (𝓡∂ 2).boundary D}.ncard = sidePoints lam W := by
  refine Finset.sum_congr rfl fun f _ => ?_
  have hfin := (L f).finite_carrier_boundary
  have hsub : ∀ k, {p ∈ (L f).carrier | p.1 ∈ τ.edgeSet (τ.side () k)} ⊆
      {p ∈ (L f).carrier | p.1 ∈ (𝓡∂ 2).boundary D} := by
    rintro k ⟨d, h⟩ ⟨hp, _, l, x, -, hx, hd⟩
    exact ⟨hp, (IdealTriangulation.mem_boundary_unit_iff τ).2 ⟨l, x, hx, hd⟩⟩
  have hunion : {p ∈ (L f).carrier | p.1 ∈ (𝓡∂ 2).boundary D} =
      ⋃ k, {p ∈ (L f).carrier | p.1 ∈ τ.edgeSet (τ.side () k)} := by
    refine Subset.antisymm (fun p hp => ?_) (iUnion_subset hsub)
    obtain ⟨k, hk, -⟩ := existsUnique_mem_edgeSet (τ := τ) hp.2
    exact mem_iUnion.2 ⟨k, hp.1, hk⟩
  rw [hunion, Set.ncard_iUnion_of_finite (fun k => hfin.subset (hsub k)) fun k l hkl =>
    Set.disjoint_left.2 fun p hp hp' => hkl
      ((existsUnique_mem_edgeSet (hsub k hp).2).unique hp.2 hp'.2), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hχ.image_edgeSet f k, ← Set.InjOn.ncard_image (f := Prod.map (χ f) (id : ℝ → ℝ))
    fun p hp q hq h => Prod.ext (injOn_edgeSet hχ f k hp.2 hq.2 (congrArg Prod.fst h))
      (congrArg Prod.snd h :)]
  congr 1
  ext ⟨z, h⟩
  constructor
  · rintro ⟨⟨d, r⟩, ⟨hp, hd⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(mem_carrier_iff_of_mem_faceLifts hτ hlam hχ hL).1 hp, mem_image_of_mem _ hd⟩
  · rintro ⟨hp, d, hd, rfl⟩
    exact ⟨(d, h), ⟨(mem_carrier_iff_of_mem_faceLifts hτ hlam hχ hL).2 hp, hd⟩, rfl⟩

end FurtherTheorems.SLnInjective
