/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.Flat
import Canon.Lemmas.Skein.BadArcEmbedding
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph

/-!
# Charts at the punctures at the ends of a boundary edge

Every boundary edge of a surface with a smooth ideal triangulation leaves a boundary puncture and
arrives at one.

## Main results

* `Surface.IdealRealization.exists_isCuspCorner_arriving`: the puncture at which a side arrives, in
  the space glued from triangles.
* `FurtherTheorems.SLnInjective.exists_isOrientedCorner_wall`: charts at the two punctures.
-/

open scoped Manifold ContDiff
open Set Function Surface Skein

universe u v t

noncomputable section

namespace Surface.IdealRealization

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

omit [Nonempty F] in
/-- Two boundary sides that leave the same cusp are equal. -/
theorem eq_of_bCuspCentre_eq {f f' : F} {k k' : Fin 3} (hb : IsBoundarySide side f k)
    (hb' : IsBoundarySide side f' k')
    (h : bCuspCentre hs.out (Sum.inl f, k) = bCuspCentre hs.out (Sum.inl f', k')) :
    (f, k) = (f', k') := by
  have key : ∀ {f : F} {k : Fin 3}, IsBoundarySide side f k →
      CuspCycle.origin (doublePerm hs.out) mirrorCorner (leftCorners F) (Sum.inl f, k) =
        (Sum.inl f, k) := fun {f k} hb => by
    have h1 := (isMixed_of_isBoundarySide hs.out hb).iterate_pos
    rwa [(isReflection_doublePerm hs.out).pos_eq_zero (inl_mem_leftCorners f k)
      (doublePerm_mirrorCorner_of_isBoundarySide hs.out hb)] at h1
  have h1 := congrArg Complex.im h
  rw [im_bCuspCentre, im_bCuspCentre] at h1
  have h2 : CuspCycle.label (doublePerm hs.out) (Sum.inl f, k) =
      CuspCycle.label (doublePerm hs.out) (Sum.inl f', k') := by
    exact_mod_cast mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) h1
  have h3 := CuspCycle.origin_congr (σ := doublePerm hs.out) (μ := mirrorCorner)
    (A := leftCorners F) ((CuspCycle.label_eq_iff_base_eq _).1 h2)
  rw [key hb, key hb', Prod.mk.injEq] at h3
  exact Prod.ext (Sum.inl_injective h3.1) h3.2

/-- **Every boundary side arrives at a puncture** which another boundary side leaves. -/
theorem exists_isCuspCorner_arriving (hsurj : ∀ e : E, ∃ f k, side f k = e) {f : F} {k : Fin 3}
    (hb : IsBoundarySide side f k) : ∃ (f' : F) (k' : Fin 3)
      (ψ : EuclideanHalfSpace 2 → IdealRealization side), IsBoundarySide side f' k' ∧
      IsCuspCorner f' k' (1 / 16) ψ ∧
      (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint f k (1 - 1 / 16 * Real.arctan 1)
        (ψ (halfPlanePt 0 1)) := by
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  have key : ∀ p : {p : F × Fin 3 // IsBoundarySide side p.1 p.2},
      ∃ q : {p : F × Fin 3 // IsBoundarySide side p.1 p.2},
      ∃ ψ : EuclideanHalfSpace 2 → IdealRealization side, IsCuspCorner p.1.1 p.1.2 (1 / 16) ψ ∧
        (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint q.1.1 q.1.2
          (1 - 1 / 16 * Real.arctan 1) (ψ (halfPlanePt 0 1)) := fun p => by
    obtain ⟨ψ, h⟩ := exists_isCuspCorner p.2 hc le_rfl
    obtain ⟨f', k', hb', h'⟩ := h.exists_isSidePoint_of_pos p.2 hc le_rfl hsurj one_pos
    exact ⟨⟨(f', k'), hb'⟩, ψ, h, h'⟩
  choose r ψ hψ hr using key
  have hinj : Injective r := fun p q hpq => by
    obtain ⟨x, hx, hx', hxe⟩ := hr p
    obtain ⟨y, hy, hy', hye⟩ := hr q
    rw [← hpq] at hy hy' hye
    have hxy : x = y := by
      have h1 := idealTriangle_sum x.2 (r p).1.2
      have h2 := idealTriangle_sum y.2 (r p).1.2
      refine Subtype.ext (funext fun i => ?_)
      rcases eq_or_eq_add_one_or_eq_add_two (r p).1.2 i with rfl | rfl | rfl <;> linarith
    have h0 := halfPlanePt_zero_ne_zero (one_ne_zero (α := ℝ))
    have h1 := ((hψ p) _ h0).2
    rw [← hxe, hxy, hye, ((hψ q) _ h0).2] at h1
    exact Subtype.ext (eq_of_bCuspCentre_eq p.2 q.2 (add_right_cancel h1.symm))
  obtain ⟨p, hp⟩ := Finite.surjective_of_injective hinj ⟨(f, k), hb⟩
  have h := hr p
  rw [hp] at h
  exact ⟨p.1.1, p.1.2, ψ p, p.2, hψ p, h⟩

end Surface.IdealRealization

namespace FurtherTheorems.SLnInjective

open IdealRealization IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E}

/-- **The punctures at the ends of a boundary edge.**  Every component of the boundary of a surface
with a smooth ideal triangulation leaves a boundary puncture and arrives at one. -/
theorem exists_isOrientedCorner_wall (hlam : lam.IsSmooth (𝓡∂ 2) o) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    (∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedCorner o ψ ∧
      ψ (halfPlanePt 0 (-1)) ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x) ∧
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedCorner o ψ ∧
      ψ (halfPlanePt 0 1) ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x := by
  have := lam.finite_faces
  have hs : Fact (SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
  have : Nonempty F := let ⟨f, _⟩ := lam.exists_faceMap_eq x; ⟨f⟩
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨Θ, hΘo, hκ⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
  choose κ hΘκ hκ0 using hκ
  have hj : IsMarkedEmbedding o (IdealRealization.orientation (side := lam.side))
      ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary _) Θ.symm :=
    .of_inverse Θ.apply_symm_apply Θ.symm_apply_apply Θ.symm.contMDiff Θ.contMDiff
      hΘo.diffeomorph_symm hΘo
  have hj' : IsMarkedEmbedding (IdealRealization.orientation (side := lam.side)) o
      ((𝓡∂ 2).boundary _) ((𝓡∂ 2).boundary S) Θ :=
    .of_inverse Θ.symm_apply_apply Θ.apply_symm_apply Θ.contMDiff Θ.symm.contMDiff hΘo
      hΘo.diffeomorph_symm
  obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hx
  obtain ⟨⟨f, k⟩, rfl, hfk⟩ := id he
  have hb : IsBoundarySide lam.side f k := fun q hq => hfk q hq
  rw [connectedComponentIn_boundary_eq he hxe]
  have hmem : ∀ {t : ℝ} {y : IdealRealization lam.side},
      (IdealTriangulation.ofSide lam.side lam.side_surjective hs.out).IsSidePoint f k t y →
        Θ y ∈ lam.edgeSet (lam.side f k) := by
    rintro t _ ⟨z, hz, -, rfl⟩
    exact ⟨f, k, z, rfl, hz, ((hΘκ f z).trans (by rw [hκ0 f _ z hz])).symm⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ, h⟩ := exists_isCuspCorner hb hc le_rfl
    exact ⟨Θ ∘ ψ, (h.isOrientedCorner lam.side_surjective hb hc le_rfl).mapEmbedding hj' hj
      Θ.symm_apply_apply Θ.apply_symm_apply,
      hmem (h.isSidePoint_neg hb hc le_rfl lam.side_surjective one_pos)⟩
  · obtain ⟨f', k', ψ, hb', h, hψ⟩ := exists_isCuspCorner_arriving lam.side_surjective hb
    exact ⟨Θ ∘ ψ, (h.isOrientedCorner lam.side_surjective hb' hc le_rfl).mapEmbedding hj' hj
      Θ.symm_apply_apply Θ.apply_symm_apply, hmem hψ⟩

end FurtherTheorems.SLnInjective
