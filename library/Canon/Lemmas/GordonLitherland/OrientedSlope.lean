/-
The boundary of an oriented surface links no closed curve off the surface.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.GordonLitherland.SeifertFraming

/-!
# The boundary of an oriented surface

The results on curves off an oriented surface, read for the surfaces of Seifert matrices, and
the inward field of such a surface: the cross product of the normal with the velocity of the
boundary.

## Main results

* `Knot.IsSeifertMatrix.IsOrientedSurface.cross_mem_posTangentConeAt`: the inward field.
* `Knot.IsSeifertMatrix.IsOrientedSurface.sum_linkingIntegral_eq_zero`: the boundary links no
  closed curve off the surface.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

namespace Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := ℝ × ℝ

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {ν : E3 → E3}

namespace IsSeifertMatrix.IsOrientedSurface

/-- An oriented surface is compact. -/
theorem isCompact (h : IsSeifertMatrix.IsOrientedSurface L F ν) : IsCompact F := by
  obtain ⟨g, hg⟩ := h.1
  exact isCompact_iff_compactSpace.2 hg.compactSpace

/-- The boundary lies in the surface. -/
theorem link_mem (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n) (t : ℝ) :
    L i t ∈ F :=
  IsSurfaceWithEdgeAt.mem (h.2.2.1 _ (L.apply_mem_carrier i t)) (L.apply_mem_carrier i t)

/-- The normal field is orthogonal to the tangent cone. -/
theorem inner_eq_zero (h : IsSeifertMatrix.IsOrientedSurface L F ν) {p w : E3} (hp : p ∈ F)
    (hw : w ∈ tangentConeAt ℝ F p) : ⟪ν p, w⟫_ℝ = 0 :=
  inner_normal_eq_zero_of_orientedSurface h.2.1 h.2.2.1
    (fun γ v hγ hv => (h.2.2.2.2.2 γ v hγ hv).1) hp hw

/-- **The inward field.**  The product `ν × T` of the normal with the velocity of the boundary
points into the surface, and is not tangent to the boundary. -/
theorem cross_mem_posTangentConeAt (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n)
    (t : ℝ) : cross (ν (L i t)) (deriv (L i) t) ∈ posTangentConeAt F (L i t) ∧
      ∀ a : ℝ, cross (ν (L i t)) (deriv (L i) t) ≠ a • deriv (L i) t := by
  set T := deriv (L i) t with hT
  set a := ν (L i t) with ha
  have hTne : T ≠ 0 := L.deriv_ne_zero i t
  have hC := L.apply_mem_carrier i t
  have ha1 : ‖a‖ = 1 := h.2.2.2.2.1 _ (h.link_mem i t)
  have haT : ⟪a, T⟫_ℝ = 0 := h.inner_eq_zero (h.link_mem i t)
    (BallCurve.hasDerivAt_mem_tangentConeAt
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt fun s => h.link_mem i s)
  have hne : 0 < ⟪cross a T, cross a T⟫_ℝ := by
    rw [inner_cross_cross, haT, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha1]
    have := norm_pos_iff.2 hTne
    nlinarith
  have hnt : ∀ b : ℝ, cross a T ≠ b • T := fun b hb => by
    nth_rewrite 2 [hb] at hne
    rw [inner_smul_right, inner_cross_right, mul_zero] at hne
    exact lt_irrefl _ hne
  refine ⟨?_, hnt⟩
  obtain ⟨c, hc⟩ := exists_edgeParam L.isClosed_carrier h.2.1 h.2.2.1 (h.link_mem i t)
  obtain ⟨x, hx, hq0, hd, -, hTx⟩ := hasDerivAt_coord_edge c h.link_mem hc
  set q := c.coord (L i t) with hq
  have hp : c.param q = L i t := (c.coord_mem_dom hc (h.link_mem i t)).2.2
  have h0 : q.2 = 0 := (c.param_mem_edge_iff hd).1 (by rwa [hp])
  -- the field is tangent
  have horth : ∀ ξ, ⟪a, fderiv ℝ c.param q ξ⟫_ℝ = 0 := fun ξ => by
    refine h.inner_eq_zero (h.link_mem i t) ?_
    rw [← hp, c.mem_tangentConeAt_iff hd h0.ge]
    exact mem_range_self ξ
  set e₁ := fderiv ℝ c.param q (1, 0) with he₁
  set e₂ := fderiv ℝ c.param q (0, 1) with he₂
  have hTe : T = x • e₁ := hTx
  have he₂nt : ∀ b : ℝ, e₂ ≠ b • T := fun b hb => by
    rw [hTe, smul_smul, he₂, he₁, ← map_smul] at hb
    simpa using c.fderiv_param_injective hd hb
  have he₂in : e₂ ∈ posTangentConeAt F (L i t) := by
    rw [← hp, c.mem_posTangentConeAt_iff hd h0]
    exact ⟨(0, 1), zero_le_one, rfl⟩
  have hpos := inner_cross_pos_of_edge h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 he₂in he₂nt
  rw [← hp, c.mem_posTangentConeAt_iff hd h0]
  -- the coefficients of the field
  have hspan := inner_cross_self_smul T e₂ (cross a T)
  have hzero : ⟪cross T e₂, cross a T⟫_ℝ = 0 := by
    have hTe₂ := eq_smul_cross_of_inner_eq_zero (T := T) (v := e₂)
      (inner_cross_self_pos hTne he₂nt).ne' haT (horth (0, 1))
    have h1 : ⟪a, cross a T⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left]
    nth_rewrite 1 [hTe₂] at h1
    rw [inner_smul_left, RCLike.conj_to_real] at h1
    exact (mul_eq_zero.1 h1).resolve_left (div_ne_zero hpos.ne'
      (inner_cross_self_pos hTne he₂nt).ne')
  rw [hzero, zero_smul, zero_add, inner_cross_right, mul_zero, zero_sub] at hspan
  have htriple : ⟪cross a T, e₂⟫_ℝ = ⟪a, cross T e₂⟫_ℝ := by
    rw [inner_eq_three, inner_eq_three]
    simp [cross]
    ring
  set d := ⟪cross T e₂, cross T e₂⟫_ℝ with hd'
  have hdpos : 0 < d := inner_cross_self_pos hTne he₂nt
  set β := ⟪T, T⟫_ℝ * ⟪cross a T, e₂⟫_ℝ - ⟪T, e₂⟫_ℝ * 0 with hβ
  set α := -(⟪T, e₂⟫_ℝ * ⟪cross a T, e₂⟫_ℝ) with hα
  refine ⟨(d⁻¹ * α * x, d⁻¹ * β), ?_, ?_⟩
  · have : 0 < ⟪T, T⟫_ℝ := real_inner_self_pos.2 hTne
    simp only [hβ, htriple, mul_zero, sub_zero]
    exact mul_nonneg (inv_nonneg.2 hdpos.le) (mul_pos this hpos).le
  · have hdec : ((d⁻¹ * α * x, d⁻¹ * β) : E2) =
        (d⁻¹ * α * x) • ((1, 0) : E2) + (d⁻¹ * β) • ((0, 1) : E2) := by simp
    rw [hdec, map_add, map_smul, map_smul, ← he₁, ← he₂]
    conv_rhs => rw [← inv_smul_smul₀ hdpos.ne' (cross a T), hspan]
    rw [smul_add, smul_smul, smul_smul, hTe, smul_smul, hα, hβ]

/-- **The boundary of an oriented surface links no closed curve off the surface.** -/
theorem sum_linkingIntegral_eq_zero (h : IsSeifertMatrix.IsOrientedSurface L F ν) {z : ℝ → E3}
    (hz : ContDiff ℝ ∞ z) (hzp : Function.Periodic z (2 * Real.pi)) (hzF : ∀ t, z t ∉ F) :
    ∑ i, linkingIntegral (L i) z = 0 := by
  rw [← sum_linkingIntegral_eq_zero_of_forall_notMem h.isCompact h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2 hz hzp hzF]
  exact Finset.sum_congr rfl fun i _ => linkingIntegral_symm ((L.contDiff i).of_le (by simp))
    (hz.of_le (by simp)) fun u t e => hzF t (e ▸ h.link_mem i u)

end IsSeifertMatrix.IsOrientedSurface

end Knot
