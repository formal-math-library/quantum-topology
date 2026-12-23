/-
The model surface with the half-twisted band of a crossing.
-/
import Canon.Lemmas.Knot.CrossingBand.Normal
import Canon.Lemmas.Knot.CrossingBand.SurfaceCharts
import Canon.Lemmas.Knot.CurveLocal
import Canon.Lemmas.Knot.OrientedSpanNormal
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.Perturbation

/-!
# The model surface with the half-twisted band of a crossing

Let `F` be an oriented surface of `ℝ³` with boundary link `L` and positive unit normal `ν`, in
smoothing position: in the standard ball, `F` is the two corner regions of the standard smoothing
and `L` is the standard smoothing.  Let `K` be the link `L` with the smoothing replaced by the
crossing `σ = ± 1`.  Then `F` together with the half-twisted band `crossingBand σ` in the ball is
an oriented surface with boundary `K`.

Near the crossing (in the open cube of half-side `3`) the new surface is the band and the new
link is its edge; away from the crossing (outside the closed cube of half-side `2`) they are `F`
and `L`.  The normal of `F` and the normal of the band agree on the corners, so they fit together
to a continuous unit normal; a curve of the new surface, slowed down, stays in one of the two
pieces, which gives the orthogonality of the normal and the rule for the direction of the
boundary from those of the pieces.

## Main statements

* `Knot.IsSmoothingPosition.exists_normal_union_crossingBand`: the continuous unit normal of the
  surface with the band.
* `Knot.IsSmoothingPosition.velocity_union_crossingBand`: the normal is orthogonal to the curves
  of the surface with the band, and the link with the crossing runs along its boundary in the
  positive direction.
* `Knot.IsSmoothingPosition.exists_isOrientedSurface_crossingBand`: the surface with the band is
  an oriented surface with boundary the link with the crossing.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {n : ℕ} {σ : ℝ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin (n + 2)}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {k : Fin (n + 1)} {a₁ a₂ c : ℝ}

/-! ### The normal field -/

/-- **The normal of the surface with the band.**  The positive normal of a surface in smoothing
position that is `± e_z` on the two corners, and the normal of the band, fit together to a
continuous field of unit vectors along the surface with the band. -/
theorem IsSmoothingPosition.exists_normal_union_crossingBand (hσ : σ = 1 ∨ σ = -1)
    (hpos : IsSmoothingPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    (hνp : ∀ p ∈ cornerRegion ∩ Skein.standardBall, 0 < p 1 - p 0 →
      ν p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (hνm : ∀ p ∈ cornerRegion ∩ Skein.standardBall, p 1 - p 0 < 0 →
      ν p = -EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :
    ∃ N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn N (F ∪ crossingBand σ ∩ Skein.standardBall) ∧
      (∀ p ∈ F ∪ crossingBand σ ∩ Skein.standardBall, ‖N p‖ = 1) ∧
      (∀ p ∈ F, N p = ν p) ∧
      ∀ p ∈ crossingBand σ ∩ Skein.standardBall, N p = crossingNormal σ p := by
  classical
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hFc : IsClosed F := by
    obtain ⟨g, hg⟩ := hF.1
    exact (isCompact_iff_compactSpace.2 hg.compactSpace).isClosed
  have hBc : IsClosed (crossingBand σ ∩ Skein.standardBall) :=
    (isCompact_crossingBand_inter σ).isClosed
  -- the two fields agree on the common part of the surface and the band
  have hagree : ∀ p ∈ F, p ∈ crossingBand σ ∩ Skein.standardBall → ν p = crossingNormal σ p := by
    intro p hpF hpB
    have hpc : p ∈ cornerRegion ∩ Skein.standardBall := hpos.surface.subset ⟨hpF, hpB.2⟩
    have h1 : 1 ≤ |p 1 - p 0| := (Skein.one_le_smoothAbs _).trans hpc.1.2
    rcases le_abs'.1 h1 with h | h
    · rw [hνm p hpc (by linarith), crossingNormal_of_le_neg_one hσ hpc.1.1 h]
    · rw [hνp p hpc (by linarith), crossingNormal_of_one_le hσ hpc.1.1 h]
  have hB : ∀ p ∈ crossingBand σ ∩ Skein.standardBall,
      F.piecewise ν (crossingNormal σ) p = crossingNormal σ p := by
    intro p hp
    by_cases hpF : p ∈ F
    · rw [piecewise_eq_of_mem _ _ _ hpF, hagree p hpF hp]
    · rw [piecewise_eq_of_notMem _ _ _ hpF]
  refine ⟨F.piecewise ν (crossingNormal σ), ?_, ?_, fun p hp => piecewise_eq_of_mem _ _ _ hp, hB⟩
  · exact ContinuousOn.union_of_isClosed
      (hF.2.2.2.1.continuous.continuousOn.congr fun p hp => piecewise_eq_of_mem _ _ _ hp)
      ((contDiff_crossingNormal hσ0).continuous.continuousOn.congr hB) hFc hBc
  · rintro p (hp | hp)
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact hF.2.2.2.2.1 p hp
    · rw [hB p hp]
      exact norm_crossingNormal hσ p

/-! ### The velocities of the curves of the surface -/

/-- Multiplying the first of three vectors of `ℝ³` by a number multiplies their determinant by
that number. -/
theorem det_rows_smul_left (a : ℝ) (x y z : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![(a • x).ofLp, y.ofLp, z.ofLp]).det =
      a * (Matrix.of ![x.ofLp, y.ofLp, z.ofLp]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- Multiplying the last of three vectors of `ℝ³` by a number multiplies their determinant by
that number. -/
theorem det_rows_smul_right (a : ℝ) (x y z : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![x.ofLp, y.ofLp, (a • z).ofLp]).det =
      a * (Matrix.of ![x.ofLp, y.ofLp, z.ofLp]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- The velocity of the link with the crossing along the upper strand. -/
theorem IsCrossingOf.deriv_overStrand (hc : 0 < c) (hK : IsCrossingOf σ L K k a₁ a₂ c) {x : ℝ}
    (hx : |x| < 3) :
    deriv (K k) (a₁ + c * x) =
      c⁻¹ • (!₂[1, 0, σ * deriv Skein.hill x] : EuclideanSpace ℝ (Fin 3)) := by
  have hd : DifferentiableAt ℝ (K k) (a₁ + c * x) :=
    (K.contDiff k).differentiable (by simp) _
  have h1 : HasDerivAt (fun s : ℝ => K k (a₁ + c * s)) (c • deriv (K k) (a₁ + c * x)) x := by
    have h := hd.hasDerivAt.scomp x (((hasDerivAt_id' x).const_mul c).const_add a₁)
    rw [mul_one] at h
    exact h
  have h2 : HasDerivAt (fun s : ℝ => (!₂[s, 0, σ * Skein.hill s] : EuclideanSpace ℝ (Fin 3)))
      !₂[1, 0, σ * deriv Skein.hill x] x := by
    rw [hasDerivAt_euclidean_iff]
    intro m
    fin_cases m
    · exact hasDerivAt_id x
    · exact hasDerivAt_const x (0 : ℝ)
    · exact (Skein.contDiff_hill.differentiable (by simp) x).hasDerivAt.const_mul σ
  have h3 : (fun s : ℝ => K k (a₁ + c * s)) =ᶠ[𝓝 x]
      fun s => (!₂[s, 0, σ * Skein.hill s] : EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [Icc_mem_nhds (abs_lt.1 hx).1 (abs_lt.1 hx).2] with s hs
      using hK.overStrand s hs
  rw [← h1.unique (h2.congr_of_eventuallyEq h3), smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The velocity of the link with the crossing along the lower strand. -/
theorem IsCrossingOf.deriv_underStrand (hc : 0 < c) (hK : IsCrossingOf σ L K k a₁ a₂ c) {y : ℝ}
    (hy : |y| < 3) :
    deriv (K k) (a₂ + c * y) =
      c⁻¹ • (!₂[0, 1, -(σ * deriv Skein.hill y)] : EuclideanSpace ℝ (Fin 3)) := by
  have hd : DifferentiableAt ℝ (K k) (a₂ + c * y) :=
    (K.contDiff k).differentiable (by simp) _
  have h1 : HasDerivAt (fun s : ℝ => K k (a₂ + c * s)) (c • deriv (K k) (a₂ + c * y)) y := by
    have h := hd.hasDerivAt.scomp y (((hasDerivAt_id' y).const_mul c).const_add a₂)
    rw [mul_one] at h
    exact h
  have h2 : HasDerivAt
      (fun s : ℝ => (!₂[0, s, -(σ * Skein.hill s)] : EuclideanSpace ℝ (Fin 3)))
      !₂[0, 1, -(σ * deriv Skein.hill y)] y := by
    rw [hasDerivAt_euclidean_iff]
    intro m
    fin_cases m
    · exact hasDerivAt_const y (0 : ℝ)
    · exact hasDerivAt_id y
    · exact ((Skein.contDiff_hill.differentiable (by simp) y).hasDerivAt.const_mul σ).neg
  have h3 : (fun s : ℝ => K k (a₂ + c * s)) =ᶠ[𝓝 y]
      fun s => (!₂[0, s, -(σ * Skein.hill s)] : EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [Icc_mem_nhds (abs_lt.1 hy).1 (abs_lt.1 hy).2] with s hs
      using hK.underStrand s hs
  rw [← h1.unique (h2.congr_of_eventuallyEq h3), smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- **The velocities of the curves of the surface with the band.**  Let `N` be a field that is
the positive normal `ν` on the surface `F` and the normal of the band on the band.  The velocity
`w` of a curve that starts at time `0` and stays in the surface with the band is orthogonal to
`N`, and if the curve starts at a point of the link `K` with the crossing, then
`det (w, N, K') ≥ 0` for the velocity `K'` of the link at that point. -/
theorem IsSmoothingPosition.velocity_union_crossingBand (hσ : σ = 1 ∨ σ = -1)
    (hpos : IsSmoothingPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    (hc : 0 < c) (hK : IsCrossingOf σ L K k a₁ a₂ c)
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hNF : ∀ p ∈ F, N p = ν p)
    (hNB : ∀ p ∈ crossingBand σ ∩ Skein.standardBall, N p = crossingNormal σ p)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ F ∪ crossingBand σ ∩ Skein.standardBall)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    inner ℝ (N (γ 0)) w = 0 ∧ ∀ k' t, γ 0 = K k' t →
      0 ≤ (Matrix.of ![w.ofLp, (N (γ 0)).ofLp, (deriv (K k') t).ofLp]).det := by
  by_cases hV : γ 0 ∈ ({p | ∀ k, |p k| ≤ 2}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
  · -- away from the crossing the curve stays in the old surface for a while
    obtain ⟨γ', δ, hδ, hγ', hw', h0⟩ :=
      exists_slow_curve_mem_inter isOpen_compl_closedCube hγ hw hV
    have hγF : ∀ s, 0 ≤ s → γ' s ∈ F := fun s hs =>
      ((hpos.union_crossingBand_inter_compl (σ := σ)).subset (hγ' s hs)).1
    obtain ⟨h1, h2⟩ := hF.2.2.2.2.2 γ' (δ • w) hγF hw'
    rw [h0] at h1 h2
    have hmem : γ 0 ∈ F := h0 ▸ hγF 0 le_rfl
    rw [hNF _ hmem]
    refine ⟨?_, fun k' t hkt => ?_⟩
    · rw [inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left hδ.ne'
    · have hKc : γ 0 ∈ K.carrier ∩ {p | ∀ k, |p k| ≤ 2}ᶜ :=
        ⟨mem_iUnion.2 ⟨k', t, hkt.symm⟩, hV⟩
      rw [hK.carrier_inter_compl hσ hpos] at hKc
      obtain ⟨i', u, hu⟩ := mem_iUnion.1 hKc.1
      obtain ⟨r, hr, hd⟩ := hK.direction k' t i' u (hkt.symm.trans hu.symm)
      have h3 := h2 i' u hu.symm
      rw [det_rows_smul_left] at h3
      rw [hd, det_rows_smul_right]
      exact mul_nonneg hr.le ((mul_nonneg_iff_of_pos_left hδ).1 h3)
  · -- near the crossing the curve stays in the band for a while
    have hW := mem_openCube_of_notMem_compl hV
    obtain ⟨γ', δ, hδ, hγ', hw', h0⟩ := exists_slow_curve_mem_inter isOpen_openCube hγ hw hW
    have hγB : ∀ s, 0 ≤ s → γ' s ∈ crossingBand σ := fun s hs =>
      ((hpos.union_crossingBand_inter_cube (σ := σ)).subset (hγ' s hs)).1
    obtain ⟨h1, h2, h3⟩ := crossingBand_velocity hσ hγB hw'
    rw [h0] at h1 h2 h3
    have hmem : γ 0 ∈ crossingBand σ ∩ Skein.standardBall :=
      ⟨h0 ▸ hγB 0 le_rfl, openCube_subset_standardBall hW⟩
    rw [hNB _ hmem]
    refine ⟨?_, fun k' t hkt => ?_⟩
    · rw [inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left hδ.ne'
    · have hKc : γ 0 ∈ K.carrier ∩ {p | ∀ k, |p k| < 3} :=
        ⟨mem_iUnion.2 ⟨k', t, hkt.symm⟩, hW⟩
      rw [hK.carrier_inter_cube] at hKc
      have hper := Perturbation.periodic_deriv (K.periodic k)
      rcases hKc.1 with ⟨hy, hz⟩ | ⟨hx, hz⟩
      · -- the starting point lies on the upper strand
        have hpt : γ 0 = !₂[γ 0 0, 0, σ * Skein.hill (γ 0 0)] := by
          ext m
          fin_cases m
          · rfl
          · exact hy
          · exact hz
        have hx3 : |γ 0 0| < 3 := hW 0
        have hKk : K k (a₁ + c * γ 0 0) = K k' t := by
          rw [hK.overStrand _ ⟨(abs_lt.1 hx3).1.le, (abs_lt.1 hx3).2.le⟩, ← hpt, hkt]
        obtain ⟨hkk, m, hm⟩ := K.injective hKk
        subst hkk
        have ht : t = a₁ + c * γ 0 0 - m * (2 * Real.pi) := by linarith
        have h4 := h2 (γ 0 0) hpt
        rw [det_rows_smul_left] at h4
        rw [ht, hper.sub_int_mul_eq, hK.deriv_overStrand hc hx3, det_rows_smul_right]
        exact mul_nonneg (inv_pos.2 hc).le ((mul_nonneg_iff_of_pos_left hδ).1 h4)
      · -- the starting point lies on the lower strand
        have hpt : γ 0 = !₂[0, γ 0 1, -(σ * Skein.hill (γ 0 1))] := by
          ext m
          fin_cases m
          · exact hx
          · rfl
          · exact hz
        have hy3 : |γ 0 1| < 3 := hW 1
        have hKk : K k (a₂ + c * γ 0 1) = K k' t := by
          rw [hK.underStrand _ ⟨(abs_lt.1 hy3).1.le, (abs_lt.1 hy3).2.le⟩, ← hpt, hkt]
        obtain ⟨hkk, m, hm⟩ := K.injective hKk
        subst hkk
        have ht : t = a₂ + c * γ 0 1 - m * (2 * Real.pi) := by linarith
        have h4 := h3 (γ 0 1) hpt
        rw [det_rows_smul_left] at h4
        rw [ht, hper.sub_int_mul_eq, hK.deriv_underStrand hc hy3, det_rows_smul_right]
        exact mul_nonneg (inv_pos.2 hc).le ((mul_nonneg_iff_of_pos_left hδ).1 h4)

/-! ### The surface with the band -/

/-- **The model surface with the band.**  Let `F` be an oriented surface with boundary `L` and
positive unit normal `ν`, in smoothing position, with `ν = ± e_z` on the two corners (`+` where
`y - x > 0`), and let `K` be the link `L` with the crossing `σ` in the ball.  Then `F` together
with the band `crossingBand σ ∩ standardBall` is an oriented surface with boundary `K`, for a
unit normal field that is `ν` on `F` and `crossingNormal σ` on the band. -/
theorem IsSmoothingPosition.exists_isOrientedSurface_crossingBand {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin (n + 2)}
    (hpos : IsSmoothingPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    (hνp : ∀ p ∈ cornerRegion ∩ Skein.standardBall, 0 < p 1 - p 0 →
      ν p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (hνm : ∀ p ∈ cornerRegion ∩ Skein.standardBall, p 1 - p 0 < 0 →
      ν p = -EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {k : Fin (n + 1)} {a₁ a₂ c : ℝ}
    (hc : 0 < c) (hK : IsCrossingOf σ L K k a₁ a₂ c) :
    ∃ N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsSeifertMatrix.IsOrientedSurface K (F ∪ crossingBand σ ∩ Skein.standardBall) N ∧
      (∀ p ∈ F, N p = ν p) ∧
      ∀ p ∈ crossingBand σ ∩ Skein.standardBall, N p = crossingNormal σ p := by
  obtain ⟨Nc, hNc, hN1, hNF, hNB⟩ := hpos.exists_normal_union_crossingBand hσ hF hνp hνm
  have hvel : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F ∪ crossingBand σ ∩ Skein.standardBall) →
      HasDerivWithinAt γ w (Ici 0) 0 →
      inner ℝ (Nc (γ 0)) w = 0 ∧ ∀ k' t, γ 0 = K k' t →
        0 ≤ (Matrix.of ![w.ofLp, (Nc (γ 0)).ofLp, (deriv (K k') t).ofLp]).det :=
    fun γ w hγ hw => hpos.velocity_union_crossingBand hσ hF hc hK hNF hNB hγ hw
  have hspan : IsOrientedSpan K (F ∪ crossingBand σ ∩ Skein.standardBall) Nc :=
    { isCompact := hF.isCompact_union_crossingBand σ
      isConnected := hpos.isConnected_union_crossingBand hσ hF
      isSurfaceAt := hpos.isSurfaceAt_union_crossingBand hσ hF hK
      isSurfaceWithEdgeAt := hpos.isSurfaceWithEdgeAt_union_crossingBand hσ hF hK
      continuousOn := hNc
      norm_eq_one := hN1
      inner_eq_zero := fun γ w hγ hw => (hvel γ w hγ hw).1 }
  obtain ⟨N, hNs, hNeq⟩ := exists_contDiff_normal_of_charts hspan.isClosed hspan.isSurfaceAt
    hspan.isSurfaceWithEdgeAt hNc hN1 hspan.inner_eq_zero
  refine ⟨N, ⟨hspan.exists_isOfType_link, hspan.isSurfaceAt, hspan.isSurfaceWithEdgeAt, hNs,
    fun p hp => ?_, fun γ w hγ hw => ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · rw [hNeq p hp]
    exact hN1 p hp
  · rw [hNeq _ (hγ 0 le_rfl)]
    exact hvel γ w hγ hw
  · rw [hNeq p (Or.inl hp)]
    exact hNF p hp
  · rw [hNeq p (Or.inr hp)]
    exact hNB p hp

end Knot
