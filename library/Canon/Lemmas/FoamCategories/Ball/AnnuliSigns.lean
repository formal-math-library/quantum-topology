/-
Signs of radial components of bases of the annuli and of directions of collars.
-/
import Canon.Lemmas.FoamCategories.Ball.RadialAnnuli

/-!
# Radial components

A positive basis of the radial annuli whose second vector follows the link has its first vector
pointing outwards, and a curve of the closed ball leaving the sphere does not point outwards.

## Main results

* `FoamCat.UnitBall.mul_inner_pos_of_mem_annuliFrames`: outwards, if the second vector follows.
* `FoamCat.UnitBall.inner_collar_nonpos`: a collar of the sphere points inwards.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Module Manifold Set

noncomputable section

namespace FoamCat.UnitBall

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- In a positive basis of the annuli whose second vector is `κ` times the velocity of the link,
`κ` times the radial component of the first vector is positive. -/
theorem mul_inner_pos_of_mem_annuliFrames {i : Fin n} {t κ : ℝ} {y : Pt}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) = sphereCurve K i t)
    {u v : TangentSpace (𝓡∂ 4) y}
    (hv : dVal y v = κ • deriv (sphereCurve K i) t)
    (h : ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) ∈
      annuliFrames K) :
    0 < κ * ⟪sphereCurve K i t, dVal y u⟫ := by
  have hsw := swap_notMem_annuliFrames K _ h
  obtain ⟨q, b, -, e⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e0, e1⟩ := e
  obtain rfl : y = annuliMap K q := congrArg Bundle.TotalSpace.proj e0
  have hu' : u = mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q (b 0) :=
    eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e0).2
  have hv' : v = mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q (b 1) :=
    eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e1).2
  set z := RoundAnnulus.plane q
  have hz : ‖z‖ = 1 := by
    have := congrArg norm hy
    rwa [coe_annuliMap, norm_annuliVal, norm_sphereCurve] at this
  have hpt : sphereCurve K (Sheets.index q) (Complex.arg z) = sphereCurve K i t := by
    rw [coe_annuliMap, annuliVal, RoundAnnulus.sweep, hz, one_smul] at hy
    exact hy
  obtain ⟨hi, k, hk⟩ := K.injective (Knot.stereoInv_injective (Subtype.ext hpt))
  have hder : deriv (sphereCurve K (Sheets.index q)) (Complex.arg z) =
      deriv (sphereCurve K i) t := by
    rw [hi]
    exact eq_of_circleExp_eq (periodic_deriv_sphereCurve K i)
      (Circle.exp_eq_exp.2 ⟨k, by linarith⟩)
  have hform : ∀ x : TangentSpace (𝓡∂ 2) q, ∃ A B : ℝ,
      dVal (annuliMap K q) (mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q x) =
        A • sphereCurve K i t + B • deriv (sphereCurve K i) t := fun x => by
    have h := (dVal_annuliMap K q x).trans (mfderiv_annuliVal K q x)
    rw [hpt, hder] at h
    exact ⟨_, _, h⟩
  obtain ⟨A, B, hA⟩ := hform (b 0)
  rw [← hu'] at hA
  have hd := ((contDiff_sphereCurve K i).differentiable (by simp) t).hasDerivAt
  have horth : ⟪sphereCurve K i t, deriv (sphereCurve K i) t⟫ = 0 :=
    (mul_eq_zero.1 (hd.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [norm_sphereCurve])))).resolve_left two_ne_zero
  have hAi : ⟪sphereCurve K i t, dVal (annuliMap K q) u⟫ = A := by
    rw [hA, inner_add_right, real_inner_smul_right, real_inner_smul_right, horth,
      real_inner_self_eq_norm_sq, norm_sphereCurve]
    ring
  rw [hAi]
  rcases lt_trichotomy (κ * A) 0 with hneg | hzero | hpos
  · exact absurd (mem_annuliFrames K (i := i) (t := t) (ρ := 1) ⟨by norm_num, le_rfl⟩
      (hy.trans (one_smul _ _).symm) (a₀ := 0) (a₁ := κ) (b₀ := A) (b₁ := B)
      (by rw [hv]; simp) hA (by linarith)) hsw
  · exfalso
    have huv : κ • u = B • v := (bijective_mfderiv_val _).1 (by
      refine ((dVal (annuliMap K q)).map_smul κ u).trans (Eq.trans ?_
        ((dVal (annuliMap K q)).map_smul B v).symm)
      rw [hA, hv, smul_add, smul_smul, smul_smul, hzero, zero_smul, zero_add, smul_smul, mul_comm])
    have hb : κ • b 0 = B • b 1 := injective_mfderiv_annuliMap K q
      (by rw [map_smul, map_smul, ← hu', ← hv']; exact huv)
    have hκ : κ = 0 := by simpa [Basis.repr_self] using congrArg (fun x => b.repr x 0) hb
    rw [hκ, zero_smul] at hv
    have hv0 : b 1 = 0 := injective_mfderiv_annuliMap K q
      (by rw [map_zero, ← hv']; exact (bijective_mfderiv_val _).1 (hv.trans (map_zero _).symm))
    exact b.ne_zero 1 hv0
  · exact hpos

/-- The collar direction of a collar of the unit sphere does not point outwards. -/
theorem inner_collar_nonpos {ε : ℝ} (hε : 0 < ε)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Pt}
    (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c (univ ×ˢ Ico 0 ε))
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : ‖val (c (p, 0))‖ = 1) :
    ⟪val (c (p, 0)), dVal (c (p, 0))
      (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c (univ ×ˢ Ico 0 ε) (p, 0) (0, (1 : ℝ)))⟫ ≤ 0 := by
  set D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := univ ×ˢ Ico 0 ε
  let g : ℝ → EuclideanSpace ℝ (Fin 4) := fun τ => val (c (p, τ))
  have h0 : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl, hε⟩
  have hcm : MDifferentiableWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c D (p, 0) :=
    (hc (p, 0) ⟨mem_univ _, h0⟩).mdifferentiableWithinAt (by simp)
  let w : EuclideanSpace ℝ (Fin 4) := dVal (c (p, 0))
    (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c D (p, 0) (0, (1 : ℝ)))
  have hj : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (fun τ : ℝ => (p, τ)) (Ico 0 ε) 0
      ((0 : ℝ →L[ℝ] TangentSpace (𝓡 3) p).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p (0 : ℝ)).hasMFDerivWithinAt.prodMk
      (hasMFDerivAt_id (0 : ℝ)).hasMFDerivWithinAt
  have hg : HasDerivWithinAt g w (Ico 0 ε) 0 := by
    have h2 := ((contMDiff_val (c (p, 0))).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
      (0 : ℝ) (hcm.hasMFDerivWithinAt.comp (0 : ℝ) hj fun τ hτ => ⟨mem_univ _, hτ⟩)
    have h3 : HasFDerivWithinAt g (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) (Ico 0 ε) 0 := by
      refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h2).congr_fderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      exact (one_smul ℝ w).symm
    simpa using h3.hasDerivWithinAt
  have hle : ⟪val (c (p, 0)), w⟫ ≤ 0 := by
    have h1 : HasDerivWithinAt (fun τ => ⟪val (c (p, 0)), g τ⟫) ⟪val (c (p, 0)), w⟫
        (Ico 0 ε) 0 := by
      simpa using (hasDerivWithinAt_const (0 : ℝ) (Ico 0 ε) (val (c (p, 0)))).inner ℝ hg
    have hmax : IsMaxOn (fun τ => ⟪val (c (p, 0)), g τ⟫) (Ico 0 ε) 0 := fun τ hτ => by
      have e : ⟪val (c (p, 0)), g 0⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hp, one_pow]
      show ⟪val (c (p, 0)), g τ⟫ ≤ ⟪val (c (p, 0)), g 0⟫
      rw [e]
      refine (real_inner_le_norm _ _).trans ?_
      rw [hp, one_mul]
      exact norm_val_le _
    rw [hasDerivWithinAt_iff_tendsto_slope] at h1
    have : Filter.NeBot (𝓝[Ico 0 ε \ {0}] (0 : ℝ)) := by
      rw [Ico_sdiff_left, nhdsWithin_Ioo_eq_nhdsGT hε]
      infer_instance
    refine le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmax hτ.1)) hτ.1.1
  exact hle

/-- The differential of the inclusion at equal points. -/
theorem dVal_eq_of_eq {x y : Pt} (h : x = y) (v : EuclideanSpace ℝ (Fin 4)) :
    dVal x v = (dVal y v : EuclideanSpace ℝ (Fin 4)) := by
  subst h
  rfl

end FoamCat.UnitBall

end
