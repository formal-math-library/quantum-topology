/-
Product neighbourhoods of surfaces in which sets are sectors.
-/
import Canon.Lemmas.HandleCalculus.Corner.Profile
import Canon.Lemmas.HandleCalculus.Corner.Tube
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sector tubes

A sector tube for three sets is a product neighbourhood of a surface in which they are the three
sectors, the surface being their common part.

* `HandleCalculus.IsSectorTube`: the property.
* `HandleCalculus.sectorFamily`: the family closing, for radius at most `1`, the half plane to the
  sector `c` linearly in the angle.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

theorem smul_polar (t r θ : ℝ) : t • Trisection.polar r θ = Trisection.polar (t * r) θ := by
  ext i
  fin_cases i <;> simp [Trisection.polar, mul_assoc]

theorem smul_mem_sector_iff {c : Fin 3} {t : ℝ} (ht : 0 < t) {w : EuclideanSpace ℝ (Fin 2)} :
    t • w ∈ Trisection.sector c ↔ w ∈ Trisection.sector c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, θ, hr, h1, h2, e⟩
    refine ⟨t⁻¹ * r, θ, by positivity, h1, h2, ?_⟩
    rw [← smul_polar, ← e, inv_smul_smul₀ ht.ne']
  · rintro ⟨r, θ, hr, h1, h2, rfl⟩
    exact ⟨t * r, θ, by positivity, h1, h2, smul_polar t r θ⟩

/-- Every point of the plane has polar coordinates with angle in a given turn. -/
theorem exists_eq_polar (w : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    ∃ θ ∈ Ico a (a + 2 * π), w = Trisection.polar ‖w‖ θ := by
  refine ⟨toIcoMod Real.two_pi_pos a (planeEquiv.symm w).arg,
    toIcoMod_mem_Ico Real.two_pi_pos a _, ?_⟩
  rw [← planeEquiv_exp, show ‖w‖ = ‖planeEquiv.symm w‖ by simp]
  conv_lhs => rw [← planeEquiv.apply_symm_apply w, ← Complex.norm_mul_exp_arg_mul_I
    (planeEquiv.symm w)]
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨toIcoDiv Real.two_pi_pos a (planeEquiv.symm w).arg, ?_⟩
  rw [toIcoMod]
  push_cast [zsmul_eq_mul]
  ring

/-- The family closing, for radius at most `1`, the half plane to the sector `c`, linearly in the
angle. -/
def sectorFamily (c : Fin 3) : AngleFamily :=
  AngleFamily.ofProfile (isProfile_sectorProfile c) 0

theorem bendPlane_sectorFamily (c : Fin 3) {r θ : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hθ : θ ∈ Icc 0 π) :
    (sectorFamily c).bendPlane (Trisection.polar r θ) =
      Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3) := by
  rw [AngleFamily.bendPlane_polar _ hr.1, sectorFamily,
    AngleFamily.ofProfile_of_le _ (Real.log_nonpos hr.1 hr.2), sectorProfile_eq c hθ]

/-- Within radius `1`, the closed upper half plane is what closes to the sector. -/
theorem bendPlane_mem_sector_iff (c : Fin 3) {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ 1) :
    (sectorFamily c).bendPlane w ∈ Trisection.sector c ↔ 0 ≤ w 1 := by
  have hπ := Real.pi_pos
  obtain ⟨θ, ⟨h0, h2π⟩, e⟩ := exists_eq_polar w 0
  rw [zero_add] at h2π
  rcases le_or_gt θ π with hθ | hθ
  · refine iff_of_true ?_ ?_
    · rw [e, bendPlane_sectorFamily c ⟨norm_nonneg w, hw⟩ ⟨h0, hθ⟩]
      exact ⟨‖w‖, _, norm_nonneg w, by linarith, by linarith, rfl⟩
    · rw [e]
      simpa [Trisection.polar] using
        mul_nonneg (norm_nonneg w) (Real.sin_nonneg_of_nonneg_of_le_pi h0 hθ)
  rcases eq_or_ne w 0 with rfl | hw0
  · refine iff_of_true ⟨0, 2 * π * (c : ℝ) / 3, le_rfl, le_rfl, by linarith, ?_⟩ le_rfl
    rw [norm_eq_zero.1 (show ‖(sectorFamily c).bendPlane 0‖ = 0 by
      rw [AngleFamily.norm_bendPlane, norm_zero])]
    ext i
    fin_cases i <;> simp [Trisection.polar]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine iff_of_false ?_ ?_
  · rintro ⟨r, φ, hr, h1, h2, e'⟩
    -- the point comes from the half plane, so its angle is also one in `[0, π]`
    set θ' := 3 / 2 * (φ - 2 * π * (c : ℝ) / 3) with hθ'
    have hm : θ' ∈ Icc 0 π := ⟨by rw [hθ']; linarith, by rw [hθ']; linarith⟩
    have hr' : r = ‖w‖ := by
      rw [← AngleFamily.norm_bendPlane (sectorFamily c) w, e', ← planeEquiv_exp]
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
    have e2 : Trisection.polar ‖w‖ θ' = w := by
      apply (Function.LeftInverse.injective
        (sectorFamily c).symm_bendPlane_bendPlane)
      rw [e', bendPlane_sectorFamily c ⟨norm_nonneg w, hw⟩ hm, hr', hθ']
      congr 1
      ring
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (e2.trans e)
    simp only [Trisection.polar, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hy
    have hy' := mul_left_cancel₀ hn.ne' hy
    have := Real.sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2
    have hneg : Real.sin θ < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    linarith
  · rw [e, not_le]
    have hneg : Real.sin θ < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    simpa [Trisection.polar] using mul_neg_of_pos_of_neg hn hneg

/-- The radial diffeomorphism of the plane onto the disc of radius `ρ`. -/
def shrink {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ) (w : E) : E :=
  (ρ * (√(1 + ‖w‖ ^ 2))⁻¹) • w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shrink_eq_univBall {ρ : ℝ} (hρ : 0 < ρ) (w : E) :
    shrink ρ w = OpenPartialHomeomorph.univBall (0 : E) ρ w := by
  simp [shrink, OpenPartialHomeomorph.univBall, hρ, OpenPartialHomeomorph.univUnitBall_apply,
    OpenPartialHomeomorph.unitBallBall, smul_smul]

theorem norm_shrink_lt {ρ : ℝ} (hρ : 0 < ρ) (w : E) : ‖shrink ρ w‖ < ρ := by
  have h := (OpenPartialHomeomorph.univBall (0 : E) ρ).map_source (x := w) (by simp)
  rw [OpenPartialHomeomorph.univBall_target _ hρ, mem_ball_zero_iff] at h
  rwa [shrink_eq_univBall hρ]

theorem isOpenEmbedding_shrink {ρ : ℝ} (hρ : 0 < ρ) : IsOpenEmbedding (shrink ρ : E → E) := by
  rw [show (shrink ρ : E → E) = OpenPartialHomeomorph.univBall (0 : E) ρ from
    funext (shrink_eq_univBall hρ)]
  exact OpenPartialHomeomorph.isOpenEmbedding _ (OpenPartialHomeomorph.univBall_source _ _)

theorem isLocalDiffeomorph_shrink {ρ : ℝ} (hρ : 0 < ρ) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (shrink ρ : E → E) := by
  intro w
  rw [show (shrink ρ : E → E) = OpenPartialHomeomorph.univBall (0 : E) ρ from
    funext (shrink_eq_univBall hρ)]
  let e := OpenPartialHomeomorph.univBall (0 : E) ρ
  exact ⟨{ toPartialEquiv := e.toPartialEquiv
           open_source := e.open_source
           open_target := e.open_target
           contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
           contMDiffOn_invFun := by
            have ht : e.target = ball 0 ρ := OpenPartialHomeomorph.univBall_target _ hρ
            rw [show e.toPartialEquiv.target = ball 0 ρ from ht]
            exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
    by simp [e], fun _ _ => rfl⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- `Φ` is a product neighbourhood of a surface in which the three sets are the three sectors;
the surface is their common part. -/
structure IsSectorTube (T : Fin 3 → Set M) (Φ : S × EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The tube is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding Φ
  /-- The tube is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ
  /-- In the tube the sets are the sectors. -/
  preimage_eq : ∀ c, Φ ⁻¹' T c = univ ×ˢ Trisection.sector c
  /-- The common part is the core. -/
  iInter_eq : ⋂ c, T c = Φ '' (univ ×ˢ {0})

end HandleCalculus

end
