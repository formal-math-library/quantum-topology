/-
The covering of a curve of genus two with its twisted holomorphic map to the sphere.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveLift

/-!
# The covering of a curve of genus two and its map to the sphere

The two functions of the square roots on the curve `y² = - ∏ (x - a)` of genus two change only their
signs with the roots, so their squares are functions on the curve.  Over the covering on which these
functions have square roots, the directions of the null vectors are a map to the unit sphere.  It is
holomorphic, and the changes of the signs turn it by half turns.

## Main definitions

* `FurtherProofs.PropertyP.curveRoots`: the functions on the curve.
* `FurtherProofs.PropertyP.coverNormal`: the map from the covering to the sphere.

## Main results

* `FurtherProofs.PropertyP.exists_isCoverLift`: holomorphic square roots near a point.
* `FurtherProofs.PropertyP.coverNormal_smul`.
* `FurtherProofs.PropertyP.exists_eventually_coverNormal_eq`: the map is holomorphic.
-/

open FloerAnalysis.Diag.Hyperelliptic
open Set Filter Topology
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The functions on the curve -/

theorem IsCurveLift.exists_eq (r : Curve 2) : ∃ v, IsCurveLift r v :=
  (exists_isCurveLift r).imp' (fun v => v r) fun _ h => h.2.self_of_nhds

theorem IsCurveLift.liftFun_sq_eq {r : Curve 2} {v v' : Fin 4 → ℂ} (h : IsCurveLift r v)
    (h' : IsCurveLift r v') (i : Fin 2) : liftFun v' i ^ 2 = liftFun v i ^ 2 := by
  obtain ⟨μ, g, hμ, rfl⟩ := h.exists_scaleLift h'
  rw [liftFun_scaleLift hμ, mul_pow]
  rcases Int.units_eq_one_or (g i) with h0 | h0 <;> simp [h0]

/-- The square of a function of the roots, as a function on the curve. -/
def curveFun (i : Fin 2) (r : Curve 2) : ℂ := liftFun (IsCurveLift.exists_eq r).choose i ^ 2

theorem IsCurveLift.curveFun_eq {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v) (i : Fin 2) :
    curveFun i r = liftFun v i ^ 2 :=
  h.liftFun_sq_eq (IsCurveLift.exists_eq r).choose_spec i

theorem contMDiff_curveFun (i : Fin 2) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (curveFun i) := by
  intro r
  obtain ⟨v, hv, hr⟩ := exists_isCurveLift r
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (hr.mono fun r hr => hr.curveFun_eq i)
  exact ((contDiffAt_liftFun hr.self_of_nhds.liftSize_pos.ne' i).pow 2).contMDiffAt.comp r
    (contMDiffAt_restrictScalars hv)

/-- The two functions on the curve. -/
def curveRoots : RootData (Fin 2) (Curve 2) where
  toFun := curveFun
  continuous_toFun i := (contMDiff_curveFun i).continuous
  ne_zero i r := by
    obtain ⟨v, hv⟩ := IsCurveLift.exists_eq r
    rw [hv.curveFun_eq i]
    exact pow_ne_zero 2 (hv.liftFun_ne_zero i)

/-! ### Roots on the covering -/

/-- The numbers `v` are roots at the projection of `p` which belong to the sheet of `p`. -/
def IsCoverLift (p : curveRoots.Cover) (v : Fin 4 → ℂ) : Prop :=
  IsCurveLift (curveRoots.proj p) v ∧ ∀ i, liftFun v i = curveRoots.root i p

/-- The roots on a sheet are unique up to a scale. -/
theorem IsCoverLift.exists_scaleLift {p : curveRoots.Cover} {v v' : Fin 4 → ℂ}
    (h : IsCoverLift p v) (h' : IsCoverLift p v') : ∃ μ : ℂ, μ ≠ 0 ∧ v' = scaleLift μ 1 v := by
  obtain ⟨μ, g, hμ, rfl⟩ := h.1.exists_scaleLift h'.1
  refine ⟨μ, hμ, congrArg (fun g => scaleLift μ g v) (funext fun i => ?_)⟩
  have h1 := (liftFun_scaleLift hμ g v i).symm.trans ((h'.2 i).trans (h.2 i).symm)
  have h2 := mul_right_cancel₀ (h.1.liftFun_ne_zero i) (h1.trans (one_mul _).symm)
  exact Units.ext (show ((g i : ℤˣ) : ℤ) = 1 by exact_mod_cast h2)

theorem IsCoverLift.smul {p : curveRoots.Cover} {v : Fin 4 → ℂ} (h : IsCoverLift p v)
    (g : Fin 2 → ℤˣ) : IsCoverLift (g • p) (scaleLift 1 g v) :=
  ⟨h.1.scaleLift one_ne_zero g, fun i => by
    rw [liftFun_scaleLift one_ne_zero, h.2, RootData.root_smul]⟩

/-- **Holomorphic roots near a point of the covering.** -/
theorem exists_isCoverLift (p₀ : curveRoots.Cover) : ∃ v : Curve 2 → Fin 4 → ℂ,
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω v (curveRoots.proj p₀) ∧
      ∀ᶠ p in 𝓝 p₀, IsCoverLift p (v (curveRoots.proj p)) := by
  obtain ⟨v, hv, hr⟩ := exists_isCurveLift (curveRoots.proj p₀)
  have h0 := hr.self_of_nhds
  have h1 : ∀ i, ∃ s : ℤˣ, ((s : ℤ) : ℂ) * liftFun (v (curveRoots.proj p₀)) i =
      curveRoots.root i p₀ := fun i => by
    have h2 : liftFun (v (curveRoots.proj p₀)) i ^ 2 = curveRoots.root i p₀ ^ 2 :=
      (h0.curveFun_eq i).symm.trans (RootData.root_sq i p₀).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact ⟨1, by simp [h3]⟩
    · exact ⟨-1, by simp [h3]⟩
  choose g hg using h1
  have h3 : ∀ i, liftFun (scaleLift 1 g (v (curveRoots.proj p₀))) i = curveRoots.root i p₀ :=
    fun i => (liftFun_scaleLift one_ne_zero g _ i).trans (hg i)
  have hw : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω (fun r => scaleLift 1 g (v r))
      (curveRoots.proj p₀) := (contDiff_scaleLift 1 g).contMDiff.contMDiffAt.comp _ hv
  have hp := RootData.continuous_proj.continuousAt (x := p₀)
  have h4 : ∀ i, ∀ᶠ p in 𝓝 p₀, liftFun (scaleLift 1 g (v (curveRoots.proj p))) i +
      curveRoots.root i p ≠ 0 := fun i => by
    refine ContinuousAt.eventually_ne (ContinuousAt.add ?_
      (RootData.continuous_root i).continuousAt) ?_
    · exact ContinuousAt.comp (f := fun p => scaleLift 1 g (v (curveRoots.proj p)))
        (contDiffAt_liftFun (h0.scaleLift one_ne_zero g).liftSize_pos.ne' i).continuousAt
        (hw.continuousAt.comp hp)
    · rw [h3, ← two_mul]
      exact mul_ne_zero two_ne_zero (RootData.root_ne_zero i p₀)
  refine ⟨fun r => scaleLift 1 g (v r), hw, ?_⟩
  filter_upwards [hp.eventually hr, eventually_all.2 h4] with p h5 h6
  have h7 := h5.scaleLift one_ne_zero g
  exact ⟨h7, fun i => (sq_eq_sq_iff_eq_or_eq_neg.1 ((h7.curveFun_eq i).symm.trans
    (RootData.root_sq i p).symm)).resolve_right fun h8 => h6 i (by rw [h8, neg_add_cancel])⟩

/-! ### The map to the sphere -/

theorem IsCoverLift.exists_eq (p : curveRoots.Cover) : ∃ v, IsCoverLift p v :=
  (exists_isCoverLift p).imp' (fun v => v (curveRoots.proj p)) fun _ h => h.2.self_of_nhds

/-- The direction of the null vector of the roots, as a function on the covering. -/
def coverNormal (p : curveRoots.Cover) : ℍ[ℝ] := liftNormal (IsCoverLift.exists_eq p).choose

variable {p : curveRoots.Cover} {v : Fin 4 → ℂ}

theorem IsCoverLift.coverNormal_eq (h : IsCoverLift p v) : coverNormal p = liftNormal v := by
  obtain ⟨μ, hμ, h1⟩ := h.exists_scaleLift (IsCoverLift.exists_eq p).choose_spec
  rw [coverNormal, h1, liftNormal_scaleLift h.1 hμ]
  simp [pairTwist]

theorem coverNormal_mul_self (p : curveRoots.Cover) : coverNormal p * coverNormal p = -1 := by
  obtain ⟨v, hv⟩ := IsCoverLift.exists_eq p
  rw [hv.coverNormal_eq]
  exact nullMap_mul_self hv.1.sum_sq hv.1.init_ne_zero

/-- The changes of the signs turn the map by half turns. -/
theorem coverNormal_smul (g : Fin 2 → ℤˣ) (p : curveRoots.Cover) :
    coverNormal (g • p) = pairTwist g * coverNormal p * (pairTwist g)⁻¹ := by
  obtain ⟨v, hv⟩ := IsCoverLift.exists_eq p
  rw [hv.coverNormal_eq, (hv.smul g).coverNormal_eq, liftNormal_scaleLift hv.1 one_ne_zero]

/-- **The map to the sphere is holomorphic**: near a point it is a function on the curve whose
derivative carries the multiplication by `i` to the multiplication by its value. -/
theorem exists_eventually_coverNormal_eq (p₀ : curveRoots.Cover) : ∃ N : Curve 2 → ℍ[ℝ],
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) ∞ N (curveRoots.proj p₀) ∧
      (∀ᶠ p in 𝓝 p₀, coverNormal p = N (curveRoots.proj p)) ∧
      ∃ D : ℂ →L[ℝ] ℍ[ℝ], HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) N (curveRoots.proj p₀) D ∧
        ∀ c, D (Complex.I * c) = coverNormal p₀ * D c := by
  obtain ⟨v, hv, hp⟩ := exists_isCoverLift p₀
  have h0 := hp.self_of_nhds
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (fun r => (Fin.init (v r) : Fin 3 → ℂ))
      (curveRoots.proj p₀) :=
    contMDiffAt_pi_space.2 fun m => contMDiffAt_pi_space.1 hv m.castSucc
  have h2 : ∀ᶠ r in 𝓝 (curveRoots.proj p₀), ∑ m, (Fin.init (v r) : Fin 3 → ℂ) m ^ 2 = 0 := by
    rw [← RootData.isLocalHomeomorph_proj.map_nhds_eq]
    exact hp.mono fun p hp => hp.1.sum_sq
  refine ⟨fun r => liftNormal (v r), ?_, hp.mono fun p hp => hp.coverNormal_eq, ?_⟩
  · exact ContMDiffAt.comp (f := fun r => (Fin.init (v r) : Fin 3 → ℂ)) _
      (contDiffAt_nullMap h0.1.sum_sq h0.1.init_ne_zero).contMDiffAt
      (contMDiffAt_restrictScalars h1)
  · rw [h0.coverNormal_eq]
    exact exists_hasMFDerivAt_nullMap (h1.mdifferentiableAt (by simp)) h0.1.init_ne_zero h2

theorem contMDiff_coverNormal : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) ∞ coverNormal := fun p₀ => by
  obtain ⟨N, hN, h1, -⟩ := exists_eventually_coverNormal_eq p₀
  exact (hN.comp p₀ (RootData.contMDiff_proj p₀)).congr_of_eventuallyEq h1

end FurtherProofs.PropertyP
