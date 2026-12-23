/-
A generic height on a planar surface below a level.
-/
import Canon.Lemmas.Analysis.GenericShear
import Canon.Lemmas.Analysis.VerticalShear
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Domain
import Canon.Lemmas.Knot.Concordance.GenericHeight

/-!
# A generic height on a planar surface

A planar surface below the level `1 / 2` can be moved along the vertical lines of `ℝ³ × ℝ`, away
from this level, to one whose height is a Morse function with distinct critical values: a small
generic shear, cut off near the level, makes the critical points non-degenerate, and small bumps
of distinct sizes at these finitely many points separate their heights.

## Main statements

* `Kirby.ExoticTrace.IsPlanarEmbedding.add_vertical`: a slight vertical move which fixes the
  points near and above the level `1 / 2` keeps a planar surface a planar surface.
* `Kirby.ExoticTrace.IsPlanarEmbedding.exists_isPlanarMorse`: the generic height exists.
-/

open Set Metric MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ} {f : ℂ → EuclideanSpace ℝ (Fin 3)} {h : ℂ → ℝ}

namespace IsPlanarEmbedding

variable (hP : IsPlanarEmbedding c r f h)
include hP

/-- The height is `1 / 2` on the unit circle. -/
theorem height_eq_half_of_norm {z : ℂ} (hz : ‖z‖ = 1) : h z = 1 / 2 := by
  have h1 := hP.apply_holeCircle 0 (Complex.arg z)
  simp only [holeCircle, Fin.cons_zero] at h1
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h2
  rwa [h2] at h1

/-- The height is `1 / 2` on the circles of the holes. -/
theorem height_eq_half_of_dist {z : ℂ} {j : Fin m} (hz : dist z (c j) = r j) : h z = 1 / 2 := by
  have h1 := hP.apply_holeCircle j.succ (-Complex.arg (z - c j))
  simp only [holeCircle, Fin.cons_succ, Complex.ofReal_neg, neg_mul, neg_neg] at h1
  have h2 := Complex.norm_mul_exp_arg_mul_I (z - c j)
  rw [← dist_eq_norm, hz] at h2
  rwa [h2, add_sub_cancel] at h1

/-- A point of the holed disc which is not below the level `1 / 2` lies on a boundary circle. -/
theorem mem_circles_of_half_le {z : ℂ} (hz : z ∈ roundHoledDisc c r) (hh : 1 / 2 ≤ h z) :
    ‖z‖ = 1 ∨ ∃ j, dist z (c j) = r j := by
  by_contra hne
  push Not at hne
  have hb : z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1) hne.1)
  have hu : z ∉ ⋃ j, closedBall (c j) (r j) := by
    rw [mem_iUnion]
    rintro ⟨j, hj⟩
    exact hz.2 (mem_iUnion.2 ⟨j, lt_of_le_of_ne hj (hne.2 j)⟩)
  linarith [hP.lt_half z ⟨hb, hu⟩]

/-- The heights of the holed disc are at most `1 / 2`. -/
theorem height_le_half {z : ℂ} (hz : z ∈ roundHoledDisc c r) : h z ≤ 1 / 2 := by
  by_contra hh
  push Not at hh
  rcases hP.mem_circles_of_half_le hz hh.le with h1 | ⟨j, h1⟩
  · linarith [hP.height_eq_half_of_norm h1]
  · linarith [hP.height_eq_half_of_dist h1]

/-- The critical points of the height on the holed disc are below the level `1 / 2`. -/
theorem height_lt_half_of_fderiv_eq_zero {z : ℂ} (hz : z ∈ roundHoledDisc c r)
    (h0 : fderiv ℝ h z = 0) : h z < 1 / 2 := by
  by_contra hh
  push Not at hh
  rcases hP.mem_circles_of_half_le hz hh with h1 | ⟨j, h1⟩
  · simpa [h0] using hP.outward_zero z (mem_sphere_zero_iff_norm.2 h1)
  · simpa [h0] using hP.outward_succ j z (mem_sphere.2 h1)

/-- The critical points of the height on the holed disc stay at a positive distance below the
level `1 / 2`. -/
theorem exists_critical_gap : ∃ δ > 0, ∀ z ∈ roundHoledDisc c r, fderiv ℝ h z = 0 →
    h z ≤ 1 / 2 - δ := by
  have hd : Continuous (fderiv ℝ h) := hP.contDiff_height.continuous_fderiv (by simp)
  have hC : IsCompact (roundHoledDisc c r ∩ {z | fderiv ℝ h z = 0}) :=
    (isCompact_roundHoledDisc c r).inter_right (isClosed_eq hd continuous_const)
  obtain ⟨δ, hδ, hle⟩ := hC.exists_forall_le' (f := fun z => 1 / 2 - h z)
    (continuous_const.sub hP.contDiff_height.continuous).continuousOn (a := 0)
    fun z hz => sub_pos.2 (hP.height_lt_half_of_fderiv_eq_zero hz.1 hz.2)
  exact ⟨δ, hδ, fun z hz h0 => by linarith [hle z ⟨hz, h0⟩]⟩

/-- A planar surface stays one under a slight move along the vertical lines which fixes the
points near and above the level `1 / 2`: the vertical derivative of the move has to be less than
`1` and less than the height of the surface. -/
theorem add_vertical {σ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {a : ℝ}
    (ha : 0 < a) (htop : ∀ x s, 1 / 2 - a ≤ s → σ (x, s) = 0) {κ : ℝ} (hκ₁ : κ < 1)
    (hκh : ∀ z ∈ roundHoledDisc c r, κ < h z)
    (hκ : ∀ z ∈ roundHoledDisc c r, ∀ s, |fderiv ℝ σ (f z, s) (0, 1)| ≤ κ) :
    IsPlanarEmbedding c r f fun z => h z + σ (f z, h z) := by
  have hσd : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hF : ContDiff ℝ ∞ fun z => (f z, h z) := hP.contDiff_map.prodMk hP.contDiff_height
  have hpos : ∀ z ∈ roundHoledDisc c r, ∀ s, 0 < 1 + fderiv ℝ σ (f z, s) (0, 1) :=
    fun z hz s => by linarith [(abs_le.1 (hκ z hz s)).1]
  have hmono : ∀ z ∈ roundHoledDisc c r, StrictMono fun s => s + σ (f z, s) :=
    fun z hz => VerticalShear.strictMono_vertical hσd _ (hpos z hz)
  have hloc : ∀ z, 1 / 2 - a < h z → (fun y => h y + σ (f y, h y)) =ᶠ[𝓝 z] h := fun z hz => by
    filter_upwards [hP.contDiff_height.continuous.continuousAt.eventually_const_lt hz] with y hy
    rw [htop _ _ hy.le, add_zero]
  refine
    { holed := hP.holed
      contDiff_map := hP.contDiff_map
      contDiff_height := hP.contDiff_height.add (hσ.comp hF)
      injOn := ?_
      injective_fderiv := ?_
      apply_holeCircle := ?_
      height_pos := ?_
      lt_half := ?_
      outward_zero := ?_
      outward_succ := ?_ }
  · intro z hz w hw he
    obtain ⟨hx, hs⟩ := Prod.mk.inj he
    refine hP.injOn hz hw (Prod.ext hx ((hmono z hz).injective ?_))
    show h z + σ (f z, h z) = h w + σ (f z, h w)
    rw [hs, hx]
  · intro z hz
    have h1 := VerticalShear.hasFDerivAt_vertical (hσd (f z, h z))
    have h2 : HasFDerivAt (fun z => (f z, h z)) (fderiv ℝ (fun z => (f z, h z)) z) z :=
      (hF.differentiable (by simp) z).hasFDerivAt
    have h3 := VerticalShear.injective_fderiv (hσd (f z, h z)) (hpos z hz (h z)).ne'
    rw [h1.fderiv] at h3
    rw [show (fun z => (f z, h z + σ (f z, h z))) =
        (fun q : _ × ℝ => (q.1, q.2 + σ q)) ∘ fun z => (f z, h z) from rfl, (h1.comp z h2).fderiv]
    exact h3.comp (hP.injective_fderiv z hz)
  · intro l t
    simp only [hP.apply_holeCircle, htop _ (1 / 2) (by linarith), add_zero]
  · intro z hz
    have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ z hz 0)
    have h1 : ‖σ (f z, h z) - σ (f z, 1 / 2)‖ ≤ κ * ‖h z - 1 / 2‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (VerticalShear.hasDerivAt_vertical (hσd (f z, s))).hasDerivWithinAt)
        (fun s _ => hκ z hz s) convex_univ (mem_univ _) (mem_univ _)
    rw [htop _ (1 / 2) (by linarith), sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 := hP.height_le_half hz
    have h3 := hP.height_pos z hz
    have h4 : |h z - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [(abs_le.1 h1).1, hκh z hz]
  · intro z hz
    have hz' : z ∈ roundHoledDisc c r :=
      ⟨ball_subset_closedBall hz.1,
        fun hu => hz.2 (iUnion_mono (fun _ => ball_subset_closedBall) hu)⟩
    have h1 := hmono z hz' (hP.lt_half z hz)
    simp only [htop _ (1 / 2) (by linarith : (1 : ℝ) / 2 - a ≤ 1 / 2), add_zero] at h1
    exact h1
  · intro z hz
    rw [(hloc z (by linarith [hP.height_eq_half_of_norm (mem_sphere_zero_iff_norm.1 hz)])).fderiv_eq]
    exact hP.outward_zero z hz
  · intro j z hz
    rw [(hloc z (by linarith [hP.height_eq_half_of_dist (mem_sphere.1 hz)])).fderiv_eq]
    exact hP.outward_succ j z hz

/-- A small generic shear, cut off near the level `1 / 2`, makes the critical points of the height
of a planar surface non-degenerate. -/
theorem exists_nondegenerate :
    ∃ h', IsPlanarEmbedding c r f h' ∧ ∀ z ∈ roundHoledDisc c r, fderiv ℝ h' z = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ h') z) := by
  have hF : ContDiff ℝ ∞ fun z => (f z, h z) := hP.contDiff_map.prodMk hP.contDiff_height
  have hFd : Differentiable ℝ fun z => (f z, h z) := hF.differentiable (by simp)
  have hhc : Continuous h := hP.contDiff_height.continuous
  have hPc := isCompact_roundHoledDisc c r
  obtain ⟨δ, hδ, hgap⟩ := hP.exists_critical_gap
  -- a cutoff of the height: it is `1` on the heights of the disc up to `1 / 2 - δ / 2`
  obtain ⟨β, hβ, -, hβ0, hβ1, C, hC⟩ :=
    VerticalShear.exists_cutoff (-(δ / 2)) (1 / 2) (δ := δ / 4) (by positivity)
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  obtain ⟨R, hR⟩ := hPc.exists_bound_of_continuousOn hP.contDiff_map.continuous.continuousOn
  obtain ⟨B, hB⟩ := hPc.exists_bound_of_continuousOn (hβ.continuous.comp hhc).continuousOn
  obtain ⟨M, hM⟩ :=
    hPc.exists_bound_of_continuousOn (hF.continuous_fderiv (by simp)).continuousOn
  obtain ⟨μ, hμ, hμh⟩ := hPc.exists_forall_le' hhc.continuousOn (a := 0) hP.height_pos
  obtain ⟨η, hη, hηh⟩ :=
    ((hPc.inter_right (isClosed_le continuous_const hhc :
      IsClosed {z | 1 / 2 - δ * (3 / 4) ≤ h z})).exists_forall_le'
      (f := fun z => ‖fderiv ℝ h z‖)
      (hP.contDiff_height.continuous_fderiv (by simp)).norm.continuousOn (a := 0)
      fun z hz => norm_pos_iff.2 fun h0 => by linarith [hgap z hz.1 h0, hz.2.out])
  -- the bound on the functional
  set T : ℝ := 2 + |C| * |R| + (|B| + |C| * |R|) * |M| with hT
  have hT0 : 0 < T := by positivity
  have hε : 0 < min (min 1 μ) η / T := by positivity
  -- a generic small functional
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := ⟨rfl⟩
  obtain ⟨ℓ, hℓ, hgood⟩ : ∃ ℓ ∈ ball (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (min (min 1 μ) η / T),
      ∀ p ∈ (univ : Set ℂ), Function.Injective (fderiv ℝ (fun z => (f z, h z)) p) →
        fderiv ℝ (fun q => h q + ℓ (f q)) p = 0 →
          Function.Injective (fderiv ℝ (fderiv ℝ fun q => h q + ℓ (f q)) p) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (Metric.measure_ball_pos _ _ hε).ne'
      (ae_restrict_of_ae (GenericShear.ae_forall_injective_fderiv_shear
        (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) isOpen_univ
        hF.contDiffOn))
  rw [mem_ball_zero_iff, lt_div_iff₀ hT0] at hℓ
  have hn := norm_nonneg ℓ
  have hℓ1 : ‖ℓ‖ * (|C| * |R|) < min (min 1 μ) η := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hn) hℓ
    have : 0 ≤ (|B| + |C| * |R|) * |M| := by positivity
    linarith
  have hℓ2 : ‖ℓ‖ * ((|B| + |C| * |R|) * |M|) < η := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hn) (hℓ.trans_le (min_le_right _ _))
    have : 0 ≤ |C| * |R| := by positivity
    linarith
  have hfR : ∀ z ∈ roundHoledDisc c r, |ℓ (f z)| ≤ ‖ℓ‖ * |R| := fun z hz =>
    (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hR z hz).trans (le_abs_self R)) hn)
  have hσ : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × ℝ => β q.2 * ℓ q.1 :=
    (hβ.comp contDiff_snd).mul (ℓ.contDiff.comp contDiff_fst)
  refine ⟨_, hP.add_vertical hσ (a := δ / 4) (by positivity)
    (fun x s hs => by simp [hβ0 s hs]) (κ := ‖ℓ‖ * (|C| * |R|))
    (hℓ1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (fun z hz => hℓ1.trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (hμh z hz)))
    fun z hz s => ?_, fun z hz h0 => ?_⟩
  · rw [VerticalShear.fderiv_shearFun hβd, abs_mul]
    calc |deriv β s| * |ℓ (f z)| ≤ |C| * (‖ℓ‖ * |R|) :=
          mul_le_mul ((hC s).trans (le_abs_self C)) (hfR z hz) (abs_nonneg _) (abs_nonneg _)
      _ = ‖ℓ‖ * (|C| * |R|) := by ring
  · dsimp only at h0
    by_cases hlow : h z < 1 / 2 - δ * (3 / 4)
    · -- far from the level the shear is linear
      have hev : (fun y => h y + β (h y) * ℓ (f y)) =ᶠ[𝓝 z] fun y => h y + ℓ (f y) := by
        filter_upwards [hhc.continuousAt.eventually_lt_const
            (by linarith : h z < 1 / 2 - δ / 2),
          hhc.continuousAt.eventually_const_lt (hP.height_pos z hz)] with y hy hy0
        rw [hβ1 _ (by linarith) (by linarith), one_mul]
      rw [hev.fderiv_eq] at h0
      have h1 := hgood z (mem_univ z) (hP.injective_fderiv z hz) h0
      rwa [← hev.fderiv.fderiv_eq] at h1
    · -- near the level there is no critical point
      exfalso
      push Not at hlow
      have hd1 : HasFDerivAt h (fderiv ℝ h z) z :=
        (hP.contDiff_height.differentiable (by simp) z).hasFDerivAt
      have hd2 : HasFDerivAt f (fderiv ℝ f z) z :=
        (hP.contDiff_map.differentiable (by simp) z).hasFDerivAt
      have hd3 : HasFDerivAt (fun y => β (h y)) (deriv β (h z) • fderiv ℝ h z) z :=
        (hβd (h z)).hasDerivAt.comp_hasFDerivAt z hd1
      have hd4 : HasFDerivAt (fun y => ℓ (f y)) (ℓ.comp (fderiv ℝ f z)) z :=
        ℓ.hasFDerivAt.comp z hd2
      have hd5 : HasFDerivAt (fun y => h y + β (h y) * ℓ (f y))
          (fderiv ℝ h z + (β (h z) • ℓ.comp (fderiv ℝ f z) +
            ℓ (f z) • deriv β (h z) • fderiv ℝ h z)) z := hd1.add (hd3.mul hd4)
      rw [hd5.fderiv, add_eq_zero_iff_eq_neg] at h0
      have h1 := hηh z ⟨hz, hlow⟩
      rw [h0, norm_neg] at h1
      have hdh : ‖fderiv ℝ h z‖ ≤ |M| ∧ ‖fderiv ℝ f z‖ ≤ |M| := by
        have h2 : fderiv ℝ (fun y => (f y, h y)) z = (fderiv ℝ f z).prod (fderiv ℝ h z) :=
          (hd2.prodMk hd1).fderiv
        have h3 := (hM z hz).trans (le_abs_self M)
        rw [h2, ContinuousLinearMap.opNorm_prod] at h3
        exact ⟨(norm_snd_le _).trans h3, (norm_fst_le _).trans h3⟩
      have h4 : ‖β (h z) • ℓ.comp (fderiv ℝ f z)‖ ≤ |B| * (‖ℓ‖ * |M|) := by
        rw [norm_smul]
        exact mul_le_mul ((hB z hz).trans (le_abs_self B))
          ((ℓ.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hdh.2 hn)) (norm_nonneg _)
          (abs_nonneg _)
      have h5 : ‖ℓ (f z) • deriv β (h z) • fderiv ℝ h z‖ ≤ ‖ℓ‖ * |R| * (|C| * |M|) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hfR z hz) (mul_le_mul ((hC _).trans (le_abs_self C)) hdh.1
          (norm_nonneg _) (abs_nonneg _)) (by positivity) (by positivity)
      linarith [norm_add_le (β (h z) • ℓ.comp (fderiv ℝ f z))
        (ℓ (f z) • deriv β (h z) • fderiv ℝ h z)]

/-- A planar surface whose height has only non-degenerate critical points has finitely many. -/
theorem finite_critical
    (hnd : ∀ z ∈ roundHoledDisc c r, fderiv ℝ h z = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ h) z)) :
    (roundHoledDisc c r ∩ {z | fderiv ℝ h z = 0}).Finite := by
  refine ((isCompact_roundHoledDisc c r).inter_right (isClosed_eq
    (hP.contDiff_height.continuous_fderiv (by simp)) continuous_const)).finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  rw [Filter.inf_principal_eq_bot]
  have hev : ∀ᶠ z in 𝓝[≠] x, fderiv ℝ h z ≠ 0 :=
    SecondDerivative.eventually_fderiv_ne_zero
      (hP.contDiff_height.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
      hx.2 fun u hu => by
        by_contra hcon
        push Not at hcon
        exact hu (hnd x hx.1 hx.2
          ((ContinuousLinearMap.ext hcon).trans (map_zero _).symm))
  filter_upwards [hev] with z hz hzS
  exact hz hzS.2

/-- Small bumps of distinct sizes at the finitely many critical points separate the heights of
the non-degenerate critical points of a planar surface. -/
theorem exists_isPlanarMorse_of_nondegenerate
    (hnd : ∀ z ∈ roundHoledDisc c r, fderiv ℝ h z = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ h) z)) :
    ∃ h', IsPlanarMorse c r f h' := by
  have hF : ContDiff ℝ ∞ fun z => (f z, h z) := hP.contDiff_map.prodMk hP.contDiff_height
  have hFd : Differentiable ℝ fun z => (f z, h z) := hF.differentiable (by simp)
  have hhd : Continuous (fderiv ℝ h) := hP.contDiff_height.continuous_fderiv (by simp)
  have hhc : Continuous h := hP.contDiff_height.continuous
  have hPc := isCompact_roundHoledDisc c r
  -- the finitely many critical points
  set S : Set ℂ := roundHoledDisc c r ∩ {z | fderiv ℝ h z = 0} with hS
  have hSfin : S.Finite := hP.finite_critical hnd
  obtain ⟨n, e, he⟩ := hSfin.fin_embedding
  have hemem : ∀ i, e i ∈ S := fun i => he ▸ mem_range_self i
  obtain ⟨δ, hδ, hgap⟩ := hP.exists_critical_gap
  set y : Fin n → EuclideanSpace ℝ (Fin 3) × ℝ := fun i => (f (e i), h (e i) + 1 / 2) with hy
  have hyinj : Function.Injective y := fun i j hij => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hij
    exact e.injective (hP.injOn (hemem i).1 (hemem j).1
      (Prod.ext h1 (show h (e i) = h (e j) by linarith)))
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := NormalBand.exists_pos_forall_le
    (fun ij : Fin n × Fin n => if ij.1 = ij.2 then 1 else dist (y ij.1) (y ij.2) / 4)
    (fun ij => by
      by_cases hij : ij.1 = ij.2
      · simp [hij]
      · simp only [hij, if_false]
        exact div_pos (dist_pos.2 fun h' => hij (hyinj h')) (by norm_num))
  set ρ : ℝ := min ρ₁ (min δ (1 / 2) / 3) with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ (by positivity)
  have hρle : 3 * ρ ≤ min δ (1 / 2) := by
    linarith [min_le_right ρ₁ (min δ (1 / 2) / 3)]
  obtain ⟨L, hL, hbump⟩ := Knot.Annulus.exists_bump_sum (y := y) hρ
    (fun i j hij => by
      have h1 := hρ₁' (i, j)
      simp only [hij, if_false] at h1
      linarith [min_le_left ρ₁ (min δ (1 / 2) / 3)])
    fun i => by
      have h1 := hP.height_pos _ (hemem i).1
      have h2 := hgap _ (hemem i).1 (hemem i).2
      show 3 * ρ ≤ h (e i) + 1 / 2 ∧ h (e i) + 1 / 2 ≤ 1 - 3 * ρ
      constructor <;> linarith [min_le_left δ (1 / 2), min_le_right δ (1 / 2)]
  -- the part of the disc away from the critical points
  set T : Set ℂ := roundHoledDisc c r ∩ ⋂ i, {z | ρ ≤ ‖(f z, h z + 1 / 2) - y i‖} with hT
  have hGc : Continuous fun z => (f z, h z + 1 / 2) :=
    hP.contDiff_map.continuous.prodMk (hhc.add continuous_const)
  have hTc : IsCompact T := hPc.inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (hGc.sub continuous_const).norm)
  obtain ⟨M, hM⟩ := hPc.exists_bound_of_continuousOn (hF.continuous_fderiv (by simp)).continuousOn
  obtain ⟨μ, hμ, hμh⟩ := hPc.exists_forall_le' hhc.continuousOn (a := 0) hP.height_pos
  obtain ⟨η, hη, hηh⟩ := hTc.exists_forall_le' (f := fun z => ‖fderiv ℝ h z‖)
    hhd.norm.continuousOn (a := 0) fun z hz => norm_pos_iff.2 fun h0 => by
      obtain ⟨i, hi⟩ : z ∈ range e := by rw [he]; exact ⟨hz.1, h0⟩
      have h1 : ρ ≤ ‖(f z, h z + 1 / 2) - y i‖ := mem_iInter.1 hz.2 i
      rw [← hi] at h1
      simp [hy] at h1
      linarith
  -- the sizes of the bumps
  set N : ℝ := ∑ i : Fin n, ((i : ℝ) + 1) with hN
  have hNL : 0 ≤ N * L := mul_nonneg (Finset.sum_nonneg fun i _ => by positivity) hL
  have hτ₀ : 0 < min (min 1 μ) η / (N * L * max |M| 1 + 1) := by positivity
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hτbad⟩ := (Set.Ioo_infinite hτ₀).exists_notMem_finite
    (Set.finite_range fun ij : Fin n × Fin n => (h (e ij.2) - h (e ij.1)) / ((ij.1 : ℝ) - ij.2))
  obtain ⟨σ, hσs, -, hσ1, hσL, hσc⟩ := hbump fun i => τ * ((i : ℝ) + 1)
  have hσd : Differentiable ℝ σ := hσs.differentiable (by simp)
  have hσL' : ∀ q, ‖fderiv ℝ σ q‖ ≤ τ * (N * L) := fun q => by
    have h1 : ∑ i : Fin n, |τ * ((i : ℝ) + 1)| = τ * N := by
      rw [hN, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (by positivity)
    have h2 := hσL q
    rw [h1, mul_assoc] at h2
    exact h2
  rw [lt_div_iff₀ (by positivity)] at hτ1
  have hτa : τ * (N * L) < min (min 1 μ) η := by
    refine lt_of_le_of_lt ?_ hτ1
    have : N * L ≤ N * L * max |M| 1 + 1 := by nlinarith [le_max_right |M| 1]
    exact mul_le_mul_of_nonneg_left this hτ0.le
  have hτb : τ * (N * L) * max |M| 1 < η := by
    nlinarith [min_le_right (min 1 μ) η]
  -- the new height
  set w : EuclideanSpace ℝ (Fin 3) × ℝ := (0, 1 / 2) with hw
  have hσw : ∀ q, fderiv ℝ (fun q => σ (q + w)) q = fderiv ℝ σ (q + w) := fun q =>
    fderiv_comp_add_right w
  have hP' : IsPlanarEmbedding c r f fun z => h z + σ ((f z, h z) + w) := by
    refine hP.add_vertical (σ := fun q => σ (q + w)) (hσs.comp (contDiff_id.add contDiff_const))
      hρ (fun x s hs => ?_) (κ := τ * (N * L))
      (hτa.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (fun z hz => hτa.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (hμh z hz)))
      fun z _ s => ?_
    · show σ ((x, s) + w) = 0
      rw [hw, Prod.mk_add_mk]
      exact hσ1 _ _ (by linarith)
    · rw [hσw]
      refine ((fderiv ℝ σ _).le_opNorm (0, 1)).trans ?_
      simpa [Prod.norm_def] using hσL' ((f z, s) + w)
  have hg' : ∀ p, HasFDerivAt (fun z => h z + σ ((f z, h z) + w))
      (fderiv ℝ h p + (fderiv ℝ σ ((f p, h p) + w)).comp (fderiv ℝ (fun z => (f z, h z)) p)) p :=
    fun p => (hP.contDiff_height.differentiable (by simp) p).hasFDerivAt.add
      ((hσd _).hasFDerivAt.comp p ((hFd p).hasFDerivAt.add_const w))
  have hGw : ∀ z, (f z, h z) + w = (f z, h z + 1 / 2) := fun z => by simp [hw]
  -- the critical points of the new height
  have hcrit : ∀ p ∈ roundHoledDisc c r, fderiv ℝ (fun z => h z + σ ((f z, h z) + w)) p = 0 →
      ∃ i, p = e i ∧ fderiv ℝ (fderiv ℝ fun z => h z + σ ((f z, h z) + w)) p =
        fderiv ℝ (fderiv ℝ h) p := by
    intro p hp h0
    obtain ⟨i, hi⟩ : ∃ i, ‖(f p, h p + 1 / 2) - y i‖ < ρ := by
      by_contra hne
      push Not at hne
      rw [(hg' p).fderiv, add_eq_zero_iff_eq_neg] at h0
      have h1 := hηh p ⟨hp, mem_iInter.2 hne⟩
      rw [h0, norm_neg] at h1
      have h2 := (fderiv ℝ σ ((f p, h p) + w)).opNorm_comp_le (fderiv ℝ (fun z => (f z, h z)) p)
      have h3 : ‖fderiv ℝ σ ((f p, h p) + w)‖ * ‖fderiv ℝ (fun z => (f z, h z)) p‖ ≤
          τ * (N * L) * max |M| 1 :=
        mul_le_mul (hσL' _) (((hM p hp).trans (le_abs_self M)).trans (le_max_left _ _))
          (norm_nonneg _) (mul_nonneg hτ0.le hNL)
      linarith
    have hev : (fun z => h z + σ ((f z, h z) + w)) =ᶠ[𝓝 p]
        fun z => h z + τ * ((i : ℝ) + 1) := by
      filter_upwards [(isOpen_lt (hGc.sub continuous_const).norm continuous_const).mem_nhds
        (show ‖(f p, h p + 1 / 2) - y i‖ < ρ from hi)] with q hq
      rw [hGw, hσc i _ (le_of_lt hq)]
    have hpg : fderiv ℝ h p = 0 := by
      rwa [hev.fderiv_eq, fderiv_add_const] at h0
    obtain ⟨j, hj⟩ : p ∈ range e := by rw [he]; exact ⟨hp, hpg⟩
    have hji : j = i := by
      by_contra hne
      have h1 := hρ₁' (j, i)
      simp only [hne, if_false, dist_eq_norm] at h1
      have h2 : y j = (f p, h p + 1 / 2) := by simp [hy, hj]
      rw [h2] at h1
      linarith [min_le_left ρ₁ (min δ (1 / 2) / 3)]
    refine ⟨i, hji ▸ hj.symm, ?_⟩
    rw [hev.fderiv.fderiv_eq]
    congr 1
    funext q
    exact fderiv_add_const _
  refine ⟨_, hP', fun p hp h0 => ?_, fun p hp q hq hp0 hq0 hpq => ?_⟩
  · obtain ⟨i, hi, h2⟩ := hcrit p hp h0
    rw [h2]
    exact hnd p hp (hi ▸ (hemem i).2)
  · obtain ⟨i, rfl, -⟩ := hcrit p hp hp0
    obtain ⟨j, rfl, -⟩ := hcrit q hq hq0
    have hval : h (e i) + τ * ((i : ℝ) + 1) = h (e j) + τ * ((j : ℝ) + 1) := by
      rwa [hGw, hGw, hσc i _ (by simpa [hy] using hρ.le), hσc j _ (by simpa [hy] using hρ.le)]
        at hpq
    have hij : i = j := by
      by_contra hne
      have h1 : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≠ 0 :=
        sub_ne_zero.2 fun h => hne (Fin.ext (by exact_mod_cast h))
      refine hτbad ⟨(i, j), ?_⟩
      show (h (e j) - h (e i)) / (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) = τ
      rw [div_eq_iff h1]
      linarith
    rw [hij]

/-- Every planar surface below the level `1 / 2` has, with the same map to space, a height which
is a Morse function with distinct critical values. -/
theorem exists_isPlanarMorse : ∃ h', IsPlanarMorse c r f h' := by
  obtain ⟨h', hP', hnd⟩ := hP.exists_nondegenerate
  exact hP'.exists_isPlanarMorse_of_nondegenerate hnd

end IsPlanarEmbedding

end Kirby.ExoticTrace
