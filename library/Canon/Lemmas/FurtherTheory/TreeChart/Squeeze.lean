/-
The ball of `ℝ⁴` squeezed towards a disc in its boundary.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FurtherTheory.TreeChart.SphereGerm
import Canon.Lemmas.Knot.SliceLevel
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The ball squeezed towards a disc in its boundary

The closed unit ball of `ℝ⁴` is carried into any neighbourhood of a disc in the unit sphere which
is convex in the stereographic chart, by diffeomorphisms which fix a neighbourhood of the disc and
move points of a slightly larger ball only.  The inversion at the pole turns the ball into a
half-space and the disc into a compact convex set in its boundary; there the points move along the
segments towards a point of this set until they are near it.

## Main results

* `FurtherTheory.TreeChart.exists_supportedFamily_star`: a compact part of a star-shaped set is
  carried towards its centre, up to a neighbourhood of the centre.
* `FurtherTheory.TreeChart.exists_supportedFamily_squeeze`: the ball squeezed towards a disc.
-/

open Set Function Metric Knot
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.TreeChart

section Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The solutions of `γ' = -χ(γ) (γ - z)` move along the segments towards `z`. -/
theorem exists_segment_of_hasDerivAt {χ : E → ℝ} (hχ : Continuous χ) {z : E} {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (-(χ (γ t) • (γ t - z))) t) (s t : ℝ) :
    γ t = z + Real.exp (-∫ u in s..t, χ (γ u)) • (γ s - z) := by
  have hc : Continuous fun u => χ (γ u) :=
    hχ.comp (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt)
  have hM (t : ℝ) : HasDerivAt (fun t => Real.exp (∫ u in s..t, χ (γ u)) • (γ t - z)) 0 t := by
    convert ((hc.integral_hasStrictDerivAt s t).hasDerivAt.exp.fun_smul
      ((hγ t).sub_const z)) using 1
    module
  have h := is_const_of_deriv_eq_zero (fun t => (hM t).differentiableAt) (fun t => (hM t).deriv) s t
  simp only [intervalIntegral.integral_same, Real.exp_zero, one_smul] at h
  rw [h, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, add_sub_cancel]

variable [FiniteDimensional ℝ E]

/-- **Star-shaped squeeze.**  A compact part of a closed star-shaped set is carried into an open
star-shaped neighbourhood `D` of the centre, inside the star-shaped set, by a family that fixes a
given closed part of `D`. -/
theorem exists_supportedFamily_star {z : E} {A D D₁ H U : Set E} (hA : IsCompact A) (hAH : A ⊆ H)
    (hH : IsClosed H) (hHz : StarConvex ℝ z H) (hD : IsOpen D) (hDz : StarConvex ℝ z D)
    (hz : z ∈ D) (hD₁ : IsClosed D₁) (hD₁D : D₁ ⊆ D) (hU : IsOpen U) (hHU : H ⊆ U) :
    ∃ Θ : ℝ → E → E, Manifold.IsSupportedFamily U Θ ∧ (∀ t, ∀ x ∈ D₁, Θ t x = x) ∧
      ∀ x ∈ A, Θ 1 x ∈ D ∩ H := by
  obtain ⟨R, hR, hAR⟩ := hA.isBounded.subset_closedBall_lt 0 z
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD z hz
  have hF : IsCompact ((H ∩ closedBall z R) \ D) :=
    ((isCompact_closedBall z R).inter_left hH).diff hD
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hF
    (hU.sdiff hD₁) fun x hx => ⟨hHU hx.1.1, fun h => hx.2 (hD₁D h)⟩
  have hv : ContDiff ℝ ∞ fun x => -(χ x • (x - z)) :=
    (hχ.smul (contDiff_id.sub contDiff_const)).neg
  have hv0 : ∀ x ∉ C, -(χ x • (x - z)) = 0 := fun x hx => by simp [hχ0 x hx]
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd, hΘfix⟩ := SmoothFlow.exists_contDiff_flow hv
    (HasCompactSupport.of_support_subset_isCompact hC fun x hx => by_contra fun h => hx (hv0 x h))
  have hfam : Manifold.IsSupportedFamily U Θ := by
    refine ⟨hΘ, hΘ0, ⟨fun t => Θ (-t), hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd),
      fun t x => ⟨?_, ?_⟩⟩, C, hC, fun x hx => (hCU hx).1, fun t x hx => hΘfix t x (hv0 x hx)⟩
    · simp only [← hΘadd, neg_add_cancel, hΘ0]
    · simp only [← hΘadd, add_neg_cancel, hΘ0]
  refine ⟨fun t => Θ (t * (R / r)), hfam.reparam (contDiff_id.mul contDiff_const) (zero_mul _),
    fun t x hx => hΘfix _ x (hv0 x fun h => (hCU h).2 hx), fun x hx => ?_⟩
  have hseg := exists_segment_of_hasDerivAt hχ.continuous (γ := fun t => Θ t x) (z := z)
    fun t => hΘd t x
  have hle : ∀ s t, s ≤ t → Real.exp (-∫ u in s..t, χ (Θ u x)) ≤ 1 := fun s t hst =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg hst fun u _ => (hχI _).1))
  have hstar : ∀ {S : Set E}, StarConvex ℝ z S → ∀ s t, s ≤ t → Θ s x ∈ S → Θ t x ∈ S := by
    intro S hS s t hst h
    rw [hseg s t]
    exact hS.add_smul_sub_mem h (Real.exp_pos _).le (hle s t hst)
  have hH' : ∀ t, 0 ≤ t → Θ t x ∈ H := fun t ht => hstar hHz 0 t ht (by rw [hΘ0]; exact hAH hx)
  have hR' : ∀ t, 0 ≤ t → Θ t x ∈ closedBall z R := fun t ht =>
    hstar ((convex_closedBall z R).starConvex (mem_closedBall_self hR.le)) 0 t ht
      (by rw [hΘ0]; exact hAR hx)
  have hT : 0 ≤ R / r := by positivity
  simp only [one_mul]
  refine ⟨by_contra fun hn => hn (hrD ?_), hH' _ hT⟩
  have h1 : ∀ t ∈ uIcc 0 (R / r), χ (Θ t x) = 1 := fun t ht => by
    rw [uIcc_of_le hT] at ht
    exact hχ1.self_of_nhdsSet _ ⟨⟨hH' t ht.1, hR' t ht.1⟩, fun h => hn (hstar hDz t _ ht.2 h)⟩
  have h2 : ∫ u in (0 : ℝ)..(R / r), χ (Θ u x) = R / r := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) h1]
    simp
  rw [mem_ball_iff_norm, hseg 0, h2, hΘ0, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
  have h3 : ‖x - z‖ ≤ R := by simpa [dist_eq_norm] using hAR hx
  have h4 : R < r * (R / r + 1) := by
    rw [mul_add, mul_div_cancel₀ _ hr.ne']
    linarith
  nlinarith [Real.add_one_le_exp (R / r)]

end Star

/-- The inversion at the pole turns the inverse of the stereographic projection into the inclusion
of the hyperplane `y₃ = 0`. -/
theorem poleInversion_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    poleInversion (stereoInv x) = !₂[x 0, x 1, x 2, 0] := by
  have h1 : ‖(stereoInv x : R4)‖ = 1 := by simp
  have h2 := (poleInversion_of_norm_eq_one h1 (stereoInv_apply_three_ne_one x)).trans
    (stereoProj_stereoInv x)
  ext i
  fin_cases i
  · simpa using congrArg (· 0) h2
  · simpa using congrArg (· 1) h2
  · simpa using congrArg (· 2) h2
  · simpa using (poleInversion_apply_three_eq_zero_iff (stereoInv_ne_pole x)).2 h1

/-- The differential of the inversion at the pole is bijective off the pole. -/
theorem bijective_fderiv_poleInversion {y : R4} (hy : y ≠ EuclideanSpace.single 3 1) :
    Bijective (fderiv ℝ poleInversion y) := by
  have hd : ∀ z : R4, z ≠ EuclideanSpace.single 3 1 → DifferentiableAt ℝ poleInversion z :=
    fun z hz => (contDiffOn_poleInversion.contDiffAt
      (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)
  have hι : ∀ z : R4, z ≠ EuclideanSpace.single 3 1 →
      poleInversion z ≠ EuclideanSpace.single 3 1 := fun z hz h => hz (poleInversion_eq_pole.1 h)
  have hc : ∀ z : R4, z ≠ EuclideanSpace.single 3 1 → ∀ v,
      fderiv ℝ poleInversion (poleInversion z) (fderiv ℝ poleInversion z v) = v := by
    intro z hz v
    have h := fderiv_comp z (hd _ (hι z hz)) (hd z hz)
    rw [show poleInversion ∘ poleInversion = id from funext poleInversion_poleInversion,
      fderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  refine bijective_iff_has_inverse.2
    ⟨fderiv ℝ poleInversion (poleInversion y), hc y hy, fun v => ?_⟩
  have h := hc _ (hι y hy) v
  rwa [poleInversion_poleInversion] at h

/-- **The ball squeezed towards a disc in its boundary.**  The closed unit ball is carried into any
neighbourhood of a disc in the unit sphere that is convex in the stereographic chart, by a family
which fixes a neighbourhood of the disc and is supported in a slightly larger ball. -/
theorem exists_supportedFamily_squeeze {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hv : Convex ℝ K) (hne : K.Nonempty) {O : Set R4} (hO : IsOpen O)
    (hKO : ∀ x ∈ K, (stereoInv x : R4) ∈ O) :
    ∃ W : Set R4, IsOpen W ∧ (∀ x ∈ K, (stereoInv x : R4) ∈ W) ∧ ∀ ε > 0,
      ∃ Θ : ℝ → R4 → R4, Manifold.IsSupportedFamily (ball 0 (1 + ε)) Θ ∧
        (∀ t, ∀ x ∈ W, Θ t x = x) ∧ ∀ x ∈ closedBall (0 : R4) 1, Θ 1 x ∈ O ∧ ‖Θ 1 x‖ ≤ 1 := by
  have hι := contDiffOn_poleInversion.continuousOn
  have h3 : Continuous fun x : R4 => x 3 := by fun_prop
  have hN : IsOpen ({EuclideanSpace.single 3 1}ᶜ : Set R4) := isOpen_compl_singleton
  -- the disc in the boundary of the half-space
  set L : Set R4 := (fun x : EuclideanSpace ℝ (Fin 3) => !₂[x 0, x 1, x 2, 0]) '' K with hLdef
  have hL : IsCompact L := hK.image (by fun_prop)
  have hLv : Convex ℝ L := hv.is_linear_image
    ⟨fun x y => by ext i; fin_cases i <;> simp, fun a x => by ext i; fin_cases i <;> simp⟩
  have hLO : L ⊆ {EuclideanSpace.single 3 1}ᶜ ∩ poleInversion ⁻¹' O := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [← poleInversion_stereoInv]
    refine ⟨fun h => stereoInv_ne_pole x (poleInversion_eq_pole.1 h), ?_⟩
    rw [mem_preimage, poleInversion_poleInversion]
    exact hKO x hx
  obtain ⟨ρ, hρ, hρO⟩ := hL.exists_thickening_subset_open (hι.isOpen_inter_preimage hN hO) hLO
  -- the disc stays under a level below the pole
  obtain ⟨c, hc1, hcK⟩ : ∃ c < (1 : ℝ), ∀ x ∈ K, (stereoInv x : R4) 3 < c := by
    obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne (f := fun x => (stereoInv x : R4) 3)
      (h3.comp (continuous_subtype_val.comp continuous_stereoInv)).continuousOn
    have hlt : (stereoInv x₀ : R4) 3 < 1 := by
      refine lt_of_le_of_ne ?_ (stereoInv_apply_three_ne_one x₀)
      have h := PiLp.norm_apply_le (stereoInv x₀ : R4) 3
      rw [show ‖(stereoInv x₀ : R4)‖ = 1 by simp] at h
      exact (le_abs_self _).trans h
    obtain ⟨c, h1, h2⟩ := exists_between hlt
    exact ⟨c, h2, fun x hx => (hmax hx).trans_lt h1⟩
  refine ⟨({EuclideanSpace.single 3 1}ᶜ ∩ poleInversion ⁻¹' thickening (ρ / 2) L) ∩ {x | x 3 < c},
    (hι.isOpen_inter_preimage hN isOpen_thickening).inter (isOpen_lt h3 continuous_const),
    fun x hx => ⟨⟨stereoInv_ne_pole x, ?_⟩, hcK x hx⟩, fun ε hε => ?_⟩
  · rw [mem_preimage, poleInversion_stereoInv]
    exact self_subset_thickening (half_pos hρ) L (mem_image_of_mem _ hx)
  -- the ball is moved off the pole
  have hlin : IsLinearMap ℝ fun x : R4 => x 3 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hball : closedBall (0 : R4) 1 ⊆ ball 0 (1 + ε) := closedBall_subset_ball (by linarith)
  obtain ⟨P, hP, hPfix, hPmap⟩ := exists_supportedFamily_star (isCompact_closedBall (0 : R4) 1)
    subset_rfl isClosed_closedBall
    ((convex_closedBall (0 : R4) 1).starConvex (mem_closedBall_self zero_le_one))
    (isOpen_lt h3 continuous_const) ((convex_halfSpace_lt hlin 1).starConvex (by simp))
    (by simp) (show IsClosed {x : R4 | x 3 ≤ c} from isClosed_le h3 continuous_const)
    (fun x hx => lt_of_le_of_lt hx hc1) isOpen_ball hball
  have hPN : ∀ x ∈ closedBall (0 : R4) 1, P 1 x ≠ EuclideanSpace.single 3 1 := fun x hx h => by
    have := (hPmap x hx).1
    simp [h] at this
  -- the half-space is squeezed towards the disc
  set G : Set R4 := {EuclideanSpace.single 3 1}ᶜ ∩ poleInversion ⁻¹' ball 0 (1 + ε) with hGdef
  have hG : IsOpen G := hι.isOpen_inter_preimage hN isOpen_ball
  have hhalf : ∀ y : R4, y 3 ≤ 0 → y ≠ EuclideanSpace.single 3 1 ∧
      poleInversion y ∈ closedBall (0 : R4) 1 := by
    intro y hy
    have hyN : y ≠ EuclideanSpace.single 3 1 := by
      rintro rfl
      simp at hy
      linarith
    refine ⟨hyN, (poleInversion_apply_three_nonpos_iff fun h =>
      hyN (poleInversion_eq_pole.1 h)).1 ?_⟩
    rwa [poleInversion_poleInversion]
  obtain ⟨k, hk⟩ := hne
  have hkL : (!₂[k 0, k 1, k 2, 0] : R4) ∈ L := mem_image_of_mem _ hk
  obtain ⟨Φ, hΦ, hΦfix, hΦmap⟩ := exists_supportedFamily_star (z := !₂[k 0, k 1, k 2, 0])
    (A := poleInversion '' (P 1 '' closedBall 0 1)) (D := thickening ρ L)
    (D₁ := cthickening (ρ / 2) L) (H := {y | y 3 ≤ 0}) (U := G)
    (((isCompact_closedBall (0 : R4) 1).image (hP.contDiff 1).continuous).image_of_continuousOn
      (hι.mono (by rintro _ ⟨x, hx, rfl⟩; exact hPN x hx)))
    (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (poleInversion_apply_three_nonpos_iff (hPN x hx)).2 (hPmap x hx).2)
    (isClosed_le h3 continuous_const) ((convex_halfSpace_le hlin 0).starConvex (by simp))
    isOpen_thickening ((hLv.thickening ρ).starConvex (self_subset_thickening hρ L hkL))
    (self_subset_thickening hρ L hkL) isClosed_cthickening
    (cthickening_subset_thickening' hρ (half_lt_self hρ) L) hG
    fun y hy => ⟨(hhalf y hy).1, hball (hhalf y hy).2⟩
  obtain ⟨Q, hQ, hQΦ⟩ := hΦ.exists_conj hG (contDiffOn_poleInversion.mono inter_subset_left)
    (LeftInverse.injective poleInversion_poleInversion).injOn
    fun y hy => bijective_fderiv_poleInversion hy.1
  refine ⟨fun t x => Q t (P t x), (hQ.mono ?_).comp hP, fun t x hx => ?_, fun x hx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  · simp only [hPfix t x (show x 3 ≤ c from le_of_lt hx.2)]
    by_cases h : x ∈ poleInversion '' G
    · obtain ⟨y, hy, rfl⟩ := h
      have hyL := hx.1.2
      rw [mem_preimage, poleInversion_poleInversion] at hyL
      rw [hQΦ t y hy, hΦfix t y (thickening_subset_cthickening _ _ hyL)]
    · exact hQ.eq_of_notMem t h
  · have h1 := hΦmap _ (mem_image_of_mem poleInversion (mem_image_of_mem (P 1) hx))
    have h2 := hQΦ 1 (poleInversion (P 1 x)) ⟨fun h => hPN x hx (poleInversion_eq_pole.1 h), by
      rw [mem_preimage, poleInversion_poleInversion]
      exact hball (hPmap x hx).2⟩
    rw [poleInversion_poleInversion] at h2
    simp only [h2]
    exact ⟨(hρO h1.1).2, mem_closedBall_zero_iff.1 (hhalf _ h1.2).2⟩

end FurtherTheory.TreeChart
