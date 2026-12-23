/-
The double of the complement of a fibre as two copies of a three-manifold, glued crosswise.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.BundleSum
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Sheets
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# Doubles as crosswise gluings

The complement of a fibre of a map `E` of a three-manifold to the circle has a double.  It is made
of two copies of the manifold, cut along the fibre and glued crosswise: each copy becomes a sheet of
the double, and the two sides of the cuts become its two seams.

Next to the seams the double is a circle of radius `r` times the surface, with the angle of `E` from
`-1` and the height of the double as coordinates.

## Main results

* `InstantonKnot.exists_isCrossGluing_double`: the crosswise gluing.
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

/-! ### Functions of one variable -/

/-- Two functions for the collars of the seams: `ψ` runs through the arc `π - δ < r cos ψ` of the
circle of radius `r`, and `l` through the levels below `δ`, which far from the middle are those of
the points of the arc. -/
structure IsSeamProfile (r δ : ℝ) (ψ l : ℝ → ℝ) : Prop where
  contDiff_angle : ContDiff ℝ ∞ ψ
  deriv_angle_pos : ∀ t, 0 < deriv ψ t
  angle_zero : ψ 0 = 0
  abs_angle_lt : ∀ t, |ψ t| < Real.pi / 2
  lt_cos : ∀ t, Real.pi - δ < r * Real.cos (ψ t)
  exists_angle : ∀ θ, |θ| ≤ Real.pi / 2 → Real.pi - δ < r * Real.cos θ → ∃ t, ψ t = θ
  contDiff_level : ContDiff ℝ ∞ l
  deriv_level_pos : ∀ t, 0 < deriv l t
  level_zero : l 0 = 0
  abs_level_lt : ∀ t, |l t| < δ
  exists_level : ∀ x, |x| < δ → ∃ t, l t = x
  level_of_le : ∀ t, 1 ≤ t → l t = Real.pi - r * Real.cos (ψ t)
  level_of_ge : ∀ t ≤ -1, l t = r * Real.cos (ψ t) - Real.pi

/-- A smooth increasing function from `-1` to `1` with the sign of its argument. -/
theorem exists_signStep : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ deriv χ t) ∧
    (∀ t, |t| < 1 → 0 < deriv χ t) ∧ (∀ t, |χ t| ≤ 1) ∧ (∀ t, 0 ≤ t → 0 ≤ χ t) ∧
    (∀ t ≤ 0, χ t ≤ 0) ∧ (∀ t, 1 ≤ t → χ t = 1) ∧ ∀ t ≤ -1, χ t = -1 := by
  have hS : ∀ t, HasDerivAt (fun t : ℝ => 2 * Real.smoothTransition ((t + 1) / 2) - 1)
      (deriv Real.smoothTransition ((t + 1) / 2)) t := fun t => by
    have h := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      ((t + 1) / 2)).hasDerivAt.comp t (((hasDerivAt_id t).add_const 1).div_const 2)).const_mul 2
    exact (h.sub_const 1).congr_deriv (by ring)
  have h1 := Real.smoothTransition_half
  refine ⟨fun t => 2 * Real.smoothTransition ((t + 1) / 2) - 1, (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))).sub
    contDiff_const, fun t => (hS t).deriv ▸ Real.smoothTransition.monotone.deriv_nonneg,
    fun t ht => ?_, fun t => abs_le.2 ⟨?_, ?_⟩, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h2 := abs_lt.1 ht
    exact (hS t).deriv ▸ Real.deriv_smoothTransition_pos (by linarith) (by linarith)
  · linarith [Real.smoothTransition.nonneg ((t + 1) / 2)]
  · linarith [Real.smoothTransition.le_one ((t + 1) / 2)]
  · linarith [Real.smoothTransition.monotone (show 1 / 2 ≤ (t + 1) / 2 by linarith)]
  · linarith [Real.smoothTransition.monotone (show (t + 1) / 2 ≤ 1 / 2 by linarith)]
  · linarith [Real.smoothTransition.one_of_one_le (show 1 ≤ (t + 1) / 2 by linarith)]
  · linarith [Real.smoothTransition.zero_of_nonpos (show (t + 1) / 2 ≤ 0 by linarith)]

/-- The two functions exist. -/
theorem exists_isSeamProfile {r δ : ℝ} (hr : r ∈ Ioo 0 Real.pi) (h1 : Real.pi - r < δ)
    (hδ : δ < Real.pi) : ∃ ψ l, IsSeamProfile r δ ψ l := by
  have hr0 := hr.1
  have hπ := Real.pi_pos
  have hq : (Real.pi - δ) / r < 1 := (div_lt_one hr0).2 (by linarith)
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a, 0 < a ∧ a < Real.pi / 2 ∧ r * Real.cos a = Real.pi - δ :=
    ⟨Real.arccos ((Real.pi - δ) / r), Real.arccos_pos.2 hq,
      Real.arccos_lt_pi_div_two.2 (div_pos (sub_pos.2 hδ) hr0), by
        rw [Real.cos_arccos (by linarith [div_pos (sub_pos.2 hδ) hr0]) hq.le,
          mul_div_cancel₀ _ hr0.ne']⟩
  -- the angle
  set k : ℝ := a / (Real.pi / 2) with hk
  have hk0 : 0 < k := by positivity
  have hka : k * (Real.pi / 2) = a := div_mul_cancel₀ _ (by positivity)
  set ψ : ℝ → ℝ := fun t => k * Real.arctan t with hψ
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.mul Real.contDiff_arctan
  have hψd : ∀ t, 0 < deriv ψ t := fun t => by
    rw [hψ, deriv_const_mul_field, Real.deriv_arctan]
    positivity
  have hψm : StrictMono ψ := strictMono_of_deriv_pos hψd
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hψa : ∀ t, |ψ t| < a := fun t => by
    rw [hψ, abs_mul, abs_of_pos hk0, ← hka]
    exact mul_lt_mul_of_pos_left
      (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩) hk0
  have hcos : ∀ t, Real.pi - δ < r * Real.cos (ψ t) := fun t => by
    rw [← ha, ← Real.cos_abs (ψ t)]
    exact mul_lt_mul_of_pos_left (Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (hψa t)) hr0
  have hψe : ∀ θ, |θ| ≤ Real.pi / 2 → Real.pi - δ < r * Real.cos θ → ∃ t, ψ t = θ :=
    fun θ h2 h3 => by
      have h4 : |θ| < a := lt_of_not_ge fun h5 => by
        have := Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) h5
        rw [Real.cos_abs] at this
        nlinarith
      have h5 := abs_lt.1 (show |θ / k| < Real.pi / 2 by
        rwa [abs_div, abs_of_pos hk0, div_lt_iff₀ hk0, mul_comm, hka])
      exact ⟨Real.tan (θ / k), by
        rw [hψ]
        simp only [Real.arctan_tan h5.1 h5.2, mul_div_cancel₀ _ hk0.ne']⟩
  -- the levels
  obtain ⟨χ, hχs, hχd, hχd', hχa, hχ0, hχ0', hχ1, hχ2⟩ := exists_signStep
  set f : ℝ → ℝ := fun t => Real.pi - r * Real.cos (ψ t) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp hψs))
  have hf0 : ∀ t, 0 < f t ∧ f t < δ := fun t =>
    ⟨by nlinarith [Real.cos_le_one (ψ t), hr.2], by linarith [hcos t]⟩
  have hfd : ∀ t, HasDerivAt f (r * deriv ψ t * Real.sin (ψ t)) t := fun t =>
    ((((Real.hasDerivAt_cos (ψ t)).comp t (hψs.differentiable (by simp) t).hasDerivAt).const_mul
      r).const_sub Real.pi).congr_deriv (by ring)
  have hsin : ∀ t, (0 < t → 0 < Real.sin (ψ t)) ∧ (t < 0 → Real.sin (ψ t) < 0) := fun t =>
    have h2 := abs_lt.1 ((hψa t).trans ha1)
    ⟨fun ht => Real.sin_pos_of_pos_of_lt_pi (hψ0 ▸ hψm ht) (by linarith),
      fun ht => Real.sin_neg_of_neg_of_neg_pi_lt (hψ0 ▸ hψm ht) (by linarith)⟩
  have hld : ∀ t, 0 < deriv (fun t => f t * χ t) t := fun t => by
    refine lt_of_lt_of_eq ?_ ((hfd t).mul (hχs.differentiable (by simp) t).hasDerivAt).deriv.symm
    have h2 : 0 < r * deriv ψ t := mul_pos hr0 (hψd t)
    rw [mul_assoc]
    rcases lt_or_ge |t| 1 with h3 | h3
    · refine add_pos_of_nonneg_of_pos (mul_nonneg h2.le ?_) (mul_pos (hf0 t).1 (hχd' t h3))
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact mul_nonneg_of_nonpos_of_nonpos ((hsin t).2 ht).le (hχ0' t ht.le)
      · simp [hψ0]
      · exact mul_nonneg ((hsin t).1 ht).le (hχ0 t ht.le)
    · refine add_pos_of_pos_of_nonneg (mul_pos h2 ?_) (mul_nonneg (hf0 t).1.le (hχd t))
      rcases le_abs'.1 h3 with ht | ht
      · rw [hχ2 t ht, mul_neg_one]
        exact neg_pos.2 ((hsin t).2 (by linarith))
      · rw [hχ1 t ht, mul_one]
        exact (hsin t).1 (by linarith)
  refine ⟨ψ, fun t => f t * χ t, hψs, hψd, hψ0, fun t => (hψa t).trans ha1, hcos, hψe, hfs.mul hχs,
    hld, by simp [(hχ0' 0 le_rfl).antisymm (hχ0 0 le_rfl)], fun t => ?_, fun x hx => ?_,
    fun t ht => by simp only [hχ1 t ht, mul_one, hf],
    fun t ht => by simp only [hχ2 t ht, hf, mul_neg_one, neg_sub]⟩
  · rw [abs_mul, abs_of_pos (hf0 t).1]
    exact (mul_le_of_le_one_right (hf0 t).1.le (hχa t)).trans_lt (hf0 t).2
  · have h2 : Tendsto f atTop (𝓝 δ) := by
      have h3 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul k
      have h4 := ((Real.continuous_cos.tendsto _).comp h3).const_mul r |>.const_sub Real.pi
      rwa [hka, ha, sub_sub_cancel] at h4
    obtain ⟨t, h3, h4⟩ := ((h2.eventually_const_lt hx).and (eventually_ge_atTop 1)).exists
    refine mem_range_of_exists_le_of_exists_ge (hfs.mul hχs).continuous ⟨-t, ?_⟩ ⟨t, ?_⟩
    · have h5 : f (-t) = f t := by simp [hf, hψ, Real.arctan_neg]
      simp only [h5, hχ2 (-t) (by linarith)]
      linarith [neg_le_of_abs_le h3.le]
    · simp only [hχ1 t h4]
      linarith [le_of_abs_le h3.le]

/-! ### Local diffeomorphisms -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A smooth map of a thickened surface to a three-manifold is a local diffeomorphism where it
becomes one after a smooth map. -/
theorem isLocalDiffeomorphAt_of_comp [IsManifold (𝓡 2) ∞ S] {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] {v : S × ℝ → Z}
    {q : Z → S × ℝ} {p : S × ℝ} (hv : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v)
    (hq : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ q (v p))
    (h : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (q ∘ v) p) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v p := by
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) v p
  have h1 : Injective L := fun a b hab => by
    have h2 := mfderiv_comp p (hq.mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ p)
    exact (h.mfderivToContinuousLinearEquiv (by simp)).injective ((DFunLike.congr_fun h2 a).trans
      ((congrArg (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) q (v p)) hab).trans
        (DFunLike.congr_fun h2 b).symm))
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => hv y)
    ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp)).1 h1⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A map of a three-manifold that is a local diffeomorphism and keeps the orientation far from the
middle of a collar, and is given on both sides of the middle by local diffeomorphisms, is one that
keeps the orientation off the middle. -/
theorem isLocalDiffeomorphAt_of_notMem_middle [IsManifold (𝓡 3) 1 N] {Z : Type}
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) 1 Z]
    {o₁ : Manifold.Orientation (𝓡 3) N} {o : Manifold.Orientation (𝓡 3) Z} {u : S × ℝ → N}
    {v v' : S × ℝ → Z} {g : N → Z} (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u)
    (hui : Injective u) (hv : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v)
    (hv' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v')
    (h : ∀ s, ∀ t ≤ 0, g (u (s, t)) = v (s, t)) (h' : ∀ s, ∀ t > 0, g (u (s, t)) = v' (s, t))
    (hg : ∀ y ∉ u '' (univ ×ˢ Icc (-1) 1),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y ∧ o₁.PreservesAt o g y)
    {y : N} (hy : y ∉ range fun s => u (s, 0)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y ∧ o₁.PreservesAt o g y := by
  have h1 : ∀ s t, t ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (u (s, t)) := fun s t ht => by
    rcases lt_or_gt_of_ne ht with ht | ht
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hu _) (hv _) ?_
      filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds
        (show (s, t).2 ∈ Iio (0 : ℝ) from ht)] with w hw
      exact h w.1 w.2 (le_of_lt hw)
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hu _) (hv' _) ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds
        (show (s, t).2 ∈ Ioi (0 : ℝ) from ht)] with w hw
      exact h' w.1 w.2 hw
  by_cases hyK : y ∈ u '' (univ ×ˢ Icc (-1) 1)
  · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hyK
    have ht0 : t ≠ 0 := fun e => hy ⟨s, by rw [e]⟩
    have h2 : 0 < |t| := abs_pos.2 ht0
    have h3 : 1 ≤ 2 / |t| := (one_le_div h2).2 (by linarith [abs_le.2 ht])
    have h4 : u (s, 2 / |t| * t) ∉ u '' (univ ×ˢ Icc (-1) 1) := fun ⟨w, hw, e⟩ => by
      have h5 := abs_le.2 hw.2
      rw [hui e, abs_mul, abs_div, abs_abs, div_mul_cancel₀ _ h2.ne'] at h5
      norm_num at h5
    refine ⟨h1 s t ht0, (hg _ h4).2.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_Ici.image (fun a : ℝ => u (s, a * t)) ?_) ?_ (mem_image_of_mem _ h3)
      ⟨1, self_mem_Ici, by simp⟩⟩
    · exact (hu.contMDiff.continuous.comp (by fun_prop)).continuousOn
    · rintro _ ⟨a, ha, rfl⟩
      exact h1 s _ (mul_ne_zero (zero_lt_one.trans_le ha).ne' ht0)
  · exact hg y hyK

/-- A map into one sheet of a double that is a section of the projection is a local diffeomorphism
and keeps the orientation if the projection does so on the sheet. -/
theorem isLocalDiffeomorphAt_of_section [IsManifold (𝓡 3) ∞ N] {f : N → ℝ}
    (H : Manifold.RegularZero 3 f) {o₁ : Manifold.Orientation (𝓡 3) N}
    {o : Manifold.Orientation (𝓡 3) H.Double} {σ : ℝ} {K : Set N} (hK : IsClosed K)
    {g : N → H.Double} (hg : ∀ y ∉ K, H.proj (g y) = y ∧ 0 < σ * H.height (g y))
    (ho : ∀ z, 0 < σ * H.height z → o.PreservesAt o₁ H.proj z) {y : N} (hy : y ∉ K) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y ∧ o₁.PreservesAt o g y := by
  obtain ⟨h1, h2⟩ := hg y hy
  have h3 := H.isLocalDiffeomorphAt_proj (right_ne_zero_of_mul h2.ne')
  have h4 : ∀ᶠ z in 𝓝 (g y), g (H.proj z) = z := by
    filter_upwards [(H.contMDiff_height.continuous.const_mul σ).continuousAt.eventually_const_lt h2,
      (hK.isOpen_compl.preimage H.contMDiff_proj.continuous).mem_nhds
        (show H.proj (g y) ∈ Kᶜ by rwa [h1])] with z hz hzK
    obtain ⟨k1, k2⟩ := hg _ hzK
    refine H.ext_double k1 ((sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_right fun e => ?_)
    · rw [H.height_sq, H.height_sq, k1]
    · rw [e] at k2
      linarith
  have h5 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h3
    ((Diffeomorph.refl (𝓡 3) H.Double ∞).isLocalDiffeomorph (g y)) h4
  have h6 := Manifold.Orientation.PreservesAt.of_comp_right (ho _ h2)
    ((o.preservesAt_id _).congr_of_eventuallyEq (h4.mono fun _ => Eq.symm))
    (h5.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))
  rw [h1] at h5 h6
  exact ⟨h5, h6⟩

/-! ### The seams -/

variable {E : N → ℂ} {J : S × ℝ → N} {ρ r δ ε : ℝ} {ψ l : ℝ → ℝ}

/-- The angles of a unit number from `1` and from `-1`. -/
theorem abs_arg_eq {z : ℂ} (hz : ‖z‖ = 1) : |arg z| = Real.pi - |arg (-z)| := by
  refine Real.injOn_cos ⟨abs_nonneg _, abs_arg_le_pi _⟩
    ⟨sub_nonneg.2 (abs_arg_le_pi _), sub_le_self _ (abs_nonneg _)⟩ ?_
  have h1 := cos_arg_neg ((norm_neg z).trans hz)
  rw [neg_neg, neg_re, neg_neg] at h1
  rw [Real.cos_pi_sub, Real.cos_abs, Real.cos_abs, cos_arg_neg hz, h1, neg_neg]

namespace IsSeamProfile

variable (P : IsSeamProfile r δ ψ l)
include P

/-- The levels over the collar of a seam. -/
theorem abs_lt (H : IsFold 3 E r) (hε : ε = 1 ∨ ε = -1) (t : ℝ) :
    |ε * (r * Real.cos (ψ t) - Real.pi)| < δ := by
  have h1 := P.lt_cos t
  have h2 : r * Real.cos (ψ t) < Real.pi := by
    nlinarith [Real.cos_le_one (ψ t), H.mem_Ioo.1, H.mem_Ioo.2]
  rcases hε with rfl | rfl <;> exact _root_.abs_lt.2 ⟨by linarith, by linarith⟩

/-- The levels of a collar, run through by `l`. -/
theorem isLocalDiffeomorph_and_injective (hJ : IsCollar E J ρ) (hδ : δ < ρ) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : S × ℝ => J (p.1, l p.2)) ∧
      Injective fun p : S × ℝ => J (p.1, l p.2) := by
  have h : ∀ t, l t ∈ Ioo (-ρ) ρ := fun t => _root_.abs_lt.1 ((P.abs_level_lt t).trans hδ)
  refine ⟨fun p => (isLocalDiffeomorph_stretch (.refl (𝓡 2) S ∞) P.contDiff_level P.deriv_level_pos
    p).comp _ _ (hJ.isLocalDiffeomorphAt _ _ (h p.2)), fun p p' e => ?_⟩
  have h1 := Prod.ext_iff.1 (hJ.injOn (mk_mem_prod (mem_univ _) (h p.2))
    (mk_mem_prod (mem_univ _) (h p'.2)) e)
  exact Prod.ext h1.1 ((strictMono_of_deriv_pos P.deriv_level_pos).injective h1.2)

end IsSeamProfile

variable [IsManifold (𝓡 3) ∞ N]

/-- The map `v` is a collar of the seam of the double on the side `ε` of the fibre. -/
structure IsSeam (H : IsFold 3 E r) (J : S × ℝ → N) (ψ : ℝ → ℝ) (ε : ℝ) (v : S × ℝ → H.Double) :
    Prop where
  eq_or_eq : ε = 1 ∨ ε = -1
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v
  proj_apply : ∀ s t, H.proj (v (s, t)) = J (s, ε * (r * Real.cos (ψ t) - Real.pi))
  height_apply : ∀ s t, H.height (v (s, t)) = -(ε * (r * Real.sin (ψ t)))

/-- The seams have collars. -/
theorem exists_isSeam [IsManifold (𝓡 2) ∞ S] [Nonempty S] (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (H : IsFold 3 E r) (hδ : δ < ρ) (P : IsSeamProfile r δ ψ l) (hε : ε = 1 ∨ ε = -1) :
    ∃ v, IsSeam H J ψ ε v := by
  have hI : ∀ t, ε * (r * Real.cos (ψ t) - Real.pi) ∈ Ioo (-ρ) ρ := fun t =>
    abs_lt.1 ((P.abs_lt H hε t).trans hδ)
  let v : S × ℝ → H.Double := fun p => H.pointOf (J (p.1, ε * (r * Real.cos (ψ p.2) - Real.pi)))
    (-(ε * (r * Real.sin (ψ p.2)))) (by
      have h1 := abs_arg_eq (H.norm_eq_one (J (p.1, ε * (r * Real.cos (ψ p.2) - Real.pi))))
      have h2 : r * Real.cos (ψ p.2) ≤ Real.pi := by
        nlinarith [Real.cos_le_one (ψ p.2), H.mem_Ioo.1, H.mem_Ioo.2]
      have h3 : |ε * (r * Real.cos (ψ p.2) - Real.pi)| = Real.pi - r * Real.cos (ψ p.2) := by
        rcases hε with rfl | rfl <;> simp [abs_of_nonpos (sub_nonpos.2 h2), h2]
      rw [hJ.arg_apply hρ.le p.1 (hI p.2), h3] at h1
      rw [← sq_abs (arg _), sub_right_inj.1 h1.symm]
      rcases hε with rfl | rfl <;> linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (ψ p.2))
  have hcs : ContDiff ℝ ∞ fun t => ε * (r * Real.cos (ψ t) - Real.pi) :=
    contDiff_const.mul ((contDiff_const.mul (Real.contDiff_cos.comp P.contDiff_angle)).sub
      contDiff_const)
  have hss : ContDiff ℝ ∞ fun t => r * Real.sin (ψ t) :=
    contDiff_const.mul (Real.contDiff_sin.comp P.contDiff_angle)
  have hv : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v := contMDiffOn_univ.1
    (H.regularZero.contMDiffOn_iff_comp.2 ⟨(hJ.contMDiff.comp (contMDiff_fst.prodMk
      (hcs.contMDiff.comp contMDiff_snd))).contMDiffOn,
      ((contDiff_const.mul hss).neg.contMDiff.comp contMDiff_snd).contMDiffOn⟩)
  have hsd : ∀ t, 0 < deriv (fun t => r * Real.sin (ψ t)) t := fun t => by
    have h := ((Real.hasDerivAt_sin (ψ t)).comp t
      (P.contDiff_angle.differentiable (by simp) t).hasDerivAt).const_mul r
    exact lt_of_lt_of_eq (mul_pos H.mem_Ioo.1 (mul_pos (Real.cos_pos_of_mem_Ioo
      (abs_lt.1 (P.abs_angle_lt t))) (P.deriv_angle_pos t))) h.deriv.symm
  obtain ⟨π, hπJ, hπ⟩ := hJ.exists_projection hρ.le
  refine ⟨v, hε, fun p => isLocalDiffeomorphAt_of_comp hv
    (q := fun z => (π (H.proj z), -(ε * H.height z))) ?_ ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ((hπ _ ((congrArg abs (hJ.arg_apply hρ.le p.1 (hI p.2))).trans_lt
      (abs_lt.2 (hI p.2)))).2.comp (v p) (H.regularZero.contMDiff_proj _)).prodMk
      ((contDiff_const.mul contDiff_id).neg.contMDiff.contMDiffAt.comp (v p)
        (H.regularZero.contMDiff_height _))
  · convert isLocalDiffeomorph_stretch (.refl (𝓡 2) S ∞) hss hsd p using 1
    refine funext fun p => Prod.ext (hπJ p.1 _ (hI p.2)) ?_
    show -(ε * -(ε * (r * Real.sin (ψ p.2)))) = r * Real.sin (ψ p.2)
    rcases hε with rfl | rfl <;> ring

namespace IsSeam

variable {H : IsFold 3 E r} {v : S × ℝ → H.Double} (hv : IsSeam H J ψ ε v) (hJ : IsCollar E J ρ)
  (hδ : δ < ρ) (P : IsSeamProfile r δ ψ l)
include hv hJ hδ P

/-- The points of the double next to a seam are in its collar. -/
theorem exists_eq {z : H.Double} (h1 : |arg (E (H.proj z))| < δ)
    (h2 : ε * arg (E (H.proj z)) < 0) : ∃ p, v p = z := by
  have hr := H.mem_Ioo.1
  have h3 := abs_arg_eq (H.norm_eq_one (H.proj z))
  have h4 := H.height_sq z
  have hε2 : ε ^ 2 = 1 := by rcases hv.eq_or_eq with rfl | rfl <;> norm_num
  have h5 : |-(ε * H.height z) / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    refine abs_le_of_sq_le_sq ?_ hr.le
    nlinarith [sq_nonneg (arg (-E (H.proj z)))]
  have h6 : r * Real.sin (Real.arcsin (-(ε * H.height z) / r)) = -(ε * H.height z) := by
    rw [Real.sin_arcsin (abs_le.1 h5).1 (abs_le.1 h5).2, mul_div_cancel₀ _ hr.ne']
  have h7 : r * Real.cos (Real.arcsin (-(ε * H.height z) / r)) = |arg (-E (H.proj z))| := by
    refine (sq_eq_sq₀ (mul_nonneg hr.le (Real.cos_arcsin_nonneg _)) (abs_nonneg _)).1 ?_
    rw [mul_pow, Real.cos_sq', mul_sub, ← mul_pow, h6, sq_abs]
    linear_combination -h4 - H.height z ^ 2 * hε2
  obtain ⟨t, ht⟩ := P.exists_angle _ (abs_le.2 (Real.arcsin_mem_Icc _)) (by rw [h7]; linarith)
  obtain ⟨s, hs⟩ := hJ.exists_eq _ (h1.trans hδ)
  refine ⟨(s, t), H.regularZero.ext_double ((hv.proj_apply s t).trans ?_)
    ((hv.height_apply s t).trans ?_)⟩
  · rw [ht, h7, show ε * (|arg (-E (H.proj z))| - Real.pi) = arg (E (H.proj z)) from ?_, hs]
    rcases hv.eq_or_eq with rfl | rfl
    · rw [abs_of_neg (by linarith)] at h3
      linarith
    · rw [abs_of_pos (by linarith)] at h3
      linarith
  · rw [ht, h6]
    linear_combination H.height z * hε2

/-- The collar of a seam is injective. -/
theorem injective : Injective v := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have hε0 : ε ≠ 0 := by rcases hv.eq_or_eq with rfl | rfl <;> norm_num
  have h1 := congrArg H.height h
  rw [hv.height_apply, hv.height_apply, neg_inj, mul_right_inj' hε0,
    mul_right_inj' H.mem_Ioo.1.ne'] at h1
  obtain rfl := (strictMono_of_deriv_pos P.deriv_angle_pos).injective
    (Real.injOn_sin (abs_le.1 (P.abs_angle_lt t).le) (abs_le.1 (P.abs_angle_lt t').le) h1)
  have h2 := congrArg H.proj h
  rw [hv.proj_apply, hv.proj_apply] at h2
  have h3 : ε * (r * Real.cos (ψ t) - Real.pi) ∈ Ioo (-ρ) ρ :=
    abs_lt.1 ((P.abs_lt H hv.eq_or_eq t).trans hδ)
  exact congrArg (fun q : S × ℝ => (q.1, t))
    (hJ.injOn (mk_mem_prod (mem_univ s) h3) (mk_mem_prod (mem_univ s') h3) h2)

/-- The angle at a point of the collar of a seam. -/
theorem arg_apply (hρ : ρ < Real.pi) (p : S × ℝ) :
    arg (E (H.proj (v p))) = ε * (r * Real.cos (ψ p.2) - Real.pi) :=
  (congrArg (fun x => arg (E x)) (hv.proj_apply p.1 p.2)).trans (hJ.arg_apply hρ.le p.1
    (abs_lt.1 ((P.abs_lt H hv.eq_or_eq p.2).trans hδ)))

end IsSeam

/-! ### The gluing -/

section Gluing

variable {H : IsFold 3 E r}

/-- The points of two copies of the manifold, cut along the fibre, are those of the double. -/
theorem exists_equiv_double {v₁ v₂ : S × ℝ → H.Double} (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (hδ : δ < ρ) (P : IsSeamProfile r δ ψ l) (h₁ : IsSeam H J ψ 1 v₁)
    (h₂ : IsSeam H J ψ (-1) v₂) :
    ∃ Ψ : N ⊕ N ≃ H.Double, Injective (Sum.elim v₁ v₂) ∧
      (∀ s, ∀ t ≤ 0, Ψ (.inl (J (s, l t))) = v₁ (s, t) ∧ Ψ (.inr (J (s, -l t))) = v₂ (s, t)) ∧
      (∀ s, ∀ t > 0, Ψ (.inl (J (s, l t))) = v₂ (s, t) ∧ Ψ (.inr (J (s, -l t))) = v₁ (s, t)) ∧
      ∀ y, δ ≤ |arg (E y)| → (H.proj (Ψ (.inl y)) = y ∧ 0 < H.height (Ψ (.inl y))) ∧
        H.proj (Ψ (.inr y)) = y ∧ H.height (Ψ (.inr y)) < 0 := by
  classical
  have hu₁ := (P.isLocalDiffeomorph_and_injective hJ hδ).2
  have hu₂ := (P.isLocalDiffeomorph_and_injective (hJ.reverse hρ.le) hδ).2
  have hl := P.abs_level_lt
  have hv : Injective (Sum.elim v₁ v₂) :=
    (h₁.injective hJ hδ P).sumElim (h₂.injective hJ hδ P) fun p q h => by
      have h3 := congrArg (fun z => arg (E (H.proj z))) h
      have h4 : ∀ t, r * Real.cos (ψ t) < Real.pi := fun t => by
        nlinarith [Real.cos_le_one (ψ t), H.mem_Ioo.1, H.mem_Ioo.2]
      simp only [h₁.arg_apply hJ hδ P hρ, h₂.arg_apply hJ hδ P hρ] at h3
      linarith [h4 p.2, h4 q.2]
  -- the collars of the fibres, before and after the cut
  let u : (S × ℝ) ⊕ (S × ℝ) → N ⊕ N :=
    Sum.map (fun p => J (p.1, l p.2)) fun p => J (p.1, -l p.2)
  let w : (S × ℝ) ⊕ (S × ℝ) → (S × ℝ) ⊕ (S × ℝ) := fun p =>
    if (Sum.elim id id p).2 ≤ 0 then p else p.swap
  have hw : Involutive w := fun p => by
    rcases p with p | p <;> by_cases hp : p.2 ≤ 0 <;> simp [w, hp]
  have hu : Injective u := Sum.map_injective.2 ⟨hu₁, hu₂⟩
  have hur : ∀ x, x ∈ range (u ∘ w) ↔ |arg (E (Sum.elim id id x))| < δ := fun x => by
    rw [hw.surjective.range_comp u]
    constructor
    · rintro ⟨⟨s, t⟩ | ⟨s, t⟩, rfl⟩
      · exact (congrArg abs (hJ.arg_apply hρ.le s (abs_lt.1 ((hl t).trans hδ)))).trans_lt (hl t)
      · have h3 := (abs_neg (l t)).trans_lt (hl t)
        exact (congrArg abs (hJ.arg_apply hρ.le s (abs_lt.1 (h3.trans hδ)))).trans_lt h3
    · intro hx
      obtain ⟨s, hs⟩ := hJ.exists_eq _ (hx.trans hδ)
      rcases x with y | y
      · obtain ⟨t, ht⟩ := P.exists_level _ hx
        exact ⟨.inl (s, t), congrArg Sum.inl ((congrArg (fun a => J (s, a)) ht).trans hs)⟩
      · obtain ⟨t, ht⟩ := P.exists_level _ ((abs_neg _).trans_lt hx)
        exact ⟨.inr (s, t), congrArg Sum.inr
          ((congrArg (fun a => J (s, a)) (neg_eq_iff_eq_neg.2 ht)).trans hs)⟩
  -- the sheets
  let i : H.Double → N ⊕ N := fun z => if 0 ≤ H.height z then .inl (H.proj z) else .inr (H.proj z)
  have hi : Injective i := fun z z' h => by
    have h3 := H.height_sq z
    by_cases hz : 0 ≤ H.height z <;> by_cases hz' : 0 ≤ H.height z' <;>
      simp only [i, hz, hz', if_true, if_false, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
    · refine H.regularZero.ext_double h ((sq_eq_sq₀ hz hz').1 ?_)
      rw [h3, h, H.height_sq z']
    · refine H.regularZero.ext_double h (neg_injective ((sq_eq_sq₀ (neg_pos.2 (not_le.1 hz)).le
        (neg_pos.2 (not_le.1 hz')).le).1 ?_))
      rw [neg_sq, neg_sq, h3, h, H.height_sq z']
  have hiz : ∀ z, Sum.elim id id (i z) = H.proj z := fun z => by
    by_cases hz : 0 ≤ H.height z <;> simp [i, hz]
  have hlift : ∀ y, δ ≤ |arg (E y)| → (∃ z, i z = .inl y ∧ H.proj z = y ∧ 0 < H.height z) ∧
      ∃ z, i z = .inr y ∧ H.proj z = y ∧ H.height z < 0 := fun y hy => by
    have h3 := abs_arg_eq (H.norm_eq_one y)
    have h4 : Real.pi - δ < r := by simpa [P.angle_zero] using P.lt_cos 0
    have h5 : ∀ _ : Unit, |arg (-E y)| < r := fun _ => by linarith
    have h6 := H.height_lift_pos h5 ()
    exact ⟨⟨H.lift h5 (), if_pos h6.le, rfl, h6⟩, H.regularZero.reflection (H.lift h5 ()),
      if_neg (neg_neg_iff_pos.2 h6).not_ge, rfl, neg_neg_iff_pos.2 h6⟩
  obtain ⟨Ψ, k1, k2⟩ := exists_equiv_extend hv (hu.comp hw.injective) hi (.refl _) (fun z => by
    rw [hur, hiz, Equiv.refl_apply]
    constructor
    · rintro ⟨p | p, rfl⟩
      · exact (congrArg abs (h₁.arg_apply hJ hδ P hρ p)).trans_lt (P.abs_lt H h₁.eq_or_eq p.2)
      · exact (congrArg abs (h₂.arg_apply hJ hδ P hρ p)).trans_lt (P.abs_lt H h₂.eq_or_eq p.2)
    · intro hz
      have h3 := abs_arg_eq (H.norm_eq_one (H.proj z))
      have h4 : arg (E (H.proj z)) ≠ 0 := abs_pos.1 (by linarith [H.abs_arg_le z, H.mem_Ioo.2])
      rcases lt_or_gt_of_ne h4 with h4 | h4
      · obtain ⟨p, rfl⟩ := h₁.exists_eq hJ hδ P hz (by linarith)
        exact ⟨.inl p, rfl⟩
      · obtain ⟨p, rfl⟩ := h₂.exists_eq hJ hδ P hz (by linarith)
        exact ⟨.inr p, rfl⟩) fun x hx => by
    rw [hur, not_lt] at hx
    rcases x with y | y
    exacts [(hlift y hx).1.imp fun z hz => hz.1, (hlift y hx).2.imp fun z hz => hz.1]
  refine ⟨Ψ, hv, fun s t ht => ⟨?_, ?_⟩, fun s t ht => ⟨?_, ?_⟩, fun y hy => ?_⟩
  · simpa [w, ht, u] using k1 (.inl (s, t))
  · simpa [w, ht, u] using k1 (.inr (s, t))
  · simpa [w, ht.not_ge, u] using k1 (.inr (s, t))
  · simpa [w, ht.not_ge, u] using k1 (.inl (s, t))
  · obtain ⟨⟨z, e, h3⟩, z', e', h3'⟩ := hlift y hy
    have h4 := k2 z (by rw [hur, e]; exact hy.not_gt)
    have h4' := k2 z' (by rw [hur, e']; exact hy.not_gt)
    rw [← e, ← e', h4, h4']
    exact ⟨h3, h3'⟩

variable [T2Space N] [CompactSpace S]

/-- Off the cut the two copies are glued smoothly and with the right orientation. -/
theorem isLocalDiffeomorphAt_copy {v v' : S × ℝ → H.Double} {u : S × ℝ → N} {g : N → H.Double}
    {o₁ : Manifold.Orientation (𝓡 3) N} {o : Manifold.Orientation (𝓡 3) H.Double}
    (hJ : IsCollar E J ρ) (hδ : δ < ρ) (P : IsSeamProfile r δ ψ l) (hv : IsSeam H J ψ ε v)
    (hv' : IsSeam H J ψ (-ε) v') (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u)
    (hui : Injective u) (hul : ∀ s t, u (s, t) = J (s, ε * l t))
    (h : ∀ s, ∀ t ≤ 0, g (u (s, t)) = v (s, t)) (h' : ∀ s, ∀ t > 0, g (u (s, t)) = v' (s, t))
    (hg : ∀ y, δ ≤ |arg (E y)| → H.proj (g y) = y ∧ 0 < ε * H.height (g y))
    (ho : ∀ z, 0 < ε * H.height z → o.PreservesAt o₁ H.proj z) {y : N}
    (hy : y ∉ range fun s => u (s, 0)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y ∧ o₁.PreservesAt o g y := by
  refine isLocalDiffeomorphAt_of_notMem_middle hu hui hv.isLocalDiffeomorph hv'.isLocalDiffeomorph
    h h' (fun y hy => isLocalDiffeomorphAt_of_section H.regularZero ((isCompact_univ.prod
      isCompact_Icc).image hu.contMDiff.continuous).isClosed (fun y hy => ?_) ho hy) hy
  show H.proj (g y) = y ∧ 0 < ε * H.height (g y)
  rcases lt_or_ge |arg (E y)| δ with h1 | h1
  · have hε2 : ε * ε = 1 := by rcases hv.eq_or_eq with rfl | rfl <;> norm_num
    obtain ⟨s, hs⟩ := hJ.exists_eq y (h1.trans hδ)
    obtain ⟨t, ht⟩ := P.exists_level (ε * arg (E y))
      (by rcases hv.eq_or_eq with rfl | rfl <;> simpa using h1)
    obtain rfl : u (s, t) = y := by rw [hul, ht, ← mul_assoc, hε2, one_mul, hs]
    have ht1 : t ∉ Icc (-1 : ℝ) 1 := fun h2 => hy ⟨(s, t), ⟨mem_univ _, h2⟩, rfl⟩
    have hψ := strictMono_of_deriv_pos P.deriv_angle_pos
    have hψt := abs_lt.1 (P.abs_angle_lt t)
    have hr := H.mem_Ioo.1
    rcases lt_or_ge t (-1) with h2 | h2
    · have h3 : Real.sin (ψ t) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
        (P.angle_zero ▸ hψ (by linarith)) (by linarith [Real.pi_pos])
      rw [h s t (by linarith), hv.proj_apply, hv.height_apply, hul, P.level_of_ge t h2.le]
      exact ⟨rfl, by nlinarith [mul_neg_of_pos_of_neg hr h3]⟩
    · have h4 : 1 < t := lt_of_not_ge fun h4 => ht1 ⟨h2, h4⟩
      have h3 : 0 < Real.sin (ψ t) := Real.sin_pos_of_pos_of_lt_pi
        (P.angle_zero ▸ hψ (by linarith)) (by linarith [Real.pi_pos])
      rw [h' s t (by linarith), hv'.proj_apply, hv'.height_apply, hul, P.level_of_le t h4.le]
      exact ⟨by ring_nf, by nlinarith [mul_pos hr h3]⟩
  · exact hg y h1

end Gluing

/-- **The double of the complement of a fibre is two copies of the manifold, glued crosswise.** -/
theorem exists_isCrossGluing_double [T2Space N] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [Nonempty S] (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (o : Manifold.Orientation (𝓡 3) N)
    (H : IsFold 3 E r) (hr : Real.pi - r < δ) (hδ : δ < ρ) :
    ∃ (o' : Manifold.Orientation (𝓡 3) H.Double) (l ψ : ℝ → ℝ) (v₁ v₂ : S × ℝ → H.Double)
      (Ψ : N ⊕ N ≃ H.Double), StrictMono l ∧ l 0 = 0 ∧ (∀ t, |l t| < δ) ∧
        IsCrossGluing o (-o) o' (fun p => J (p.1, l p.2)) (fun p => J (p.1, -l p.2)) v₁ v₂ Ψ ∧
        IsDual (fun y => -I * H.angle y) v₁ ∧ ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
        (∀ s t, -I * H.angle (v₁ (s, t)) = exp (ψ t * I)) ∧
        ∀ y, δ ≤ |arg (E y)| → H.proj (Ψ (.inl y)) = y ∧ H.proj (Ψ (.inr y)) = y := by
  obtain ⟨ψ, l, P⟩ := exists_isSeamProfile H.mem_Ioo hr (hδ.trans hρ)
  obtain ⟨v₁, h₁⟩ := exists_isSeam hJ hρ H hδ P (.inl rfl)
  obtain ⟨v₂, h₂⟩ := exists_isSeam hJ hρ H hδ P (.inr rfl)
  obtain ⟨Ψ, hv, k1, k2, k3⟩ := exists_equiv_double hJ hρ hδ P h₁ h₂
  obtain ⟨o', ho₁, ho₂, -⟩ := H.regularZero.exists_orientation o
  obtain ⟨hu₁, hu₁'⟩ := P.isLocalDiffeomorph_and_injective hJ hδ
  obtain ⟨hu₂, hu₂'⟩ := P.isLocalDiffeomorph_and_injective (hJ.reverse hρ.le) hδ
  have hr0 := H.mem_Ioo.1.ne'
  have hψ := strictMono_of_deriv_pos P.deriv_angle_pos
  have hψI : ∀ t, -Real.pi < ψ t ∧ ψ t < Real.pi := fun t =>
    abs_lt.1 ((P.abs_angle_lt t).trans (half_lt_self Real.pi_pos))
  have hangle : ∀ s t, -I * H.angle (v₁ (s, t)) = exp (ψ t * I) := fun s t => by
    have h3 := h₁.arg_apply hJ hδ P hρ (s, t)
    have h4 : r * Real.cos (ψ t) < Real.pi := by
      nlinarith [Real.cos_le_one (ψ t), H.mem_Ioo.1, H.mem_Ioo.2]
    have h5 : arg (-E (H.proj (v₁ (s, t)))) = r * Real.cos (ψ t) := by
      rw [arg_neg_eq_arg_add_pi_of_im_neg (arg_neg_iff.1 (by rw [h3]; linarith)), h3]
      ring
    refine Complex.ext ?_ ?_
    · rw [exp_ofReal_mul_I_re]
      simp [IsFold.angle, h5, hr0]
    · rw [exp_ofReal_mul_I_im]
      simp [IsFold.angle, h₁.height_apply, neg_div, hr0]
  refine ⟨o', l, ψ, v₁, v₂, Ψ, strictMono_of_deriv_pos P.deriv_level_pos, P.level_zero,
    P.abs_level_lt, isCrossGluing_of_isLocalDiffeomorphAt hu₁ hu₁' hu₂ hu₂' h₁.isLocalDiffeomorph
      h₂.isLocalDiffeomorph hv (fun s t ht => (k1 s t ht).1) (fun s t ht => (k2 s t ht).1)
      (fun s t ht => (k1 s t ht).2) (fun s t ht => (k2 s t ht).2)
      (fun y => isLocalDiffeomorphAt_copy hJ hδ P h₁ h₂ hu₁ hu₁' (fun s t => by rw [one_mul])
        (fun s t ht => (k1 s t ht).1) (fun s t ht => (k2 s t ht).1)
        (fun y hy => by rw [one_mul]; exact (k3 y hy).1)
        fun z hz => ho₁ z (by rwa [one_mul] at hz))
      fun y => isLocalDiffeomorphAt_copy hJ hδ P h₂ (by rwa [neg_neg]) hu₂ hu₂'
        (fun s t => by rw [neg_one_mul]) (fun s t ht => (k1 s t ht).2)
        (fun s t ht => (k2 s t ht).2)
        (fun y hy => by rw [neg_one_mul, neg_pos]; exact (k3 y hy).2)
        fun z hz => ho₂ z (by rwa [neg_one_mul, neg_pos] at hz),
    ⟨continuous_const.mul H.contMDiff_angle.continuous, fun y => by
      rw [norm_mul, norm_neg, norm_I, one_mul, H.norm_angle], fun y => ?_, fun s => ?_,
      fun s => ?_⟩,
    P.contDiff_angle, P.deriv_angle_pos, hangle, fun y hy => ⟨(k3 y hy).1.1, (k3 y hy).2.1⟩⟩
  · constructor
    · intro h
      have h3 : arg (-E (H.proj y)) / r = 1 := by simpa [IsFold.angle] using congrArg re h
      rw [div_eq_one_iff_eq hr0] at h3
      have h4 := sin_arg_neg (H.norm_eq_one (H.proj y))
      have h5 := Real.sin_pos_of_pos_of_lt_pi H.mem_Ioo.1 H.mem_Ioo.2
      have h6 : arg (E (H.proj y)) < 0 := arg_neg_iff.2 (by rw [h3] at h4; linarith)
      obtain ⟨⟨s, t⟩, rfl⟩ := h₁.exists_eq hJ hδ P
        (by rwa [abs_arg_eq (H.norm_eq_one _), h3, abs_of_pos H.mem_Ioo.1]) (by rwa [one_mul])
      have h7 := congrArg im ((hangle s t).symm.trans h)
      rw [exp_ofReal_mul_I_im, one_im, Real.sin_eq_zero_iff_of_lt_of_lt (hψI t).1 (hψI t).2,
        ← P.angle_zero] at h7
      exact ⟨s, by rw [hψ.injective h7]⟩
    · rintro ⟨s, rfl⟩
      simp [hangle, P.angle_zero]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hangle, exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (P.angle_zero ▸ hψ ht) (hψI t).2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hangle, exp_ofReal_mul_I_im]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (P.angle_zero ▸ hψ ht) (hψI t).1

end FurtherProofs.InstantonKnot
