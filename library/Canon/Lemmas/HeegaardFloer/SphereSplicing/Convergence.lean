/-
The solutions over a disk with a small sphere spliced in tend to those over the sphere.
-/
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Estimate
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Splice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The solutions over a spliced disk

A section over the sphere that vanishes at infinity, cut off on a large disc and read at a small
scale, solves the equation of the spliced disk up to a small error on a ring.  The error is the
right-hand side of a framed equation of the disk, whose solution is small, and so the section has a
small correction that makes it an exact solution.

## Main results

* `HeegaardFloer.SphereSplicing.exists_cutoff_error`: the error of a section that is cut off.
* `HeegaardFloer.SphereSplicing.exists_near_solution`: the exact solution near a section.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ}

/-- The derivative `∂φ/∂x + i ∂φ/∂y` of a real function. -/
def realDbar (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I

/-- The product rule. -/
theorem sphereOperator_smul {φ : ℂ → ℝ} {ζ : ℂ → Fin d → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hζ : DifferentiableAt ℝ ζ z) :
    sphereOperator (fun z => φ z • ζ z) z = φ z • sphereOperator ζ z + realDbar φ z • ζ z := by
  rw [sphereOperator, show (fun z => φ z • ζ z) = φ • ζ from rfl, fderiv_smul hφ hζ]
  funext k
  simp [sphereOperator, realDbar]
  ring

/-- Cut-offs on discs, with small derivatives on large ones. -/
theorem exists_scaledCutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ s > 0, ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ z, ‖z‖ ≤ s / 2 → φ z = 1) ∧ (∀ z, 3 / 4 * s ≤ ‖z‖ → φ z = 0) ∧
    ∀ z, ‖realDbar φ z‖ ≤ C / s := by
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨C, hC⟩ := (β.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hβ.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C + C, by positivity, fun s hs => ⟨fun z => β (s⁻¹ • z), ?_, fun z hz => ?_,
    fun z hz => ?_, fun z => ?_⟩⟩
  · exact hβ.comp (contDiff_id.const_smul s⁻¹)
  · refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
      inv_mul_le_iff₀ hs]
    exact hz.trans_eq (by simp [β]; ring)
  · refine β.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, le_inv_mul_iff₀ hs]
    exact (by simp [β]; ring : _ = 3 / 4 * s).trans_le hz
  · have h : ∀ v, fderiv ℝ (fun z => β (s⁻¹ • z)) z v = s⁻¹ * fderiv ℝ β (s⁻¹ • z) v := fun v => by
      rw [fderiv_comp_smul (f := β) s⁻¹]
      rfl
    have hb : ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ (fun z => β (s⁻¹ • z)) z v| ≤ C / s := fun v hv => by
      rw [h, abs_mul, abs_inv, abs_of_pos hs, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ β (s⁻¹ • z)).le_of_opNorm_le (hC _) v).trans_eq
        (by rw [hv, mul_one])) (inv_nonneg.2 hs.le)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, add_div]
    exact add_le_add (hb 1 norm_one) (hb Complex.I Complex.norm_I)

/-- The derivative is smooth. -/
theorem contDiff_realDbar {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (realDbar φ) := by
  have h : ∀ v : ℂ, ContDiff ℝ ∞ fun z => (fderiv ℝ φ z v : ℂ) := fun v =>
    Complex.ofRealCLM.contDiff.comp ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  exact (h 1).add (contDiff_const.mul (h Complex.I))

/-- The derivative vanishes where the function is constant nearby. -/
theorem realDbar_eq_zero {φ : ℂ → ℝ} {z : ℂ} {t : ℝ} (h : ∀ᶠ w in 𝓝 z, φ w = t) :
    realDbar φ z = 0 := by
  rw [realDbar, (show φ =ᶠ[𝓝 z] fun _ => t from h).fderiv_eq]
  simp

variable [NeZero d] {n : ℕ} {a : Fin n → ℂ} {R : ℝ} {ζ : ℂ → Fin d → ℂ}

/-- **The error of a section that is cut off** on a large disc: it is small, and is carried from the
frame at infinity. -/
theorem exists_cutoff_error (haR : ∀ k, ‖a k‖ < R)
    (hζ : ζ ∈ sphereSections d fun z => ∏ k, (z - a k)) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, ∀ s > s₀, ∃ (φ : ℂ → ℝ) (G : ℂ → Fin d → ℂ), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ G ∧
      (∀ z, ‖z‖ ≤ s / 2 → φ z = 1) ∧ (∀ z, 4 / 5 * s ≤ ‖z‖ → φ z = 0 ∧ G z = 0) ∧
      (∀ z, ‖G z‖ ≤ η / s) ∧
      ∀ z, sphereOperator (fun z => φ z • ζ z) z =
        φ z • sphereOperator ζ z + firstScale d (∏ k, (z - a k)) (G z) := by
  obtain ⟨C, hC0, hC⟩ := exists_scaledCutoff
  have h1 : ∀ᶠ z in Bornology.cobounded ℂ,
      ‖firstScale d (∏ k, (z - a k))⁻¹ (ζ z)‖ < η / (C + 1) := by
    rw [Metric.cobounded_eq_cocompact]
    exact (tendsto_zero_iff_norm_tendsto_zero.1 hζ.2).eventually (gt_mem_nhds (by positivity))
  obtain ⟨r₀, -, hr₀⟩ := hasBasis_cobounded_norm.eventually_iff.1 h1
  refine ⟨max (2 * r₀) (max (2 * R) 0), fun s hs => ?_⟩
  obtain ⟨hs1, hs2, hs0⟩ : 2 * r₀ < s ∧ 2 * R < s ∧ 0 < s := by simpa using hs
  obtain ⟨φ, hφ, hφ1, hφ0, hφC⟩ := hC s hs0
  have hP : ∀ z, s / 2 ≤ ‖z‖ → ∏ k, (z - a k) ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.2 fun k _ h => by
      have := haR k
      rw [← sub_eq_zero.1 h] at this
      linarith
  have hin : ∀ z, ‖z‖ < s / 2 → ∀ᶠ w in 𝓝 z, φ w = 1 := fun z hz =>
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono fun w hw => hφ1 w hw.le
  have hout : ∀ z, 4 / 5 * s ≤ ‖z‖ → ∀ᶠ w in 𝓝 z, φ w = 0 := fun z hz =>
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (show 3 / 4 * s < ‖z‖ by linarith))).mono
      fun w hw => hφ0 w hw.le
  set G : ℂ → Fin d → ℂ := fun z => realDbar φ z • firstScale d (∏ k, (z - a k))⁻¹ (ζ z)
  refine ⟨φ, G, hφ, contDiff_iff_contDiffAt.2 fun z => ?_, hφ1, fun z hz => ⟨?_, ?_⟩, fun z => ?_,
    fun z => ?_⟩
  · rcases lt_or_ge ‖z‖ (s / 2) with hz | hz
    · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(hin z hz).eventually_nhds] with w hw
      simp [G, realDbar_eq_zero hw]
    · have h : ContDiffAt ℝ ∞ (fun z => (∏ k, (z - a k))⁻¹) z := ContDiffAt.inv
        (contDiff_prod fun k _ => contDiff_id.sub contDiff_const).contDiffAt (hP z hz)
      exact (contDiff_realDbar hφ).contDiffAt.smul ((contDiffAt_const.add
        ((firstEntry d).contDiff.contDiffAt.comp z (h.sub contDiffAt_const))).clm_apply
          hζ.1.contDiffAt)
  · exact (hout z hz).self_of_nhds
  · simp [G, realDbar_eq_zero (hout z hz)]
  · rcases lt_or_ge ‖z‖ (s / 2) with hz | hz
    · simp only [G, realDbar_eq_zero (hin z hz), zero_smul, norm_zero]
      positivity
    · calc ‖G z‖ ≤ C / s * (η / (C + 1)) := by
            rw [norm_smul]
            exact mul_le_mul (hφC z) (hr₀ (show r₀ ≤ ‖z‖ by linarith)).le (norm_nonneg _)
              (by positivity)
        _ = C / (C + 1) * (η / s) := by ring
        _ ≤ η / s := mul_le_of_le_one_left (by positivity)
            ((div_le_one (by positivity)).2 (by linarith))
  · rw [sphereOperator_smul (hφ.differentiable (by simp) z) (hζ.1.differentiable (by simp) z)]
    congr 1
    rcases lt_or_ge ‖z‖ (s / 2) with hz | hz
    · simp [G, realDbar_eq_zero (hin z hz)]
    · funext k
      simp only [G, firstScale_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hk
      · field_simp [hP z hz]
      · rfl

omit [NeZero d] in
/-- A smooth map with compact support in the interior of the strip is a section. -/
theorem mem_stripSections_of_support {f : ℝ × ℝ → Fin d → ℂ} {K : Set (ℝ × ℝ)}
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hKs : K ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (h0 : ∀ q ∉ K, f q = 0) : f ∈ stripSections d := by
  have hs : indicator strip f = f := indicator_eq_self.2 fun q hq =>
    prod_mono Ioo_subset_Icc_self Subset.rfl (hKs (by_contra fun h => hq (h0 q h)))
  refine ⟨hs ▸ indicator_mem_stripTargets (HasCompactSupport.intro hK h0) hf, fun t => ⟨?_, ?_⟩⟩
  · rw [h0 (0, t) fun h => lt_irrefl _ (hKs h).1.1]
    exact fun k => rfl
  · rw [h0 (1, t) fun h => lt_irrefl _ (hKs h).1.2]
    exact fun k => rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} {L : StripW d →L[ℝ] StripE d}
  {c : ℝ × ℝ} {ρ : ℝ} {b : StripBorder d}

omit [NeZero d] in
/-- A section over the sphere that vanishes off a disc, read in a smaller disc of the strip. -/
theorem inner_mem_stripSections {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hN : ContDiffOn ℝ ∞ N {q | StripRep.distFrom c q < ρ})
    (hdisc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t * ε < ρ) {η : ℂ → Fin d → ℂ} (hη : ContDiff ℝ ∞ η)
    (h0 : ∀ z, t ≤ ‖z‖ → η z = 0) :
    (fun q => N q (η (zoom c ε q))) ∈ stripSections d ∧ ∀ q, ρ ≤ StripRep.distFrom c q →
      r.operator J (fun q => N q (η (zoom c ε q))) q = 0 := by
  have hzero : ∀ q, t * ε ≤ StripRep.distFrom c q → N q (η (zoom c ε q)) = 0 := fun q hq => by
    rw [h0 _ (by rwa [norm_zoom c q hε, le_div_iff₀ hε]), map_zero]
  have hnear : ∀ q, ρ ≤ StripRep.distFrom c q → (fun q => N q (η (zoom c ε q))) =ᶠ[𝓝 q] 0 :=
    fun q hq => ((continuous_distFrom c).continuousAt.eventually
      (lt_mem_nhds (ht.trans_le hq))).mono fun y hy => hzero y hy.le
  refine ⟨mem_stripSections_of_support (contDiff_iff_contDiffAt.2 fun q => ?_)
    (isCompact_disc c (t * ε)) (fun q hq => hdisc q (le_trans hq ht.le))
    fun q hq => hzero q (not_le.1 hq).le, fun q hq => ?_⟩
  · rcases lt_or_ge (StripRep.distFrom c q) ρ with hq | hq
    · exact (hN.contDiffAt ((isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds
        hq)).clm_apply (hη.comp (contDiff_zoom c ε)).contDiffAt
    · exact (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq (hnear q hq)
  · simp only [StripRep.operator]
    split_ifs
    · rw [((hnear q hq).filter_mono nhdsWithin_le_nhds).fderivWithin_eq (hnear q hq).self_of_nhds,
        hzero q (ht.le.trans hq)]
      simp only [fderivWithin_zero, Pi.zero_apply, zero_apply, map_zero, zero_add, add_zero]
      exact (congrArg _ (map_zero (J q.1 (r.map q)))).trans (map_zero _)
    · rfl

/-- **The exact solution near a section over the sphere**, when the sphere is spliced in at a small
scale. -/
theorem exists_near_solution (hL : (realisation d).Realises (r.operator J) L) (hL' : L.IsFredholm)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hρ : 0 < ρ) (hdisc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (haR : ∀ k, ‖a k‖ < R) (hζ : ζ ∈ sphereSections d fun z => ∏ k, (z - a k))
    (hf : HasCompactSupport (sphereOperator ζ)) (R₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ (r' : StripRep d X) (M N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContDiffOn ℝ ∞ N {q | StripRep.distFrom c q < ρ} →
      (∀ η : ℂ → Fin d → ℂ, ContDiff ℝ ∞ η → ∀ q, StripRep.distFrom c q < ρ →
        r'.operator J (fun x => N x (η (zoom c ε x))) q =
          ε⁻¹ • N q (sphereOperator η (zoom c ε q))) →
      (∀ q, StripRep.distFrom c q < ρ → ∀ w,
        M q w = N q (firstScale d (∏ k, (zoom c ε q - a k)) w)) →
      (∀ ξ ∈ stripSections d, fieldMul M ξ ∈ stripSections d ∧
        r'.operator J (fieldMul M ξ) = fieldMul M (r.operator J ξ)) →
      ∃ u ∈ stripSections d, ∃ κ ∈ stripSections d, ∃ x : Fin b.m → ℝ,
        r'.operator J u + ∑ j, x j • fieldMul M (b.ψ j) = (fun q =>
          if StripRep.distFrom c q < ρ then ε⁻¹ • N q (sphereOperator ζ (zoom c ε q)) else 0) ∧
        b.Q κ + b.M.mulVec x = 0 ∧ (∀ q, ρ ≤ StripRep.distFrom c q → u q = M q (κ q)) ∧
        ∀ z, ‖z‖ ≤ R₁ → ‖firstScale d (∏ k, (z - a k)) (κ (unzoom c ε z))‖ < δ ∧
          u (unzoom c ε z) = N (unzoom c ε z)
            (ζ z + firstScale d (∏ k, (z - a k)) (κ (unzoom c ε z))) := by
  obtain ⟨C, hC⟩ := exists_bound_solution hL hL' hb (isCompact_disc c ρ)
  -- the bound on the scaling near the centre
  have hPc : Continuous fun z : ℂ => firstScale d (∏ k, (z - a k)) :=
    continuous_const.add ((firstEntry d).continuous.comp
      ((continuous_finsetProd _ fun k _ => continuous_id.sub continuous_const).sub
        continuous_const))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (E := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) hPc.continuousOn
  -- the size of the error
  set η : ℝ := δ * ρ / ((|B| + 1) * (|C| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨s₀, hs₀⟩ := exists_cutoff_error haR hζ hη0
  obtain ⟨R₂, hR₂⟩ := hf.isCompact.isBounded.exists_norm_le
  set s₁ : ℝ := max (max s₀ 1) (2 * max R₁ R₂) with hs₁
  have hs₁0 : 0 < s₁ := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨ρ / s₁, by positivity, fun ε hε r' M N hN hop hMN hM => ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  have hsε : s₁ < ρ / ε := by rwa [lt_div_iff₀ hε0, mul_comm, ← lt_div_iff₀ hs₁0]
  set s : ℝ := ρ / ε with hs
  have hs0 : 0 < s := hs₁0.trans hsε
  obtain ⟨φ, G, hφ, hG, hφ1, hφG, hGη, hφζ⟩ := hs₀ s
    (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hsε)
  have hR₁s : 2 * max R₁ R₂ < s := (le_max_right _ _).trans_lt hsε
  have hsρ : ε * s = ρ := by rw [hs]; field_simp
  have hdist : ∀ q, StripRep.distFrom c q = ε * ‖zoom c ε q‖ := fun q => by
    rw [norm_zoom c q hε0]; field_simp
  have hfar : ∀ q, 4 / 5 * ρ ≤ StripRep.distFrom c q → 4 / 5 * s ≤ ‖zoom c ε q‖ := fun q hq => by
    rw [norm_zoom c q hε0, le_div_iff₀ hε0]
    linarith
  -- the error on the strip and its solution
  set f₁ : ℝ × ℝ → Fin d → ℂ := fun q => -(ε⁻¹ • G (zoom c ε q)) with hf₁
  have hf₁s : f₁ ∈ stripSections d := mem_stripSections_of_support
    ((hG.comp (contDiff_zoom c ε)).const_smul ε⁻¹).neg (isCompact_disc c (4 / 5 * ρ))
    (fun q hq => hdisc q (le_trans hq (by linarith)))
    fun q hq => by simp [hf₁, (hφG _ (hfar q (not_le.1 hq).le)).2]
  obtain ⟨⟨κ, x⟩, ⟨hκ, hκx⟩, -⟩ := hb.2.2.2.2 f₁ hf₁s.1 0
  have hκη : ∀ q, StripRep.distFrom c q ≤ ρ → ‖κ q‖ ≤ C * (η / ρ) :=
    hC f₁ hf₁s.1 (fun q hq => by
      have hq' : ρ < StripRep.distFrom c q := not_le.1 hq
      simp [hf₁, (hφG _ (hfar q (by linarith))).2])
      (η / ρ) (fun q => by
        rw [hf₁, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hε0.le]
        refine (mul_le_mul_of_nonneg_left (hGη _) (inv_nonneg.2 hε0.le)).trans_eq ?_
        rw [← hsρ]; field_simp) κ hκ x hκx
  -- the section cut off
  have hφζs : ContDiff ℝ ∞ fun z => φ z • ζ z := hφ.smul hζ.1
  set u₁ : ℝ × ℝ → Fin d → ℂ := fun q => N q (φ (zoom c ε q) • ζ (zoom c ε q)) with hu₁
  obtain ⟨hu₁s, hu₁0⟩ : u₁ ∈ stripSections d ∧ ∀ q, ρ ≤ StripRep.distFrom c q →
      r'.operator J u₁ q = 0 := inner_mem_stripSections hN hdisc hε0 (t := 4 / 5 * s)
    (by linarith) hφζs fun z hz => by rw [(hφG z hz).1, zero_smul]
  have hMκ := hM κ hκ
  have hlin := isLinearMap_operator r' J
  have hadd : r'.operator J (u₁ + fieldMul M κ) =
      r'.operator J u₁ + r'.operator J (fieldMul M κ) := hlin.map_add ⟨u₁, hu₁s⟩ ⟨_, hMκ.1⟩
  have hκ1 : r.operator J κ + ∑ j, x j • b.ψ j = f₁ := congrArg Prod.fst hκx
  refine ⟨u₁ + fieldMul M κ, (sectionSubmodule d).add_mem hu₁s hMκ.1, κ, hκ, x, ?_,
    congrArg Prod.snd hκx, fun q hq => ?_, fun z hz => ?_⟩
  · have e : r'.operator J (u₁ + fieldMul M κ) + ∑ j, x j • fieldMul M (b.ψ j) =
        r'.operator J u₁ + fieldMul M f₁ := by
      rw [hadd, hMκ.2, ← hκ1, map_add, map_sum, add_assoc]
      simp only [map_smul]
    rw [e]
    funext q
    rw [Pi.add_apply, show fieldMul M f₁ q = M q (f₁ q) from rfl]
    split_ifs with hq
    · have hφf : φ (zoom c ε q) • sphereOperator ζ (zoom c ε q) =
          sphereOperator ζ (zoom c ε q) := by
        by_cases h : zoom c ε q ∈ tsupport (sphereOperator ζ)
        · rw [hφ1 _ (by linarith [hR₂ _ h, le_max_right R₁ R₂]), one_smul]
        · rw [image_eq_zero_of_notMem_tsupport h, smul_zero]
      rw [hop _ hφζs q hq, hMN q hq, hφζ, hφf]
      simp [hf₁]
    · rw [not_lt] at hq
      simp [hu₁0 q hq, hf₁, (hφG _ (hfar q (by linarith))).2]
  · show u₁ q + M q (κ q) = _
    simp [hu₁, (hφG _ (hfar q (by linarith))).1]
  · have hz1 : ‖z‖ ≤ s / 2 := by linarith [le_max_left R₁ R₂]
    have hdz : StripRep.distFrom c (unzoom c ε z) < ρ := by
      rw [hdist, zoom_unzoom c hε0.ne', ← hsρ]
      exact mul_lt_mul_of_pos_left (by linarith) hε0
    refine ⟨?_, ?_⟩
    · calc ‖firstScale d (∏ k, (z - a k)) (κ (unzoom c ε z))‖ ≤ |B| * (|C| * (η / ρ)) :=
            ((firstScale d (∏ k, (z - a k))).le_of_opNorm_le ((hB z (by simpa using hz)).trans
              (le_abs_self B)) _).trans (mul_le_mul_of_nonneg_left ((hκη _ hdz.le).trans
                (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (abs_nonneg B))
        _ = |B| / (|B| + 1) * (|C| / (|C| + 1)) * δ := by rw [hη]; field_simp
        _ < δ := mul_lt_of_lt_one_left hδ (mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
            ((div_lt_one (by positivity)).2 (lt_add_one _))
            ((div_le_one (by positivity)).2 (lt_add_one _).le))
    · show u₁ (unzoom c ε z) + M (unzoom c ε z) (κ (unzoom c ε z)) = _
      rw [hMN _ hdz, hu₁]
      simp only [zoom_unzoom c hε0.ne', hφ1 z hz1, one_smul, map_add]

end HeegaardFloer.SphereSplicing
