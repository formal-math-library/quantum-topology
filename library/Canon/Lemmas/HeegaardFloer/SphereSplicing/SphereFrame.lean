/-
Complex frames of a sphere over the plane.
-/
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Frame
import Canon.Lemmas.HeegaardFloer.SphereSplicing.ComplexFrame
import Canon.Lemmas.HeegaardFloer.SphereSplicing.RingField
import Canon.Lemmas.HeegaardFloer.SphereSplicing.PlaneFrame

/-!
# Complex frames of a sphere

Let a smooth map of the plane be constant off a disc, and let a frame along it be given over a
larger disc.  For one of the structures of a path there is a complex frame over the disc which is,
far out, a fixed complex frame with its first vector multiplied by a power of the coordinate.  The
power may be replaced by a polynomial with roots in the disc.

## Main definitions

* `HeegaardFloer.SphereSplicing.planeStructure`: the structures, read in the frame.

## Main results

* `HeegaardFloer.SphereSplicing.contDiffOn_planeStructure`: they are smooth.
* `HeegaardFloer.SphereSplicing.exists_sphereFrame`: the complex frame.
* `HeegaardFloer.SphereSplicing.exists_rootsFactor`: a polynomial in place of the power.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The structure `J_s` along the map `S` of the plane, read in the frame `Θ`. -/
def planeStructure (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (S : ℂ → X)
    (Θ : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a : ℝ × ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (Θ a.2) * GLUB.flatPath J a.1 (S a.2) * Θ a.2

/-- The square of a conjugate. -/
theorem inverse_mul_mul_sq {A : Type*} [Ring A] {u a : A} (hu : IsUnit u) (h : a * a = -1) :
    Ring.inverse u * a * u * (Ring.inverse u * a * u) = -1 := by
  calc Ring.inverse u * a * u * (Ring.inverse u * a * u) =
      Ring.inverse u * a * (u * Ring.inverse u) * a * u := by simp only [mul_assoc]
    _ = Ring.inverse u * (a * a) * u := by
      rw [Ring.mul_inverse_cancel _ hu, mul_one]; simp only [mul_assoc]
    _ = -1 := by rw [h, mul_neg_one, neg_mul, Ring.inverse_mul_cancel _ hu]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The coefficient of the path in a chart. -/
theorem coefficients_mul_chartDeriv {w z : X} (s : ℝ)
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source) :
    coefficients J w (s, extChartAt 𝓘(ℝ, Fin d → ℂ) w z) * chartDeriv w z =
      chartDeriv w z * GLUB.flatPath J s z := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) w with he
  have hl : e.symm (e z) = z := e.left_inv hz
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, Fin d → ℂ)) hz
  rw [show range (𝓘(ℝ, Fin d → ℂ) : (Fin d → ℂ) → (Fin d → ℂ)) = univ by simp,
    mfderivWithin_univ] at hinv
  set D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm (e z) with hD'
  have hc : coefficients J w (s, e z) =
      (chartDeriv w z).comp ((GLUB.flatPath J s z).comp D') := by
    rw [hD']
    simp only [coefficients]
    rw [hl]
    rfl
  rw [hc]
  ext v : 1
  exact congrArg (fun u => chartDeriv w z (GLUB.flatPath J s z u)) (DFunLike.congr_fun hinv v)

variable {S : ℂ → X} {Θ : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}

/-- The structure along the sphere is smooth. -/
theorem contDiffOn_planeStructure (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ S)
    (hΘ : ∀ z, ‖z‖ ≤ R → IsUnit (Θ z) ∧ ∀ w, S z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
      ContDiffAt ℝ ∞ (fun z => chartDeriv w (S z) * Θ z) z) :
    ContDiffOn ℝ ∞ (planeStructure J S Θ) (Icc 0 1 ×ˢ {z | ‖z‖ ≤ R}) := by
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (S z) with he
  have hzs : S z ∈ e.source := mem_extChartAt_source _
  obtain ⟨hu, hsm⟩ := hΘ z hz
  set D : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun y => chartDeriv (S z) (S y) * Θ y with hD
  have hF : ContDiffAt ℝ ∞ D z := hsm (S z) hzs
  have hFi := contDiffAt_inverse hF ((isUnit_chartDeriv hzs).mul hu)
  have heS : ContDiffAt ℝ ∞ (fun y => e (S y)) z :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := S z)).comp z hS.contMDiffAt)
  have hev : ∀ᶠ y in 𝓝 z, S y ∈ e.source :=
    hS.continuous.continuousAt.eventually_mem ((isOpen_extChartAt_source (S z)).mem_nhds hzs)
  have hev' : ∀ᶠ a : ℝ × ℂ in 𝓝[Icc 0 1 ×ˢ {z | ‖z‖ ≤ R}] (s, z), S a.2 ∈ e.source :=
    mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto (s, z)).eventually hev)
  have hc := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 (S z)
  have hcs : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℂ => coefficients J (S z) (a.1, e (S a.2)))
      (Icc 0 1 ×ˢ {z | ‖z‖ ≤ R}) (s, z) := by
    refine (hc (s, e (S z)) ⟨hs, e.map_source hzs⟩).comp_of_preimage_mem_nhdsWithin
      (f := fun a : ℝ × ℂ => (a.1, e (S a.2))) (s, z)
      (contDiffWithinAt_fst.prodMk (heS.comp_contDiffWithinAt (f := Prod.snd) (s, z)
        contDiffWithinAt_snd)) ?_
    filter_upwards [self_mem_nhdsWithin, hev'] with a ha ha'
    exact ⟨ha.1, e.map_source ha'⟩
  have h1 : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℂ => Ring.inverse (D a.2))
      (Icc 0 1 ×ˢ {z | ‖z‖ ≤ R}) (s, z) := hFi.comp_contDiffWithinAt (s, z) contDiffWithinAt_snd
  have h2 : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℂ => D a.2)
      (Icc 0 1 ×ˢ {z | ‖z‖ ≤ R}) (s, z) := hF.comp_contDiffWithinAt (s, z) contDiffWithinAt_snd
  refine ((h1.clm_mul hcs).clm_mul h2).congr_of_eventuallyEq_of_mem ?_ ⟨hs, hz⟩
  filter_upwards [self_mem_nhdsWithin, hev'] with a ha ha'
  have h1 := isUnit_chartDeriv (d := d) ha'
  have h2 := (hΘ a.2 ha.2).1
  have h3 : coefficients J (S z) (a.1, e (S a.2)) * chartDeriv (S z) (S a.2) =
      chartDeriv (S z) (S a.2) * GLUB.flatPath J a.1 (S a.2) := coefficients_mul_chartDeriv a.1 ha'
  have h4 : IsUnit (D a.2) := h1.mul h2
  suffices h : D a.2 * planeStructure J S Θ a = coefficients J (S z) (a.1, e (S a.2)) * D a.2 by
    rw [mul_assoc, ← h, ← mul_assoc, Ring.inverse_mul_cancel _ h4, one_mul]
  simp only [hD, planeStructure]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (chartDeriv (S z) (S a.2)),
    Ring.mul_inverse_cancel _ h2, mul_one, ← h3, mul_assoc]

/-- The structure read in the frame squares to minus one. -/
theorem planeStructure_mul_self (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {a : ℝ × ℂ}
    (ha : a.1 ∈ Icc (0 : ℝ) 1) (hΘ : IsUnit (Θ a.2)) :
    planeStructure J S Θ a * planeStructure J S Θ a = -1 := by
  have h : GLUB.flatPath J a.1 (S a.2) * GLUB.flatPath J a.1 (S a.2) = -1 :=
    ContinuousLinearMap.ext fun v => hJ.1 a.1 ha (S a.2) v
  simp only [planeStructure]
  exact inverse_mul_mul_sq hΘ h

/-- Where the sphere is constant its frame is smooth. -/
theorem contDiffAt_planeFrame {x₀ : X} {R₁ : ℝ} (hx₀ : ∀ z, R₁ ≤ ‖z‖ → S z = x₀) {z : ℂ}
    (hz : R₁ < ‖z‖) (hs : ∀ w, S z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
      ContDiffAt ℝ ∞ (fun z => chartDeriv w (S z) * Θ z) z) : ContDiffAt ℝ ∞ Θ z := by
  have hz₁ : ∀ᶠ y in 𝓝 z, S y = x₀ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    exact hx₀ y (le_of_lt hy)
  have hD := isUnit_chartDeriv (d := d) (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) x₀)
  refine ((contDiffAt_const (c := Ring.inverse (chartDeriv x₀ x₀))).clm_mul
    (hs x₀ (hz₁.self_of_nhds ▸ mem_extChartAt_source _))).congr_of_eventuallyEq ?_
  filter_upwards [hz₁] with y hy
  rw [hy, ← mul_assoc, Ring.inverse_mul_cancel _ hD, one_mul]

/-- A complex frame of the sphere over the plane, standard at infinity but for a power. -/
theorem exists_sphereFrame [NeZero d] {x₀ : X} {R₁ s₀ : ℝ}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ S) (hx₀ : ∀ z, R₁ ≤ ‖z‖ → S z = x₀)
    (hΘ : ∀ z, ‖z‖ ≤ R → IsUnit (Θ z) ∧ ∀ w, S z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
      ContDiffAt ℝ ∞ (fun z => chartDeriv w (S z) * Θ z) z)
    (h0 : 0 < R) (hR : R₁ < R) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {F₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF₀ : IsUnit F₀) (hF₀J : GLUB.flatPath J s₀ x₀ * F₀ = F₀ * Gauge.mulI d) :
    ∃ (k : ℤ) (M : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ContDiffOn ℝ ∞ M {z | ‖z‖ < R} ∧
      (∀ z, ‖z‖ < R → IsUnit (M z) ∧
        planeStructure J S Θ (s₀, z) * M z = M z * Gauge.mulI d) ∧
      ∃ ρ < R, ∀ z, ρ < ‖z‖ → ‖z‖ < R → Θ z * M z * firstScale d (z ^ k) = F₀ := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM with he
  have hd : ∀ q, StripRep.distFrom 0 q = ‖e.symm q‖ := fun q => by
    rw [StripRep.distFrom]
    congr 1
    exact (congrArg (e.symm q - ·) (map_zero e.symm)).trans (sub_zero _)
  have hA := contDiffOn_planeStructure hJ hS hΘ
  obtain ⟨C, hC, hCq⟩ := exists_complexFrame (c := 0) h0.le
    (A := fun q => planeStructure J S Θ (s₀, e.symm q))
    (hA.comp (contDiff_const.prodMk e.symm.contDiff).contDiffOn fun q hq =>
      ⟨hs₀, (hd q).symm.trans_le hq⟩)
    fun q hq => planeStructure_mul_self hJ hs₀ (hΘ _ ((hd q).symm.trans_le hq)).1
  set r₀ : ℝ := max R₁ (R / 2) with hr₀
  have hr₀0 : 0 < r₀ := lt_max_of_lt_right (half_pos h0)
  have hr₀R : r₀ < R := max_lt hR (half_lt_self h0)
  have hCz : ∀ z, ‖z‖ ≤ R → IsUnit (C (e z)) ∧
      planeStructure J S Θ (s₀, z) * C (e z) = C (e z) * Gauge.mulI d := fun z hz => by
    have h := hCq (e z) (by rw [hd, e.symm_apply_apply]; exact hz)
    rwa [e.symm_apply_apply] at h
  have hCs : ContDiffOn ℝ ∞ (fun z => C (e z)) {z | ‖z‖ < R} :=
    hC.comp e.contDiff.contDiffOn fun z hz => by
      show StripRep.distFrom 0 (e z) ≤ R
      rw [hd, e.symm_apply_apply]
      exact le_of_lt hz
  set G : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun z => Ring.inverse (C (e z)) * (Ring.inverse (Θ z) * F₀) with hGd
  have hGs : ContDiffOn ℝ ∞ G {z | r₀ < ‖z‖ ∧ ‖z‖ < R} := fun z hz => by
    obtain ⟨hu, hs⟩ := hΘ z hz.2.le
    have hT := contDiffAt_planeFrame hx₀ ((le_max_left _ _).trans_lt hz.1) hs
    exact ((contDiffAt_inverse (hCs.contDiffAt ((isOpen_lt continuous_norm
      continuous_const).mem_nhds hz.2)) (hCz z hz.2.le).1).clm_mul
        ((contDiffAt_inverse hT hu).clm_mul contDiffAt_const)).contDiffWithinAt
  have hGu : ∀ z, r₀ < ‖z‖ → ‖z‖ < R → IsUnit (G z) ∧ Commute (G z) (Gauge.mulI d) :=
    fun z hz hzR => by
    obtain ⟨hu, hCJ⟩ := hCz z hzR.le
    have hT := (hΘ z hzR.le).1
    refine ⟨hu.ringInverse.mul (hT.ringInverse.mul hF₀), ?_⟩
    have h1 : Ring.inverse (Θ z) * F₀ * Gauge.mulI d =
        planeStructure J S Θ (s₀, z) * (Ring.inverse (Θ z) * F₀) := by
      rw [mul_assoc, ← hF₀J]
      simp only [planeStructure]
      rw [hx₀ z ((le_max_left _ _).trans hz.le), mul_assoc _ (Θ z), ← mul_assoc (Θ z),
        Ring.mul_inverse_cancel _ hT, one_mul, mul_assoc]
    show Ring.inverse (C (e z)) * (Ring.inverse (Θ z) * F₀) * Gauge.mulI d =
      Gauge.mulI d * (Ring.inverse (C (e z)) * (Ring.inverse (Θ z) * F₀))
    rw [mul_assoc, h1, ← mul_assoc, ← IndexBridge.mul_ringInverse_of_intertwines hu hCJ.symm,
      mul_assoc]
  obtain ⟨k, W, r, ⟨hr, hrR⟩, hW, hG⟩ := exists_ringExtension hr₀0 hr₀R hGs hGu
  refine ⟨k, fun z => C (e z) * W z, hCs.clm_mul fun z hz => (hW z hz).1.contDiffWithinAt,
    fun z hz => ⟨(hCz z (le_of_lt hz)).1.mul (hW z hz).2.1, ?_⟩, r, hrR, fun z hz hzR => ?_⟩
  · rw [← mul_assoc, (hCz z (le_of_lt hz)).2, mul_assoc, ← (hW z hz).2.2.eq, mul_assoc]
  · rw [mul_assoc, mul_assoc, ← hG z hz hzR, ← mul_assoc (C (e z)),
      Ring.mul_inverse_cancel _ (hCz z hzR.le).1, one_mul, ← mul_assoc,
      Ring.mul_inverse_cancel _ (hΘ z hzR.le).1, one_mul]

/-! ### Moving roots to the origin -/

/-- A factor without zeros that moves a root to the origin, far out. -/
theorem exists_rootFactor {R : ℝ} {a : ℂ} (ha : ‖a‖ < R) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ z, g z ≠ 0) ∧
      ∃ ρ < R, ∀ z, ρ < ‖z‖ → g z * (z - a) = z := by
  set u : ℝ := (2 * ‖a‖ + R) / 3 with hu
  set v : ℝ := (‖a‖ + 2 * R) / 3 with hv
  have h0 := norm_nonneg a
  have hau : ‖a‖ < u := by rw [hu]; linarith
  have huv : u < v := by rw [hu, hv]; linarith
  have hvR : v < R := by rw [hv]; linarith
  have hne : ∀ z, (1 : ℂ) - share u v z * (a / z) ≠ 0 := fun z h => by
    rcases le_or_gt ‖z‖ u with hz | hz
    · simp [share_of_le huv hz] at h
    · have h1 : ‖(share u v z : ℂ) * (a / z)‖ < 1 := by
        have hz0 : 0 < ‖z‖ := by linarith
        have hs : ‖share u v z‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (show 0 ≤ share u v z from Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        rw [norm_mul, Complex.norm_real, norm_div]
        refine (mul_le_of_le_one_left (by positivity) hs).trans_lt ?_
        rw [div_lt_one hz0]
        exact hau.trans hz
      rw [← sub_eq_zero.1 h, norm_one] at h1
      exact lt_irrefl _ h1
  refine ⟨fun z => (1 - share u v z * (a / z))⁻¹, contDiff_iff_contDiffAt.2 fun z => ?_,
    fun z => inv_ne_zero (hne z), v, hvR, fun z hz => ?_⟩
  · rcases lt_or_ge ‖z‖ u with hz | hz
    · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      simp [share_of_le huv (le_of_lt hy)]
    · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      exact (contDiffAt_const.sub ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (contDiffAt_share hz0)).mul (contDiffAt_const.mul (contDiffAt_id.inv hz0)))).inv (hne z)
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hza : z - a ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h] at hz
      linarith
    have e : (1 : ℂ) - share u v z * (a / z) = (z - a) / z := by
      rw [share_of_ge huv hz.le, Complex.ofReal_one, one_mul, sub_div, div_self hz0]
    simp only [e]
    rw [inv_div, div_mul_cancel₀ _ hza]

/-- A factor without zeros that moves all the roots of a polynomial to the origin, far out. -/
theorem exists_rootsFactor {R : ℝ} {n : ℕ} {a : Fin n → ℂ} (ha : ∀ k, ‖a k‖ < R) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ z, g z ≠ 0) ∧
      ∃ ρ < R, ∀ z, ρ < ‖z‖ → g z * ∏ k, (z - a k) = z ^ n := by
  choose g hg hg0 ρ hρ hgρ using fun k => exists_rootFactor (ha k)
  obtain ⟨ρ', hρ', hle⟩ : ∃ ρ' < R, ∀ k, ρ k ≤ ρ' := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨R - 1, by linarith, fun k => (h.false k).elim⟩
    · obtain ⟨k, hk⟩ := Finite.exists_max ρ
      exact ⟨ρ k, hρ k, hk⟩
  refine ⟨fun z => ∏ k, g k z, contDiff_prod fun k _ => hg k,
    fun z => Finset.prod_ne_zero_iff.2 fun k _ => hg0 k z, ρ', hρ', fun z hz => ?_⟩
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun k _ => hgρ k z ((hle k).trans_lt hz)]
  simp

end HeegaardFloer.SphereSplicing
