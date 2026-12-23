/-
An isotopy of a disc that lengthens the cap of a round circle into a profile.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ProfileCurve
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.PlanarFit
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy
import Canon.Lemmas.FloerAnalysis.BP.PlaneSeparable

/-!
# Lengthened caps

A round circle that enters the disc over a diameter `[a, b]` from the left and a curve with a
profile that follows it there and turns back further right are carried to one another by an
isotopy with compact support in the open disc.  In the coordinates `x + i u √d / √(1 + u²)` of
the disc, `d = (x - a) (b - x)`, one scales the heights `u` and then moves the abscissas.

## Main results

* `FarFloer.Sutured.exists_supportedFamily_fibreScale`: the scaling of the heights.
* `FarFloer.Sutured.exists_profileShift`: the isotopy of the disc.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric FloerAnalysis FloerAnalysis.HS FarFloer.Signs

noncomputable section

namespace FarFloer.Sutured

/-- **Scaled heights.**  A family with compact support scales the heights below a bound by the
square root of the exponential of a function of the abscissa. -/
theorem exists_supportedFamily_fibreScale {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) {lo hi : ℝ}
    (hLs : ∀ x ∉ Ioo lo hi, L x = 0) (B : ℝ) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily {z : ℂ | z.re ∈ Icc lo hi} Θ ∧
      (∀ z : ℂ, |z.im| ≤ B → Θ 1 z = ⟨z.re, z.im * Real.exp (L z.re / 2)⟩) ∧
      ∀ s, ∀ z : ℂ, L z.re = 0 → Θ s z = z := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |L x| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL.continuous.continuousOn
      (s := Icc lo hi)
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ Ioo lo hi
    · exact (hC x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
    · simp [hLs x hx]
  set μ : ℝ → ℝ := Real.smoothTransition
  have hμ : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ x, |deriv μ x| ≤ C₁ := by
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hμ.continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1)
    refine ⟨max C₁ 0, fun x => ?_⟩
    rcases lt_or_ge x 0 with hx | hx
    · have : μ =ᶠ[𝓝 x] fun _ => 0 :=
        (eventually_lt_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
      simp [this.deriv_eq]
    rcases lt_or_ge 1 x with hx' | hx'
    · have : μ =ᶠ[𝓝 x] fun _ => 1 :=
        (eventually_gt_nhds hx').mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
      simp [this.deriv_eq]
    exact (hC₁ x ⟨hx, hx'⟩).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  -- a slow cutoff
  set K : ℝ := C * C₁ + 1 with hKdef
  have hK : 0 < K := by positivity
  set c : ℝ := Real.log (1 + B ^ 2) with hc
  set β : ℝ → ℝ := fun u => μ ((c - Real.log (1 + u ^ 2)) / K + 1) with hβ
  have hpos : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u => by positivity
  have hβs : ContDiff ℝ ∞ β := hμ.comp (((contDiff_const.sub
    ((contDiff_const.add (contDiff_id.pow 2)).log fun u => (hpos u).ne')).div_const K).add
      contDiff_const)
  have hβ1 : ∀ u, |u| ≤ B → β u = 1 := fun u hu => by
    refine Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (div_nonneg ?_ hK.le))
    have h : u ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2
    exact sub_nonneg.2 (Real.log_le_log (hpos u) (by linarith))
  set M : ℝ := Real.exp (c + K) with hMdef
  have hβ0 : ∀ u, u ∉ Ioo (-M) M → β u = 0 := fun u hu => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [div_add_one hK.ne', div_nonpos_iff]
    refine Or.inr ⟨?_, hK.le⟩
    have hM1 : 1 ≤ M := Real.one_le_exp (by
      have := Real.log_nonneg (show 1 ≤ 1 + B ^ 2 by nlinarith [sq_nonneg B])
      linarith)
    have hu' : M ≤ |u| := by
      by_contra h
      exact hu (abs_lt.1 (not_le.1 h))
    have h : M ≤ 1 + u ^ 2 := by nlinarith [sq_abs u]
    have := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at this
    linarith
  -- the scaling of one height
  set f : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    p.2 * Real.exp (μ p.1.1 * L p.1.2 * β p.2 / 2) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_snd.mul ((((hμ.comp (contDiff_fst.comp contDiff_fst)).mul
    (hL.comp (contDiff_snd.comp contDiff_fst))).mul (hβs.comp contDiff_snd)).div_const 2).exp
  have hfd : ∀ t u, 0 < deriv (fun u => f (t, u)) u := fun t u => by
    have h1 : HasDerivAt β
        (deriv μ ((c - Real.log (1 + u ^ 2)) / K + 1) * (-(2 * u / (1 + u ^ 2)) / K)) u := by
      refine ((hμ.differentiable (by simp) _).hasDerivAt).comp u ?_
      simpa using ((((hasDerivAt_pow 2 u).const_add 1).log (hpos u).ne').const_sub c).div_const K
        |>.add_const 1
    set q := μ t.1 * L t.2 with hq
    have h2 : HasDerivAt (fun u => f (t, u))
        (1 * Real.exp (q * β u / 2) + u * (Real.exp (q * β u / 2) * (q * (deriv μ
          ((c - Real.log (1 + u ^ 2)) / K + 1) * (-(2 * u / (1 + u ^ 2)) / K)) / 2))) u :=
      (hasDerivAt_id' u).fun_mul ((h1.const_mul q).div_const 2).exp
    rw [h2.deriv]
    set e := Real.exp (q * β u / 2)
    set m := deriv μ ((c - Real.log (1 + u ^ 2)) / K + 1)
    have hkey : |q * m * (u ^ 2 / (1 + u ^ 2))| ≤ C * C₁ := by
      rw [abs_mul, abs_mul]
      have hq' : |q| ≤ C := by
        rw [hq, abs_mul]
        refine le_trans (mul_le_mul ?_ (hC _) (abs_nonneg _) zero_le_one) (one_mul C).le
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      calc |q| * |m| * |u ^ 2 / (1 + u ^ 2)| ≤ C * C₁ * 1 := by
            gcongr
            · exact hC₁ _
            · rw [abs_of_nonneg (by positivity), div_le_one (hpos u)]
              linarith
        _ = C * C₁ := mul_one _
    have he : (0 : ℝ) < e := Real.exp_pos _
    have hlt : q * m * (u ^ 2 / (1 + u ^ 2)) < K := by
      linarith [le_abs_self (q * m * (u ^ 2 / (1 + u ^ 2)))]
    calc (0 : ℝ) < e * ((K - q * m * (u ^ 2 / (1 + u ^ 2))) / K) :=
          mul_pos he (div_pos (by linarith) hK)
      _ = _ := by
          field_simp
          ring
  have hfid : ∀ t u, (L t.2 = 0 ∨ u ∉ Ioo (-M) M) → f (t, u) = u := fun t u h => by
    rcases h with h | h
    · simp [hf, h]
    · simp [hf, hβ0 u h]
  have hM : -M ≤ M := by linarith [Real.exp_pos (c + K)]
  have hsurj : ∀ t, Surjective fun u => f (t, u) := fun t w => by
    rcases em (w ∈ Ioo (-M) M) with hw | hw
    · obtain ⟨u, -, hu⟩ := intermediate_value_Icc hM
        ((hfs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          (s := Icc (-M) M))
        (show w ∈ Icc (f (t, -M)) (f (t, M)) by
          rw [hfid t (-M) (Or.inr (by simp)), hfid t M (Or.inr (by simp))]
          exact Ioo_subset_Icc_self hw)
      exact ⟨u, hu⟩
    · exact ⟨w, hfid t w (Or.inr hw)⟩
  obtain ⟨g, hg, hgl, hgr⟩ := Real.exists_contDiff_fibrewise_inverse hfs hfd hsurj
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hsm : ∀ k : (ℝ × ℝ) × ℝ → ℝ, ContDiff ℝ ∞ k →
      ContDiff ℝ ∞ fun p : ℝ × ℂ => e.symm ((e p.2).1, k ((p.1, (e p.2).1), (e p.2).2)) :=
    fun k hk => e.symm.contDiff.comp ((contDiff_fst.comp (e.contDiff.comp contDiff_snd)).prodMk
      (hk.comp ((contDiff_fst.prodMk (contDiff_fst.comp (e.contDiff.comp contDiff_snd))).prodMk
        (contDiff_snd.comp (e.contDiff.comp contDiff_snd)))))
  set Θ : ℝ → ℂ → ℂ := fun s z => e.symm ((e z).1, f ((s, (e z).1), (e z).2)) with hΘ
  set Θ' : ℝ → ℂ → ℂ := fun s z => e.symm ((e z).1, g ((s, (e z).1), (e z).2)) with hΘ'
  refine ⟨Θ, ⟨hsm f hfs, fun z => ?_, ⟨Θ', hsm g hg, fun s z => ⟨?_, ?_⟩⟩,
    (fun p : ℝ × ℝ => e.symm p) '' (Icc lo hi ×ˢ Icc (-M) M),
    (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous, ?_, fun s z hz => ?_⟩,
    fun z hz => ?_, fun s z hz => ?_⟩
  · show e.symm ((e z).1, f ((0, (e z).1), (e z).2)) = z
    simp [hf, μ, Real.smoothTransition.zero]
  · show e.symm ((e (Θ s z)).1, g ((s, (e (Θ s z)).1), (e (Θ s z)).2)) = z
    simp [hΘ, hgl]
  · show e.symm ((e (Θ' s z)).1, f ((s, (e (Θ' s z)).1), (e (Θ' s z)).2)) = z
    simp [hΘ', hgr]
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  · show e.symm ((e z).1, f ((s, (e z).1), (e z).2)) = z
    rw [hfid]
    · simp
    by_contra hin
    rw [not_or, not_not] at hin
    exact hz ⟨e z, ⟨Ioo_subset_Icc_self (by_contra fun h => hin.1 (hLs _ h)),
      Ioo_subset_Icc_self hin.2⟩, by simp⟩
  · show e.symm ((e z).1, f ((1, (e z).1), (e z).2)) = _
    apply Complex.ext <;>
      simp [e, hf, μ, hβ1 _ hz, Real.smoothTransition.one]
  · show e.symm ((e z).1, f ((s, (e z).1), (e z).2)) = z
    rw [hfid _ _ (Or.inl (by simpa [e] using hz))]
    simp

/-- The closed disc over a diameter is where the squared height is at most the product of the
distances to the ends. -/
theorem mem_closedBall_diameter {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    z ∈ closedBall (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) ↔
      z.im ^ 2 ≤ (z.re - a) * (b - z.re) := by
  rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) (by linarith : (0 : ℝ) ≤ (b - a) / 2),
    ← sub_nonpos, ← roundForm_eq_norm, roundForm_eq]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 800000 in
-- the coordinates and the two stages of the isotopy are built in one proof
/-- **A lengthened cap.**  Inside the disc over `[a, b]` an isotopy with compact support carries
the part of the circle over `[l, r₁]` in the disc to that of the curve over `[l, r₂]` with a
profile that follows the circle left of `x₀`, if both are inside the open disc right of `x₀`. -/
theorem exists_profileShift {a b l r₁ r₂ x₀ : ℝ} (hla : l < a) (hax : a < x₀) (h₁ : x₀ < r₁)
    (h₂ : r₁ < r₂) (hb : r₂ < b) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hkpos : ∀ x, 0 < k x)
    (hleft : ∀ x ≤ x₀, (x - l) * (r₂ - x) * k x = (x - l) * (r₁ - x))
    (hin₁ : ∀ x ∈ Icc x₀ r₁, (x - l) * (r₁ - x) < (x - a) * (b - x))
    (hin₂ : ∀ x ∈ Icc x₀ r₂, (x - l) * (r₂ - x) * k x < (x - a) * (b - x)) :
    ∃ (S : Set ℂ) (G : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Sᶜ), IsCompact S ∧
      S ⊆ ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) ∧
      G.map 1 '' (roundCircle l r₁ ∩ closedBall (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2)) =
        range (profileMap k ∘ roundCurve l r₂) ∩
          closedBall (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := by
  classical
  set o : ℂ := (((a + b) / 2 : ℝ) : ℂ)
  set R : ℝ := (b - a) / 2
  set d : ℝ → ℝ := fun x => (x - a) * (b - x) with hd
  set q₀ : ℝ → ℝ := fun x => (x - l) * (r₁ - x) with hq₀
  set q₁ : ℝ → ℝ := fun x => (x - l) * (r₂ - x) * k x with hq₁
  have hds : ContDiff ℝ ∞ d := (contDiff_id.sub contDiff_const).mul
    (contDiff_const.sub contDiff_id)
  have hq₁s : ContDiff ℝ ∞ q₁ := ((contDiff_id.sub contDiff_const).mul
    (contDiff_const.sub contDiff_id)).mul hk
  have hdpos : ∀ x, x ∈ Ioo a b ↔ 0 < d x := fun x => by
    simp only [hd, mem_Ioo]
    refine ⟨fun h => mul_pos (by linarith) (by linarith), fun h => ?_⟩
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h <;> constructor <;> linarith
  -- the movement of the abscissas
  set hi := (r₂ + b) / 2 with hhi
  set κ := min (r₁ - x₀) (hi - r₂) / 2 with hκdef
  have hκ : 0 < κ := by
    have := lt_min (show 0 < r₁ - x₀ by linarith) (show 0 < hi - r₂ by simp only [hhi]; linarith)
    linarith
  have hκ' : 2 * κ ≤ r₁ - x₀ ∧ 2 * κ ≤ hi - r₂ :=
    ⟨by linarith [min_le_left (r₁ - x₀) (hi - r₂)], by linarith [min_le_right (r₁ - x₀) (hi - r₂)]⟩
  obtain ⟨σ, hσ, hσ', hσt, hσfix⟩ := BP.exists_increasing_fix (lo := x₀) (hi := hi)
    (a := r₁ - κ) (b := r₁ + κ) (m := 1) (d := r₂ - r₁) one_pos (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hσx : ∀ x ≤ x₀, σ x = x := fun x hx => hσfix x fun h => by linarith [h.1]
  have hσr : ∀ x ∈ Icc (r₁ - κ) (r₁ + κ), r₂ - σ x = r₁ - x := fun x hx => by
    rw [hσt x hx]; ring
  have hσr₁ : σ r₁ = r₂ := by linarith [hσr r₁ ⟨by linarith, by linarith⟩]
  have hσI : ∀ x ∈ Icc x₀ r₁, σ x ∈ Icc x₀ r₂ := fun x hx =>
    ⟨(hσx x₀ le_rfl).symm.le.trans (hσm.monotone hx.1), (hσm.monotone hx.2).trans hσr₁.le⟩
  -- the ratio of the distances to the right ends
  set e : ℝ → ℝ := fun x => if x = r₁ then 1 else (r₂ - σ x) / (r₁ - x) with he
  have hee : ∀ x, (r₁ - x) * e x = r₂ - σ x := fun x => by
    by_cases hx : x = r₁
    · simp [he, hx, hσr₁]
    · simp only [he, if_neg hx]
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm hx))]
  have hepos : ∀ x, 0 < e x := fun x => by
    by_cases hx : x = r₁
    · simp [he, hx]
    simp only [he, if_neg hx]
    rcases lt_or_gt_of_ne hx with h | h
    · exact div_pos (sub_pos.2 ((hσm h).trans_le hσr₁.le)) (by linarith)
    · exact div_pos_of_neg_of_neg (sub_neg.2 (hσr₁.symm.le.trans_lt (hσm h))) (by linarith)
  have hes : ContDiff ℝ ∞ e := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x = r₁
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds (show r₁ - κ < x by linarith) (show x < r₁ + κ by linarith)]
        with y hy
      by_cases hy' : y = r₁
      · simp [he, hy']
      · simp [he, hy', hσr y hy, sub_ne_zero.2 (Ne.symm hy')]
    · have hf : ContDiffAt ℝ ∞ (fun y => (r₂ - σ y) / (r₁ - y)) x :=
        (contDiffAt_const.sub hσ.contDiffAt).div (contDiffAt_const.sub contDiffAt_id)
          (sub_ne_zero.2 (Ne.symm hx))
      refine hf.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hx] with y hy
      simp [he, hy]
  -- the scale
  set W : Set ℝ := {x | (l < x ∧ 0 < d x - q₀ x) ∧ (l < σ x ∧ 0 < d (σ x) - q₁ (σ x)) ∧
    x ∈ Ioo ((a + x₀) / 2) hi} with hW
  have hWo : IsOpen W := by
    simp only [hW, ofPred_and]
    exact ((isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (hds.continuous.sub (by fun_prop)))).inter
      (((isOpen_lt continuous_const hσ.continuous).inter
        (isOpen_lt continuous_const
          ((hds.continuous.sub hq₁s.continuous).comp hσ.continuous))).inter isOpen_Ioo)
  have hIW : Icc x₀ r₁ ⊆ W := fun x hx =>
    ⟨⟨by linarith [hx.1], sub_pos.2 (hin₁ x hx)⟩,
      ⟨by linarith [(hσI x hx).1], sub_pos.2 (hin₂ _ (hσI x hx))⟩,
      by linarith [hx.1], by simp only [hhi]; linarith [hx.2]⟩
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff (E := ℝ)
    (isCompact_Icc (a := x₀) (b := r₁)) (Z := Wᶜ) hWo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hIW)
  set ρ₀ : ℝ → ℝ := fun x => (x - l) / (d x - q₀ x) with hρ₀
  set ρ₁ : ℝ → ℝ := fun x => (x - l) * k x / (d x - q₁ x) with hρ₁
  have hρpos : ∀ x ∈ W, 0 < e x * ρ₁ (σ x) / ρ₀ x := fun x hx =>
    div_pos (mul_pos (hepos x) (div_pos (mul_pos (by linarith [hx.2.1.1]) (hkpos _)) hx.2.1.2))
      (div_pos (by linarith [hx.1.1]) hx.1.2)
  set L : ℝ → ℝ := fun x => χ x * Real.log (e x * ρ₁ (σ x) / ρ₀ x) with hLdef
  have hLs : ContDiff ℝ ∞ L := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ W
    · refine hχ.contDiffAt.mul (ContDiffAt.log ?_ (hρpos x hx).ne')
      refine (hes.contDiffAt.mul ?_).div ?_ (div_pos (by linarith [hx.1.1]) hx.1.2).ne'
      · exact ((((contDiff_id.sub contDiff_const).mul hk).comp hσ).contDiffAt).div
          ((hds.sub hq₁s).comp hσ).contDiffAt hx.2.1.2.ne'
      · exact (contDiff_id.sub contDiff_const).contDiffAt.div
          (hds.sub ((contDiff_id.sub contDiff_const).mul
            (contDiff_const.sub contDiff_id))).contDiffAt hx.1.2.ne'
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hχ0 x hx).mono fun y hy => by simp [hLdef, hy])
  have hL0 : ∀ x, x ∉ W → L x = 0 := fun x hx => by simp [hLdef, (hχ0 x hx).self_of_nhds]
  have hLx : ∀ x ≤ x₀, L x = 0 := fun x hx => by
    by_cases hxW : x ∈ W
    · have hl0 : 0 < x - l := by linarith [hxW.1.1]
      have hq : q₁ x = q₀ x := hleft x hx
      have hke : e x * k x = 1 := by
        have h := hee x
        rw [hσx x hx] at h
        have h' := hleft x hx
        rw [mul_assoc, ← h] at h'
        have h3 : r₁ - x ≠ 0 := by linarith
        refine mul_right_cancel₀ (mul_ne_zero hl0.ne' h3) ?_
        linear_combination h'
      have h1 : e x * ρ₁ (σ x) / ρ₀ x = 1 := by
        rw [div_eq_one_iff_eq (div_pos hl0 hxW.1.2).ne']
        simp only [hρ₁, hσx x hx, hq, mul_div_assoc']
        rw [show e x * ((x - l) * k x) = (x - l) * (e x * k x) by ring, hke, mul_one]
      simp [hLdef, h1]
    · exact hL0 x hxW
  -- the two stages in the strip
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x₀ r₁)
    (f := fun x => (r₁ - x) * ρ₀ x) (by
      refine (continuousOn_const.sub continuousOn_id).mul
        ((continuousOn_id.sub continuousOn_const).div ?_ fun x hx => (hIW hx).1.2.ne')
      exact (hds.continuous.sub (by fun_prop)).continuousOn)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ (left_mem_Icc.2 h₁.le))
  obtain ⟨Θ₁, hΘ₁, hΘ₁v, hΘ₁z⟩ := exists_supportedFamily_fibreScale hLs
    (lo := (a + x₀) / 2) (hi := hi) (fun x hx => hL0 x fun h => hx h.2.2) (B + 1)
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x₀ r₁)
    (f := fun x => (B + 1) * Real.exp (L x / 2)) (by
      exact (continuous_const.mul (hLs.continuous.div_const 2).rexp).continuousOn)
  obtain ⟨Θ₂, hΘ₂, hΘ₂v, -, hΘ₂z⟩ := BP.exists_supportedFamily_coordinate
    Complex.equivRealProdCLM hσ hσ' (lo := x₀) (hi := hi) (lo' := -(C₂ + 1)) (hi' := C₂ + 1)
    (a := -C₂) (b := C₂) (by simp only [hhi]; linarith) hσfix (by linarith) (by linarith)
    (O := {z : ℂ | z.re ∈ Icc ((a + x₀) / 2) hi})
    fun z hz _ => ⟨(by linarith : (a + x₀) / 2 ≤ x₀).trans hz.1, hz.2⟩
  set Θ : ℝ → ℂ → ℂ := fun s z => Θ₂ s (Θ₁ s z)
  obtain ⟨h3, h4, h5, C, hC, hCs, hCfix⟩ := hΘ₂.comp hΘ₁
  set V : Set ℂ := {z | z.re ∈ Ioo a b}
  have hV : IsOpen V := isOpen_Ioo.preimage Complex.continuous_re
  have hCV : C ⊆ V := fun z hz =>
    ⟨(by linarith : a < (a + x₀) / 2).trans_le (hCs hz).1,
      (hCs hz).2.trans_lt (by simp only [hhi]; linarith)⟩
  have hfixΘ : ∀ z : ℂ, z.re ≤ x₀ → Θ 1 z = z := fun z hz => by
    show Θ₂ 1 (Θ₁ 1 z) = z
    rw [hΘ₁z 1 z (hLx _ hz), hΘ₂z 1 z (Or.inl fun h => ?_)]
    simp at h
    linarith [h.1]
  obtain ⟨G₀, hG₀⟩ := BP.IsDisc.exists_ambientIsotopy (ψ := (id : ℂ → ℂ)) (O := univ) (U := C)
    ⟨isOpen_univ, contMDiffOn_id, injOn_id _, fun z _ => by
      rw [mfderiv_id]
      exact lt_of_lt_of_eq one_pos (LinearMap.det_id (M := ℂ) (A := ℝ)).symm⟩
    (subset_univ _) ⟨h3, h4, h5, C, hC, subset_rfl, hCfix⟩
  -- the coordinates of the disc
  set Q : ℂ → ℂ := fun z => ⟨z.re, z.im * √(d z.re) / √(1 + z.im ^ 2)⟩ with hQ
  set Rv : ℂ → ℂ := fun w => ⟨w.re, w.im / √(d w.re - w.im ^ 2)⟩ with hRv
  have hQd : ∀ z ∈ V, d z.re - (Q z).im ^ 2 = d z.re / (1 + z.im ^ 2) := fun z hz => by
    have h1 : (0 : ℝ) < 1 + z.im ^ 2 := by positivity
    simp only [hQ, div_pow, mul_pow, Real.sq_sqrt ((hdpos _).1 hz).le, Real.sq_sqrt h1.le]
    field_simp
    ring
  have hRQ : ∀ z ∈ V, Rv (Q z) = z := fun z hz => by
    refine Complex.ext rfl ?_
    show (Q z).im / √(d z.re - (Q z).im ^ 2) = z.im
    rw [hQd z hz, Real.sqrt_div ((hdpos _).1 hz).le]
    show z.im * √(d z.re) / √(1 + z.im ^ 2) / (√(d z.re) / √(1 + z.im ^ 2)) = z.im
    have h1 := (Real.sqrt_pos.2 ((hdpos _).1 hz)).ne'
    have h2 : √(1 + z.im ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  have hpack : ∀ {u : ℂ → ℝ} {s : Set ℂ}, ContDiffOn ℝ ∞ u s →
      ContDiffOn ℝ ∞ (fun z : ℂ => (⟨z.re, u z⟩ : ℂ)) s := fun {u s} hu =>
    Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      (Complex.reCLM.contDiff.contDiffOn.prodMk hu)
  have hQs : ContDiffOn ℝ ∞ Q V := hpack <|
    (Complex.imCLM.contDiff.contDiffOn.mul
      ((hds.comp Complex.reCLM.contDiff).contDiffOn.sqrt fun z hz => ((hdpos _).1 hz).ne')).div
      ((contDiff_const.add (Complex.imCLM.contDiff.pow 2)).sqrt
        fun z => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).contDiffOn
      fun z _ => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne'
  have hQder : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z) := fun z hz => by
    rw [mfderiv_eq_fderiv]
    have hw : 0 < d (Q z).re - (Q z).im ^ 2 :=
      lt_of_lt_of_eq (div_pos ((hdpos _).1 hz) (by positivity)) (hQd z hz).symm
    have h1 : DifferentiableAt ℝ Rv (Q z) := by
      have : ContDiffOn ℝ ∞ Rv {w | 0 < d w.re - w.im ^ 2} := hpack <|
        Complex.imCLM.contDiff.contDiffOn.div
          (((hds.comp Complex.reCLM.contDiff).sub (Complex.imCLM.contDiff.pow 2)).contDiffOn.sqrt
            fun w hw => ne_of_gt hw) fun w hw => (Real.sqrt_pos.2 hw).ne'
      exact (this.differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hw)
    have h2 : DifferentiableAt ℝ Q z := (hQs.differentiableOn (by simp)).differentiableAt
      (hV.mem_nhds hz)
    have h3 : fderiv ℝ (Rv ∘ Q) z = ContinuousLinearMap.id ℝ ℂ := by
      rw [(show (Rv ∘ Q) =ᶠ[𝓝 z] id from (hV.eventually_mem hz).mono hRQ).fderiv_eq, fderiv_id]
    rw [fderiv_comp z h1 h2] at h3
    exact fun v w hvw => (congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h3).symm.trans
      ((congrArg (fderiv ℝ Rv (Q z)) hvw).trans (congrArg (fun T : ℂ →L[ℝ] ℂ => T w) h3))
  obtain ⟨G, hG⟩ := exists_imageIsotopy hV (fun x hx y hy h => by rw [← hRQ x hx, h, hRQ y hy])
    hQs.contMDiffOn hQder hC hCV
    { G₀ with map_eq_self := fun t z hz => G₀.map_eq_self t z (by rwa [image_id]) }
  have hball : ∀ z ∈ V, Q z ∈ ball o R := fun z hz => by
    rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) (by simp only [R]; linarith),
      ← sub_neg, ← roundForm_eq_norm, roundForm_eq]
    have hp := (div_pos ((hdpos _).1 hz) (show (0 : ℝ) < 1 + z.im ^ 2 by positivity))
    rw [← hQd z hz] at hp
    show (z.re - a) * (z.re - b) + (Q z).im ^ 2 < 0
    simp only [hd] at hp
    linarith
  have hS : Q '' C ⊆ ball o R := image_subset_iff.2 fun z hz => hball z (hCV hz)
  refine ⟨Q '' C, G, hC.image_of_continuousOn (hQs.continuousOn.mono hCV), hS, ?_⟩
  have hab : a < b := by linarith
  have hl1 : l < r₁ := by linarith
  have hl2 : l < r₂ := by linarith
  have hJ : ∀ z, z ∈ roundCircle l r₁ ↔ z.im ^ 2 = q₀ z.re := fun z => by
    show roundForm l r₁ z = 0 ↔ _
    rw [roundForm_eq]
    constructor <;> intro h <;> simp only [hq₀] at * <;> linarith
  have hJI : ∀ z, z ∈ roundCircle l r₁ → z.re ∈ Icc l r₁ := fun z hz => by
    have h := (hJ z).1 hz
    simp only [hq₀] at h
    constructor <;> nlinarith [sq_nonneg z.im]
  have hT : ∀ z, z ∈ range (profileMap k ∘ roundCurve l r₂) ↔
      z.re ∈ Icc l r₂ ∧ z.im ^ 2 = q₁ z.re :=
    mem_range_profileCurve_iff hl2 fun x _ => hkpos x
  -- left of the junction nothing moves
  have hQsurj : ∀ z, z.im ^ 2 < d z.re → Rv z ∈ V ∧ Q (Rv z) = z := fun z hz => by
    have h0 : 0 < d z.re - z.im ^ 2 := by linarith
    have hv : Rv z ∈ V := (hdpos _).2 (by nlinarith [sq_nonneg z.im])
    refine ⟨hv, Complex.ext rfl ?_⟩
    show z.im / √(d z.re - z.im ^ 2) * √(d z.re) / √(1 + (z.im / √(d z.re - z.im ^ 2)) ^ 2) = z.im
    rw [div_pow, Real.sq_sqrt h0.le, one_add_div h0.ne', sub_add_cancel,
      Real.sqrt_div' _ h0.le]
    have := (Real.sqrt_pos.2 h0).ne'
    have := (Real.sqrt_pos.2 (show 0 < d z.re by nlinarith [sq_nonneg z.im])).ne'
    field_simp
  have hG1 : ∀ w ∈ V, G.map 1 (Q w) = Q (Θ 1 w) := fun w hw =>
    (hG 1 w hw).trans (congrArg Q (hG₀ 1 w trivial))
  have hfix : ∀ z : ℂ, z.re ≤ x₀ → G.map 1 z = z := fun z hz => by
    by_cases hzb : z ∈ ball o R
    · obtain ⟨hv, hQz⟩ := hQsurj z (by
        rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) (by simp only [R]; linarith),
          ← sub_neg, ← roundForm_eq_norm, roundForm_eq] at hzb
        simp only [hd]
        linarith)
      rw [← hQz, hG1 _ hv, hfixΘ]
      exact hz
    · exact G.map_eq_self 1 z fun h => hzb (hS h)
  -- right of it the strip coordinates match
  have hmid : ∀ x ∈ Icc x₀ r₁, ∀ u : ℝ, u ^ 2 = (r₁ - x) * ρ₀ x →
      (⟨x, u⟩ : ℂ) ∈ V ∧ G.map 1 (Q ⟨x, u⟩) = Q ⟨σ x, u * Real.exp (L x / 2)⟩ ∧
        (u * Real.exp (L x / 2)) ^ 2 = (r₂ - σ x) * ρ₁ (σ x) := fun x hx u hu => by
    have hxV : (⟨x, u⟩ : ℂ) ∈ V :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb1 : |u| ≤ B + 1 := by
      have := (abs_le.1 (hB x hx)).2
      have h0 : u ^ 2 ≤ (B + 1) ^ 2 := by nlinarith
      exact abs_le_of_sq_le_sq h0 (by linarith)
    have hb2 : u * Real.exp (L x / 2) ∈ Icc (-C₂) C₂ := by
      refine abs_le.1 (le_trans ?_ ((le_abs_self _).trans (hC₂ x hx)))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hb1 (Real.exp_pos _).le
    have hexp : Real.exp (L x / 2) ^ 2 = e x * ρ₁ (σ x) / ρ₀ x := by
      rw [sq, ← Real.exp_add, add_halves, hLdef]
      simp only [(hχ1 x hx).self_of_nhds, one_mul]
      exact Real.exp_log (hρpos x (hIW hx))
    refine ⟨hxV, ?_, ?_⟩
    · rw [hG1 _ hxV]
      congr 1
      show Θ₂ 1 (Θ₁ 1 _) = _
      rw [hΘ₁v _ hb1]
      exact Complex.equivRealProdCLM.injective (hΘ₂v _ hb2)
    · have hρ : ρ₀ x ≠ 0 := (div_pos (by linarith [(hIW hx).1.1]) (hIW hx).1.2).ne'
      rw [mul_pow, hexp, hu, ← hee x]
      field_simp
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨hzJ, hzb⟩, rfl⟩
    have hzI := hJI z hzJ
    rcases le_or_gt z.re x₀ with hzx | hzx
    · rw [hfix z hzx]
      exact ⟨(hT z).2 ⟨⟨hzI.1, by linarith⟩, ((hJ z).1 hzJ).trans (hleft _ hzx).symm⟩, hzb⟩
    have hx : z.re ∈ Icc x₀ r₁ := ⟨hzx.le, hzI.2⟩
    have hlt : z.im ^ 2 < d z.re := ((hJ z).1 hzJ).trans_lt (hin₁ _ hx)
    obtain ⟨hv, hQz⟩ := hQsurj z hlt
    have hu : (Rv z).im ^ 2 = (r₁ - z.re) * ρ₀ z.re := by
      show (z.im / √(d z.re - z.im ^ 2)) ^ 2 = _
      rw [div_pow, Real.sq_sqrt (by linarith), (hJ z).1 hzJ]
      simp only [hρ₀, hq₀]
      ring
    obtain ⟨-, hGz, hu'⟩ := hmid z.re hx _ hu
    rw [show (⟨z.re, (Rv z).im⟩ : ℂ) = Rv z from rfl, hQz] at hGz
    rw [hGz]
    obtain ⟨hY₀, hY₁⟩ := hσI _ hx
    have hY : (⟨σ z.re, (Rv z).im * Real.exp (L z.re / 2)⟩ : ℂ) ∈ V :=
      ⟨by linarith, by linarith⟩
    refine ⟨(hT _).2 ⟨⟨by show l ≤ σ z.re; linarith, hY₁⟩, ?_⟩, ball_subset_closedBall (hball _ hY)⟩
    show ((Rv z).im * Real.exp (L z.re / 2) * √(d (σ z.re)) /
      √(1 + ((Rv z).im * Real.exp (L z.re / 2)) ^ 2)) ^ 2 = q₁ (σ z.re)
    have hp := sub_pos.2 (hin₂ _ ⟨hY₀, hY₁⟩)
    have hdY := ((hdpos _).1 hY).le
    rw [div_pow, mul_pow, Real.sq_sqrt hdY, Real.sq_sqrt (by positivity), hu']
    simp only [hρ₁]
    have e1 : 1 + (r₂ - σ z.re) * ((σ z.re - l) * k (σ z.re) / (d (σ z.re) - q₁ (σ z.re))) =
        d (σ z.re) / (d (σ z.re) - q₁ (σ z.re)) := by
      have h : d (σ z.re) - q₁ (σ z.re) ≠ 0 := hp.ne'
      rw [eq_div_iff h, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h]
      simp only [hq₁]
      ring
    rw [e1]
    have hne : d (σ z.re) - q₁ (σ z.re) ≠ 0 := hp.ne'
    have hne' : d (σ z.re) ≠ 0 := ((hdpos _).1 hY).ne'
    field_simp
    simp only [hq₁]
    ring
  · rintro w ⟨hwT, hwb⟩
    obtain ⟨hwI, hwq⟩ := (hT w).1 hwT
    rcases le_or_gt w.re x₀ with hwx | hwx
    · exact ⟨w, ⟨(hJ w).2 (hwq.trans (hleft _ hwx)), hwb⟩, hfix w hwx⟩
    have hY : w.re ∈ Icc x₀ r₂ := ⟨hwx.le, hwI.2⟩
    obtain ⟨x, hx, hσe⟩ := intermediate_value_Icc h₁.le hσ.continuous.continuousOn
      (show w.re ∈ Icc (σ x₀) (σ r₁) by rwa [hσx x₀ le_rfl, hσr₁])
    have hlt : w.im ^ 2 < d w.re := hwq.trans_lt (hin₂ _ hY)
    obtain ⟨hv, hQw⟩ := hQsurj w hlt
    set E := Real.exp (L x / 2)
    set u := (Rv w).im / E
    have hp := sub_pos.2 (hin₁ x hx)
    have hx0 : 0 < x - l := by linarith [hx.1]
    have hu : u ^ 2 = (r₁ - x) * ρ₀ x := by
      have hw' : (Rv w).im ^ 2 = (r₂ - σ x) * ρ₁ (σ x) := by
        show (w.im / √(d w.re - w.im ^ 2)) ^ 2 = _
        rw [div_pow, Real.sq_sqrt (by linarith), hwq, hσe]
        simp only [hρ₁, hq₁]
        ring
      have hexp : E ^ 2 = e x * ρ₁ (σ x) / ρ₀ x := by
        rw [sq, ← Real.exp_add, add_halves, hLdef]
        simp only [(hχ1 x hx).self_of_nhds, one_mul]
        exact Real.exp_log (hρpos x (hIW hx))
      have hρ : ρ₀ x ≠ 0 := (div_pos hx0 (hIW hx).1.2).ne'
      have hρ' : ρ₁ (σ x) ≠ 0 :=
        (div_pos (mul_pos (by linarith [(hσI x hx).1]) (hkpos _)) (hIW hx).2.1.2).ne'
      have he0 := (hepos x).ne'
      rw [div_pow, hw', hexp, ← hee x]
      field_simp
    obtain ⟨hxV, hGx, -⟩ := hmid x hx u hu
    refine ⟨Q ⟨x, u⟩, ⟨(hJ _).2 ?_, ball_subset_closedBall (hball _ hxV)⟩, ?_⟩
    · show (u * √(d x) / √(1 + u ^ 2)) ^ 2 = q₀ x
      have hdx := ((hdpos x).1 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      rw [div_pow, mul_pow, Real.sq_sqrt hdx.le, Real.sq_sqrt (by positivity), hu]
      have hne : d x - q₀ x ≠ 0 := hp.ne'
      have e1 : 1 + (r₁ - x) * ρ₀ x = d x / (d x - q₀ x) := by
        simp only [hρ₀]
        field_simp
        simp only [hq₀]
        ring
      rw [e1]
      simp only [hρ₀]
      have := hdx.ne'
      field_simp
      simp only [hq₀]
      ring
    · rw [hGx, show u * Real.exp (L x / 2) = (Rv w).im from
        div_mul_cancel₀ _ (Real.exp_pos _).ne', hσe]
      exact hQw

end FarFloer.Sutured

end
