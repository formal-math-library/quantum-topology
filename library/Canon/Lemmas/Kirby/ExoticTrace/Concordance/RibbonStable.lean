/-
Slightly tilted copies of a ribbon disc are ribbon.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.HandlePieces
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.RibbonCentre

/-!
# Tilted copies of a ribbon disc

The copy of the core of a thickened disc with second coordinate `τ ‖z‖ (z/‖z‖)ⁿ b` is the curve
that the middle coordinates of a pushed handle follow.  If the core is ribbon, so is the copy for
small `τ`: near the centre and near the sphere the squared radius is a multiple of that of the
parameter, and in between being ribbon is an open condition on the first two derivatives.

## Main results

* `Kirby.ExoticTrace.isRibbonAt_of_norm_sq_eq`: multiples of the squared parameter.
* `Kirby.ExoticTrace.exists_width_isRibbonAt`: the tilted copies.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {Δ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}

/-- The point over `z` of the copy of the core tilted by `τ` in the direction `b`. -/
def tilt (τ : ℝ) (n : ℤ) (b z : ℂ) : ℂ × ℂ := (z, ((τ * ‖z‖ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) ^ n * b)

/-- The middle coordinates follow tilted copies. -/
theorem spun_eq_tilt (s δ : ℝ) (n : ℤ) (q : ℂ × ℂ) :
    spun s δ n q = tilt δ n q.2 ((s / depth s ‖q.1‖ / ‖q.1‖) • q.1) := rfl

/-- The length of the second coordinate of a tilted copy. -/
theorem norm_tilt_snd (τ : ℝ) (n : ℤ) (b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ‖(tilt τ n b z).2‖ = |τ| * ‖z‖ * ‖b‖ := by
  simp only [tilt, norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.2 hz), one_zpow, mul_one]

/-- The tilted copies depend smoothly on the tilt and the parameter. -/
theorem contDiffAt_tilt (n : ℤ) (b : ℂ) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => tilt x.1 n b x.2) p := by
  have hn : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => ‖x.2‖) p := contDiffAt_snd.norm ℝ hp
  have hu : p.2 / (‖p.2‖ : ℂ) ≠ 0 :=
    div_ne_zero hp (by exact_mod_cast norm_ne_zero_iff.2 hp)
  refine contDiffAt_snd.prodMk (((Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (contDiffAt_fst.mul hn)).mul ?_).mul contDiffAt_const)
  refine ContDiffAt.comp (g := fun x : ℂ => x ^ n) p
    (((analyticAt_id (𝕜 := ℂ)).zpow hu).contDiffAt.restrict_scalars ℝ) ?_
  exact contDiffAt_snd.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hn).inv
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)))

/-- Where the squared radius is a multiple of that of the parameter it is not critical. -/
theorem isRibbonAt_of_norm_sq_eq {d : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} {c : ℝ} (hc : c ≠ 0)
    (hz : z ≠ 0) (h : ∀ᶠ y in 𝓝 z, ‖d y‖ ^ 2 = c * ‖y‖ ^ 2) : IsRibbonAt d z := fun h0 => by
  have e : fderiv ℝ (fun y => c * ‖y‖ ^ 2) z = 0 := (Filter.EventuallyEq.fderiv_eq h).symm.trans h0
  have e' : HasFDerivAt (fun y : ℂ => c * ‖y‖ ^ 2) _ z := (hasFDerivAt_id z).norm_sq.const_mul c
  rw [e'.fderiv] at e
  have hzz := DFunLike.congr_fun e z
  simp [hc, hz] at hzz

/-- Along a compact set without `0` being ribbon is stable under small tilts. -/
theorem exists_tilt_isRibbonAt_of_isCompact (hΔ : ContDiff ℝ ∞ Δ) (n : ℤ) (b : ℂ) {C : Set ℂ}
    (hC : IsCompact C) (hC0 : ∀ z ∈ C, z ≠ 0)
    (hrib : ∀ z ∈ C, IsRibbonAt (fun y => Δ (y, 0)) z) :
    ∃ τ₀ > 0, ∀ τ, |τ| ≤ τ₀ → ∀ z ∈ C, IsRibbonAt (fun y => Δ (tilt τ n b y)) z := by
  set U : Set (ℝ × ℂ) := {p | p.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage continuous_snd
  set G : ℝ × ℂ → ℝ := fun p => ‖Δ (tilt p.1 n b p.2)‖ ^ 2
  have hG : ContDiffOn ℝ ∞ G U := fun p hp =>
    ((hΔ.contDiffAt.comp p (contDiffAt_tilt n b hp)).norm_sq ℝ).contDiffWithinAt
  -- the derivatives in the parameter
  set R : (ℝ × ℂ →L[ℝ] ℝ) →L[ℝ] ℂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ ℂ (ℝ × ℂ) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ ℂ)
  set P : ℝ × ℂ → ℂ →L[ℝ] ℝ := fun p => R (fderiv ℝ G p)
  have hP : ContDiffOn ℝ ∞ P U :=
    R.contDiff.comp_contDiffOn (hG.fderiv_of_isOpen hU (by simp))
  have hD : ∀ p ∈ U, fderiv ℝ (fun y => G (p.1, y)) p.2 = P p := fun p hp => by
    have h : HasFDerivAt (fun y => G (p.1, y))
        ((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) p.2 :=
      HasFDerivAt.comp (g := G) p.2
        ((hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact h.fderiv
  set Q : ℝ × ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun p =>
    (fderiv ℝ P p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hQ : ContinuousOn Q U :=
    (hP.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const
  have hH : ∀ p ∈ U, fderiv ℝ (fderiv ℝ fun y => G (p.1, y)) p.2 = Q p := fun p hp => by
    have he : fderiv ℝ (fun y => G (p.1, y)) =ᶠ[𝓝 p.2] fun y => P (p.1, y) := by
      filter_upwards [isOpen_ne.mem_nhds hp] with y hy using hD (p.1, y) hy
    rw [he.fderiv_eq]
    exact (((hP.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  -- being ribbon is open
  set V : Set (ℝ × ℂ) := (U ∩ P ⁻¹' {0}ᶜ) ∪ (U ∩ Q ⁻¹' ({L | Injective L} ∩
    ⋃ v : ℂ, {L | 0 < L v v}))
  have hV : IsOpen V := (hP.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton).union
    (hQ.isOpen_inter_preimage hU (ContinuousLinearMap.isOpen_injective.inter
      (isOpen_iUnion fun v => isOpen_lt continuous_const (by fun_prop))))
  have hVr : ∀ p ∈ V, IsRibbonAt (fun y => Δ (tilt p.1 n b y)) p.2 := by
    rintro p (⟨hp, hP0⟩ | ⟨hp, hi, hv⟩) hc
    · exact absurd ((hD p hp).symm.trans hc) hP0
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hv
      rw [hH p hp]
      exact ⟨hi, v, hv⟩
  have h0 : ∀ z ∈ C, ((0 : ℝ), z) ∈ V := fun z hz => by
    have hp : ((0 : ℝ), z) ∈ U := hC0 z hz
    by_cases hP0 : P (0, z) = 0
    · have e : (fun y => G (0, y)) = fun y => ‖Δ (y, 0)‖ ^ 2 := by
        funext y
        simp [G, tilt]
      obtain ⟨hi, v, hv⟩ := hrib z hz (by rw [← e]; exact (hD _ hp).trans hP0)
      rw [← e, hH _ hp] at hi hv
      exact Or.inr ⟨hp, hi, mem_iUnion.2 ⟨v, hv⟩⟩
    · exact Or.inl ⟨hp, hP0⟩
  obtain ⟨u, v, hu, -, h0u, hCv, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) hC hV
      (fun p hp => by rw [show p = (0, p.2) from Prod.ext hp.1 rfl]; exact h0 _ hp.2)
  obtain ⟨r, hr, hru⟩ := nhds_basis_closedBall.mem_iff.1 (hu.mem_nhds (h0u rfl))
  exact ⟨r, hr, fun τ hτ z hz => hVr (τ, z) (huv ⟨hru (by simpa using hτ), hCv hz⟩)⟩

/-- **Slightly tilted copies of a ribbon disc are ribbon.** -/
theorem exists_width_isRibbonAt (T : Knot.Tube K) (hΔ : ContDiff ℝ ∞ Δ) {ε : ℝ} (hε : 0 < ε)
    (hrim : ∀ z b, |‖z‖ - 1| ≤ ε → ‖b‖ ≤ ε → Δ (z, b) = radialTube T (z, b))
    (hcen : ∀ z b, ‖z‖ ≤ ε → ‖b‖ ≤ ε → Δ (z, b) = toR4 (z, b))
    (hrib : ∀ z, z ≠ 0 → ‖z‖ < 1 → IsRibbonAt (fun y => Δ (y, 0)) z) (n : ℤ) {b : ℂ}
    (hb : ‖b‖ ≤ 1) :
    ∃ τ₀ > 0, ∀ τ, |τ| ≤ τ₀ → ∀ z, z ≠ 0 → ‖z‖ < 1 →
      IsRibbonAt (fun y => Δ (tilt τ n b y)) z := by
  obtain ⟨τ₁, hτ₁, hmid⟩ := exists_tilt_isRibbonAt_of_isCompact hΔ n b
    ((isCompact_closedBall (0 : ℂ) (1 - ε)).inter_right
      (isClosed_le continuous_const continuous_norm : IsClosed {z : ℂ | ε ≤ ‖z‖}))
    (fun z hz h => by rw [h] at hz; simp at hz; linarith [hz.2])
    (fun z hz => hrib z (fun h => by rw [h] at hz; simp at hz; linarith [hz.2])
      ((mem_closedBall_zero_iff.1 hz.1).trans_lt (by linarith)))
  refine ⟨min τ₁ (ε / 2), lt_min hτ₁ (by linarith), fun τ hτ z hz hz1 => ?_⟩
  obtain ⟨hτ1, hτε⟩ := le_min_iff.1 hτ
  have hsmall : ∀ y : ℂ, y ≠ 0 → ‖y‖ < 2 → ‖(tilt τ n b y).2‖ ≤ ε := fun y hy hy2 => by
    rw [norm_tilt_snd τ n b hy]
    calc |τ| * ‖y‖ * ‖b‖ ≤ |τ| * ‖y‖ * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ ε := by nlinarith [abs_nonneg τ, norm_nonneg y]
  have hne : ∀ᶠ y in 𝓝 z, y ≠ 0 ∧ ‖y‖ < 2 :=
    Eventually.and (isOpen_ne.mem_nhds hz)
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (show ‖z‖ < 2 by linarith))
  rcases lt_or_ge ‖z‖ ε with h | h
  · refine isRibbonAt_of_norm_sq_eq (c := 1 + |τ| ^ 2 * ‖b‖ ^ 2) (by positivity) hz ?_
    filter_upwards [hne, continuous_norm.continuousAt.eventually_lt continuousAt_const h] with y
      ⟨hy, hy2⟩ hyε
    rw [show tilt τ n b y = (y, (tilt τ n b y).2) from rfl, hcen y _ hyε.le (hsmall y hy hy2),
      norm_toR4_sq, norm_tilt_snd τ n b hy]
    ring
  rcases le_or_gt ‖z‖ (1 - ε) with h' | h'
  · exact hmid τ hτ1 z ⟨mem_closedBall_zero_iff.2 h', h⟩
  · refine isRibbonAt_of_norm_sq_eq one_ne_zero hz ?_
    filter_upwards [hne, (continuous_norm.sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (show |‖z‖ - 1| < ε by rw [abs_lt]; constructor <;> linarith)] with y
      ⟨hy, hy2⟩ hyr
    rw [show tilt τ n b y = (y, (tilt τ n b y).2) from rfl, hrim y _ hyr.le (hsmall y hy hy2),
      radialTube, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one, one_mul]

end Kirby.ExoticTrace

end
