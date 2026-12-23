/-
Paths which take longer and operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried

/-!
# Paths which take longer

If the unit of time is changed, Green operators become Green operators, and the operators `1 + b R`
with their coherent signs become such operators with the same limits.

## Main definitions

* `FurtherProofs.InstantonKnot.dilatedPath`: a path which takes longer.
* `FurtherProofs.InstantonKnot.dilatedOperator`: the operators on these paths.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.dilated`: **Green operators** for another unit of time.
* `FurtherProofs.InstantonKnot.IsGreenLine.dilated`: **coherent signs** for another unit of time.
-/

open scoped BoundedContinuousFunction
open Filter Set MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Reparametrised

variable {ι ι' 𝓛 : Type*} {l : Filter ι} {l' : Filter ι'} {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
  {σ : 𝓛 → 𝓛 → BorderFunction E F}

/-- The places of the cuts may be given by other parameters. -/
theorem IsSignedLine.comp_tendsto (h : IsSignedLine l Y 𝒟 σ) {φ : ι' → ι} (hφ : Tendsto φ l' l) :
    IsSignedLine l' (fun i j => Y (φ i) (φ j)) 𝒟 σ where
  isGlueing r s t := by
    filter_upwards [hφ.eventually (h.isGlueing r s t)] with i hi
    obtain ⟨c, hc⟩ := hi.isExhausting.exists_isBoundedBy
    exact ⟨⟨⟨c, hφ.eventually hc⟩, fun w => (hi.isExhausting.tendsto_glueF w).comp hφ,
      fun ψ => (hi.isExhausting.tendsto_comp ψ).comp hφ⟩, hi.whole, hi.first, hi.second,
        fun h₁ h₂ hε => hφ.eventually (hi.exists_isSplit h₁ h₂ hε)⟩
  orients := h.orients
  multiplies r s t := by
    filter_upwards [hφ.eventually (h.multiplies r s t)] with i hi
    intro p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂
    obtain ⟨ε, hε, h1⟩ := hi S₁ S₂ h₁ h₂ i₁ i₂
    exact ⟨ε, hε, hφ.eventually h1⟩

end Reparametrised

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c : ℝ}

private theorem memLp_dilated (hc : 0 < c) (f : SquarePaths H) :
    MemLp (fun t => (√c)⁻¹ • f (t / c)) 2 volume := by
  have h1 : AEStronglyMeasurable (fun t => f (t / c)) volume :=
    ((Lp.stronglyMeasurable f).comp_measurable (by fun_prop)).aestronglyMeasurable
  have h2 := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1
    (Lp.memLp f)).comp_div hc.ne'
  exact ((memLp_two_iff_integrable_sq_norm h1).2 h2).const_smul _

private theorem ae_div (hc : 0 < c) {p : ℝ → Prop} (h : ∀ᵐ t, p t) : ∀ᵐ t, p (t / c) := by
  have h1 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc.ne')).ae h
  filter_upwards [h1] with t ht
  rwa [div_eq_inv_mul]

/-- A path which takes `c` times as long. It is divided by `√c`, so that the norm is the same. -/
def dilatedPath (hc : 0 < c) : SquarePaths H ≃ₗᵢ[ℝ] SquarePaths H :=
  have h1 {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (h : c' * c = 1) (f : SquarePaths H) :
      (memLp_dilated hc' ((memLp_dilated hc f).toLp _)).toLp _ = f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_dilated hc' ((memLp_dilated hc f).toLp _)).coeFn_toLp,
      ae_div hc' (memLp_dilated hc f).coeFn_toLp] with t h1 h2
    rw [h1, h2, smul_smul, ← mul_inv, ← Real.sqrt_mul hc'.le, h, Real.sqrt_one, inv_one, one_smul,
      div_div, h, div_one]
  { toFun f := (memLp_dilated hc f).toLp _
    invFun f := (memLp_dilated (inv_pos.2 hc) f).toLp _
    map_add' f g := by
      refine Lp.ext ?_
      filter_upwards [(memLp_dilated hc (f + g)).coeFn_toLp, (memLp_dilated hc f).coeFn_toLp,
        (memLp_dilated hc g).coeFn_toLp, Lp.coeFn_add ((memLp_dilated hc f).toLp _)
          ((memLp_dilated hc g).toLp _), ae_div hc (Lp.coeFn_add f g)] with t h1 h2 h3 h4 h5
      rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]
    map_smul' a f := by
      refine Lp.ext ?_
      filter_upwards [(memLp_dilated hc (a • f)).coeFn_toLp, (memLp_dilated hc f).coeFn_toLp,
        Lp.coeFn_smul a ((memLp_dilated hc f).toLp _), ae_div hc (Lp.coeFn_smul a f)]
        with t h1 h2 h3 h4
      rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_comm]
    left_inv := h1 hc (inv_pos.2 hc) (inv_mul_cancel₀ hc.ne')
    right_inv := h1 (inv_pos.2 hc) hc (mul_inv_cancel₀ hc.ne')
    norm_map' f := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      have h2 : ∫ t, inner ℝ ((memLp_dilated hc f).toLp _ t) ((memLp_dilated hc f).toLp _ t) =
          ∫ t, c⁻¹ * inner ℝ (f (t / c)) (f (t / c)) := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_dilated hc f).coeFn_toLp] with t h1
        rw [h1, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hc.le]
      refine h2.trans ?_
      rw [integral_const_mul, Measure.integral_comp_div (fun t => inner ℝ (f t) (f t)), smul_eq_mul,
        abs_of_pos hc, inv_mul_cancel_left₀ hc.ne'] }

theorem coeFn_dilatedPath (hc : 0 < c) (f : SquarePaths H) :
    dilatedPath hc f =ᵐ[volume] fun t => (√c)⁻¹ • f (t / c) :=
  (memLp_dilated hc f).coeFn_toLp

theorem coeFn_dilatedPath_symm (hc : 0 < c) (f : SquarePaths H) :
    (dilatedPath hc).symm f =ᵐ[volume] fun t => √c • f (c * t) := by
  have h1 : (dilatedPath hc).symm f = dilatedPath (inv_pos.2 hc) f := rfl
  rw [h1]
  filter_upwards [coeFn_dilatedPath (inv_pos.2 hc) f] with t h2
  rw [h2, Real.sqrt_inv, inv_inv, div_inv_eq_mul, mul_comm]

/-- Paths which take longer are cut at a later time. -/
theorem dilatedPath_cutPath (hc : 0 < c) {θ θ' : ℝ →ᵇ ℝ} {a a' : ℝ} (h : ∀ t, θ' t = θ (t / c))
    (ha : a' = c * a) (f : SquarePaths H) :
    dilatedPath hc (cutPath θ a f) = cutPath θ' a' (dilatedPath hc f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilatedPath hc (cutPath θ a f), ae_div hc (coeFn_cutPath θ a f),
    coeFn_cutPath θ' a' (dilatedPath hc f),
    (measurePreserving_add_right volume a').quasiMeasurePreserving.ae (coeFn_dilatedPath hc f)]
    with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h, ha, add_div, mul_div_cancel_left₀ a hc.ne', smul_comm]

/-- **Paths which take longer** are cut later. -/
theorem isCarried_dilatedPath {σ : ℝ} (hσ : σ * σ = 1) (hc : 0 < c) {a a' : ℝ}
    {r r' : Ioi (0 : ℝ)} (ha : a' = c * a) (hr : (r' : ℝ) = c * r) :
    (timePieces (H := H) hσ a r).IsCarried (timePieces hσ a' r')
      (dilatedPath hc).toContinuousLinearEquiv (dilatedPath hc).toContinuousLinearEquiv
      ((dilatedPath hc).toContinuousLinearEquiv.prodCongr (dilatedPath hc).toContinuousLinearEquiv)
      ((dilatedPath hc).toContinuousLinearEquiv.prodCongr
        (dilatedPath hc).toContinuousLinearEquiv) := by
  have hr0 : (r : ℝ) ≠ 0 := r.2.ne'
  have h0 (s b t : ℝ) : neckPath (s / r') b t = neckPath (s / r) b (t / c) := by
    rw [neckPath_apply, neckPath_apply, hr]
    field_simp
  have ha' : 2 * a' / r' = 2 * a / r := by
    rw [ha, hr]
    field_simp
  have h1 (f : SquarePaths H) : (timePieces hσ a' r').cut (dilatedPath hc f) =
      (dilatedPath hc).toContinuousLinearEquiv.prodCongr (dilatedPath hc).toContinuousLinearEquiv
        ((timePieces hσ a r).cut f) :=
    Prod.ext (dilatedPath_cutPath hc (fun t => by rw [h0, ha']) (mul_zero c).symm f).symm
      (dilatedPath_cutPath hc (h0 (-σ) _) (by rw [ha, hr]; ring) f).symm
  have h2 (w : SquarePaths H × SquarePaths H) : (timePieces hσ a' r').glue
      ((dilatedPath hc).toContinuousLinearEquiv.prodCongr
        (dilatedPath hc).toContinuousLinearEquiv w) = dilatedPath hc ((timePieces hσ a r).glue w) :=
    ((map_add (dilatedPath hc) _ _).trans (congrArg₂ (· + ·)
      (dilatedPath_cutPath hc (fun t => by rw [h0, ha']) (mul_zero c).symm w.1)
      (dilatedPath_cutPath hc (fun t => by rw [h0, ha']) (by rw [ha, hr]; ring) w.2))).symm
  exact ⟨h1, h1, h2, h2⟩

/-- Operators on paths which take longer. -/
def dilatedOperator (hc : 0 < c) (R : SquarePaths H →L[ℝ] SquarePaths H) :
    SquarePaths H →L[ℝ] SquarePaths H :=
  (dilatedPath (H := H) hc : SquarePaths H →L[ℝ] SquarePaths H) ∘L R ∘L
    ((dilatedPath (H := H) hc).symm : SquarePaths H →L[ℝ] SquarePaths H)

variable {R : SquarePaths H →L[ℝ] SquarePaths H}

/-- **Green operators** on paths which take longer. -/
theorem IsGreen.dilated (hR : IsGreen R) (hc : 0 < c) : IsGreen (dilatedOperator hc R) where
  exists_norm_sub_le := by
    obtain ⟨C, h0⟩ := hR.exists_norm_sub_le
    refine ⟨C * c, fun θ a s hθ h1 hs f => ?_⟩
    let θ' : ℝ →ᵇ ℝ := θ.compContinuous ⟨fun t => c * t, by fun_prop⟩
    have hθ' (t : ℝ) : θ t = θ' (t / c) :=
      show θ t = θ (c * (t / c)) by rw [mul_div_cancel₀ t hc.ne']
    have h2 (t : ℝ) : |deriv θ' t| ≤ c * s := by
      have h3 : deriv θ' t = c • deriv θ (c * t) := deriv_comp_mul_left c θ t
      rw [h3, smul_eq_mul, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (hs _) hc.le
    have h3 (f : SquarePaths H) : (dilatedPath hc).symm (cutPath θ a f) =
        cutPath θ' (c⁻¹ * a) ((dilatedPath hc).symm f) :=
      dilatedPath_cutPath (inv_pos.2 hc)
        (fun t => show θ (c * t) = _ by rw [div_inv_eq_mul, mul_comm]) rfl f
    have h4 (f : SquarePaths H) : dilatedPath hc (cutPath θ' (c⁻¹ * a) f) =
        cutPath θ a (dilatedPath hc f) :=
      dilatedPath_cutPath hc hθ' (mul_inv_cancel_left₀ hc.ne' a).symm f
    have h5 := h0 θ' (c⁻¹ * a) (c * s) (hθ.comp (contDiff_const.mul contDiff_id)) (fun t => h1 _) h2
      ((dilatedPath hc).symm f)
    rw [← h3, LinearIsometryEquiv.norm_map, ← (dilatedPath hc).norm_map, map_sub, h4,
      ← mul_assoc] at h5
    exact h5
  mem_approximable {θ} hθ := by
    let θ' : ℝ →ᵇ ℝ := θ.compContinuous ⟨fun t => c * t, by fun_prop⟩
    have hθ' : HasCompactSupport θ' := hθ.comp_homeomorph (Homeomorph.mulLeft₀ c hc.ne')
    have h1 := comp_mem_approximable (dilatedPath (H := H) hc : SquarePaths H →L[ℝ] SquarePaths H)
      (mem_approximable_comp (hR.mem_approximable hθ')
        ((dilatedPath (H := H) hc).symm : SquarePaths H →L[ℝ] SquarePaths H))
    convert h1 using 1
    exact ContinuousLinearMap.ext fun f => (dilatedPath_cutPath hc
      (fun t => show θ t = θ (c * (t / c)) by rw [mul_div_cancel₀ t hc.ne'])
      (mul_zero c).symm _).symm

/-- The operators `1 + b R` on paths which take longer. -/
theorem dilatedOperator_greenOperator (hc : 0 < c) {b b' : ℝ →ᵇ H →L[ℝ] H}
    (h : ∀ t, b' t = b (t / c)) :
    dilatedOperator hc (greenOperator R b) = greenOperator (dilatedOperator hc R) b' := by
  refine ContinuousLinearMap.ext fun f => ?_
  refine (map_add (dilatedPath hc) _ _).trans
    (congrArg₂ (· + ·) ((dilatedPath hc).apply_symm_apply f) ?_)
  change dilatedPath hc (fibreMul volume 2 b (R ((dilatedPath hc).symm f))) =
    fibreMul volume 2 b' (dilatedPath hc (R ((dilatedPath hc).symm f)))
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul b' (dilatedPath hc (R ((dilatedPath hc).symm f))),
    coeFn_dilatedPath hc (R ((dilatedPath hc).symm f)),
    coeFn_dilatedPath hc (fibreMul volume 2 b (R ((dilatedPath hc).symm f))),
    ae_div hc (coeFn_fibreMul b (R ((dilatedPath hc).symm f)))] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h, map_smul]

/-- Operators with two limits on paths which take longer. -/
theorem greenHull_subset_carriedClass_dilatedPath (hc : 0 < c) {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} :
    greenHull σ (dilatedOperator hc R) β₀ β₁ ⊆
      carriedClass (dilatedPath hc).toContinuousLinearEquiv (dilatedPath hc).toContinuousLinearEquiv
        (greenHull σ R β₀ β₁) := by
  rintro T ⟨_, ⟨b, h₀, h₁, rfl⟩, hT⟩
  let b' : ℝ →ᵇ H →L[ℝ] H := b.compContinuous ⟨fun t => c * t, by fun_prop⟩
  have hb (t : ℝ) : b' (σ * t) = b (σ * (c * t)) := congrArg b (mul_left_comm _ _ _)
  refine ⟨greenOperator R b', ⟨b', ?_, ?_, rfl⟩, ?_⟩
  · simpa only [hb] using! h₀.comp (tendsto_id.const_mul_atBot hc)
  · simpa only [hb] using! h₁.comp (tendsto_id.const_mul_atTop hc)
  rw [← dilatedOperator_greenOperator (b := b') hc
    fun t => congrArg b (mul_div_cancel₀ t hc.ne').symm] at hT
  have h3 := comp_mem_approximable
    ((dilatedPath (H := H) hc).symm : SquarePaths H →L[ℝ] SquarePaths H)
      (mem_approximable_comp hT (dilatedPath (H := H) hc : SquarePaths H →L[ℝ] SquarePaths H))
  convert h3 using 1
  refine ContinuousLinearMap.ext fun f => ?_
  change (dilatedPath hc).symm (T (dilatedPath hc f)) - _ = (dilatedPath hc).symm
    (T (dilatedPath hc f) -
      dilatedPath hc (greenOperator R b' ((dilatedPath hc).symm (dilatedPath hc f))))
  rw [map_sub, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- **Coherent signs** on paths which take longer. -/
theorem IsGreenLine.dilated [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}
    {β : 𝓛 → H →L[ℝ] H} {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    (h : IsGreenLine hσ R β τ) (hc : 0 < c) : IsGreenLine hσ (dilatedOperator hc R) β fun s t =>
      (τ s t).carried (dilatedPath hc).toContinuousLinearEquiv
        (dilatedPath hc).toContinuousLinearEquiv := by
  have hi (s : 𝓛) : (greenOperator (dilatedOperator hc R) (.const ℝ (β s))).IsInvertible := by
    obtain ⟨e, he⟩ := h.isInvertible s
    rw [← dilatedOperator_greenOperator (b := .const ℝ (β s)) hc fun _ => rfl, ← he]
    exact ⟨((dilatedPath hc).symm.toContinuousLinearEquiv.trans e).trans
      (dilatedPath hc).toContinuousLinearEquiv, rfl⟩
  let φ (a : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨a / c, div_pos a.2 hc⟩
  have hφ : Tendsto φ atTop atTop := tendsto_atTop.2 fun b => eventually_atTop.2
    ⟨⟨b * c, mul_pos b.2 hc⟩, fun a ha => (le_div_iff₀ hc).2 ha⟩
  exact ⟨h.isGreen.dilated hc, hi, (h.isSignedLine.comp_tendsto hφ).carried (fun r s t =>
    .of_forall fun a => ((h.isGreen.dilated hc).isGlueing hσ a (hi r) (hi s) (hi t)).hull)
      (fun _ _ => greenHull_subset_carriedClass_dilatedPath hc) (.of_forall fun a η hη =>
        .of_forall fun r => (isCarried_dilatedPath hσ hc (mul_div_cancel₀ _ hc.ne').symm
          (mul_div_cancel₀ _ hc.ne').symm).isNearlyCarried hη.le)⟩

end FurtherProofs.InstantonKnot
