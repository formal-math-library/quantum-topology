/-
Operators over a line whose time is measured in another unit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried

/-!
# Another unit of time

If the time of a line is measured in another unit, operators `1 + b R` become such operators, and
coherent signs stay coherent.

## Main definitions

* `FurtherProofs.InstantonKnot.stretchPath`: paths in the new time.
* `FurtherProofs.InstantonKnot.stretched`: operators on paths in the new time.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.stretched`: **coherent signs** in the new time.
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul)
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c : ℝ}

private theorem map_mul_volume (hc : 0 < c) :
    MeasurePreserving (c * ·) volume (ENNReal.ofReal |c⁻¹| • (volume : Measure ℝ)) :=
  ⟨by fun_prop, Real.map_volume_mul_left hc.ne'⟩

private theorem quasiMeasurePreserving_mul (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (c * ·) (volume : Measure ℝ) volume :=
  ⟨by fun_prop, by
    rw [Real.map_volume_mul_left hc.ne']
    exact Measure.smul_absolutelyContinuous⟩

private theorem memLp_stretch (hc : 0 < c) (f : SquarePaths H) :
    MemLp (fun t => √c • f (c * t)) 2 volume :=
  (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    (map_mul_volume hc)).const_smul √c

/-- The path `t ↦ √c f(c t)`. -/
private def stretchFun (hc : 0 < c) (f : SquarePaths H) : SquarePaths H :=
  (memLp_stretch hc f).toLp _

private theorem coeFn_stretchFun (hc : 0 < c) (f : SquarePaths H) :
    stretchFun hc f =ᵐ[volume] fun t => √c • f (c * t) := (memLp_stretch hc f).coeFn_toLp

private theorem stretchFun_stretchFun {c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (h : c' * c = 1)
    (f : SquarePaths H) : stretchFun hc (stretchFun hc' f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_stretchFun hc (stretchFun hc' f),
    (quasiMeasurePreserving_mul hc).ae (coeFn_stretchFun hc' f)] with t h1 h2
  rw [h1, h2, smul_smul, ← mul_assoc, h, one_mul, ← Real.sqrt_mul hc.le, mul_comm c, h,
    Real.sqrt_one, one_smul]

/-- **Another unit of time**: the path `t ↦ √c f(c t)`. -/
def stretchPath (hc : 0 < c) : SquarePaths H ≃ₗᵢ[ℝ] SquarePaths H where
  toFun := stretchFun hc
  invFun := stretchFun (inv_pos.2 hc)
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_stretchFun hc (f + g), coeFn_stretchFun hc f, coeFn_stretchFun hc g,
      Lp.coeFn_add (stretchFun hc f) (stretchFun hc g),
      (quasiMeasurePreserving_mul hc).ae (Lp.coeFn_add f g)] with t h1 h2 h3 h4 h5
    rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, smul_add]
  map_smul' a f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_stretchFun hc (a • f), coeFn_stretchFun hc f,
      Lp.coeFn_smul a (stretchFun hc f),
      (quasiMeasurePreserving_mul hc).ae (Lp.coeFn_smul a f)] with t h1 h2 h4 h5
    rw [h1, RingHom.id_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h2, smul_comm]
  left_inv := stretchFun_stretchFun _ _ (mul_inv_cancel₀ hc.ne')
  right_inv := stretchFun_stretchFun _ _ (inv_mul_cancel₀ hc.ne')
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 : ∫ t, ⟪stretchFun hc f t, stretchFun hc f t⟫ = ∫ t, c * ⟪f (c * t), f (c * t)⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_stretchFun hc f] with t h1
      rw [h1, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hc.le]
    refine h1.trans ?_
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => ⟪f t, f t⟫), smul_eq_mul,
      ← mul_assoc, abs_of_pos (inv_pos.2 hc), mul_inv_cancel₀ hc.ne', one_mul]

theorem coeFn_stretchPath (hc : 0 < c) (f : SquarePaths H) :
    stretchPath hc f =ᵐ[volume] fun t => √c • f (c * t) := coeFn_stretchFun hc f

/-- Terms in the new time. -/
theorem stretchPath_fibreMul (hc : 0 < c) {b b' : ℝ →ᵇ H →L[ℝ] H} (h : ∀ t, b' t = b (c * t))
    (f : SquarePaths H) :
    stretchPath hc (fibreMul volume 2 b f) = fibreMul volume 2 b' (stretchPath hc f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_stretchPath hc (fibreMul volume 2 b f), coeFn_stretchPath hc f,
    FloerAnalysis.coeFn_fibreMul b' (stretchPath hc f),
    (quasiMeasurePreserving_mul hc).ae (FloerAnalysis.coeFn_fibreMul b f)] with t h1 h2 h3 h4
  rw [h1, h3, h2, h4, h, map_smul]

/-- Paths are cut in the new time. -/
theorem cutPath_stretchPath (hc : 0 < c) {θ θ' : ℝ →ᵇ ℝ} (h : ∀ t, θ t = θ' (c * t)) {s s' : ℝ}
    (hs : s' = c * s) (f : SquarePaths H) :
    cutPath θ s (stretchPath hc f) = stretchPath hc (cutPath θ' s' f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cutPath θ s (stretchPath hc f),
    (measurePreserving_add_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae
      (coeFn_stretchPath hc f), coeFn_stretchPath hc (cutPath θ' s' f),
    (quasiMeasurePreserving_mul hc).ae (coeFn_cutPath θ' s' f)] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h, hs, mul_add, smul_comm]

/-- Operators on paths in the new time. -/
def stretched (hc : 0 < c) (K : SquarePaths H →L[ℝ] SquarePaths H) :
    SquarePaths H →L[ℝ] SquarePaths H :=
  (stretchPath hc).toContinuousLinearEquiv.toContinuousLinearMap ∘L K ∘L
    (stretchPath hc).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem stretched_stretchPath (hc : 0 < c) (K : SquarePaths H →L[ℝ] SquarePaths H)
    (f : SquarePaths H) : stretched hc K (stretchPath hc f) = stretchPath hc (K f) :=
  congrArg (fun f => stretchPath hc (K f)) ((stretchPath hc).symm_apply_apply f)

variable {R : SquarePaths H →L[ℝ] SquarePaths H}

/-- **Green operators** in the new time. -/
theorem IsGreen.stretched (h : IsGreen R) (hc : 0 < c) : IsGreen (stretched hc R) where
  exists_norm_sub_le := by
    obtain ⟨C, hC⟩ := h.exists_norm_sub_le
    refine ⟨C * c⁻¹, fun θ s b hθ hθ1 hb f => ?_⟩
    obtain ⟨g, rfl⟩ := (stretchPath hc).surjective f
    set θ' : ℝ →ᵇ ℝ := θ.compContinuous ⟨(c⁻¹ * ·), by fun_prop⟩ with hθ'
    have h1 (t : ℝ) : θ t = θ' (c * t) := by simp [hθ', hc.ne']
    have h2 (t : ℝ) : deriv θ' t = c⁻¹ * deriv θ (c⁻¹ * t) := deriv_comp_mul_left c⁻¹ θ t
    rw [cutPath_stretchPath hc h1 rfl, stretched_stretchPath, stretched_stretchPath,
      cutPath_stretchPath hc h1 rfl, ← map_sub, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
    refine (hC θ' (c * s) (c⁻¹ * b) (hθ.comp (contDiff_const.mul contDiff_id)) (fun t => hθ1 _)
      (fun t => ?_) g).trans_eq (by ring)
    rw [h2, abs_mul, abs_of_pos (inv_pos.2 hc)]
    exact mul_le_mul_of_nonneg_left (hb _) (inv_pos.2 hc).le
  mem_approximable {θ} hθ := by
    set θ' : ℝ →ᵇ ℝ := θ.compContinuous ⟨(c⁻¹ * ·), by fun_prop⟩ with hθ'
    have h1 (t : ℝ) : θ t = θ' (c * t) := by simp [hθ', hc.ne']
    have h2 := comp_mem_approximable
      (stretchPath hc).toContinuousLinearEquiv.toContinuousLinearMap (mem_approximable_comp
        (h.mem_approximable (θ := θ') (hθ.comp_homeomorph (.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne'))))
        (stretchPath hc).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    refine (iff_of_eq (congrArg (· ∈ approximable _ _) (ContinuousLinearMap.ext fun f => ?_))).2 h2
    exact cutPath_stretchPath hc h1 (mul_zero c).symm _

/-- Operators `1 + b R` in the new time. -/
theorem greenOperator_stretched (hc : 0 < c) {b b' : ℝ →ᵇ H →L[ℝ] H} (h : ∀ t, b' t = b (c * t)) :
    greenOperator (stretched hc R) b' = stretched hc (greenOperator R b) := by
  refine ContinuousLinearMap.ext fun f => ?_
  obtain ⟨g, rfl⟩ := (stretchPath hc).surjective f
  rw [stretched_stretchPath]
  change stretchPath hc g + fibreMul volume 2 b' (stretched hc R (stretchPath hc g)) =
    stretchPath hc (g + fibreMul volume 2 b (R g))
  rw [stretched_stretchPath, map_add, stretchPath_fibreMul hc h]

variable {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} {𝓛 : Type*}

private theorem tendsto_comp_mul {b b' : ℝ →ᵇ H →L[ℝ] H} (hc : 0 < c) (h : ∀ t, b' t = b (c * t)) :
    (Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀) → Tendsto (fun t => b' (σ * t)) atBot (𝓝 β₀)) ∧
      (Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁) → Tendsto (fun t => b' (σ * t)) atTop (𝓝 β₁)) := by
  have h1 : (fun t => b' (σ * t)) = (fun t => b (σ * t)) ∘ (c * ·) :=
    funext fun t => (h _).trans (congrArg b (mul_left_comm c σ t))
  rw [h1]
  exact ⟨fun h => h.comp (tendsto_id.const_mul_atBot hc), fun h =>
    h.comp (tendsto_id.const_mul_atTop hc)⟩

/-- **Operators with given limits** in the new time. -/
theorem carriedClass_stretchPath_greenHull (hc : 0 < c) :
    carriedClass (stretchPath hc).toContinuousLinearEquiv (stretchPath hc).toContinuousLinearEquiv
      (greenHull σ R β₀ β₁) = greenHull σ (stretched hc R) β₀ β₁ := by
  refine Subset.antisymm ?_ ?_
  · rintro T ⟨_, ⟨b, h₀, h₁, rfl⟩, hT⟩
    have h1 := tendsto_comp_mul (σ := σ) (β₀ := β₀) (β₁ := β₁) (b := b)
      (b' := b.compContinuous ⟨(c * ·), by fun_prop⟩) hc fun _ => rfl
    refine ⟨_, ⟨_, h1.1 h₀, h1.2 h₁, rfl⟩, ?_⟩
    rw [greenOperator_stretched hc fun _ => rfl]
    refine (iff_of_eq (congrArg (· ∈ approximable _ _) (ContinuousLinearMap.ext fun f => ?_))).2
      (comp_mem_approximable (stretchPath hc).toContinuousLinearEquiv.toContinuousLinearMap
        (mem_approximable_comp hT
          (stretchPath hc).symm.toContinuousLinearEquiv.toContinuousLinearMap))
    obtain ⟨g, rfl⟩ := (stretchPath hc).surjective f
    change T (stretchPath hc g) - stretched hc _ (stretchPath hc g) = stretchPath hc
      ((stretchPath hc).symm (T (stretchPath hc ((stretchPath hc).symm (stretchPath hc g)))) -
        greenOperator R b ((stretchPath hc).symm (stretchPath hc g)))
    rw [stretched_stretchPath, map_sub, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply]
  · rintro T ⟨_, ⟨b, h₀, h₁, rfl⟩, hT⟩
    have h1 (t : ℝ) : b t = b (c⁻¹ * (c * t)) := by rw [inv_mul_cancel_left₀ hc.ne']
    have h2 := tendsto_comp_mul (σ := σ) (β₀ := β₀) (β₁ := β₁) (b := b)
      (b' := b.compContinuous ⟨(c⁻¹ * ·), by fun_prop⟩) (inv_pos.2 hc) fun _ => rfl
    refine ⟨_, ⟨_, h2.1 h₀, h2.2 h₁, rfl⟩, ?_⟩
    rw [greenOperator_stretched hc (b := b.compContinuous ⟨(c⁻¹ * ·), by fun_prop⟩) h1] at hT
    refine (iff_of_eq (congrArg (· ∈ approximable _ _) (ContinuousLinearMap.ext fun g => ?_))).2
      (comp_mem_approximable (stretchPath hc).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (mem_approximable_comp hT (stretchPath hc).toContinuousLinearEquiv.toContinuousLinearMap))
    change (stretchPath hc).symm (T (stretchPath hc g)) - greenOperator R _ g =
      (stretchPath hc).symm (T (stretchPath hc g) - stretched hc _ (stretchPath hc g))
    rw [stretched_stretchPath, map_sub, LinearIsometryEquiv.symm_apply_apply]

/-- **Paths are cut** in the new time at the new places. -/
private theorem isCarried_stretchPath (hσ : σ * σ = 1) (hc : 0 < c) (a : ℝ) (r : Ioi (0 : ℝ)) :
    (timePieces (H := H) hσ (c * a) ⟨c * r, mul_pos hc r.2⟩).IsCarried (timePieces hσ a r)
      (stretchPath hc).toContinuousLinearEquiv (stretchPath hc).toContinuousLinearEquiv
      ((stretchPath hc).toContinuousLinearEquiv.prodCongr (stretchPath hc).toContinuousLinearEquiv)
      ((stretchPath hc).toContinuousLinearEquiv.prodCongr
        (stretchPath hc).toContinuousLinearEquiv) := by
  have hr : (0 : ℝ) < r := r.2
  have h1 (x b b' : ℝ) (hb : b = b') (t : ℝ) :
      neckPath (x / r) b t = neckPath (x / (c * r)) b' (c * t) := by
    rw [neckPath_apply, neckPath_apply, hb]
    congr 2
    field_simp
  have h2 : 2 * a / r = 2 * (c * a) / (c * r) := by field_simp
  have h3 (f : SquarePaths H) : (timePieces hσ a r).cut (stretchPath hc f) =
      (stretchPath hc ((timePieces hσ (c * a) ⟨c * r, mul_pos hc r.2⟩).cut f).1,
        stretchPath hc ((timePieces hσ (c * a) ⟨c * r, mul_pos hc r.2⟩).cut f).2) :=
    Prod.ext (cutPath_stretchPath hc (h1 σ _ _ (by rw [h2])) (mul_zero c).symm f)
      (cutPath_stretchPath hc (h1 (-σ) _ _ rfl) (by ring) f)
  have h4 (w : SquarePaths H × SquarePaths H) :
      (timePieces hσ a r).glue (stretchPath hc w.1, stretchPath hc w.2) =
        stretchPath hc ((timePieces hσ (c * a) ⟨c * r, mul_pos hc r.2⟩).glue w) := by
    refine Eq.trans ?_ (map_add (stretchPath hc) _ _).symm
    exact congrArg₂ (· + ·)
      (cutPath_stretchPath hc (h1 σ _ _ (by rw [h2])) (mul_zero c).symm w.1)
      (cutPath_stretchPath hc (h1 (-σ) _ _ (by rw [h2])) (by ring) w.2)
  exact ⟨h3, h3, h4, h4⟩

section Index

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {l : Filter ι} {m : ι → ι}

/-- Other numbers of the cuts. -/
private theorem IsGlueing.comp {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟 : Set (E →L[ℝ] F)}
    {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (hm : Tendsto m l l) : IsGlueing l (fun i => P (m i)) 𝒟 𝒟₁ 𝒟₂ where
  isExhausting := ⟨h.isExhausting.exists_isBoundedBy.imp fun _ hc => hm.eventually hc,
    fun w => (h.isExhausting.tendsto_glueF w).comp hm,
    fun φ => (h.isExhausting.tendsto_comp φ).comp hm⟩
  whole := h.whole
  first := h.first
  second := h.second
  exists_isSplit h₁ h₂ hε := hm.eventually (h.exists_isSplit h₁ h₂ hε)

/-- Other numbers of the cuts. -/
private theorem Multiplies.comp {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ : ℤ}
    {𝒟 : Set (E →L[ℝ] F)} {τ : BorderFunction E F} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
    {τ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {τ₂ : BorderFunction E₂ F₂}
    (h : Multiplies l P χ 𝒟 τ 𝒟₁ τ₁ 𝒟₂ τ₂) (hm : Tendsto m l l) :
    Multiplies l (fun i => P (m i)) χ 𝒟 τ 𝒟₁ τ₁ 𝒟₂ τ₂ := fun _ _ _ _ S₁ S₂ h₁ h₂ i₁ i₂ =>
  (h S₁ S₂ h₁ h₂ i₁ i₂).imp fun _ h => ⟨h.1, hm.eventually h.2⟩

/-- Other numbers of the cuts. -/
private theorem IsSignedLine.comp_tendsto {Y : ι → ι → Pieces E F (E × E) (F × F)}
    {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {τ : 𝓛 → 𝓛 → BorderFunction E F} (h : IsSignedLine l Y 𝒟 τ)
    (hm : Tendsto m l l) : IsSignedLine l (fun i j => Y (m i) (m j)) 𝒟 τ where
  isGlueing r s t := hm.eventually ((h.isGlueing r s t).mono fun _ h => h.comp hm)
  orients := h.orients
  multiplies r s t := hm.eventually ((h.multiplies r s t).mono fun _ h => h.comp hm)

end Index

variable [CompleteSpace H] {hσ : σ * σ = 1} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

omit [CompleteSpace H] in
private theorem isInvertible_stretched (hc : 0 < c)
    (h : (greenOperator R (.const ℝ β₀)).IsInvertible) :
    (greenOperator (stretched hc R) (.const ℝ β₀)).IsInvertible := by
  rw [greenOperator_stretched hc (b := .const ℝ β₀) fun _ => rfl]
  exact ContinuousLinearMap.isInvertible_equiv.comp
    (h.comp ContinuousLinearMap.isInvertible_equiv)

/-- **Coherent signs** in the new time. -/
theorem IsGreenLine.stretched (h : IsGreenLine hσ R β τ) (hc : 0 < c) :
    IsGreenLine hσ (stretched hc R) β fun s t => (τ s t).carried
      (stretchPath hc).toContinuousLinearEquiv (stretchPath hc).toContinuousLinearEquiv where
  isGreen := h.isGreen.stretched hc
  isInvertible s := isInvertible_stretched hc (h.isInvertible s)
  isSignedLine := by
    refine (h.isSignedLine.comp_tendsto (m := fun r => ⟨c * r, mul_pos hc r.2⟩) ?_).carried
      (fun r s t => ?_) (fun s t => (carriedClass_stretchPath_greenHull hc).ge) ?_
    · exact tendsto_Ioi_atTop.2 ((tendsto_Ioi_atTop.1 tendsto_id).const_mul_atTop hc)
    · exact .of_forall fun a => ((h.isGreen.stretched hc).isGlueing hσ a
        (isInvertible_stretched hc (h.isInvertible r))
          (isInvertible_stretched hc (h.isInvertible s))
          (isInvertible_stretched hc (h.isInvertible t))).hull
    · exact .of_forall fun a η hη => .of_forall fun r =>
        (isCarried_stretchPath hσ hc a r).isNearlyCarried hη.le

end FurtherProofs.InstantonKnot
