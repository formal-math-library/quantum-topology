/-
Operators over a line which are coupled to the adjoints of others.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Columns

/-!
# Coupled operators over a line

An operator `1 + b₁ R₁` is coupled to the adjoint of an operator `1 + b₂ R₂` by the multiples of an
operator between the paths.  We compute the limits of coupled operators, and we reduce lower bounds
for them, alone or beside a static operator, to dense sets.

## Main definitions

* `FurtherProofs.InstantonKnot.coupling n n'`: the coupling of two Hilbert spaces.
* `FurtherProofs.InstantonKnot.pathCoupling N N'`: the coupling of the paths in them.
* `FurtherProofs.InstantonKnot.coupledOperator R₁ R₂ N N' b₁ b₂ κ`: the operator `1 + b₁ R₁`,
  coupled to the adjoint of `1 + b₂ R₂`.

## Main results

* `FurtherProofs.InstantonKnot.coupledOperator_mem_greenHull`: the limits of coupled operators.
* `FurtherProofs.InstantonKnot.isBelow_coupledOperator`,
  `FurtherProofs.InstantonKnot.isBelow_withColumns_coupledOperator`,
  `FurtherProofs.InstantonKnot.isLinearBeside_withoutBorder`: estimates on dense sets.
-/

open ContinuousLinearMap Filter MeasureTheory Set Topology WithLp
open AffineMap (lineMap lineMap_apply_module')
open FloerAnalysis (fibreMul coeFn_fibreMul)
open scoped BoundedContinuousFunction
open private exists_eq_termSum tendsto_termSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
open private linearised_withoutBorder from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Columns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The coupling of two Hilbert spaces by the maps `n` and `n'`. -/
def coupling (n n' : H₁ →L[ℝ] H₂) : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap ∘L
    (-adjoint n' ∘L .snd ℝ H₁ H₂).prod (n ∘L .fst ℝ H₁ H₂) ∘L
      (prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap

/-- The coupling of the paths in two Hilbert spaces by the operators `N` and `N'`. -/
def pathCoupling (N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂) : PathOperator (WithLp 2 (H₁ × H₂)) :=
  (lpProd H₁ H₂ volume).symm.toContinuousLinearMap ∘L
    (-adjoint N' ∘L .snd ℝ (SquarePaths H₁) (SquarePaths H₂)).prod (N ∘L .fst ℝ _ _) ∘L
      (lpProd H₁ H₂ volume).toContinuousLinearMap

private theorem lpProd_pathCoupling (N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂)
    (f : SquarePaths (WithLp 2 (H₁ × H₂))) : lpProd H₁ H₂ volume (pathCoupling N N' f) =
      (-adjoint N' (lpProd H₁ H₂ volume f).2, N (lpProd H₁ H₂ volume f).1) :=
  (lpProd H₁ H₂ volume).apply_symm_apply _

/-- Terms which couple the values couple the paths. -/
private theorem fibreMul_eq_pathCoupling {n n' : ℝ →ᵇ H₁ →L[ℝ] H₂}
    {c : ℝ →ᵇ WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    (hc : ∀ t, c t = coupling (n t) (n' t)) :
    fibreMul volume 2 c = pathCoupling (fibreMul volume 2 n) (fibreMul volume 2 n') := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ →ᵇ H₂ →L[ℝ] H₁, ∀ t, a t = adjoint (n' t) :=
    ⟨n'.comp _ (adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).lipschitz, fun _ => rfl⟩
  have h1 : adjoint (fibreMul volume 2 n') = fibreMul volume 2 a := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fibreMul a f, coeFn_fibreMul n' g] with t h1 h2
    rw [h1, h2, ha]
    exact ContinuousLinearMap.adjoint_inner_left (n' t) (g t) (f t)
  refine ContinuousLinearMap.ext fun f => (lpProd H₁ H₂ volume).injective ?_
  rw [lpProd_pathCoupling, h1]
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [(fstL 2 ℝ H₁ H₂).coeFn_compLpL (p := 2) (fibreMul volume 2 c f),
      coeFn_fibreMul c f, (sndL 2 ℝ H₁ H₂).coeFn_compLpL (p := 2) f,
      Lp.coeFn_neg (fibreMul volume 2 a (lpProd H₁ H₂ volume f).2),
      coeFn_fibreMul a (lpProd H₁ H₂ volume f).2] with t h2 h3 h4 h5 h6
    refine h2.trans ?_
    rw [h3, hc, h5, Pi.neg_apply, h6, ha]
    exact congrArg (fun x => -adjoint (n' t) x) h4.symm
  · filter_upwards [(sndL 2 ℝ H₁ H₂).coeFn_compLpL (p := 2) (fibreMul volume 2 c f),
      coeFn_fibreMul c f, (fstL 2 ℝ H₁ H₂).coeFn_compLpL (p := 2) f,
      coeFn_fibreMul n (lpProd H₁ H₂ volume f).1] with t h2 h3 h4 h5
    refine h2.trans ?_
    rw [h3, hc, h5]
    exact congrArg (n t) h4.symm

/-- Maps of the values give the coupling of the values. -/
theorem pathCoupling_compLpL (n n' : H₁ →L[ℝ] H₂) :
    pathCoupling (n.compLpL 2 volume) (n'.compLpL 2 volume) =
      (coupling n n').compLpL 2 volume := by
  have h1 (β : H₁ →L[ℝ] H₂) : fibreMul volume 2 (.const ℝ β) = β.compLpL 2 volume := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [coeFn_fibreMul (.const ℝ β) f, β.coeFn_compLpL (p := 2) f] with t h1 h2
    exact h1.trans h2.symm
  rw [← h1, ← h1, ← fibreMul_eq_pathCoupling (n := .const ℝ n) (n' := .const ℝ n')
    (c := .const ℝ (coupling n n')) fun _ => rfl]
  exact ContinuousLinearMap.ext (fibreMul_const _)

private theorem continuous_coupling {X : Type*} [TopologicalSpace X] {n n' : X → H₁ →L[ℝ] H₂}
    (h : Continuous n) (h' : Continuous n') : Continuous fun x => coupling (n x) (n' x) :=
  continuous_const.clm_comp (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    ((((adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.comp h').neg.clm_comp
      continuous_const).prodMk (h.clm_comp continuous_const))).clm_comp continuous_const)

private theorem norm_coupling_le (n n' : H₁ →L[ℝ] H₂) : ‖coupling n n'‖ ≤ ‖n‖ + ‖n'‖ := by
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : ‖coupling n n' x‖ ^ 2 = ‖adjoint n' x.snd‖ ^ 2 + ‖n x.fst‖ ^ 2 := by
    rw [← norm_neg (adjoint n' x.snd)]
    exact prod_norm_sq_eq_of_L2 _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h2 : ‖adjoint n' x.snd‖ ≤ (‖n‖ + ‖n'‖) * ‖x.snd‖ :=
    (adjoint n').le_of_opNorm_le (by
      rw [LinearIsometryEquiv.norm_map]
      linarith [norm_nonneg n]) _
  have h3 : ‖n x.fst‖ ≤ (‖n‖ + ‖n'‖) * ‖x.fst‖ :=
    n.le_of_opNorm_le (by linarith [norm_nonneg n']) _
  rw [h1, mul_pow, prod_norm_sq_eq_of_L2, mul_add, ← mul_pow, ← mul_pow, add_comm]
  gcongr

variable {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂}
  {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂} {σ κ : ℝ}

variable (R₁ R₂ N N' b₁ b₂ κ) in
/-- The operator `1 + b₁ R₁`, coupled to the adjoint of `1 + b₂ R₂`. -/
def coupledOperator : PathOperator (WithLp 2 (H₁ × H₂)) :=
  greenSum (greenOperator R₁ b₁) (greenOperator (adjoint R₂) (adjointTerm b₂)) +
    κ • pathCoupling N N' ∘L greenSum R₁ (adjoint R₂)

/-- The two equations of the coupled operator. -/
theorem lpProd_coupledOperator (f : SquarePaths H₁) (g : SquarePaths H₂) :
    lpProd H₁ H₂ volume (coupledOperator R₁ R₂ N N' b₁ b₂ κ ((lpProd H₁ H₂ volume).symm (f, g))) =
      (greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g),
        greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f)) := by
  have h1 : coupledOperator R₁ R₂ N N' b₁ b₂ κ ((lpProd H₁ H₂ volume).symm (f, g)) =
      greenSum (greenOperator R₁ b₁) (greenOperator (adjoint R₂) (adjointTerm b₂))
        ((lpProd H₁ H₂ volume).symm (f, g)) + κ • pathCoupling N N' (greenSum R₁ (adjoint R₂)
          ((lpProd H₁ H₂ volume).symm (f, g))) := rfl
  rw [h1, map_add, map_smul, lpProd_pathCoupling, lpProd_greenSum, lpProd_greenSum,
    ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  change greenOperator R₁ b₁ f + κ • -adjoint N' (adjoint R₂ g) = _
  rw [smul_neg, ← sub_eq_add_neg]

/-- The coupling is switched on. -/
theorem lineMap_coupledOperator (z : ℝ) :
    lineMap (greenSum (greenOperator R₁ b₁) (greenOperator (adjoint R₂) (adjointTerm b₂)))
      (coupledOperator R₁ R₂ N N' b₁ b₂ κ) z = coupledOperator R₁ R₂ N N' b₁ b₂ (z * κ) := by
  rw [lineMap_apply_module', coupledOperator, coupledOperator, add_sub_cancel_left, add_comm,
    mul_smul]

/-- Coupled operators have the form `1 + B R`. -/
private theorem coupledOperator_eq {b : ℝ →ᵇ WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    (hb : ∀ t, b t = termSum (b₁ t) (adjointTerm b₂ t)) : coupledOperator R₁ R₂ N N' b₁ b₂ κ =
      .id ℝ _ + (fibreMul volume 2 b + κ • pathCoupling N N') ∘L greenSum R₁ (adjoint R₂) := by
  have h1 : greenSum (greenOperator R₁ b₁) (greenOperator (adjoint R₂) (adjointTerm b₂)) =
      greenOperator (greenSum R₁ (adjoint R₂)) b :=
    ContinuousLinearMap.ext fun f => (lpProd H₁ H₂ volume).symm_apply_eq.2
      (lpProd_greenOperator hb f).symm
  rw [coupledOperator, h1, greenOperator, add_assoc, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp]

/-- Static coupled operators. -/
theorem greenOperator_coupling (β₁ : H₁ →L[ℝ] H₁) (β₂ : H₂ →L[ℝ] H₂) (n n' : H₁ →L[ℝ] H₂) :
    greenOperator (greenSum R₁ (adjoint R₂))
        (.const ℝ (termSum β₁ (adjoint β₂) + κ • coupling n n')) =
      coupledOperator R₁ R₂ (n.compLpL 2 volume) (n'.compLpL 2 volume) (.const ℝ β₁) (.const ℝ β₂)
        κ := by
  rw [coupledOperator_eq (b₁ := .const ℝ β₁) (b₂ := .const ℝ β₂)
    (b := .const ℝ (termSum β₁ (adjoint β₂))) fun _ => rfl, pathCoupling_compLpL]
  refine ContinuousLinearMap.ext fun f => ?_
  refine (greenOperator_add_const _ (.const ℝ (termSum β₁ (adjoint β₂)))
    (κ • coupling n n') f).trans ?_
  rw [ContinuousLinearMap.smul_compLpL]
  exact add_assoc _ _ _

/-- Cut-offs which are one on a given interval. -/
private theorem exists_eq_one (s : ℝ) : ∃ θ : ℝ →ᵇ ℝ, HasCompactSupport θ ∧
    (∀ t, θ t ∈ Icc 0 1) ∧ ∀ t ∈ Icc (-s) s, θ t = 1 := by
  obtain ⟨f, h1, -, h2, h3⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := -s) (b := s)) isClosed_empty (disjoint_empty _)
  exact ⟨.ofNormedAddCommGroup f f.continuous 1 fun t =>
    (Real.norm_of_nonneg (h3 t).1).trans_le (h3 t).2, h2, h3, fun t ht => h1 ht⟩

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem norm_sq_eq_lpProd (f : SquarePaths (WithLp 2 (H₁ × H₂))) :
    ‖f‖ ^ 2 = ‖(lpProd H₁ H₂ volume f).1‖ ^ 2 + ‖(lpProd H₁ H₂ volume f).2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_eq_add_inner_lpProd f f

/-- Couplings differ little if this is so for the operators, after `R₁` and `R₂`. -/
private theorem norm_pathCoupling_sub_le {M M' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {δ : ℝ}
    (hδ : 0 ≤ δ) {θ : ℝ →ᵇ ℝ} (h : ∀ f, ‖(N - M) (R₁ f - cutPath θ 0 (R₁ f))‖ ≤ δ * ‖f‖)
    (h' : ∀ g, ‖(adjoint N' - adjoint M') (adjoint R₂ g - cutPath θ 0 (adjoint R₂ g))‖ ≤ δ * ‖g‖)
    (f : SquarePaths (WithLp 2 (H₁ × H₂))) : ‖(pathCoupling N N' - pathCoupling M M')
      (greenSum R₁ (adjoint R₂) f - cutPath θ 0 (greenSum R₁ (adjoint R₂) f))‖ ≤ δ * ‖f‖ := by
  have h1 : lpProd H₁ H₂ volume ((pathCoupling N N' - pathCoupling M M')
      (greenSum R₁ (adjoint R₂) f - cutPath θ 0 (greenSum R₁ (adjoint R₂) f))) =
        (-(adjoint N' - adjoint M') (adjoint R₂ (lpProd H₁ H₂ volume f).2 -
          cutPath θ 0 (adjoint R₂ (lpProd H₁ H₂ volume f).2)), (N - M)
            (R₁ (lpProd H₁ H₂ volume f).1 - cutPath θ 0 (R₁ (lpProd H₁ H₂ volume f).1))) := by
    rw [sub_apply, map_sub, lpProd_pathCoupling, lpProd_pathCoupling, map_sub, lpProd_cutPath,
      lpProd_greenSum]
    generalize lpProd H₁ H₂ volume f = p
    exact Prod.ext ((neg_sub_neg _ _).trans (neg_sub _ _).symm) rfl
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq_lpProd, h1, norm_neg, mul_pow, norm_sq_eq_lpProd f, mul_add, ← mul_pow, ← mul_pow,
    add_comm]
  gcongr
  exacts [h _, h' _]

/-- Terms which couple the values. -/
private theorem exists_eq_coupling (n n' : ℝ →ᵇ H₁ →L[ℝ] H₂) :
    ∃ c : ℝ →ᵇ WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂), ∀ t, c t = coupling (n t) (n' t) :=
  ⟨.ofNormedAddCommGroup (fun t => coupling (n t) (n' t))
    (continuous_coupling n.continuous n'.continuous) (‖n‖ + ‖n'‖) fun t =>
      (norm_coupling_le _ _).trans (add_le_add (n.norm_coe_le_norm t) (n'.norm_coe_le_norm t)),
    fun _ => rfl⟩

private theorem tendsto_coupledTerm {l : Filter ℝ} {c₁ : ℝ → H₁ →L[ℝ] H₁} {c₂ : ℝ → H₂ →L[ℝ] H₂}
    {n n' : ℝ → H₁ →L[ℝ] H₂} {β₁ : H₁ →L[ℝ] H₁} {β₂ : H₂ →L[ℝ] H₂} {n₀ n₀' : H₁ →L[ℝ] H₂}
    (h₁ : Tendsto c₁ l (𝓝 β₁)) (h₂ : Tendsto c₂ l (𝓝 β₂)) (h : Tendsto n l (𝓝 n₀))
    (h' : Tendsto n' l (𝓝 n₀')) :
    Tendsto (fun t => termSum (c₁ t) (adjoint (c₂ t)) + κ • coupling (n t) (n' t)) l
      (𝓝 (termSum β₁ (adjoint β₂) + κ • coupling n₀ n₀')) :=
  (tendsto_termSum h₁ (((adjoint (𝕜 := ℝ) (E := H₂) (F := H₂)).continuous.tendsto β₂).comp h₂)).add
    ((((continuous_coupling continuous_fst continuous_snd).tendsto (n₀, n₀')).comp
      (h.prodMk_nhds h')).const_smul κ)

/-- **The limits of coupled operators**, if the coupling acts on the values at early and at late
times. -/
theorem coupledOperator_mem_greenHull (h₁ : IsGreen R₁) (h₂ : IsGreen R₂) {β₁ β₁' : H₁ →L[ℝ] H₁}
    {β₂ β₂' : H₂ →L[ℝ] H₂} {n₀ n₀' n₁ n₁' : H₁ →L[ℝ] H₂} {n n' : ℝ →ᵇ H₁ →L[ℝ] H₂}
    (h₁₀ : Tendsto (fun t => b₁ (σ * t)) atBot (𝓝 β₁))
    (h₁₁ : Tendsto (fun t => b₁ (σ * t)) atTop (𝓝 β₁'))
    (h₂₀ : Tendsto (fun t => b₂ (σ * t)) atBot (𝓝 β₂))
    (h₂₁ : Tendsto (fun t => b₂ (σ * t)) atTop (𝓝 β₂'))
    (hn₀ : Tendsto (fun t => n (σ * t)) atBot (𝓝 n₀))
    (hn₁ : Tendsto (fun t => n (σ * t)) atTop (𝓝 n₁))
    (hn₀' : Tendsto (fun t => n' (σ * t)) atBot (𝓝 n₀'))
    (hn₁' : Tendsto (fun t => n' (σ * t)) atTop (𝓝 n₁'))
    (hN : ∀ ε > 0, ∃ s : ℝ, ∀ θ : ℝ →ᵇ ℝ, HasCompactSupport θ → (∀ t, θ t ∈ Icc 0 1) →
      (∀ t ∈ Icc (-s) s, θ t = 1) → ∀ f,
        ‖(N - fibreMul volume 2 n) (R₁ f - cutPath θ 0 (R₁ f))‖ ≤ ε * ‖f‖)
    (hN' : ∀ ε > 0, ∃ s : ℝ, ∀ θ : ℝ →ᵇ ℝ, HasCompactSupport θ → (∀ t, θ t ∈ Icc 0 1) →
      (∀ t ∈ Icc (-s) s, θ t = 1) → ∀ g,
        ‖(adjoint N' - adjoint (fibreMul volume 2 n' : SquarePaths H₁ →L[ℝ] SquarePaths H₂))
          (adjoint R₂ g - cutPath θ 0 (adjoint R₂ g))‖ ≤ ε * ‖g‖) :
    coupledOperator R₁ R₂ N N' b₁ b₂ κ ∈ greenHull σ (greenSum R₁ (adjoint R₂))
      (termSum β₁ (adjoint β₂) + κ • coupling n₀ n₀')
      (termSum β₁' (adjoint β₂') + κ • coupling n₁ n₁') := by
  obtain ⟨b, hb⟩ := exists_eq_termSum b₁ (adjointTerm b₂)
  obtain ⟨c, hc⟩ := exists_eq_coupling n n'
  have hbc (t : ℝ) : termSum (b₁ (σ * t)) (adjoint (b₂ (σ * t))) +
      κ • coupling (n (σ * t)) (n' (σ * t)) = (b + κ • c) (σ * t) :=
    (congrArg₂ (· + κ • ·) (hb (σ * t)) (hc (σ * t))).symm
  rw [coupledOperator_eq hb]
  refine (h₁.sum h₂.adjoint).id_add_comp_mem_greenHull (b := b + κ • c)
    ((tendsto_coupledTerm h₁₀ h₂₀ hn₀ hn₀').congr hbc)
    ((tendsto_coupledTerm h₁₁ h₂₁ hn₁ hn₁').congr hbc) fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, |κ| * δ ≤ ε :=
    ⟨ε / (|κ| + 1), by positivity, by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith⟩
  obtain ⟨s, hs⟩ := hN δ hδ
  obtain ⟨s', hs'⟩ := hN' δ hδ
  obtain ⟨θ, hθ, h2, h3⟩ := exists_eq_one (max s s')
  have h4 := norm_pathCoupling_sub_le hδ.le (hs θ hθ h2 fun t ht => h3 t (Icc_subset_Icc
    (neg_le_neg (le_max_left _ _)) (le_max_left _ _) ht)) (hs' θ hθ h2 fun t ht => h3 t
      (Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _) ht))
  have h5 : fibreMul volume 2 b + κ • pathCoupling N N' - fibreMul volume 2 (b + κ • c) =
      κ • (pathCoupling N N' - pathCoupling (fibreMul volume 2 n) (fibreMul volume 2 n')) := by
    rw [map_add, map_smul, add_sub_add_left_eq_sub, ← smul_sub, fibreMul_eq_pathCoupling hc]
  refine ⟨θ, hθ, fun f => ?_⟩
  rw [h5, smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h4 f) (abs_nonneg κ)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg f)

/-- **Coupled operators with further columns are bounded below** if this is so on dense sets. -/
theorem isBelow_withColumns_coupledOperator {m : ℕ} {𝒮 : Set (SquarePaths H₁)}
    {𝒯 : Set (SquarePaths H₂)} (h𝒮 : Dense 𝒮) (h𝒯 : Dense 𝒯) {a : Fin m → SquarePaths H₂} {c : ℝ}
    (h : ∀ f ∈ 𝒮, ∀ g ∈ 𝒯, ∀ y : Fin m → ℝ, ‖R₁ f‖ + ‖adjoint R₂ g‖ + ‖y‖ ≤
      c * (‖greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g)‖ +
        ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f) + ∑ i, y i • a i‖)) :
    IsBelow (withColumns (coupledOperator R₁ R₂ N N' b₁ b₂ κ)
      fun i => (lpProd H₁ H₂ volume).symm (0, a i)) := by
  obtain ⟨b, hb⟩ := exists_eq_termSum b₁ (adjointTerm b₂)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, lpProd H₁ H₂ (volume : Measure ℝ) = Φ := ⟨_, rfl⟩
  have h1 : Dense (Φ.symm '' 𝒮 ×ˢ 𝒯) := Φ.symm.surjective.denseRange.dense_image
    Φ.symm.continuous (h𝒮.prod h𝒯)
  have h2 := coupledOperator_eq (R₁ := R₁) (R₂ := R₂) (N := N) (N' := N') (κ := κ) hb
  rw [h2, hΦ]
  refine isBelow_withColumns _ h1 (b := (‖Φ.symm.toContinuousLinearMap‖ + 1) *
    (|c| * (2 * ‖Φ.toContinuousLinearMap‖))) ?_
  rintro _ ⟨⟨f, g⟩, ⟨hf, hg⟩, rfl⟩ y
  obtain ⟨K, hK⟩ : ∃ K, coupledOperator R₁ R₂ N N' b₁ b₂ κ (Φ.symm (f, g)) = K := ⟨_, rfl⟩
  have h3 : Φ.symm (f, g) + (fibreMul volume 2 b + κ • pathCoupling N N')
      (greenSum R₁ (adjoint R₂) (Φ.symm (f, g))) = K := by rw [← hK, h2]; rfl
  have h4 := lpProd_coupledOperator (R₁ := R₁) (R₂ := R₂) (N := N) (N' := N') (b₁ := b₁)
    (b₂ := b₂) (κ := κ) f g
  rw [hΦ, hK] at h4
  have h5 : greenSum R₁ (adjoint R₂) (Φ.symm (f, g)) = Φ.symm (R₁ f, adjoint R₂ g) := by
    subst hΦ
    refine (lpProd H₁ H₂ volume).injective ?_
    rw [lpProd_greenSum, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have h6 : Φ (K + ∑ i, y i • Φ.symm (0, a i)) = (greenOperator R₁ b₁ f -
      κ • adjoint N' (adjoint R₂ g), greenOperator (adjoint R₂) (adjointTerm b₂) g +
        κ • N (R₁ f) + ∑ i, y i • a i) := by
    rw [map_add, map_sum, h4]
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  have h7 := h f hf g hg y
  rw [h3, h5]
  generalize K + ∑ i, y i • Φ.symm (0, a i) = K' at h6 ⊢
  have h8 : ‖R₁ f‖ + ‖adjoint R₂ g‖ + ‖y‖ ≤ |c| * (2 * ‖Φ.toContinuousLinearMap‖) * ‖K'‖ := by
    refine h7.trans ((mul_le_mul (le_abs_self c) ?_ (by positivity) (abs_nonneg c)).trans_eq
      (mul_assoc _ _ _).symm)
    have h9 : ‖Φ K'‖ ≤ ‖Φ.toContinuousLinearMap‖ * ‖K'‖ := Φ.toContinuousLinearMap.le_opNorm K'
    have h10 := norm_fst_le (Φ K')
    have h11 := norm_snd_le (Φ K')
    rw [h6] at h9 h10 h11
    linarith
  have h9 : ‖Φ.symm (R₁ f, adjoint R₂ g)‖ ≤
      ‖Φ.symm.toContinuousLinearMap‖ * (‖R₁ f‖ + ‖adjoint R₂ g‖) :=
    Φ.symm.toContinuousLinearMap.le_opNorm_of_le (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h8 (by positivity :
    0 ≤ ‖Φ.symm.toContinuousLinearMap‖ + 1)).trans_eq (mul_assoc _ _ _).symm)
  have h10 : 0 ≤ ‖Φ.symm.toContinuousLinearMap‖ * ‖y‖ := by positivity
  linarith [norm_nonneg (R₁ f), norm_nonneg (adjoint R₂ g)]

/-- **Coupled operators are bounded below** if this is so on dense sets. -/
theorem isBelow_coupledOperator {𝒮 : Set (SquarePaths H₁)} {𝒯 : Set (SquarePaths H₂)}
    (h𝒮 : Dense 𝒮) (h𝒯 : Dense 𝒯) {c : ℝ} (h : ∀ f ∈ 𝒮, ∀ g ∈ 𝒯, ‖R₁ f‖ + ‖adjoint R₂ g‖ ≤
      c * (‖greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g)‖ +
        ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f)‖)) :
    IsBelow (coupledOperator R₁ R₂ N N' b₁ b₂ κ) := by
  obtain ⟨c', hc', h1⟩ := isBelow_withColumns_coupledOperator (R₁ := R₁) (R₂ := R₂) (N := N)
    (N' := N') (b₁ := b₁) (b₂ := b₂) (κ := κ) h𝒮 h𝒯 (a := fun i : Fin 0 => i.elim0) (c := c)
      fun f hf g hg y => by
        rw [Subsingleton.elim y 0, norm_zero, add_zero, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero]
        exact h f hf g hg
  refine ⟨c', hc', fun f => ?_⟩
  have h2 := h1 (f, 0)
  rwa [withColumns_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg _), Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h2

private theorem isBelow_withoutBorder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : E →L[ℝ] F} (h : IsBelow K) :
    IsBelow (withoutBorder K) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun x => ?_⟩
  rw [Prod.norm_def, Subsingleton.elim x.2 0, norm_zero, max_eq_left (norm_nonneg _)]
  exact (h x.1).trans (le_max_left _ _)

section Beside

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R B K : PathOperator H} {R' K' : PathOperator H'}

/-- **Operators become complex linear** beside a static one if they are bounded below on a dense
set all the time. -/
theorem isLinearBeside_withoutBorder {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
    {β' : H' →L[ℝ] H'} (hJ : IsComplexFor (greenSum R R') J C) (hK : K = .id ℝ _ + B ∘L R)
    {𝒯 : Set (SquarePaths (WithLp 2 (H × H')))} (h𝒯 : Dense 𝒯)
    (h : ∀ z : unitInterval, ∃ c : ℝ, ∀ f ∈ 𝒯, ‖greenSum R R' f‖ ≤
      c * ‖greenSum K (greenOperator R' (.const ℝ β')) f - (z / 2 : ℝ) •
        (greenSum K (greenOperator R' (.const ℝ β')) f + J.compLpL 2 volume
          (greenSum K (greenOperator R' (.const ℝ β')) (onUnknowns (greenSum R R') J C f)))‖) :
    IsLinearBeside R R' J C β' (withoutBorder K) := by
  intro z
  obtain ⟨c, hc⟩ := h z
  obtain ⟨B', h2⟩ : ∃ B', greenSum K (greenOperator R' (.const ℝ β')) =
      .id ℝ _ + B' ∘L greenSum R R' := ⟨greenSum B (fibreMul volume 2 (.const ℝ β')), by
    rw [hK]
    exact greenSum_id_add_comp _⟩
  rw [greenTogether_eq_withoutBorder]
  rw [h2] at hc ⊢
  have h3 := linearised_withoutBorder hJ (B := B') z
  rw [h3]
  have h4 (A L : PathOperator (WithLp 2 (H × H'))) (hL : L = .id ℝ _ + A ∘L greenSum R R')
      (h5 : ∀ f ∈ 𝒯, ‖greenSum R R' f‖ ≤ c * ‖L f‖) : IsBelow L := by
    have h6 : 0 < 1 + ‖A‖ * |c| := by positivity
    have h7 : 𝒯 ⊆ {f | ‖f‖ ≤ (1 + ‖A‖ * |c|) * ‖L f‖} := by
      intro f hf
      change ‖f‖ ≤ (1 + ‖A‖ * |c|) * ‖L f‖
      have h8 : L f = f + A (greenSum R R' f) := DFunLike.congr_fun hL f
      have h9 : ‖A (greenSum R R' f)‖ ≤ ‖A‖ * (|c| * ‖L f‖) := A.le_opNorm_of_le
        ((h5 f hf).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)))
      have h10 := norm_sub_le (L f) (A (greenSum R R' f))
      rw [sub_eq_iff_eq_add.2 h8] at h10
      linarith
    refine ⟨(1 + ‖A‖ * |c|)⁻¹, by positivity, fun x => (inv_mul_le_iff₀ h6).2 ?_⟩
    exact closure_minimal h7 (isClosed_le continuous_norm
      (continuous_const.mul L.continuous.norm)) (h𝒯 x)
  refine isBelow_withoutBorder (h4 _ _ rfl fun f hf => ?_)
  exact (hc f hf).trans_eq (congrArg (fun x => c * ‖x.1‖) (DFunLike.congr_fun h3 (f, 0)))

end Beside

end FurtherProofs.InstantonKnot
