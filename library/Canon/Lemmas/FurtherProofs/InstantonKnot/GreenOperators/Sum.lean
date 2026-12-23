/-
Direct sums of operators over a line which are given by bounded operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumPieces

/-!
# Direct sums of Green operators

Paths in a direct sum of two Hilbert spaces are pairs of paths.  They are cut part by part, and the
direct sum of two Green operators is a Green operator.

## Main definitions

* `FurtherProofs.InstantonKnot.greenSum R R'`: the direct sum of two Green operators.
* `FurtherProofs.InstantonKnot.termSum β β'`: the direct sum of two terms.

## Main results

* `FurtherProofs.InstantonKnot.isCarried_timePieces`: **pairs of paths are cut** part by part.
* `FurtherProofs.InstantonKnot.IsGreen.sum`: **the direct sum** is a Green operator.
* `FurtherProofs.InstantonKnot.prodMap_mem_carriedClass_greenSum`: the direct sum of two operators
  with limits.
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory WithLp
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : SquarePaths H →L[ℝ] SquarePaths H}
  {R' : SquarePaths H' →L[ℝ] SquarePaths H'}

theorem lpProd_cutPath (θ : ℝ →ᵇ ℝ) (c : ℝ) (f : SquarePaths (WithLp 2 (H × H'))) :
    lpProd H H' volume (cutPath θ c f) =
      (cutPath θ c).prodMap (cutPath θ c) (lpProd H H' volume f) :=
  Prod.ext (compLpL_cutPath _ θ c f) (compLpL_cutPath _ θ c f)

/-- **Pairs of paths are cut** part by part. -/
theorem isCarried_timePieces {σ : ℝ} (hσ : σ * σ = 1) (a : ℝ) (r : Ioi (0 : ℝ)) :
    (timePieces (H := WithLp 2 (H × H')) hσ a r).IsCarried
      ((timePieces hσ a r).beside (timePieces hσ a r)) (lpProd H H' volume) (lpProd H H' volume)
      ((lpProd H H' volume).prodCongr (lpProd H H' volume))
      ((lpProd H H' volume).prodCongr (lpProd H H' volume)) where
  cut f := by
    have h1 := lpProd_cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 f
    have h2 := lpProd_cutPath (neckPath (-σ / r) (-1)) (σ * (2 * r - 2 * a)) f
    exact (Prod.ext h1 h2).symm
  cutF f := by
    have h1 := lpProd_cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 f
    have h2 := lpProd_cutPath (neckPath (-σ / r) (-1)) (σ * (2 * r - 2 * a)) f
    exact (Prod.ext h1 h2).symm
  glue f := by
    have h1 := lpProd_cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 f.1
    have h2 := lpProd_cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a))) f.2
    exact ((map_add (lpProd H H' volume) _ _).trans (congrArg₂ (· + ·) h1 h2)).symm
  glueF f := by
    have h1 := lpProd_cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 f.1
    have h2 := lpProd_cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a))) f.2
    exact ((map_add (lpProd H H' volume) _ _).trans (congrArg₂ (· + ·) h1 h2)).symm

/-- Operators on the paths in a Hilbert space. -/
abbrev PathOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Type _ :=
  SquarePaths H →L[ℝ] SquarePaths H

variable (R R') in
/-- The direct sum of two Green operators. -/
def greenSum : PathOperator (WithLp 2 (H × H')) :=
  (lpProd H H' volume).symm.toContinuousLinearMap ∘L R.prodMap R' ∘L
    (lpProd H H' volume).toContinuousLinearMap

theorem lpProd_greenSum (f : SquarePaths (WithLp 2 (H × H'))) :
    lpProd H H' volume (greenSum R R' f) = R.prodMap R' (lpProd H H' volume f) :=
  (lpProd H H' volume).apply_symm_apply _

/-- **The direct sum** of two Green operators is a Green operator. -/
theorem IsGreen.sum (h : IsGreen R) (h' : IsGreen R') :
    IsGreen (greenSum R R') where
  exists_norm_sub_le := by
    obtain ⟨C, hC⟩ := h.exists_norm_sub_le
    obtain ⟨C', hC'⟩ := h'.exists_norm_sub_le
    obtain ⟨K, hK, hCK, hCK'⟩ : ∃ K, 0 ≤ K ∧ C ≤ K ∧ C' ≤ K :=
      ⟨max 0 (max C C'), by simp, by simp, by simp⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ, lpProd H H' (volume : Measure ℝ) = Φ := ⟨_, rfl⟩
    refine ⟨‖Φ.symm.toContinuousLinearMap‖ * (K * ‖Φ.toContinuousLinearMap‖),
      fun θ c s hθ hθ' hs f => ?_⟩
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
    have h1 : Φ (greenSum R R' (cutPath θ c f) - cutPath θ c (greenSum R R' f)) =
        (R (cutPath θ c (Φ f).1) - cutPath θ c (R (Φ f).1),
          R' (cutPath θ c (Φ f).2) - cutPath θ c (R' (Φ f).2)) := by
      rw [map_sub, ← hΦ, lpProd_greenSum, lpProd_cutPath, lpProd_cutPath, lpProd_greenSum]
      rfl
    have h2 : ‖Φ (greenSum R R' (cutPath θ c f) - cutPath θ c (greenSum R R' f))‖ ≤
        K * s * ‖Φ f‖ := by
      rw [h1]
      exact max_le ((hC θ c s hθ hθ' hs _).trans (by gcongr; exact norm_fst_le (Φ f)))
        ((hC' θ c s hθ hθ' hs _).trans (by gcongr; exact norm_snd_le (Φ f)))
    have h3 := Φ.symm.toContinuousLinearMap.le_opNorm
      (Φ (greenSum R R' (cutPath θ c f) - cutPath θ c (greenSum R R' f)))
    rw [ContinuousLinearEquiv.coe_coe, Φ.symm_apply_apply] at h3
    refine h3.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (Φ.toContinuousLinearMap.le_opNorm f) (by positivity))) (norm_nonneg _)).trans_eq (by ring))
  mem_approximable {θ} hθ := by
    have h1 : cutPath θ 0 ∘L greenSum R R' = (lpProd H H' volume).symm.toContinuousLinearMap ∘L
        (cutPath θ 0 ∘L R).prodMap (cutPath θ 0 ∘L R') ∘L
          (lpProd H H' volume).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun f => (lpProd H H' volume).injective ?_
      have h2 := lpProd_cutPath (H := H) (H' := H') θ 0 (greenSum R R' f)
      rw [lpProd_greenSum] at h2
      exact h2.trans ((lpProd H H' volume).apply_symm_apply _).symm
    rw [h1]
    exact comp_mem_approximable _ (mem_approximable_comp (prodMap_mem_approximable
      (h.mem_approximable hθ) (h'.mem_approximable hθ)) _)

/-- The direct sum of two terms. -/
def termSum (β : H →L[ℝ] H) (β' : H' →L[ℝ] H') : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H') :=
  (prodContinuousLinearEquiv 2 ℝ H H').symm.toContinuousLinearMap ∘L β.prodMap β' ∘L
    (prodContinuousLinearEquiv 2 ℝ H H').toContinuousLinearMap

theorem continuous_termSum {X : Type*} [TopologicalSpace X] {β : X → H →L[ℝ] H}
    {β' : X → H' →L[ℝ] H'} (h : Continuous β) (h' : Continuous β') :
    Continuous fun x => termSum (β x) (β' x) :=
  continuous_const.clm_comp ((h.prod_mapL ℝ h').clm_comp continuous_const)

private theorem tendsto_termSum {X : Type*} {l : Filter X} {β : X → H →L[ℝ] H}
    {β' : X → H' →L[ℝ] H'} {γ : H →L[ℝ] H} {γ' : H' →L[ℝ] H'} (h : Tendsto β l (𝓝 γ))
    (h' : Tendsto β' l (𝓝 γ')) : Tendsto (fun x => termSum (β x) (β' x)) l (𝓝 (termSum γ γ')) :=
  Tendsto.comp (f := fun x => (β x, β' x)) (g := fun β => termSum β.1 β.2)
    ((continuous_termSum continuous_fst continuous_snd).tendsto (γ, γ')) (h.prodMk_nhds h')

variable {b : ℝ →ᵇ H →L[ℝ] H} {b' : ℝ →ᵇ H' →L[ℝ] H'}
  {c : ℝ →ᵇ WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}

/-- Terms act on pairs of paths part by part. -/
private theorem lpProd_fibreMul (hc : ∀ t, c t = termSum (b t) (b' t))
    (f : SquarePaths (WithLp 2 (H × H'))) : lpProd H H' volume (fibreMul volume 2 c f) =
      (fibreMul volume 2 b).prodMap (fibreMul volume 2 b') (lpProd H H' volume f) := by
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [(fstL 2 ℝ H H').coeFn_compLpL (p := 2) (fibreMul volume 2 c f),
      coeFn_fibreMul c f, coeFn_fibreMul b ((fstL 2 ℝ H H').compLpL 2 volume f),
      (fstL 2 ℝ H H').coeFn_compLpL (p := 2) f] with t h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h3.symm)
    rw [h2, h4, hc]
    rfl
  · filter_upwards [(sndL 2 ℝ H H').coeFn_compLpL (p := 2) (fibreMul volume 2 c f),
      coeFn_fibreMul c f, coeFn_fibreMul b' ((sndL 2 ℝ H H').compLpL 2 volume f),
      (sndL 2 ℝ H H').coeFn_compLpL (p := 2) f] with t h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h3.symm)
    rw [h2, h4, hc]
    rfl

/-- **Operators with direct sums of terms** are direct sums. -/
theorem lpProd_greenOperator (hc : ∀ t, c t = termSum (b t) (b' t))
    (f : SquarePaths (WithLp 2 (H × H'))) : lpProd H H' volume (greenOperator (greenSum R R') c f) =
      (greenOperator R b).prodMap (greenOperator R' b') (lpProd H H' volume f) := by
  have h1 := lpProd_fibreMul hc (greenSum R R' f)
  rw [lpProd_greenSum] at h1
  exact (map_add (lpProd H H' volume) _ _).trans (congrArg (lpProd H H' volume f + ·) h1)

set_option maxSynthPendingDepth 3 in
private theorem exists_eq_termSum (b : ℝ →ᵇ H →L[ℝ] H) (b' : ℝ →ᵇ H' →L[ℝ] H') :
    ∃ c : ℝ →ᵇ WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H'), ∀ t, c t = termSum (b t) (b' t) := by
  have h1 (t : ℝ) : ‖termSum (b t) (b' t)‖ ≤
      ‖(prodContinuousLinearEquiv 2 ℝ H H').symm.toContinuousLinearMap‖ *
        (‖ContinuousLinearMap.prodMapL ℝ H H H' H'‖ * max ‖b‖ ‖b'‖ *
          ‖(prodContinuousLinearEquiv 2 ℝ H H').toContinuousLinearMap‖) := by
    have h2 : ‖(b t).prodMap (b' t)‖ ≤ ‖ContinuousLinearMap.prodMapL ℝ H H H' H'‖ * max ‖b‖ ‖b'‖ :=
      (ContinuousLinearMap.prodMapL ℝ H H H' H').le_opNorm_of_le (x := (b t, b' t))
        (max_le_max (b.norm_coe_le_norm t) (b'.norm_coe_le_norm t))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_
      (norm_nonneg _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h2
      (norm_nonneg _))
  exact ⟨.ofNormedAddCommGroup (fun t => termSum (b t) (b' t))
    (continuous_termSum b.continuous b'.continuous) _ h1, fun _ => rfl⟩

/-- **The direct sum** of two operators with limits. -/
theorem prodMap_mem_carriedClass_greenSum {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} {β₀' β₁' : H' →L[ℝ] H'}
    {K : SquarePaths H →L[ℝ] SquarePaths H} {K' : SquarePaths H' →L[ℝ] SquarePaths H'}
    (hK : K ∈ greenOperators σ R β₀ β₁) (hK' : K' ∈ greenOperators σ R' β₀' β₁') :
    K.prodMap K' ∈ carriedClass (lpProd H H' volume) (lpProd H H' volume)
      (greenOperators σ (greenSum R R') (termSum β₀ β₀') (termSum β₁ β₁')) := by
  obtain ⟨b, hb, hb₁, rfl⟩ := hK
  obtain ⟨b', hb', hb₁', rfl⟩ := hK'
  obtain ⟨c, hc⟩ := exists_eq_termSum b b'
  refine ⟨c, ?_, ?_, ?_⟩
  · simp only [hc]
    exact tendsto_termSum hb hb'
  · simp only [hc]
    exact tendsto_termSum hb₁ hb₁'
  · refine ContinuousLinearMap.ext fun f => (lpProd H H' volume).symm_apply_eq.2 ?_
    exact (lpProd_greenOperator hc f).symm

end FurtherProofs.InstantonKnot
