/-
Paths which are read backwards and operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried

/-!
# Paths which are read backwards

If the time runs backwards, Green operators become Green operators, and the operators `1 + b R` with
their coherent signs become such operators.  The limits change their places.

## Main definitions

* `FurtherProofs.InstantonKnot.backwardPath`: a path which is read backwards.
* `FurtherProofs.InstantonKnot.backwardOperator`: the operators on these paths.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.backward`: **Green operators** are read backwards.
* `FurtherProofs.InstantonKnot.IsGreenLine.backward`: **coherent signs** are read backwards.
-/

open scoped BoundedContinuousFunction
open Set MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A path which is read backwards. -/
def backwardPath : SquarePaths H ≃ₗᵢ[ℝ] SquarePaths H :=
  have hp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have h (f : SquarePaths H) :
      Lp.compMeasurePreserving Neg.neg hp (Lp.compMeasurePreserving Neg.neg hp f) = f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving Neg.neg hp f) hp,
      hp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hp)] with t h1 h2
    rw [h1, Function.comp_apply, h2, Function.comp_apply, neg_neg]
  { Lp.compMeasurePreservingₗᵢ ℝ Neg.neg hp with
    invFun := Lp.compMeasurePreservingₗᵢ ℝ Neg.neg hp
    left_inv := h
    right_inv := h }

theorem coeFn_backwardPath (f : SquarePaths H) : backwardPath f =ᵐ[volume] fun t => f (-t) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

@[simp]
theorem backwardPath_backwardPath (f : SquarePaths H) : backwardPath (backwardPath f) = f :=
  backwardPath.symm_apply_apply f

/-- Paths which are read backwards are cut at the opposite time. -/
theorem backwardPath_cutPath {θ θ' : ℝ →ᵇ ℝ} {c c' : ℝ} (h : ∀ t, θ' t = θ (-t)) (hc : c' = -c)
    (f : SquarePaths H) : backwardPath (cutPath θ c f) = cutPath θ' c' (backwardPath f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_backwardPath (cutPath θ c f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (coeFn_cutPath θ c f),
    coeFn_cutPath θ' c' (backwardPath f),
    (measurePreserving_add_right volume c').quasiMeasurePreserving.ae (coeFn_backwardPath f)]
    with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h, hc]
  ring_nf

/-- **Paths which are read backwards** are cut for the other direction of the time. -/
theorem isCarried_backwardPath {σ σ' : ℝ} (hσ : σ * σ = 1) (hσ' : σ' * σ' = 1) (hσσ' : σ' = -σ)
    (a : ℝ) (r : Ioi (0 : ℝ)) : (timePieces (H := H) hσ a r).IsCarried (timePieces hσ' a r)
      backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv
      (backwardPath.toContinuousLinearEquiv.prodCongr backwardPath.toContinuousLinearEquiv)
      (backwardPath.toContinuousLinearEquiv.prodCongr backwardPath.toContinuousLinearEquiv) := by
  subst hσσ'
  have h0 (s b t : ℝ) : neckPath (-s / r) b t = neckPath (s / r) b (-t) := by
    rw [neckPath_apply, neckPath_apply]
    ring_nf
  have h1 (f : SquarePaths H) : (timePieces hσ' a r).cut (backwardPath f) =
      backwardPath.toContinuousLinearEquiv.prodCongr backwardPath.toContinuousLinearEquiv
        ((timePieces hσ a r).cut f) :=
    Prod.ext (backwardPath_cutPath (h0 σ _) neg_zero.symm f).symm
      (backwardPath_cutPath (h0 (-σ) _) (by ring) f).symm
  have h2 (w : SquarePaths H × SquarePaths H) : (timePieces hσ' a r).glue
      (backwardPath.toContinuousLinearEquiv.prodCongr backwardPath.toContinuousLinearEquiv w) =
        backwardPath ((timePieces hσ a r).glue w) :=
    ((map_add backwardPath _ _).trans (congrArg₂ (· + ·)
      (backwardPath_cutPath (h0 σ _) neg_zero.symm w.1)
      (backwardPath_cutPath (h0 (-σ) _) (by ring) w.2))).symm
  exact ⟨h1, h1, h2, h2⟩

/-- Operators on paths which are read backwards. -/
def backwardOperator (R : SquarePaths H →L[ℝ] SquarePaths H) : SquarePaths H →L[ℝ] SquarePaths H :=
  (backwardPath (H := H) : SquarePaths H →L[ℝ] SquarePaths H) ∘L R ∘L
    (backwardPath (H := H) : SquarePaths H →L[ℝ] SquarePaths H)

variable {R : SquarePaths H →L[ℝ] SquarePaths H}

/-- **Green operators** for the other direction of the time. -/
theorem IsGreen.backward (hR : IsGreen R) : IsGreen (backwardOperator R) where
  exists_norm_sub_le := by
    obtain ⟨C, h0⟩ := hR.exists_norm_sub_le
    refine ⟨C, fun θ c s hθ h1 hs f => ?_⟩
    let θ' : ℝ →ᵇ ℝ := θ.compContinuous ⟨Neg.neg, continuous_neg⟩
    have h2 (t : ℝ) : |deriv θ' t| ≤ s := by
      have h3 : deriv θ' t = -deriv θ (-t) := deriv_comp_neg θ t
      rw [h3, abs_neg]
      exact hs (-t)
    have h3 (f : SquarePaths H) : backwardPath (cutPath θ c f) =
        cutPath θ' (-c) (backwardPath f) := backwardPath_cutPath (fun _ => rfl) rfl f
    have h4 (f : SquarePaths H) : backwardPath (cutPath θ' (-c) f) =
        cutPath θ c (backwardPath f) :=
      backwardPath_cutPath (fun t => show θ t = θ (- -t) by rw [neg_neg]) (neg_neg c).symm f
    have h5 := h0 θ' (-c) s (hθ.comp contDiff_neg) (fun t => h1 (-t)) h2 (backwardPath f)
    rw [← h3, LinearIsometryEquiv.norm_map, ← backwardPath.norm_map, map_sub, h4] at h5
    exact h5
  mem_approximable {θ} hθ := by
    let θ' : ℝ →ᵇ ℝ := θ.compContinuous ⟨Neg.neg, continuous_neg⟩
    have hθ' : HasCompactSupport θ' := hθ.comp_homeomorph (Homeomorph.neg ℝ)
    have h1 := comp_mem_approximable (backwardPath (H := H) : SquarePaths H →L[ℝ] SquarePaths H)
      (mem_approximable_comp (hR.mem_approximable hθ')
        (backwardPath (H := H) : SquarePaths H →L[ℝ] SquarePaths H))
    convert h1 using 1
    exact ContinuousLinearMap.ext fun f => (backwardPath_cutPath
      (fun t => show θ t = θ (- -t) by rw [neg_neg]) neg_zero.symm _).symm

/-- The operators `1 + b R` on paths which are read backwards. -/
theorem backwardOperator_greenOperator {b b' : ℝ →ᵇ H →L[ℝ] H} (h : ∀ t, b' t = b (-t)) :
    backwardOperator (greenOperator R b) = greenOperator (backwardOperator R) b' := by
  refine ContinuousLinearMap.ext fun f => ?_
  refine (map_add backwardPath _ _).trans (congrArg₂ (· + ·) (backwardPath_backwardPath f) ?_)
  change backwardPath (fibreMul volume 2 b (R (backwardPath f))) =
    fibreMul volume 2 b' (backwardPath (R (backwardPath f)))
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul b' (backwardPath (R (backwardPath f))),
    coeFn_backwardPath (R (backwardPath f)),
    coeFn_backwardPath (fibreMul volume 2 b (R (backwardPath f))),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (coeFn_fibreMul b (R (backwardPath f)))] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h]

/-- Operators with two limits on paths which are read backwards. -/
theorem greenHull_subset_carriedClass_backwardPath {σ σ' : ℝ} (hσσ' : σ' = -σ)
    {β₀ β₁ : H →L[ℝ] H} : greenHull σ' (backwardOperator R) β₀ β₁ ⊆
      carriedClass backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv
        (greenHull σ R β₀ β₁) := by
  rintro T ⟨_, ⟨b, h₀, h₁, rfl⟩, hT⟩
  let b' : ℝ →ᵇ H →L[ℝ] H := b.compContinuous ⟨Neg.neg, continuous_neg⟩
  have hb (t : ℝ) : b' (σ * t) = b (σ' * t) := by
    rw [hσσ', neg_mul]
    rfl
  refine ⟨greenOperator R b', ⟨b', by simpa only [hb], by simpa only [hb], rfl⟩, ?_⟩
  rw [← backwardOperator_greenOperator (b := b') fun t => congrArg b (neg_neg t).symm] at hT
  have h3 := comp_mem_approximable (backwardPath (H := H) : SquarePaths H →L[ℝ] SquarePaths H)
    (mem_approximable_comp hT (backwardPath (H := H) : SquarePaths H →L[ℝ] SquarePaths H))
  convert h3 using 1
  refine ContinuousLinearMap.ext fun f => ?_
  change backwardPath (T (backwardPath f)) - _ = backwardPath (T (backwardPath f) -
    backwardPath (greenOperator R b' (backwardPath (backwardPath f))))
  rw [map_sub, backwardPath_backwardPath, backwardPath_backwardPath]
  rfl

/-- **Coherent signs** for the other direction of the time. -/
theorem IsGreenLine.backward [CompleteSpace H] {σ σ' : ℝ} {hσ : σ * σ = 1} {hσ' : σ' * σ' = 1}
    (hσσ' : σ' = -σ) {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} (h : IsGreenLine hσ R β τ) :
    IsGreenLine hσ' (backwardOperator R) β fun s t =>
      (τ s t).carried backwardPath.toContinuousLinearEquiv
        backwardPath.toContinuousLinearEquiv := by
  have hi (s : 𝓛) : (greenOperator (backwardOperator R) (.const ℝ (β s))).IsInvertible := by
    obtain ⟨e, he⟩ := h.isInvertible s
    rw [← backwardOperator_greenOperator (b := .const ℝ (β s)) fun _ => rfl, ← he]
    exact ⟨(backwardPath.toContinuousLinearEquiv.trans e).trans
      backwardPath.toContinuousLinearEquiv, rfl⟩
  exact ⟨h.isGreen.backward, hi, h.isSignedLine.carried (fun r s t => .of_forall fun a =>
    (h.isGreen.backward.isGlueing hσ' a (hi r) (hi s) (hi t)).hull)
      (fun _ _ => greenHull_subset_carriedClass_backwardPath hσσ') (.of_forall fun a η hη =>
        .of_forall fun r => (isCarried_backwardPath hσ hσ' hσσ' a r).isNearlyCarried hη.le)⟩

end FurtherProofs.InstantonKnot
