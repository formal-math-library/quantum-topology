/-
Isomorphisms of the values of paths and operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried

/-!
# Isomorphisms of the values

An isomorphism of two Hilbert spaces acts on the values of paths.  It carries Green operators to
Green operators, and the operators `1 + b R` with their coherent signs to such operators.

## Main definitions

* `FurtherProofs.InstantonKnot.pathEquiv A`: the isomorphism `A` of the values acts on paths.
* `FurtherProofs.InstantonKnot.operatorEquiv A`: it acts on operators on paths.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.congr`: **Green operators** are carried along.
* `FurtherProofs.InstantonKnot.IsGreenLine.congr`: **coherent signs** are carried along.
-/

open scoped BoundedContinuousFunction
open Set MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] (A : H ≃L[ℝ] H')

/-- Square integrable paths in isomorphic spaces. -/
def pathEquiv : SquarePaths H ≃L[ℝ] SquarePaths H' := A.compLpL volume 2

theorem coeFn_pathEquiv (f : SquarePaths H) : pathEquiv A f =ᵐ[volume] fun t => A (f t) :=
  A.coeFn_compLpL volume 2 f

theorem pathEquiv_cutPath (θ : ℝ →ᵇ ℝ) (c : ℝ) (f : SquarePaths H) :
    pathEquiv A (cutPath θ c f) = cutPath θ c (pathEquiv A f) :=
  compLpL_cutPath (A : H →L[ℝ] H') θ c f

/-- **Paths are cut** before and after an isomorphism of the values. -/
theorem isCarried_pathEquiv {σ : ℝ} (hσ : σ * σ = 1) (a : ℝ) (r : Ioi (0 : ℝ)) :
    (timePieces hσ a r).IsCarried (timePieces hσ a r) (pathEquiv A) (pathEquiv A)
      ((pathEquiv A).prodCongr (pathEquiv A)) ((pathEquiv A).prodCongr (pathEquiv A)) := by
  have h1 (f : SquarePaths H) : (timePieces hσ a r).cut (pathEquiv A f) =
      (pathEquiv A).prodCongr (pathEquiv A) ((timePieces hσ a r).cut f) :=
    Prod.ext (pathEquiv_cutPath A _ _ f).symm (pathEquiv_cutPath A _ _ f).symm
  have h2 (w : SquarePaths H × SquarePaths H) :
      (timePieces hσ a r).glue ((pathEquiv A).prodCongr (pathEquiv A) w) =
        pathEquiv A ((timePieces hσ a r).glue w) :=
    ((map_add (pathEquiv A) _ _).trans (congrArg₂ (· + ·) (pathEquiv_cutPath A _ _ w.1)
      (pathEquiv_cutPath A _ _ w.2))).symm
  exact ⟨h1, h1, h2, h2⟩

/-- Operators on square integrable paths in isomorphic spaces. -/
def operatorEquiv : (SquarePaths H →L[ℝ] SquarePaths H) ≃L[ℝ] SquarePaths H' →L[ℝ] SquarePaths H' :=
  (pathEquiv A).arrowCongr (pathEquiv A)

variable {R : SquarePaths H →L[ℝ] SquarePaths H}

theorem operatorEquiv_apply_pathEquiv (f : SquarePaths H) :
    operatorEquiv A R (pathEquiv A f) = pathEquiv A (R f) :=
  congrArg (fun f => pathEquiv A (R f)) ((pathEquiv A).symm_apply_apply f)

/-- **Green operators** are carried along. -/
theorem IsGreen.congr (hR : IsGreen R) : IsGreen (operatorEquiv A R) where
  exists_norm_sub_le := by
    obtain ⟨c₀, h0⟩ := hR.exists_norm_sub_le
    refine ⟨‖(pathEquiv A).toContinuousLinearMap‖ * |c₀| *
      ‖(pathEquiv A).symm.toContinuousLinearMap‖, fun θ c s hθ h1 hs f => ?_⟩
    obtain ⟨f, rfl⟩ := (pathEquiv A).surjective f
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
    have h2 := (pathEquiv A).symm.toContinuousLinearMap.le_opNorm (pathEquiv A f)
    rw [ContinuousLinearEquiv.coe_coe, (pathEquiv A).symm_apply_apply] at h2
    rw [← pathEquiv_cutPath, operatorEquiv_apply_pathEquiv, operatorEquiv_apply_pathEquiv,
      ← pathEquiv_cutPath, ← map_sub]
    refine ((pathEquiv A).toContinuousLinearMap.le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((h0 θ c s hθ h1 hs f).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_abs_self c₀) hs0) h2 (norm_nonneg _) (by positivity)))
        (norm_nonneg _)).trans_eq ?_
    ring
  mem_approximable {θ} hθ := by
    have h1 := comp_mem_approximable (pathEquiv A).toContinuousLinearMap (mem_approximable_comp
      (hR.mem_approximable hθ) (pathEquiv A).symm.toContinuousLinearMap)
    convert h1 using 1
    exact ContinuousLinearMap.ext fun f => (pathEquiv_cutPath A θ 0 _).symm

/-- The operators `1 + b R` are carried along. -/
theorem operatorEquiv_greenOperator {b : ℝ →ᵇ H →L[ℝ] H} {b' : ℝ →ᵇ H' →L[ℝ] H'}
    (h : ∀ t, b' t = A.arrowCongr A (b t)) :
    operatorEquiv A (greenOperator R b) = greenOperator (operatorEquiv A R) b' := by
  refine ContinuousLinearMap.ext fun f => ?_
  obtain ⟨f, rfl⟩ := (pathEquiv A).surjective f
  rw [operatorEquiv_apply_pathEquiv]
  refine (map_add (pathEquiv A) f _).trans (congrArg (pathEquiv A f + ·) ?_)
  change pathEquiv A (fibreMul volume 2 b (R f)) =
    fibreMul volume 2 b' (operatorEquiv A R (pathEquiv A f))
  rw [operatorEquiv_apply_pathEquiv]
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul b' (pathEquiv A (R f)), coeFn_pathEquiv A (R f),
    coeFn_pathEquiv A (fibreMul volume 2 b (R f)), coeFn_fibreMul b (R f)] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h]
  exact (congrArg (fun x => A (b t x)) (A.symm_apply_apply _)).symm

/-- Operators with two limits in isomorphic spaces. -/
theorem greenHull_subset_carriedClass {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} :
    greenHull σ (operatorEquiv A R) (A.arrowCongr A β₀) (A.arrowCongr A β₁) ⊆
      carriedClass (pathEquiv A) (pathEquiv A) (greenHull σ R β₀ β₁) := by
  rintro T ⟨_, ⟨b, h₀, h₁, rfl⟩, hT⟩
  let c : (H' →L[ℝ] H') →L[ℝ] H →L[ℝ] H := (A.arrowCongr A).symm.toContinuousLinearMap
  have hb (t : ℝ) : b t = A.arrowCongr A (c.compLeftContinuousBounded ℝ b t) :=
    ((A.arrowCongr A).apply_symm_apply (b t)).symm
  have h2 (β : H →L[ℝ] H) : c (A.arrowCongr A β) = β := (A.arrowCongr A).symm_apply_apply β
  refine ⟨greenOperator R (c.compLeftContinuousBounded ℝ b), ⟨_, ?_, ?_, rfl⟩, ?_⟩
  · have h3 := (c.continuous.tendsto _).comp h₀
    rwa [h2] at h3
  · have h3 := (c.continuous.tendsto _).comp h₁
    rwa [h2] at h3
  · rw [← operatorEquiv_greenOperator A hb] at hT
    have h3 := comp_mem_approximable (pathEquiv A).symm.toContinuousLinearMap
      (mem_approximable_comp hT (pathEquiv A).toContinuousLinearMap)
    convert h3 using 1
    refine ContinuousLinearMap.ext fun f => ?_
    change (pathEquiv A).symm (T (pathEquiv A f)) - _ = (pathEquiv A).symm (T (pathEquiv A f) -
      operatorEquiv A _ (pathEquiv A f))
    rw [operatorEquiv_apply_pathEquiv, map_sub, ContinuousLinearEquiv.symm_apply_apply]
    rfl

/-- **Operators with two limits** are carried along. -/
theorem carriedClass_greenHull {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} :
    carriedClass (pathEquiv A) (pathEquiv A) (greenHull σ R β₀ β₁) =
      greenHull σ (operatorEquiv A R) (A.arrowCongr A β₀) (A.arrowCongr A β₁) := by
  refine Subset.antisymm (fun T hT => ?_) (greenHull_subset_carriedClass A)
  have h1 : operatorEquiv A.symm (operatorEquiv A R) = R := (operatorEquiv A).symm_apply_apply R
  have h2 (β : H →L[ℝ] H) : A.symm.arrowCongr A.symm (A.arrowCongr A β) = β :=
    (A.arrowCongr A).symm_apply_apply β
  have h3 := greenHull_subset_carriedClass (σ := σ) A.symm (R := operatorEquiv A R)
    (β₀ := A.arrowCongr A β₀) (β₁ := A.arrowCongr A β₁)
  rw [h1, h2, h2] at h3
  exact (congrArg (· ∈ greenHull σ (operatorEquiv A R) (A.arrowCongr A β₀) (A.arrowCongr A β₁))
    ((operatorEquiv A).apply_symm_apply T)).mp (h3 hT)

/-- **Coherent signs** are carried along. -/
theorem IsGreenLine.congr [CompleteSpace H] [CompleteSpace H'] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}
    {β : 𝓛 → H →L[ℝ] H} {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    (h : IsGreenLine hσ R β τ) : IsGreenLine hσ (operatorEquiv A R)
      (fun s => A.arrowCongr A (β s)) fun s t => (τ s t).carried (pathEquiv A) (pathEquiv A) := by
  have hi (s : 𝓛) : (greenOperator (operatorEquiv A R)
      (.const ℝ (A.arrowCongr A (β s)))).IsInvertible := by
    obtain ⟨e, he⟩ := h.isInvertible s
    rw [← operatorEquiv_greenOperator A (b := .const ℝ (β s)) fun _ => rfl, ← he]
    exact ⟨((pathEquiv A).symm.trans e).trans (pathEquiv A), rfl⟩
  exact ⟨h.isGreen.congr A, hi, h.isSignedLine.carried (fun r s t => .of_forall fun a =>
    ((h.isGreen.congr A).isGlueing hσ a (hi r) (hi s) (hi t)).hull)
      (fun _ _ => greenHull_subset_carriedClass A) (.of_forall fun a η hη => .of_forall fun r =>
        (isCarried_pathEquiv A hσ a r).isNearlyCarried hη.le)⟩

end FurtherProofs.InstantonKnot
