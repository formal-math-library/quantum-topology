/-
Products of functions of the time and vectors on which a static operator is determined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticInverse
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# A core of static operators over the line

Let `G` be the inverse of a self-adjoint operator `A` on a Hilbert space. The operator `d/dt + A`
over the line is determined by its values on products `φ(t) G g` of smooth functions of the time and
vectors: these values are dense.

## Main result

* `FurtherProofs.InstantonKnot.dense_of_product_mem`
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : ℝ → ℝ}

/-- Products of a function of the time and a vector. -/
private def productPath (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (g : H) : SquarePaths H :=
  ((hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport (p := 2) (μ := volume)
    (hc.smul_right (f' := fun _ => g))).toLp fun t => φ t • g

private theorem coeFn_productPath (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (g : H) :
    productPath hφ hc g =ᵐ[volume] fun t => φ t • g := MemLp.coeFn_toLp _

/-- The derivatives of moved products. -/
private theorem hasDerivAt_productPath (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (g : H)
    (s : ℝ) : ∃ (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ),
      cutPath 1 s (productPath hφ hc g) = productPath hψ hψc g ∧
      HasDerivAt (fun s => cutPath 1 s (productPath hφ hc g))
        (productPath hψ.deriv' hψc.deriv g) s := by
  have h1 : ContDiff ℝ ∞ fun t => φ (t + s) := hφ.comp (contDiff_id.add contDiff_const)
  have h2 : HasCompactSupport fun t => φ (t + s) := hc.comp_homeomorph (.addRight s)
  have h3 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (h1 : ContDiff ℝ ∞ fun t => φ (t + s)) (h2 : HasCompactSupport fun t => φ (t + s)) :
      cutPath 1 s (productPath hφ hc g) = productPath h1 h2 g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cutPath_one s (productPath hφ hc g), coeFn_productPath h1 h2 g,
      (measurePreserving_add_right volume s).quasiMeasurePreserving.ae
        (coeFn_productPath hφ hc g)] with t h4 h5 h6
    rw [h4, h5, h6]
  refine ⟨_, h1, h2, h3 hφ hc h1 h2, ?_⟩
  have h4 : deriv (fun t => φ (t + s)) = fun t => deriv φ (t + s) :=
    funext fun t => deriv_comp_add_const φ s t
  have h5 : deriv (fun t => φ t • g) = fun t => deriv φ t • g :=
    funext fun t => ((hφ.differentiable (by simp) t).hasDerivAt.smul_const g).deriv
  have hu : ContDiff ℝ 1 fun t => φ t • g := (hφ.smul contDiff_const).of_le (by simp)
  have hu' : HasCompactSupport fun t => φ t • g := hc.smul_right (f' := fun _ => g)
  have h6 : IsTimeDeriv (productPath hφ hc g) (productPath hφ.deriv' hc.deriv g) := by
    refine (isTimeDeriv_of_hasCompactSupport hu hu' _
      ((hu.continuous_deriv le_rfl).memLp_of_hasCompactSupport hu'.deriv)).congr_deriv
        (Lp.ext ((MemLp.coeFn_toLp _).trans ?_))
    rw [h5]
    exact (coeFn_productPath hφ.deriv' hc.deriv g).symm
  refine (h6.hasDerivAt s).congr_deriv ?_
  rw [h3 hφ.deriv' hc.deriv (h4 ▸ h1.deriv') (h4 ▸ h2.deriv)]
  congr 1
  exact h4.symm

variable [CompleteSpace H]

/-- The inner products with these paths. -/
private theorem inner_productPath (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (g : H)
    (w : SquarePaths H) : ⟪g, ∫ t, φ t • w t⟫ = ⟪productPath hφ hc g, w⟫ := by
  have h1 : Integrable fun t => φ t • w t :=
    ((Lp.memLp w).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
  rw [← integral_inner h1, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_productPath hφ hc g] with t h2
  rw [h2, real_inner_smul_left, real_inner_smul_right]

/-- Paths which are orthogonal to all products vanish. -/
private theorem eq_zero_of_forall_productPath {w : SquarePaths H}
    (h : ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (g : H),
      ⟪productPath hφ hc g, w⟫ = 0) : w = 0 := by
  have h1 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp w).locallyIntegrable one_le_two) fun φ hφ hc => ext_inner_left ℝ fun g => by
      rw [inner_productPath hφ hc, h, inner_zero_right]
  refine Lp.ext ?_
  filter_upwards [h1, Lp.coeFn_zero H 2 volume] with t h2 h3
  exact h2.trans h3.symm

/-- **Products of functions of the time and vectors** are a core of static operators. -/
theorem dense_of_product_mem {G : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric) {E : Set H}
    (hE : Dense E) {P : Submodule ℝ (SquarePaths H)}
    (hP : ∀ g ∈ E, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ f ∈ P, f =ᵐ[volume] fun t => deriv φ t • G g + φ t • g) :
    Dense (P : Set (SquarePaths H)) := by
  refine Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun w hw => ?_))
  set W := G.compLpL 2 volume w with hW
  have h1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (g : H) :
      ⟪productPath hφ hc g, w⟫ + ⟪productPath hφ.deriv' hc.deriv g, W⟫ = 0 := by
    rw [← inner_productPath hφ hc, ← inner_productPath hφ.deriv' hc.deriv, ← inner_add_right]
    refine hE.induction (P := fun g => ⟪g, _⟫ = 0) (fun g hg => ?_)
      (isClosed_eq (by fun_prop) continuous_const) g
    obtain ⟨f, hf, hf'⟩ := hP g hg φ hφ hc
    have h2 : f = productPath hφ hc g + G.compLpL 2 volume (productPath hφ.deriv' hc.deriv g) := by
      refine Lp.ext ?_
      filter_upwards [hf', Lp.coeFn_add (productPath hφ hc g)
        (G.compLpL 2 volume (productPath hφ.deriv' hc.deriv g)), coeFn_productPath hφ hc g,
        G.coeFn_compLpL (productPath hφ.deriv' hc.deriv g),
        coeFn_productPath hφ.deriv' hc.deriv g] with t h3 h4 h5 h6 h7
      rw [h3, h4, Pi.add_apply, h5, h6, h7, map_smul, add_comm]
    rw [inner_add_right, inner_productPath hφ hc, inner_productPath hφ.deriv' hc.deriv, hW,
      ← inner_compLpL hG, ← inner_add_left, ← h2]
    exact hw f hf
  have h2 (c : ℝ) : cutPath 1 c W = W + ∫ s in (0 : ℝ)..c, cutPath 1 s w := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_productPath fun φ hφ hc g => ?_
    set x := productPath hφ hc g with hx
    have h3 (s : ℝ) : HasDerivAt (fun s => ⟪x, cutPath 1 s W⟫) ⟪x, cutPath 1 s w⟫ s := by
      have h4 (s : ℝ) (y : SquarePaths H) : ⟪x, cutPath 1 s y⟫ = ⟪cutPath 1 (-s) x, y⟫ := by
        rw [← inner_cutPath_one s (cutPath 1 (-s) x), cutPath_one_add, add_neg_cancel, cutPath_one]
      obtain ⟨ψ, hψ, hψc, h5, h6⟩ := hasDerivAt_productPath hφ hc g (-s)
      have h7 := (h6.scomp s (hasDerivAt_neg s)).inner ℝ (hasDerivAt_const s W)
      simp only [h4]
      refine h7.congr_deriv ?_
      have h8 := h1 hψ hψc g
      rw [inner_zero_right, zero_add, neg_one_smul, inner_neg_left, hx, h5]
      linarith
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c)
      (fun s _ => h3 s) ((continuous_const.inner (continuous_cutPath_one w)).intervalIntegrable _ _)
    rw [cutPath_one] at h4
    have h5 : ⟪x, ∫ s in (0 : ℝ)..c, cutPath 1 s w⟫ = ∫ s in (0 : ℝ)..c, ⟪x, cutPath 1 s w⟫ :=
      ((innerSL ℝ x).intervalIntegral_comp_comm
        ((continuous_cutPath_one w).intervalIntegrable _ _)).symm
    rw [inner_sub_right, inner_add_right, h5, h4]
    ring
  have h3 : IsTimeDeriv W w := isTimeDeriv_iff.2 h2
  have h4 := norm_le_norm_staticMap (G := -G) (fun x y => by simpa using hG x y) ⟨(W, w), h3⟩
  have h5 : staticMap (-G) ⟨(W, w), h3⟩ = 0 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add W ((-G).compLpL 2 volume w), G.coeFn_compLpL w,
      (-G).coeFn_compLpL w, Lp.coeFn_zero H 2 volume] with t k1 k2 k3 k4
    rw [staticMap_apply, k1, k4, Pi.add_apply, k2, k3, neg_apply, add_neg_cancel, Pi.zero_apply]
  rw [h5, norm_zero, norm_le_zero_iff] at h4
  rw [show W = 0 from h4] at h3
  exact h3.unique (timeGraph H).zero_mem

end FurtherProofs.InstantonKnot
