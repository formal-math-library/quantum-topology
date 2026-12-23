/-
The two-form on connections on an interval and its contraction with gauge directions.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Calculus of the two-form on connections over an interval

For a continuous connection `A` on `[0, 1]` with values in a Lie algebra, the left translated
variation `ζ` of the parallel transport in the direction `α` solves `ζ' + [A, ζ] = α`, `ζ 0 = 0`.
In these terms the two-form of connections is
`ε (α, β) = ½ ∫ ((ζ_α, β) - (ζ_β, α))`.  Its contraction with gauge directions is an identity of
calculus, stated for any solutions of these equations, so that it applies to any construction of
the parallel transport.

## Main results

* `QuasiHamiltonian.loopTwoForm_gauge`: the contraction with a gauge direction.
-/

open Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

namespace QuasiHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {br : E →L[ℝ] E →L[ℝ] E}
  {B : E →L[ℝ] E →L[ℝ] ℝ} {A α β x y : ℝ → E}

/-- The function `ζ` is the left translated variation of the parallel transport of the connection
`A` in the direction `α`. -/
structure IsVariation (br : E →L[ℝ] E →L[ℝ] E) (A α ζ : ℝ → E) : Prop where
  /-- It vanishes at the start. -/
  apply_zero : ζ 0 = 0
  /-- It is continuous on the interval. -/
  continuousOn : ContinuousOn ζ (Icc 0 1)
  /-- It solves the linearised equation. -/
  hasDerivAt : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ζ (α s - br (A s) (ζ s)) s

/-- The fundamental theorem of calculus for the pairing of two solutions of linearised equations:
the connection cancels by invariance. -/
theorem integral_pairing {a b t : ℝ → E}
    (hinv : ∀ s c d, B (br (t s) c) d + B c (br (t s) d) = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : ContinuousOn x (Icc 0 1))
    (hy : ContinuousOn y (Icc 0 1)) (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1))
    (hdx : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt x (a s - br (t s) (x s)) s)
    (hdy : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt y (b s - br (t s) (y s)) s) :
    ∫ s in (0 : ℝ)..r, (B (a s) (y s) + B (x s) (b s)) = B (x r) (y r) - B (x 0) (y 0) := by
  have hsub : Icc (0 : ℝ) r ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hr.2
  have cB : ∀ {f g : ℝ → E}, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      ContinuousOn (fun s => B (f s) (g s)) (Icc 0 r) := fun hf hg =>
    ((B.continuous.comp_continuousOn hf).clm_apply hg).mono hsub
  refine integral_eq_sub_of_hasDerivAt_of_le (f := fun s => B (x s) (y s)) hr.1 (cB hx hy)
    (fun s hs => ?_) (((cB ha hy).add (cB hx hb)).intervalIntegrable_of_Icc hr.1)
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le hr.2⟩
  refine (B.hasDerivAt_of_bilinear (fun _ => hdx s hs') fun _ => hdy s hs').congr_deriv ?_
  simp only [map_sub, sub_apply]
  linarith [hinv s (x s) (y s)]

variable (B) in
/-- The two-form on connections in terms of the variations `x` of `α` and `y` of `β`. -/
def loopTwoForm (x α y β : ℝ → E) : ℝ :=
  2⁻¹ * ∫ s in (0 : ℝ)..1, (B (x s) (β s) - B (y s) (α s))

/-- The two-form is alternating. -/
theorem loopTwoForm_swap : loopTwoForm B y β x α = -loopTwoForm B x α y β := by
  rw [loopTwoForm, loopTwoForm, ← mul_neg, ← intervalIntegral.integral_neg]
  simp

/-- A gauge direction `ξ` has variation `c - ξ` for the parallel `c` with `c 0 = ξ 0`. -/
theorem IsVariation.gaugeDirection (hanti : ∀ a b, br a b = -br b a) {ξ ξ' c : ℝ → E}
    (hξc : ContinuousOn ξ (Icc 0 1)) (hξ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ξ (ξ' s) s)
    (hc0 : c 0 = ξ 0) (hcc : ContinuousOn c (Icc 0 1))
    (hc : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt c (-br (A s) (c s)) s) :
    IsVariation br A (fun s => br (ξ s) (A s) - ξ' s) (c - ξ) where
  apply_zero := by simp [hc0]
  continuousOn := hcc.sub hξc
  hasDerivAt s hs := by
    refine ((hc s hs).sub (hξ s hs)).congr_deriv ?_
    simp only [Pi.sub_apply, map_sub, hanti (ξ s) (A s)]
    abel

/-- The contraction of the two-form with a gauge direction. -/
theorem loopTwoForm_gauge (hanti : ∀ a b, br a b = -br b a) (hs : ∀ a b, B a b = B b a)
    (hinv : ∀ s b c, B (br (A s) b) c + B b (br (A s) c) = 0) (hA : ContinuousOn A (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (hy : IsVariation br A β y) {ξ ξ' c : ℝ → E}
    (hξc : ContinuousOn ξ (Icc 0 1)) (hξ'c : ContinuousOn ξ' (Icc 0 1))
    (hξ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ξ (ξ' s) s) (hc0 : c 0 = ξ 0)
    (hcc : ContinuousOn c (Icc 0 1))
    (hc : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt c (-br (A s) (c s)) s) :
    loopTwoForm B (c - ξ) (fun s => br (ξ s) (A s) - ξ' s) y β =
      -(∫ s in (0 : ℝ)..1, B (β s) (ξ s)) + 2⁻¹ * B (c 1 + ξ 1) (y 1) := by
  have hv := IsVariation.gaugeDirection hanti hξc hξ hc0 hcc hc
  have hδ : ContinuousOn (fun s => br (ξ s) (A s) - ξ' s) (Icc 0 1) :=
    ((br.continuous.comp_continuousOn hξc).clm_apply hA).sub hξ'c
  have cB : ∀ {f g : ℝ → E}, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      IntervalIntegrable (fun s => B (f s) (g s)) volume 0 1 := fun hf hg =>
    ((B.continuous.comp_continuousOn hf).clm_apply hg).intervalIntegrable_of_Icc zero_le_one
  have h₁ := integral_pairing hinv (t := A) (right_mem_Icc.2 zero_le_one) hy.continuousOn
    hv.continuousOn hβ hδ hy.hasDerivAt hv.hasDerivAt
  have h₂ := integral_pairing hinv (t := A) (right_mem_Icc.2 zero_le_one) hcc hy.continuousOn
    continuousOn_const hβ (a := fun _ => 0) (fun s hs => by simpa using hc s hs) hy.hasDerivAt
  simp only [map_zero, zero_apply, zero_add, hy.apply_zero, sub_zero] at h₂
  rw [intervalIntegral.integral_add (cB hβ hv.continuousOn) (cB hy.continuousOn hδ),
    hv.apply_zero, map_zero, sub_zero] at h₁
  have e₁ : ∫ s in (0 : ℝ)..1, B ((c - ξ) s) (β s) =
      B (c 1) (y 1) - ∫ s in (0 : ℝ)..1, B (β s) (ξ s) := by
    rw [← h₂, ← intervalIntegral.integral_sub (cB hcc hβ) (cB hβ hξc)]
    refine integral_congr fun s _ => ?_
    simp [hs (β s) (ξ s)]
  have e₂ : ∫ s in (0 : ℝ)..1, B (β s) ((c - ξ) s) = ∫ s in (0 : ℝ)..1, B ((c - ξ) s) (β s) :=
    integral_congr fun s _ => hs _ _
  rw [loopTwoForm, intervalIntegral.integral_sub (cB hv.continuousOn hβ) (cB hy.continuousOn hδ)]
  rw [e₂, e₁] at h₁
  rw [e₁, map_add, add_apply]
  rw [Pi.sub_apply, map_sub, hs (y 1) (c 1), hs (y 1) (ξ 1)] at h₁
  linarith

end QuasiHamiltonian
