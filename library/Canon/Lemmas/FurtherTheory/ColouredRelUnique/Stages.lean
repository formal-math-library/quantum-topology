/-
Three families run one after the other.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Three families in succession

Smooth families over `[0, 1]` which begin where the one before ends are run through one after the
other, resting at the junctions, as one smooth family over the line.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_concat`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Three families in succession.** -/
theorem exists_concat {S : Set (ℝ × ℝ)} {f g h : ℝ × ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f (Icc 0 1 ×ˢ S))
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g (Icc 0 1 ×ˢ S))
    (hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ h (Icc 0 1 ×ˢ S))
    (hfg : ∀ q ∈ S, f (1, q) = g (0, q)) (hgh : ∀ q ∈ S, g (1, q) = h (0, q)) :
    ∃ α : ℝ → ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun x : ℝ × ℝ × ℝ => α x.1 x.2) (univ ×ˢ S) ∧
      α 0 = (fun q => f (0, q)) ∧ α 1 = (fun q => h (1, q)) ∧
      ∀ u, ∃ r ∈ Icc (0 : ℝ) 1,
        α u = (fun q => f (r, q)) ∨ α u = (fun q => g (r, q)) ∨ α u = fun q => h (r, q) := by
  let T : ℝ → ℝ := fun x => Real.smoothTransition (2 * x - 1 / 2)
  have hT : ContDiff ℝ ∞ T :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hTI : ∀ x, T x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hT0 : ∀ x ≤ 1 / 4, T x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hT1 : ∀ x, 3 / 4 ≤ x → T x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  let α : ℝ → ℝ × ℝ → M := fun u =>
    if u < 1 / 3 then fun q => f (T (3 * u), q)
    else if u < 2 / 3 then fun q => g (T (3 * u - 1), q) else fun q => h (T (3 * u - 2), q)
  have e₁ : ∀ u < 5 / 12, ∀ q ∈ S, α u q = f (T (3 * u), q) := by
    intro u hu q hq
    simp only [α]
    split_ifs with h₁ h₂
    · rfl
    · rw [hT0 _ (by linarith), hT1 _ (by linarith [not_lt.1 h₁])]
      exact (hfg q hq).symm
    · linarith [not_lt.1 h₂]
  have e₂ : ∀ u ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ q ∈ S, α u q = g (T (3 * u - 1), q) := by
    intro u hu q hq
    simp only [α]
    split_ifs with h₁ h₂
    · rw [hT1 _ (by linarith [hu.1]), hT0 _ (by linarith)]
      exact hfg q hq
    · rfl
    · rw [hT0 _ (by linarith [hu.2]), hT1 _ (by linarith [not_lt.1 h₂])]
      exact (hgh q hq).symm
  have e₃ : ∀ u, 7 / 12 < u → ∀ q ∈ S, α u q = h (T (3 * u - 2), q) := by
    intro u hu q hq
    simp only [α]
    split_ifs with h₁ h₂
    · linarith
    · rw [hT1 _ (by linarith), hT0 _ (by linarith)]
      exact hgh q hq
    · rfl
  have hcomp : ∀ {F : ℝ × ℝ × ℝ → M} {τ : ℝ → ℝ},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ F (Icc 0 1 ×ˢ S) → ContDiff ℝ ∞ τ →
      (∀ u, τ u ∈ Icc (0 : ℝ) 1) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun x : ℝ × ℝ × ℝ => F (τ x.1, x.2)) (univ ×ˢ S) :=
    fun hF hτ hm => hF.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun x hx => ⟨hm _, hx.2⟩
  have k₁ := hcomp hf (hT.comp (contDiff_const (c := (3 : ℝ)) |>.mul contDiff_id)) fun u => hTI _
  have k₂ := hcomp hg (hT.comp (((contDiff_const (c := (3 : ℝ))).mul contDiff_id).sub
    (contDiff_const (c := (1 : ℝ))))) fun u => hTI _
  have k₃ := hcomp hh (hT.comp (((contDiff_const (c := (3 : ℝ))).mul contDiff_id).sub
    (contDiff_const (c := (2 : ℝ))))) fun u => hTI _
  refine ⟨α, fun x hx => ?_, ?_, ?_, fun u => ?_⟩
  · have hon : ∀ {F : ℝ × ℝ × ℝ → M} {U : Set ℝ}, IsOpen U → x.1 ∈ U →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ F (univ ×ˢ S) → (∀ u ∈ U, ∀ q ∈ S, α u q = F (u, q)) →
        ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun x => α x.1 x.2) (univ ×ˢ S) x :=
      fun hU hxU hF he => (hF x hx).congr_of_eventuallyEq
        (eventually_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((hU.preimage continuous_fst).mem_nhds hxU))) fun y hy => he y.1 hy.2 y.2 hy.1.2)
        (he x.1 hxU x.2 hx.2)
    rcases lt_or_ge x.1 (5 / 12) with h₁ | h₁
    · exact hon (U := Iio (5 / 12)) isOpen_Iio h₁ k₁ e₁
    rcases lt_or_ge x.1 (3 / 4) with h₂ | h₂
    · exact hon (U := Ioo (1 / 4) (3 / 4)) isOpen_Ioo ⟨by linarith, h₂⟩ k₂ e₂
    · exact hon (U := Ioi (7 / 12)) isOpen_Ioi (show (7 / 12 : ℝ) < x.1 by linarith) k₃
        fun u hu => e₃ u hu
  · simp only [α]
    rw [if_pos (by norm_num : (0 : ℝ) < 1 / 3), hT0 _ (by norm_num)]
  · simp only [α]
    rw [if_neg (by norm_num : ¬(1 : ℝ) < 1 / 3), if_neg (by norm_num : ¬(1 : ℝ) < 2 / 3),
      hT1 _ (by norm_num)]
  · simp only [α]
    split_ifs
    exacts [⟨_, hTI _, .inl rfl⟩, ⟨_, hTI _, .inr (.inl rfl)⟩, ⟨_, hTI _, .inr (.inr rfl)⟩]

end FurtherTheory.ColouredRelUnique
