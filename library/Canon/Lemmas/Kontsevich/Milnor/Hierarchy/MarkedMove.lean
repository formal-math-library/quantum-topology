/-
Moving a mark of the Kontsevich integral with marks down along its edge: the integral form.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigReindex
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigStep
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Insertion
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MoveKernelIntegrable
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.WordSplit

/-!
# The move of a mark as a sum of integrals of its kernel

Let `N` be a string picture whose forms are integrable and `ℓ` a linear functional on the
diagrams on the strands and the extra strand `*` that vanishes on the diagrams with a component
having two legs on `*`.  When the mark `a` of a family of marks moves down along its edge `e`
from the height `t` to the height `t'`, the Kontsevich integral with `d + 1` chords and these
marks, seen through `ℓ`, changes by `(2πi)⁻¹ ^ (d + 1)` times the sum, over the pairs `q` of
edges and the words `w'` of `d` pairs, of the integral of the kernel of the move
(`StringPicture.moveKernel`) over the height of `q` and the decreasing heights of `w'`.

For almost all heights of the chords the two classes of configurations differ by the sum over
the chord feet that the mark passes (`StringPicture.apply_cfgClass_sub_of_le_of_reindex`); the
integrand and the sign of a word are those of the chord taken out times those of the rest of
the word, and the integral over the decreasing heights of `d + 1` chords of a sum over the
chord taken out is an integral over its height and the decreasing heights of the other chords
(`Kontsevich.Milnor.sum_integral_strictAnti_insert`).

## Main results

* `StringPicture.markedFn_succ_sub_eq_sum`: the change of the Kontsevich integral with marks as
  a sum of integrals of the kernel.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} (N : StringPicture m)

/-- The sign of an edge is the integer `1` or `-1` of its direction. -/
theorem dir_eq_intCast (x : Fin N.c) : N.dir x = ((bif N.up x then 1 else -1 : ℤ) : ℂ) := by
  unfold dir
  cases N.up x <;> simp

/-- **The move of a mark down along its edge, as a sum of integrals.**  For a string picture
with integrable forms and a linear functional that vanishes on the diagrams with a component
having two legs on `*`: when the mark `a` moves on the edge `e` from the height `t` down to the
height `t'`, the Kontsevich integral with `d + 1` chords and marks changes by `(2πi)⁻¹ ^ (d + 1)`
times the sum over the pairs `q` of edges and the words `w'` of `d` pairs of the integral of the
kernel of the move over the height of `q` and the decreasing heights of `w'`. -/
theorem markedFn_succ_sub_eq_sum (hN : N.IsCutOff) {ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ}
    (hℓ : ∀ x ∈ starPart ℂ (starKinds m), ℓ x = 0) (μ : Fin n → Fin N.c × ℝ) (a : Fin n)
    (e : Fin N.c) {t t' : ℝ} (htt : t' ≤ t) :
    N.markedFn ℓ (d + 1) (Function.update μ a (e, t')) -
        N.markedFn ℓ (d + 1) (Function.update μ a (e, t)) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ (d + 1) *
        ∑ q, ∑ w' : Fin d → Fin N.c × Fin N.c, ∫ s, ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'},
          N.moveKernel ℓ μ a e t' t q s w' τ' := by
  classical
  rw [← sum_integral_strictAnti_insert
    (fun q s (w' : Fin d → Fin N.c × Fin N.c) τ' => N.moveKernel ℓ μ a e t' t q s w' τ')
    fun q w' => N.integrable_moveKernel hN ℓ μ a e t' t q w']
  unfold markedFn
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · -- a word of pairs `e₁ < e₂`: the two classes differ by the chord feet that the mark passes
    have hw' : ∀ j, (w j).1 ≠ (w j).2 := fun j => (hw j).ne
    have hint : ∀ ν : Fin n → Fin N.c × ℝ, IntegrableOn
        (fun τ => N.wordIntegrand w τ * ℓ (N.cfgClass w τ ν))
        {τ : Fin (d + 1) → ℝ | StrictAnti τ} := fun ν =>
      N.integrableOn_wordIntegrand_mul_apply_cfgClass ℓ
        (N.integrable_wordIntegrand hN.integrable_form hw').integrableOn ν
    rw [if_pos hw, if_pos hw, ← mul_sub, ← integral_sub (hint _) (hint _), ← integral_const_mul]
    refine setIntegral_congr_ae (measurableSet_strictAnti _) ?_
    filter_upwards [ae_forall_notMem_finset (d + 1)
      (insert t (insert t' (Finset.univ.image fun a' => (μ a').2)))] with τ hgen hτ
    have hτ' : Function.Injective τ := (hτ : StrictAnti τ).injective
    have hgen' : ∀ i, τ i ≠ t ∧ τ i ≠ t' ∧ ∀ a', a' ≠ a → (μ a').2 ≠ τ i := by
      intro i
      have h := hgen i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at h
      exact ⟨h.1, h.2.1, fun a' _ => h.2.2 a'⟩
    rw [← mul_sub, apply_cfgClass_sub_of_le_of_reindex hℓ hw' hτ' μ a e htt hgen'
      fun μ' i β p hg hs => jumpClass_eq_cfgClass hw' hτ' μ' a i β p hg hs,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [moveKernel, if_pos ⟨hw i, fun j => hw _⟩, N.wordIntegrand_succAbove i w τ,
      wordSign_succAbove N.up i w]
    push_cast
    rw [← N.dir_eq_intCast, ← N.dir_eq_intCast]
    simp only [footEdge, Bool.cond_not]
    ring
  · -- a word with a pair that is not `e₁ < e₂` does not contribute
    rw [if_neg hw, if_neg hw, sub_zero]
    have h0 : ∀ (τ : Fin (d + 1) → ℝ) (i : Fin (d + 1)),
        N.moveKernel ℓ μ a e t' t (w i) (τ i) (fun j => w (i.succAbove j))
          (fun j => τ (i.succAbove j)) = 0 := by
      intro τ i
      rw [moveKernel, if_neg]
      rintro ⟨h1, h2⟩
      exact hw ((Fin.forall_iff_succAbove i).2 ⟨h1, h2⟩)
    simp only [h0, Finset.sum_const_zero, integral_zero]

end StringPicture

end Milnor

end Kontsevich

end
