/-
The conditions on a trajectory which say that a function of the slices vanishes at time zero.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.ZeroPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Equivariant

/-!
# Zeros of equivariant functions as conditions

Gauge transformations multiply two functions `f` and `g` of the pairs on a slice by the same
character, and `f` and `g` have no common zeros on the trajectories in question.  Then the zeros of
`f` at time zero are given by conditions on monopoles with one more parameter.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.cutCondition f g`: these conditions.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isCondition_apply`: invariant functions at time zero.
* `FurtherProofs.MonopoleKnot.SliceDatum.isCondition_cutCondition`.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- The conditions with the further parameter `l.2` which say that `f` vanishes at time zero. -/
def cutCondition (f g : MonopoleFloer.Field D.Slice → ℂ) (l : Unit × ℝ)
    (v : ℝ × D.Slice → PairSpace) : ℂ × ℝ :=
  zeroPair (f (D.neck.slice v 0)) (g (D.neck.slice v 0)) l.2

variable {p : D.Slice} {χ : (D.Slice → ℂ) → ℂ} {τ f g : MonopoleFloer.Field D.Slice → ℂ}

/-- The character has modulus one. -/
theorem IsBasepointFactor.norm_character (hτ : D.IsBasepointFactor p χ τ) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) : ‖χ g‖ = 1 := by
  have h1 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have h2 := congrArg norm (hτ.apply_gaugeField h1 hg)
  rwa [norm_mul, norm_mul, hτ.norm_eq_one, hτ.norm_eq_one, hg.2, one_mul, one_mul] at h2

/-- Functions of two equivariant functions which do not depend on a common factor of modulus one are
invariant. -/
private theorem isInvariantFunction_comp (hτ : D.IsBasepointFactor p χ τ)
    (hf : D.IsEquivariantFunction χ f) (hg : D.IsEquivariantFunction χ g) {φ : ℂ × ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (h : ∀ c : ℂ, ‖c‖ = 1 → ∀ a b, φ (c * a, c * b) = φ (a, b)) :
    D.IsInvariantFunction fun x => φ (f x, g x) where
  apply_gaugeField hx hu := by
    rw [hf.apply_gaugeField hx hu, hg.apply_gaugeField hx hu, h _ (hτ.norm_character hu)]
  exists_contDiff := by
    obtain ⟨a, ha, hfa⟩ := hf.exists_contDiff
    obtain ⟨b, hb, hgb⟩ := hg.exists_contDiff
    exact ⟨fun w => φ (a w, b w), hφ.comp (ha.prodMk hb), fun x hx w hw => by
      rw [hfa x hx w hw, hgb x hx w hw]⟩

/-- The value of an invariant function at time zero is a condition. -/
theorem isCondition_apply {F : MonopoleFloer.Field D.Slice → ℝ}
    (hF : D.IsInvariantFunction F) (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    D.spinc.theory.IsCondition fun (_ : Λ) v => F (D.neck.slice v 0) := by
  have h := D.neck.isCondition_integral hF (Measure.dirac 0) isCompact_singleton (subset_univ {0})
    (by simp) Λ
  simpa only [integral_dirac] using h

/-- The product with the conjugate of `g` at time zero is a condition. -/
theorem isCondition_mul_conj (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    D.spinc.theory.IsCondition fun (_ : Λ) v =>
      f (D.neck.slice v 0) * conj (g (D.neck.slice v 0)) := by
  have hc : ContDiff ℝ 2 fun a : ℂ × ℂ => a.1 * conj a.2 :=
    contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_snd)
  have h0 {c : ℂ} (h : ‖c‖ = 1) (a b : ℂ) : c * a * conj (c * b) = a * conj b := by
    have h1 : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num
    rw [map_mul]
    linear_combination a * conj b * h1
  have h1 := isCondition_apply (isInvariantFunction_comp hτ hf hg
    (φ := fun a => (a.1 * conj a.2).re) (Complex.reCLM.contDiff.comp hc) fun c h a b =>
      congrArg Complex.re (h0 h a b)) Λ
  have h2 := isCondition_apply (isInvariantFunction_comp hτ hf hg
    (φ := fun a => (a.1 * conj a.2).im) (Complex.imCLM.contDiff.comp hc) fun c h a b =>
      congrArg Complex.im (h0 h a b)) Λ
  exact (h1.prodMk h2).comp (f := fun q : Λ × ℝ × ℝ => Complex.equivRealProdCLM.symm q.2)
    (by fun_prop)

/-- **The conditions for a zero at time zero.** -/
theorem isCondition_cutCondition (hτ : D.IsBasepointFactor p χ τ)
    (hf : D.IsEquivariantFunction χ f) (hg : D.IsEquivariantFunction χ g) :
    D.spinc.theory.IsCondition (cutCondition f g) := by
  have h3 := isCondition_apply (isInvariantFunction_comp hτ hf hg
    (φ := fun a => ‖a.1‖ ^ 2) (contDiff_fst.norm_sq ℝ) fun c h a b => by
      simp only [norm_mul, h, one_mul]) (Unit × ℝ)
  have h4 := isCondition_apply (isInvariantFunction_comp hτ hf hg
    (φ := fun a => ‖a.2‖ ^ 2) (contDiff_snd.norm_sq ℝ) fun c h a b => by
      simp only [norm_mul, h, one_mul]) (Unit × ℝ)
  exact ((isCondition_mul_conj hτ hf hg (Unit × ℝ)).prodMk (h3.prodMk h4)).comp
    (f := fun q : (Unit × ℝ) × ℂ × ℝ × ℝ =>
      (q.2.1, q.2.2.1 + q.1.2 * q.2.2.2)) (by fun_prop)

end FurtherProofs.MonopoleKnot.SliceDatum
