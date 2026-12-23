import Canon.Lemmas.FurtherNotions.WeilPetersson.Coverings
import Canon.Lemmas.FurtherNotions.WeilPetersson.Rigidity
import Canon.Lemmas.FurtherNotions.WeilPetersson.Transport

/-!
# The Weil–Petersson metric does not depend on the choices

On a punctured surface a velocity of hyperbolic metrics has at most one dual quadratic differential,
whatever deformation is used, and the products of the duals of two velocities are the same for all
orientation preserving coverings of metrics at one point of the Teichmüller space.

## Main results

* `FurtherNotions.WeilPetersson.IsDual.unique`: the dual of a velocity is unique.
* `FurtherNotions.WeilPetersson.coMetric_eq_of_isDual`: the products of duals are well defined.
-/

open UpperHalfPlane MeasureTheory Teichmuller
open scoped MatrixGroups ModularForm

namespace FurtherNotions.WeilPetersson

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : V → FiniteAreaSpace S} {y v w : V}
  {p q : ℍ → S} {W W' : ℍ → ℂ}

/-- The integrand of the value of a quadratic differential on a vector field is integrable. -/
theorem integrableOn_beltrami_mul (hp : IsFiniteAreaUniformization p)
    (hι : Surface.IsPuncturedSurface ι g n) (hd : ContDiffOn ℝ 1 (W ∘ ofComplex) {z | 0 < z.im})
    {C : ℝ} (hC : ∀ z, ‖beltrami W z‖ ≤ C) (φ : QuadraticDifferential p) :
    IntegrableOn (fun z => beltrami W z * φ z * z.im ^ 2) (sheet p) := by
  obtain ⟨K, hK⟩ := exists_bound hp hι φ
  refine Measure.integrableOn_of_bounded (M := C * K) (volume_sheet_lt_top hp).ne
    (((continuous_beltrami hd).mul φ.holo'.continuous).mul
      (by fun_prop)).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [mul_assoc, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
  exact mul_le_mul (hC z) (hK z) (by positivity) ((norm_nonneg _).trans (hC z))

/-- Two deformations with the same velocity have the same value on every quadratic differential. -/
theorem IsDeformation.pairing_eq (hp : IsFiniteAreaUniformization p)
    (hι : Surface.IsPuncturedSurface ι g n) (hW : IsDeformation X y v p W)
    (hW' : IsDeformation X y v p W') (φ : QuadraticDifferential p) :
    pairing p W φ = pairing p W' φ := by
  obtain ⟨a, b, c, hinv⟩ := exists_quadratic_of_isDeformation hp hW hW'
  have hbel (z : ℍ) : beltrami (fun z : ℍ => W z - W' z - (a * (z : ℂ) ^ 2 + b * z + c)) z =
      beltrami W z - beltrami W' z := by
    rw [beltrami_sub (f := fun z => W z - W' z)
      ((hW.differentiableAt z).sub (hW'.differentiableAt z))
      ((differentiableAt_quadratic a b c z).restrictScalars ℝ),
      beltrami_sub (hW.differentiableAt z) (hW'.differentiableAt z),
      beltrami_eq_zero (differentiableAt_quadratic a b c z), sub_zero]
  obtain ⟨hd, ⟨C, hC⟩, -, -⟩ := id hW
  obtain ⟨hd', ⟨C', hC'⟩, -, -⟩ := id hW'
  have h := integral_beltrami_mul_eq_zero
    (W := fun z : ℍ => W z - W' z - (a * (z : ℂ) ^ 2 + b * z + c)) hp hι ?_ ?_ hinv φ
  · simp_rw [hbel, sub_mul] at h
    rw [integral_sub (integrableOn_beltrami_mul hp hι hd (fun z => (hC z).1) φ)
      (integrableOn_beltrami_mul hp hι hd' (fun z => (hC' z).1) φ), sub_eq_zero] at h
    rw [WeilPetersson.pairing_eq, WeilPetersson.pairing_eq, h]
  · have hk : ContDiff ℝ 1 fun w : ℂ => (a * w ^ 2 + b * w + c : ℂ) := by fun_prop
    refine ((hd.sub hd').sub hk.contDiffOn).congr fun w hw => ?_
    simp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_pos hw]
  · refine ⟨C + C' + (|a| + |b| + |c|), fun z => ⟨?_, ?_⟩⟩
    · rw [hbel]
      have := norm_sub_le (beltrami W z) (beltrami W' z)
      have := (hC z).1
      have := (hC' z).1
      have : 0 ≤ |a| + |b| + |c| := by positivity
      linarith
    · have h1 := norm_sub_le (W z - W' z) (a * (z : ℂ) ^ 2 + b * z + c)
      have h2 := norm_sub_le (W z) (W' z)
      have h3 := norm_quadratic_le a b c z
      have := (hC z).2
      have := (hC' z).2
      linarith

/-- **The dual of a velocity is unique.** -/
theorem IsDual.unique (hp : IsFiniteAreaUniformization p) (hι : Surface.IsPuncturedSurface ι g n)
    {ψ ψ' : QuadraticDifferential p} (h : IsDual X y v p ψ) (h' : IsDual X y v p ψ') : ψ = ψ' := by
  obtain ⟨W, ⟨-, hW⟩, hψ⟩ := h
  obtain ⟨W', ⟨-, hW'⟩, hψ'⟩ := h'
  by_contra hne
  obtain ⟨C, hC⟩ := exists_bound hp hι (ψ - ψ')
  obtain ⟨A, hA⟩ := exists_bound hp hι ψ
  obtain ⟨B, hB⟩ := exists_bound hp hι ψ'
  have hpos := coMetric_self_pos hp hC (sub_ne_zero.2 hne)
  have h1 : coMetric p (ψ - ψ') (ψ - ψ') = coMetric p (ψ - ψ') ψ - coMetric p (ψ - ψ') ψ' := by
    rw [coMetric_eq, coMetric_eq, coMetric_eq,
      ← integral_sub (integrableOn_petersson hp hC hA) (integrableOn_petersson hp hC hB)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [petersson, FunLike.coe_sub, Pi.sub_apply, map_sub]
    ring
  rw [h1, ← hψ, ← hψ', hW.pairing_eq hp hι hW', sub_self] at hpos
  exact lt_irrefl _ hpos

/-- **The products of duals are well defined**: they are the same for two orientation preserving
coverings of metrics at one point of the Teichmüller space. -/
theorem coMetric_eq_of_isDual {o : Set (OpenPartialHomeomorph S ℂ)}
    (ho : ∀ x, ∃ e ∈ o, x ∈ e.source) (hι : Surface.IsPuncturedSurface ι g n)
    {hp : IsFiniteAreaUniformization p} {hq : IsFiniteAreaUniformization q}
    (h : FiniteAreaSpace.mk p hp = FiniteAreaSpace.mk q hq)
    (hop : ∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z)
    (hoq : ∀ e ∈ o, ∀ z : ℍ, q z ∈ e.source → IsOrientationPreservingAt (e ∘ q ∘ ofComplex) z)
    {φ ψ : QuadraticDifferential p} {φ' ψ' : QuadraticDifferential q}
    (hφ : IsDual X y v p φ) (hψ : IsDual X y w p ψ) (hφ' : IsDual X y v q φ')
    (hψ' : IsDual X y w q ψ') : coMetric p φ ψ = coMetric q φ' ψ' := by
  obtain ⟨k, m, hk, hkm⟩ := exists_smul_of_mk_eq_mk ho h hop hoq
  obtain ⟨φ₁, hφ₁⟩ := exists_quadraticDifferential_slash hkm φ'
  obtain ⟨ψ₁, hψ₁⟩ := exists_quadraticDifferential_slash hkm ψ'
  rw [hφ.unique hp hι (hφ'.slash hkm hk h hφ₁), hψ.unique hp hι (hψ'.slash hkm hk h hψ₁),
    coMetric_slash hkm hp hq hφ₁ hψ₁]

end FurtherNotions.WeilPetersson
