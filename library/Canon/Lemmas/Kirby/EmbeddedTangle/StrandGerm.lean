/-
A germ of a framed strand is straightened.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Straightening the germ of a framed strand

A strand in `ℝ × ℂ` that is a graph over the first coordinate, the height, is made vertical near one
of its points, and its horizontal framing is turned to `-i`, by an isotopy with small support that
keeps the level of the point.

## Main results

* `Kirby.exists_isSupportedFamily_strand`
-/

open Complex Filter Function Manifold Set
open scoped ContDiff Topology

noncomputable section

namespace Kirby

/-- At a zero of the first factor, a product has the derivative of this factor times the second. -/
theorem hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → ℂ} {A' : E →L[ℝ] ℂ} {q : E} (hA : HasFDerivAt A A' q) (hB : DifferentiableAt ℝ B q)
    (h0 : A q = 0) : HasFDerivAt (fun x => A x * B x) (B q • A') q := by
  refine (hA.mul hB.hasFDerivAt).congr_fderiv ?_
  ext v
  simp [h0]

/-- **Straightening the germ of a framed strand.** -/
theorem exists_isSupportedFamily_strand {g u : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u)
    {t₀ : ℝ} (hu0 : u t₀ ≠ 0) {O : Set (ℝ × ℂ)} (hO : IsOpen O) (h0 : (t₀, g t₀) ∈ O) :
    ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, IsSupportedFamily O Θ ∧ (∀ t q, (Θ t q).1 = t₀ ↔ q.1 = t₀) ∧
      ∀ᶠ q in 𝓝 (t₀, g t₀), q.2 = g q.1 → Θ 1 q = (q.1, g t₀) ∧
        fderiv ℝ (Θ 1) q (1, deriv g q.1) = (1, 0) ∧ fderiv ℝ (Θ 1) q (0, u q.1) = (0, -I) := by
  let lam : ℝ → ℂ := fun t => log (-I / u t₀) + log (u t₀ / u t)
  let W : Set (ℝ × ℂ) := {q | u t₀ / u q.1 ∈ slitPlane}
  have hU : IsOpen {t | u t₀ / u t ∈ slitPlane} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have h1 : u t ≠ 0 := fun h => by simp [h] at ht
    exact (continuousAt_const.div hu.continuous.continuousAt h1).preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds ht)
  have hW : IsOpen W := hU.preimage continuous_fst
  have hlam : ContDiffOn ℝ ∞ lam {t | u t₀ / u t ∈ slitPlane} := by
    intro t ht
    have h1 : u t ≠ 0 := fun h => by simp [h] at ht
    have h2 : ContDiffAt ℝ ∞ (fun t => u t₀ / u t) t :=
      contDiffAt_const.mul (hu.contDiffAt.inv h1)
    exact (contDiffAt_const.add (((contDiffAt_log ht).restrict_scalars ℝ).comp t
      h2)).contDiffWithinAt
  let f : ℝ → ℝ × ℂ → ℝ × ℂ := fun s q =>
    (q.1, g t₀ + (q.2 - (g t₀ + s * (g q.1 - g t₀))) * exp (s * lam q.1))
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2 - (g t₀ + q.1 * (g q.2.1 - g t₀)) :=
    contDiff_snd.snd.sub (contDiff_const.add ((ofRealCLM.contDiff.comp contDiff_fst).mul
      ((hg.comp contDiff_snd.fst).sub contDiff_const)))
  have hB : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℂ => exp (q.1 * lam q.2.1)) (univ ×ˢ W) :=
    (((ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul
      (hlam.comp contDiff_snd.fst.contDiffOn fun q hq => hq.2))).cexp
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    contDiff_snd.fst.contDiffOn.prodMk (contDiffOn_const.add (hA.contDiffOn.mul hB))
  have hfd : ∀ s : ℝ, ∀ q ∈ W, q.2 = g t₀ + s * (g q.1 - g t₀) → ∀ v, fderiv ℝ (f s) q v =
      (v.1, (v.2 - s * (v.1 * deriv g q.1)) * exp (s * lam q.1)) := by
    intro s q hq h v
    have h1 : HasFDerivAt (fun q : ℝ × ℂ => g q.1) _ q :=
      (hg.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_fst
    have h2 := hasFDerivAt_snd.sub (((h1.sub_const (g t₀)).const_mul (s : ℂ)).const_add (g t₀))
    have h3 : DifferentiableAt ℝ (fun q : ℝ × ℂ => exp (s * lam q.1)) q :=
      ((((hlam.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).comp q
        differentiableAt_fst).const_mul (s : ℂ)).cexp
    have h4 := hasFDerivAt_fst.prodMk
      ((hasFDerivAt_mul_of_eq_zero h2 h3 (sub_eq_zero.2 h)).const_add (g t₀))
    refine (DFunLike.congr_fun (h4.fderiv : fderiv ℝ (f s) q = _) v).trans ?_
    simp [mul_comm]
  have hp : (t₀, g t₀) ∈ W := by simp [W, hu0]
  obtain ⟨Θ, τ, hΘ, hsides, -, -, -, -, hτ, -, hΘf⟩ := exists_supportedFamily_extending_fixing
    (isCompact_singleton (x := (t₀, g t₀))) hW (singleton_subset_iff.2 hp) hf
    (fun q _ => by simp [f]) hO isOpen_empty (fun s q hq => absurd hq.1 (notMem_empty q))
    (fun s _ => injOn_singleton _ _) (fun s _ q hq => by
      obtain rfl := hq
      have hinj : Injective (fderiv ℝ (f s) (t₀, g t₀)) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        rw [hfd s _ hp (by simp)] at hv
        obtain ⟨h1, h2⟩ := Prod.mk.inj hv
        exact Prod.ext h1 (by simpa [h1, exp_ne_zero] using h2)
      exact ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (f s) (t₀, g t₀)).toLinearMap)).1 hinj⟩)
    (fun s _ q hq => Or.inl (by
      obtain rfl := hq
      simpa [f] using h0)) (isClosed_empty (X := ℝ × ℂ))
    (fun s _ q hq => absurd hq.1 (notMem_empty q)) (fun s _ q _ h => absurd h (notMem_empty _))
  refine ⟨Θ, hΘ, fun t q => ?_, ?_⟩
  · have h := hsides (ContinuousLinearMap.fst ℝ ℝ ℂ) t₀ (1, 0) rfl (by
        refine mul_le_one₀ (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) ?_
        simp [Prod.norm_def]) (fun r _ y _ => Iff.rfl) t q
    rw [← sub_eq_zero, ← sub_eq_zero (a := q.1), ← sign_eq_zero_iff (a := (Θ t q).1 - t₀),
      ← sign_eq_zero_iff (a := q.1 - t₀)]
    exact Eq.congr_left h
  · rw [nhdsSet_singleton] at hΘf
    filter_upwards [eventually_eventually_nhds.2 (hΘf.mono fun q h => h 1), hW.mem_nhds hp] with
      q hq hqW hqg
    have h1 : q.2 = g t₀ + (1 : ℝ) * (g q.1 - g t₀) := by simp [hqg]
    rw [hτ] at hq
    have hd : fderiv ℝ (Θ 1) q = fderiv ℝ (f 1) q := EventuallyEq.fderiv_eq hq
    refine ⟨?_, ?_, ?_⟩
    · rw [hq.self_of_nhds]
      simp [f, hqg]
    · rw [hd, hfd 1 q hqW h1]
      simp
    · have h2 : u q.1 ≠ 0 := fun h => by simp [W, h] at hqW
      rw [hd, hfd 1 q hqW h1, ofReal_one, one_mul, one_mul, exp_add,
        exp_log (div_ne_zero (neg_ne_zero.2 I_ne_zero) hu0), exp_log (div_ne_zero hu0 h2)]
      refine Prod.ext rfl ?_
      simp only [ofReal_zero, zero_mul, sub_zero]
      field_simp

end Kirby

end
