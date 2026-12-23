import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossMatrix
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ImageFrames

/-!
# The form of the potential on families of matrices by their blocks

The form is a sum: one part for the base, one for each diagonal block, and one for the factor of the
mixed blocks.  The point of the sphere does not enter, but for its height.

## Main results

* `SymplecticKhovanov.potentialForm_crossMatrix`
-/

open EmbeddedKahler Matrix FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ComplexConjugate ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

/-- The trace of the product of the mixed blocks. -/
theorem trace_mixed_crossMatrix {P : Matrix (Fin 2) (Fin 2) ℂ} {a e q : ℂ} (htr : P.trace = 1)
    (hdet : P.det = 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    (P * crossMatrix P (splitPauli P v) a e q * (1 - P) *
      crossMatrix P (splitPauli P v) a e q).trace = q ^ 2 * (1 - splitEntry P v ^ 2 : ℝ) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  obtain ⟨h1, h2, -⟩ := splitPauli_spec P hv
  have h3 := mixed_mul_mixed htr hdet h1
  rw [h2, (splitEntry_spec htr hdet hv).1, neg_neg] at h3
  obtain ⟨h4, h5⟩ := crossMatrix_blocks (N := splitPauli P v) (a := a) (e := e) (q := q) hP
  have h6 : (1 - P).trace = 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num
  generalize crossMatrix P (splitPauli P v) a e q = m at h4 h5 ⊢
  have h7 : (P * m * (1 - P) * m).trace = ((1 - P) * m * P * (P * m * (1 - P))).trace := by
    have h7 : (1 - P) * m * P * (P * m * (1 - P)) = (1 - P) * m * (P * P) * m * (1 - P) := by
      simp only [Matrix.mul_assoc]
    rw [h7, hP, Matrix.trace_mul_comm _ (1 - P), Matrix.mul_assoc (P * m), Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc, one_sub_mul_one_sub hP]
  rw [h7, h4, h5, Matrix.smul_mul, Matrix.mul_smul, h3, smul_smul, smul_smul, Matrix.trace_smul,
    h6, smul_eq_mul, mul_one]
  push_cast
  ring

/-- The argument of a product with a square does not see the real factor. -/
theorem im_conj_mul_sq {q q' : ℂ} {c c' : ℝ} (hq : q ≠ 0) (hc : 0 ≤ c) :
    2 * (conj (q ^ 2 * (c : ℂ)) * (q ^ 2 * (c' : ℂ) + c * (2 * q * q'))).im / ‖q ^ 2 * (c : ℂ)‖ =
      4 * c * (conj q * q').im := by
  have h1 : conj (q ^ 2 * (c : ℂ)) * (q ^ 2 * (c' : ℂ) + c * (2 * q * q')) =
      ((c * c' * ‖q‖ ^ 4 : ℝ) : ℂ) + ((2 * c ^ 2 * ‖q‖ ^ 2 : ℝ) : ℂ) * (conj q * q') := by
    have h1 : conj q * q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [map_mul, map_pow, Complex.conj_ofReal]
    push_cast at h1 ⊢
    linear_combination (c * c' * (conj q * q + ‖q‖ ^ 2) + 2 * c ^ 2 * conj q * q') * h1
  have h2 : ‖q ^ 2 * (c : ℂ)‖ = ‖q‖ ^ 2 * c := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hc]
  rw [h1, h2, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
  rcases eq_or_ne c 0 with rfl | h3
  · simp
  · have h4 := norm_ne_zero_iff.2 hq
    field_simp
    ring

section Along

variable {F E₀ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₀]
  [InnerProductSpace ℂ E₀] {X : Set F} {x w : F} (hx : x ∈ X)
  (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ X x)) {F₀ : Set E₀}
  {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ}
include hx hw

/-- **The form of the potential on families of matrices by their blocks.**  The families live on a
subset of a normed space, and the vector is tangent to it. -/
theorem potentialForm_crossMatrix (hP : ContDiff ℂ ω P)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) {Q : F → E₀}
    {v : F → EuclideanSpace ℝ (Fin 3)} {a e q : F → ℂ} (hQ : DifferentiableAt ℝ Q x)
    (hv : DifferentiableAt ℝ v x) (ha : DifferentiableAt ℝ a x) (he : DifferentiableAt ℝ e x)
    (hq : DifferentiableAt ℝ q x) (hQF : MapsTo Q X F₀) (hv1 : ∀ y ∈ X, ‖v y‖ = 1)
    (hq0 : q x ≠ 0) {m : F → Matrix (Fin 2) (Fin 2) ℂ}
    (hm : m = fun y => crossMatrix (P (Q y)) (splitPauli (P (Q y)) (v y)) (a y) (e y) (q y)) :
    potentialForm (matrixPotential fun z => splitMetric 1 (P z.1)) (Q x, m x)
        (fderiv ℝ Q x w, fderiv ℝ m x w) =
      liouvilleForm (Q x) (fderiv ℝ Q x w) + 2 * (conj (a x) * fderiv ℝ a x w).im +
        2 * (conj (e x) * fderiv ℝ e x w).im +
          4 * (1 - splitEntry (P (Q x)) (v x) ^ 2) * (conj (q x) * fderiv ℝ q x w).im := by
  obtain ⟨htr, hdet⟩ := hF _ (hQF hx)
  have hPd := hP.differentiable (by simp)
  have hPQ : DifferentiableAt ℝ (fun y => P (Q y)) x :=
    (((hPd (Q x)).hasFDerivAt.restrictScalars ℝ).comp x hQ.hasFDerivAt).differentiableAt
  have hm' : DifferentiableAt ℝ m x := by
    have h1 := (contDiff_crossMatrix.differentiable (by simp) _).comp x
      (hPQ.prodMk (hv.prodMk (ha.prodMk (he.prodMk hq))))
    rw [hm]
    exact h1
  have hu : DifferentiableAt ℝ (fun y => splitEntry (P (Q y)) (v y)) x := by
    have h1 := (contDiff_splitEntry.differentiable (by simp) _).comp x (hPQ.prodMk hv)
    exact h1
  -- the three functions of the matrix along the set
  have hc : ∀ {f : E₀ × Matrix (Fin 2) (Fin 2) ℂ → ℂ} {g : F → ℂ}, Differentiable ℂ f →
      DifferentiableAt ℝ g x → (∀ y ∈ X, f (Q y, m y) = g y) →
        fderiv ℂ f (Q x, m x) (fderiv ℝ Q x w, fderiv ℝ m x w) = fderiv ℝ g x w :=
    fun {f g} hf hg hfg => by
      have h1 := ((hf (Q x, m x)).hasFDerivAt.restrictScalars ℝ).comp x
        (hQ.hasFDerivAt.prodMk hm'.hasFDerivAt)
      rw [← fderiv_apply_eq_of_eqOn_span hx hw h1.differentiableAt hg hfg, h1.fderiv]
      rfl
  have hz : Differentiable ℂ fun z : E₀ × Matrix (Fin 2) (Fin 2) ℂ => P z.1 :=
    hPd.comp differentiable_fst
  have ht : ∀ {f : E₀ × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}, Differentiable ℂ f →
      Differentiable ℂ fun z => (f z).trace := fun hf =>
    (Matrix.traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap.differentiable.comp hf
  have h1 := hc (f := fun z => ((1 - P z.1) * z.2).trace)
    (ht ((hz.const_sub 1).fun_mul differentiable_snd)) ha fun y hy => by
      obtain ⟨h1, h2⟩ := hF _ (hQF hy)
      simp only [hm, (trace_mul_crossMatrix h1 h2).1]
  have h2 := hc (f := fun z => (P z.1 * z.2).trace) (ht (hz.fun_mul differentiable_snd)) he
    fun y hy => by
      obtain ⟨h1, h2⟩ := hF _ (hQF hy)
      simp only [hm, (trace_mul_crossMatrix h1 h2).2]
  obtain ⟨g, hg⟩ : ∃ g : F → ℝ, g = fun y => 1 - splitEntry (P (Q y)) (v y) ^ 2 := ⟨_, rfl⟩
  have hgd : DifferentiableAt ℝ g x := by
    rw [hg]
    exact (hu.fun_pow 2).const_sub 1
  have h3 : HasFDerivAt (fun y => q y ^ 2 * (g y : ℂ)) _ x :=
    (HasFDerivAt.pow hq.hasFDerivAt 2).mul (Complex.ofRealCLM.hasFDerivAt.comp x hgd.hasFDerivAt)
  have h4 := hc (f := fun z => (P z.1 * z.2 * (1 - P z.1) * z.2).trace)
    (ht (((hz.fun_mul differentiable_snd).fun_mul (hz.const_sub 1)).fun_mul differentiable_snd))
      h3.differentiableAt fun y hy => by
        obtain ⟨h1, h2⟩ := hF _ (hQF hy)
        simp only [hm, hg, trace_mixed_crossMatrix h1 h2 (hv1 y hy)]
  obtain ⟨ζ, -, h5⟩ := exists_circle_crossMatrix (a := a x) (e := e x) htr hdet (v x) hq0
  have h6 := potentialForm_splitMetric hP hF (hQF hx) (m := m x) (ζ := ζ) (by rw [hm]; exact h5)
    (w := (fderiv ℝ Q x w, fderiv ℝ m x w)) ?_ rfl rfl rfl
  · refine h6.trans ?_
    have h7 := im_conj_mul_sq (q' := fderiv ℝ q x w) (c' := fderiv ℝ g x w) hq0
      (c := g x) (by
        rw [hg]
        nlinarith [abs_le.1 (splitEntry_spec htr hdet (hv1 x hx)).2])
    simp only at h1 h2 h4 ⊢
    rw [h1, h2, h4, h3.fderiv]
    simp only [hm, (trace_mul_crossMatrix htr hdet).1, (trace_mul_crossMatrix htr hdet).2,
      trace_mixed_crossMatrix htr hdet (hv1 x hx)]
    have h8 : (q x ^ 2 • Complex.ofRealCLM ∘SL fderiv ℝ g x +
        (g x : ℂ) • (2 • q x ^ (2 - 1)) • fderiv ℝ q x) w =
          q x ^ 2 * (fderiv ℝ g x w : ℂ) + g x * (2 * q x * fderiv ℝ q x w) := by
      simp [mul_assoc]
    rw [h8]
    simp only [hg] at h7 ⊢
    rw [h7]
  · have h8 : tangentConeAt ℝ X x ⊆ (tangent F₀ (Q x)).comap (fderiv ℝ Q x).toLinearMap :=
      fun y hy => Submodule.subset_span (tangentConeAt_mono hQF.image_subset
        (hQ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hy))
    exact Submodule.span_le.2 h8 hw

end Along

/-- The form of a potential on a product with planes. -/
theorem potentialForm_planes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ}
    {Φ : E → ℝ} {q : PlaneSpace E N} (hΦ : DifferentiableAt ℝ Φ q.fst) (c : ℝ)
    (v : PlaneSpace E N) :
    potentialForm (fun q : PlaneSpace E N => Φ q.fst + c * (‖q.snd‖ ^ 2 / 4)) q v =
      potentialForm Φ q.fst v.fst + c * liouvilleForm q.snd v.snd := by
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℂ (Fin N) => c * ‖z‖ ^ 2 / 4 :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 4
  have h2 := (hΦ.hasFDerivAt.comp q (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt).add
    ((h1.differentiable (by simp) q.snd).hasFDerivAt.comp q
      (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt)
  rw [← potentialForm_flat, potentialForm, potentialForm, potentialForm, ← neg_add]
  simp only [← mul_div_assoc]
  exact congrArg Neg.neg (DFunLike.congr_fun h2.fderiv (Complex.I • v))

end SymplecticKhovanov
