/-
Functions on the half plane that are real on one boundary arc, doubled along it.
-/
import Canon.Lemmas.Analysis.Complex.HalfPlaneReflection
import Canon.Lemmas.FurtherProofs.KnotContact.Point.DoubledPath
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TurnLift

/-!
# Doubled half planes

A function on the upper half plane that is real on the boundary right of a point is doubled along
this arc, by reflection.  The doubled half plane is a half plane again, by `z ↦ c - z ^ 2`.

## Main definition

* `KnotContact.doubled c f`: the function `f` on the doubled half plane.

## Main results

* `KnotContact.continuousOn_doubled`, `KnotContact.differentiableOn_doubled`,
  `KnotContact.tendsto_doubled`
-/

open Filter Set Topology
open scoped ComplexConjugate

noncomputable section

namespace KnotContact

/-- The function `f` on the half plane, doubled along the boundary right of `c`. -/
def doubled (c : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.re ≤ 0 then f (c - z ^ 2) else conj (f (c - conj z ^ 2))

variable {c : ℝ} {f : ℂ → ℂ}

private theorem fold_mem {z : ℂ} (h : z ∈ upperHalf) (h' : z.re ≤ 0) : c - z ^ 2 ∈ upperHalf := by
  have h1 : (c - z ^ 2 : ℂ).im = -(2 * (z.re * z.im)) := by simp [sq]; ring
  have h2 : 0 ≤ z.im := h
  show 0 ≤ (c - z ^ 2 : ℂ).im
  rw [h1]
  nlinarith

private theorem fold_pos {z : ℂ} (h : 0 < z.im) (h' : z.re < 0) : 0 < (c - z ^ 2 : ℂ).im := by
  have h1 : (c - z ^ 2 : ℂ).im = -(2 * (z.re * z.im)) := by simp [sq]; ring
  rw [h1]
  nlinarith

private theorem conj_fold (z : ℂ) : c - conj z ^ 2 = (c - (-conj z) ^ 2 : ℂ) := by rw [neg_sq]

/-- The values of doubled functions at one point are those of the functions, or conjugate to
them. -/
theorem exists_doubled_eq (c : ℝ) {z : ℂ} (hz : z ∈ upperHalf) : ∃ y ∈ upperHalf,
    (∀ f, doubled c f z = f y) ∨ ∀ f, doubled c f z = conj (f y) := by
  rcases le_or_gt z.re 0 with h | h
  · exact ⟨_, fold_mem hz h, .inl fun f => if_pos h⟩
  · exact ⟨_, conj_fold z ▸ fold_mem (by simpa [upperHalf] using hz) (by simpa using h.le),
      .inr fun f => if_neg h.not_ge⟩

theorem doubled_of_nonneg (hf : ∀ y : ℝ, c ≤ y → (f y).im = 0) {z : ℂ} (h : 0 ≤ z.re) :
    doubled c f z = conj (f (c - conj z ^ 2)) := by
  rcases h.lt_or_eq with h' | h'
  · exact if_neg (not_le.2 h')
  · obtain ⟨y, rfl⟩ : ∃ y : ℝ, z = y * Complex.I := ⟨z.im, Complex.ext (by simp [← h']) (by simp)⟩
    have h1 : (c - (y * Complex.I) ^ 2 : ℂ) = (c + y ^ 2 : ℝ) := by
      push_cast
      rw [mul_pow, Complex.I_sq]
      ring
    have h2 : (c - conj (y * Complex.I) ^ 2 : ℂ) = (c + y ^ 2 : ℝ) := by
      rw [← h1]
      simp [mul_pow]
    rw [doubled, if_pos h'.ge, h1, h2, Complex.conj_eq_iff_im.2 (hf _ (by nlinarith))]

theorem continuousOn_doubled (hf : ∀ y : ℝ, c ≤ y → (f y).im = 0) (h : ContinuousOn f upperHalf) :
    ContinuousOn (doubled c f) upperHalf := by
  have h1 : ContinuousOn (doubled c f) (upperHalf ∩ {z | z.re ≤ 0}) :=
    (h.comp (f := fun z : ℂ => c - z ^ 2) (by fun_prop) fun z hz => fold_mem hz.1 hz.2).congr
      fun z hz => if_pos hz.2
  have h2 : ContinuousOn (doubled c f) (upperHalf ∩ {z | 0 ≤ z.re}) := by
    refine (Complex.continuous_conj.comp_continuousOn (h.comp (f := fun z : ℂ => c - conj z ^ 2)
      (by fun_prop) fun z hz => ?_)).congr fun z hz => doubled_of_nonneg hf hz.2
    beta_reduce
    rw [conj_fold]
    exact fold_mem (by simpa [upperHalf] using hz.1) (by simpa using hz.2)
  refine (h1.union_of_isClosed h2 ?_ ?_).mono fun z hz => ?_
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_re continuous_const)
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_const Complex.continuous_re)
  · exact (le_total z.re 0).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩

theorem differentiableOn_doubled (hf : ∀ y : ℝ, c ≤ y → (f y).im = 0)
    (h : ContinuousOn f upperHalf) (h' : DifferentiableOn ℂ f {z | 0 < z.im}) :
    DifferentiableOn ℂ (doubled c f) {z | 0 < z.im} := by
  have hI (z : ℂ) : (-Complex.I * z) ^ 2 = -z ^ 2 := by
    rw [mul_pow, neg_sq, Complex.I_sq]
    ring
  have h1 := Complex.exists_differentiableOn_eqOn_conj_symm (f := fun z => f (c + z ^ 2))
    (U := {z : ℂ | 0 < z.re}) (isOpen_lt continuous_const Complex.continuous_re)
    (fun z hz => by simpa using hz) ?_ ?_ ?_
  · obtain ⟨g, hg, hgf, hgc⟩ := h1
    refine (hg.comp (f := fun z => -Complex.I * z) (by fun_prop) fun z hz => ?_).congr
      fun z hz => ?_
    · simpa using hz
    · rw [Function.comp_apply, doubled]
      split_ifs with h2
      · rw [hgf ⟨by simpa using hz, by simpa using h2⟩]
        simp only [hI, sub_eq_add_neg]
      · rw [← Complex.conj_conj (-Complex.I * z), hgc _ (by simpa using hz),
          hgf ⟨by simpa using hz, by simpa using (not_le.1 h2).le⟩]
        simp only [← map_pow, hI, map_neg, sub_eq_add_neg]
  · refine h.comp (by fun_prop) fun z hz => ?_
    have h2 : (c + z ^ 2 : ℂ) = c - (Complex.I * z) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      ring
    rw [h2]
    exact fold_mem (by simpa [upperHalf] using le_of_lt hz.1) (by simpa using hz.2)
  · refine h'.comp (by fun_prop) fun z hz => ?_
    have h2 : (c + z ^ 2 : ℂ) = c - (Complex.I * z) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      ring
    rw [h2]
    exact fold_pos (by simpa using hz.1) (by simpa using hz.2)
  · intro z hz h0
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, z = y := ⟨z.re, Complex.ext (by simp) (by simpa using h0)⟩
    have h2 := hf (c + y ^ 2) (by nlinarith)
    push_cast at h2
    exact h2

theorem tendsto_doubled {a : ℂ} (ha : conj a = a)
    (h : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 a)) :
    Tendsto (doubled c f) (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 a) := by
  have h1 : Tendsto (fun z : ℂ => c - z ^ 2) (cocompact ℂ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h2 : Tendsto (fun z : ℂ => ‖z‖ ^ 2 - |c|) (Bornology.cobounded ℂ) atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_norm_cobounded_atTop)
    refine tendsto_atTop_mono (fun z => ?_) h2
    have h3 := norm_sub_norm_le (z ^ 2) (c : ℂ)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs] at h3
    rwa [norm_sub_rev (c : ℂ)]
  refine Tendsto.if ?_ ?_
  · refine h.comp (tendsto_inf.2 ⟨h1.mono_left (inf_le_left.trans inf_le_left),
      tendsto_principal.2 ?_⟩)
    filter_upwards [mem_inf_of_left (mem_inf_of_right (mem_principal_self _)),
      mem_inf_of_right (mem_principal_self _)] with z hz hz' using fold_mem hz hz'
  · refine (ha ▸ (Complex.continuous_conj.tendsto a)).comp (h.comp (tendsto_inf.2 ⟨?_,
      tendsto_principal.2 ?_⟩))
    · refine ((Complex.conjLIE.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp h1).congr
        fun z => ?_).mono_left (inf_le_left.trans inf_le_left)
      exact (map_sub conj _ _).trans (by rw [Complex.conj_ofReal, map_pow])
    · filter_upwards [mem_inf_of_left (mem_inf_of_right (mem_principal_self _)),
        mem_inf_of_right (mem_principal_self _)] with z hz hz'
      rw [conj_fold]
      exact fold_mem (by simpa [upperHalf] using hz) (by simpa using (not_le.1 hz').le)

end KnotContact
