import Canon.Knot.Basic
import Canon.Lemmas.Knot.ProductCurve

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The differential of the image of a curve `c` in a normed space under a map `f` into a
manifold, evaluated at the unit vector of the line, is the differential of `f` applied to the
velocity of `c`. -/
theorem mfderiv_comp_curve_apply_one {f : E' → M} {c : ℝ → E'} {b : E'} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, E') I f (c t)) (hc : HasDerivAt c b t) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => f (c t)) t (1 : ℝ) = mfderiv 𝓘(ℝ, E') I f (c t) b := by
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') c t := hc.differentiableAt.mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (f ∘ c) t =
      (mfderiv 𝓘(ℝ, E') I f (c t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') c t) :=
    mfderiv_comp t hf hcd
  have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') c t) (1 : ℝ) = b := by
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') c t = fderiv ℝ c t := mfderiv_eq_fderiv
    exact (congrArg (fun φ : ℝ →L[ℝ] E' => φ (1 : ℝ)) e).trans hc.deriv
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun t => f (c t)) t (1 : ℝ) =
      (mfderiv 𝓘(ℝ, E') I f (c t)) ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') c t) (1 : ℝ)) :=
    congrArg (fun φ => φ (1 : ℝ)) h1
  rw [h3, h2]

/-- A curve with non-zero velocity in a normed space is carried by a map into a manifold whose
differential is injective at the point of the curve to a curve whose differential does not
vanish. -/
theorem mfderiv_comp_curve_ne_zero {f : E' → M} {c : ℝ → E'} {b : E'} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, E') I f (c t)) (hc : HasDerivAt c b t) (hb : b ≠ 0)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E') I f (c t))) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => f (c t)) t ≠ 0 := by
  intro h0
  have h1 := mfderiv_comp_curve_apply_one (I := I) hf hc
  rw [h0] at h1
  have h2 : mfderiv 𝓘(ℝ, E') I f (c t) b = mfderiv 𝓘(ℝ, E') I f (c t) 0 := by
    rw [← h1, map_zero]
    rfl
  exact hb (hinj h2)

/-- The differential of the composite of a differentiable map `g` of normed spaces with a map `f`
into a manifold is the differential of `f` composed with the derivative of `g`. -/
theorem mfderiv_comp_map {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {f : E'' → M}
    {g : E' → E''} {w : E'} (hf : MDifferentiableAt 𝓘(ℝ, E'') I f (g w))
    (hg : DifferentiableAt ℝ g w) :
    mfderiv 𝓘(ℝ, E') I (fun w => f (g w)) w =
      (mfderiv 𝓘(ℝ, E'') I f (g w)).comp (fderiv ℝ g w) := by
  have h1 : mfderiv 𝓘(ℝ, E') I (f ∘ g) w =
      (mfderiv 𝓘(ℝ, E'') I f (g w)).comp (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E'') g w) :=
    mfderiv_comp w hf hg.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h1
  exact h1

/-- The differential of the composite of a map `g` of normed spaces, with derivative `g'`, with a
map `f` into a manifold is the differential of `f` composed with `g'`. -/
theorem mfderiv_comp_map_of_hasFDerivAt {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {f : E'' → M} {g : E' → E''} {g' : E' →L[ℝ] E''} {w : E'}
    (hf : MDifferentiableAt 𝓘(ℝ, E'') I f (g w)) (hg : HasFDerivAt g g' w) :
    mfderiv 𝓘(ℝ, E') I (fun w => f (g w)) w = (mfderiv 𝓘(ℝ, E'') I f (g w)).comp g' := by
  have h1 := mfderiv_comp_map (I := I) hf hg.differentiableAt
  have h2 : fderiv ℝ g w = g' := hg.fderiv
  rw [h1]
  exact congrArg (fun φ : E' →L[ℝ] E'' => (mfderiv 𝓘(ℝ, E'') I f (g w)).comp φ) h2

/-- The differential of a map of 3-manifolds at two equal points takes the same values. -/
theorem mfderiv_apply_congr_point {N N' : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] (f : N → N') {p q : N} (h : p = q)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) f p : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) u =
      (mfderiv (𝓡 3) (𝓡 3) f q : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) u := by
  subst h
  rfl

/-- An injective real-linear map `φ` of `ℂ` that sends no real number to the vector `u` does not
send `1` to a multiple of `u`. -/
theorem apply_one_ne_smul_of_forall_ne {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ →L[ℝ] F} (hφ : Function.Injective φ) {u : F} (hu : ∀ r : ℝ, φ (r : ℂ) ≠ u) (c : ℝ) :
    φ 1 ≠ c • u := by
  intro e
  by_cases hc : c = 0
  · rw [hc, zero_smul] at e
    have h0 : φ 1 = φ 0 := by rw [e, map_zero]
    exact one_ne_zero (hφ h0)
  · refine hu c⁻¹ ?_
    have h1 : ((c⁻¹ : ℝ) : ℂ) = c⁻¹ • (1 : ℂ) := by
      rw [Complex.real_smul, mul_one]
    rw [h1, map_smul, e, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- An injective real-linear map of `ℂ` does not send `1` to a multiple of the image of `i`. -/
theorem apply_one_ne_smul_apply_I {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ →L[ℝ] F} (hφ : Function.Injective φ) (c : ℝ) : φ 1 ≠ c • φ Complex.I := by
  intro e
  have h1 : φ 1 = φ (c • Complex.I) := by rw [map_smul]; exact e
  have h2 := congrArg Complex.re (hφ h1)
  simp at h2

/-- For an injective real-linear map `φ` of `ℂ` whose image misses a vector `u`, the vectors
`φ 1`, `φ i` and `u` are linearly independent. -/
theorem linearIndependent_apply_one_apply_I {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ →L[ℝ] F} (hφ : Function.Injective φ) {u : F} (hu : ∀ w : ℂ, φ w ≠ u) :
    LinearIndependent ℝ ![φ 1, φ Complex.I, u] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hg' : g 0 • φ 1 + g 1 • φ Complex.I + g 2 • u = 0 := hg
  have e1 : φ ((g 0 : ℂ) + (g 1 : ℂ) * Complex.I) = g 0 • φ 1 + g 1 • φ Complex.I := by
    have e2 : ((g 0 : ℂ) + (g 1 : ℂ) * Complex.I) = g 0 • (1 : ℂ) + g 1 • Complex.I := by
      simp [Complex.real_smul]
    rw [e2, map_add, map_smul, map_smul]
  have h2 : g 2 = 0 := by
    by_contra h2
    refine hu (-(g 2)⁻¹ • ((g 0 : ℂ) + (g 1 : ℂ) * Complex.I)) ?_
    rw [map_smul, e1, eq_neg_of_add_eq_zero_left hg', smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  have h01 : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := by
    apply hφ
    rw [e1, map_zero]
    rw [h2, zero_smul, add_zero] at hg'
    exact hg'
  have h0 : g 0 = 0 := by simpa using congrArg Complex.re h01
  have h1 : g 1 = 0 := by simpa using congrArg Complex.im h01
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

end Link

end Knot
