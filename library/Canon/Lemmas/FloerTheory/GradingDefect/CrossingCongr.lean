/-
Crossings of Heegaard circles do not depend on their parametrisations.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ChartCrossing
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Crossings and parametrisations

Two circles of a Heegaard surface that cross at a point still cross there, with some sign, when
each is replaced by an embedded circle with the same image: the straightening of space is shrunk
until it misses the opposite points of the new parameters, and both horizontal axes are turned
over when the first circle changes its direction.

## Main results

* `FloerTheory.GradingDefect.exists_isHeegaardCrossing_of_range_eq`: the crossing.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.GradingDefect

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The line shrunk into an interval about zero, turned over when `ε = -1`. -/
private def squeeze (δ : ℝ) (ε : ℤˣ) (x : ℝ) : ℝ := δ / 2 * Real.arctan (((ε : ℤ) : ℝ) * x)

/-- Space shrunk about zero, the two horizontal axes turned over when `ε = -1`. -/
private def shrink (δ : ℝ) (ε : ℤˣ) (v : E3) : E3 :=
  !₂[squeeze δ ε (v 0), squeeze δ ε (v 1), squeeze δ 1 (v 2)]

private theorem abs_squeeze_lt {δ : ℝ} (hδ : 0 < δ) (ε : ℤˣ) (x : ℝ) : |squeeze δ ε x| < δ := by
  have h : |Real.arctan (((ε : ℤ) : ℝ) * x)| < π / 2 :=
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [squeeze, abs_mul, abs_of_pos (half_pos hδ)]
  nlinarith [Real.pi_lt_four]

private theorem squeeze_injective {δ : ℝ} (hδ : 0 < δ) (ε : ℤˣ) : Injective (squeeze δ ε) :=
  fun x y h => by
    have h' := Real.arctan_injective (mul_left_cancel₀ (half_pos hδ).ne' h)
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using h'

private theorem squeeze_mul (δ : ℝ) (ε : ℤˣ) (x : ℝ) :
    squeeze δ 1 (((ε : ℤ) : ℝ) * x) = squeeze δ ε x := by
  simp [squeeze]

private theorem squeeze_nonpos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    squeeze δ 1 x ≤ 0 ↔ x ≤ 0 := by
  simp [squeeze, mul_nonpos_iff, (half_pos hδ).le, (half_pos hδ).not_ge]

private theorem hasDerivAt_squeeze (δ : ℝ) (ε : ℤˣ) (x : ℝ) :
    HasDerivAt (squeeze δ ε)
      (δ / 2 * ((1 / (1 + (((ε : ℤ) : ℝ) * x) ^ 2)) * ((ε : ℤ) : ℝ))) x := by
  have h : HasDerivAt (fun y : ℝ => ((ε : ℤ) : ℝ) * y) ((ε : ℤ) : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul ((ε : ℤ) : ℝ)
  exact ((Real.hasDerivAt_arctan _).comp x h).const_mul _

private theorem contDiff_shrink (δ : ℝ) (ε : ℤˣ) : ContDiff ℝ ∞ (shrink δ ε) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul
      (EuclideanSpace.proj _ : E3 →L[ℝ] ℝ).contDiff))

private theorem shrink_preserves {δ : ℝ} (hδ : 0 < δ) (ε : ℤˣ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (shrink δ ε) := by
  intro v
  set c : Fin 3 → ℝ := fun i =>
    δ / 2 * ((1 / (1 + (((![ε, ε, 1] i : ℤˣ) : ℤ) : ℝ) ^ 2 * v i ^ 2)) *
      (((![ε, ε, 1] i : ℤˣ) : ℤ) : ℝ)) with hc
  have hd : HasFDerivAt (shrink δ ε) ((PiLp.continuousLinearEquiv 2 ℝ
      fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => c i • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ))) v := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp v
      (hasFDerivAt_pi.2 fun i => ?_)
    have h := fun (η : ℤˣ) (j : Fin 3) =>
      (hasDerivAt_squeeze δ η (v j)).comp_hasFDerivAt (f := fun w : E3 => w j) v
        (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt
    fin_cases i
    · simpa [hc, mul_pow, comp_def] using h ε 0
    · simpa [hc, mul_pow, comp_def] using h ε 1
    · simpa [hc, mul_pow, comp_def] using h 1 2
  have hdet : 0 < LinearMap.det (fderiv ℝ (shrink δ ε) v : E3 →ₗ[ℝ] E3) := by
    rw [hd.fderiv]
    set L : E3 →ₗ[ℝ] E3 := Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Matrix.diagonal c) with hL
    rw [show (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => c i • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) :
          E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = L from ?_]
    · rw [hL, LinearMap.det_toLin, Matrix.det_diagonal]
      have h : 0 < δ / 2 := half_pos hδ
      have hsq : (((ε : ℤ) : ℝ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      simp only [hc, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Units.val_one, Int.cast_one,
        one_pow, one_mul, mul_one, hsq]
      have hpos : ∀ y : ℝ, 0 < 1 / (1 + y ^ 2) := fun y => by positivity
      calc (0 : ℝ) < δ / 2 * (1 / (1 + v 0 ^ 2)) * (δ / 2 * (1 / (1 + v 1 ^ 2))) *
            (δ / 2 * (1 / (1 + v 2 ^ 2))) * ((ε : ℤ) : ℝ) ^ 2 := by rw [hsq]; positivity
        _ = _ := by ring
    · refine LinearMap.ext fun w => ?_
      ext i
      simp [hL, Matrix.toLin_apply, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply,
        Pi.single_apply]
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  exact lt_of_lt_of_eq hdet (Manifold.Orientation.basisFun_det_apply_single _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {a b a' b' : Circle → M}
  {s t s' t' : Circle} {ε : ℤˣ}

/-- **Crossings do not depend on the parametrisations**: circles with the images of two crossing
circles cross at the point too, with some sign. -/
theorem exists_isHeegaardCrossing_of_range_eq
    (h : Manifold3.IsHeegaardCrossing o H₁ H₂ a b s t ε) (ha' : IsEmbedding a')
    (hb' : IsEmbedding b') (hra : range a' = range a) (hrb : range b' = range b)
    (hs : a' s' = a s) (ht : b' t' = b t) :
    ∃ ε' : ℤˣ, Manifold3.IsHeegaardCrossing o H₁ H₂ a' b' s' t' ε' := by
  obtain ⟨hsplit, -, -, hasub, hbsub, ψ, hψ, hψi, hψo, h0a, h0b, h1, h2, hax, hby⟩ := h
  have hc : Continuous ψ := hψ.continuous
  have hant : ∀ (f : Circle → M), IsEmbedding f → ∀ w, f w ≠ f (w * Circle.exp π) :=
    fun f hf w e => by
      have := congrArg (fun z : Circle => (z : ℂ)) (hf.injective e)
      simp [Complex.exp_pi_mul_I] at this
      exact Circle.coe_ne_zero w (by linear_combination this / 2)
  obtain ⟨_, g, hs'⟩ := hsplit
  have : T2Space M := ‹_›
  have hev : ∀ (κ : ℝ → E3), Continuous κ → κ 0 = 0 → ∀ (f : Circle → M), IsEmbedding f →
      ∀ w, f w = ψ 0 → ∀ᶠ x in 𝓝 (0 : ℝ), ψ (κ x) ≠ f (w * Circle.exp π) :=
    fun κ hκ hκ0 f hf w hw => (hc.comp hκ).continuousAt.eventually_ne (by
      simp only [comp_apply, hκ0, ← hw]
      exact hant f hf w)
  have hz : (!₂[0, 0, 0] : E3) = 0 := by ext i; fin_cases i <;> simp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hev (fun x => !₂[x, 0, 0]) (by fun_prop) hz a' ha' s' (hs.trans h0a.symm)).and
      (hev (fun y => !₂[0, y, 0]) (by fun_prop) hz b' hb' t' (ht.trans h0b.symm)))
  have hin : ∀ η x, squeeze δ η x ∈ {y : ℝ | dist y 0 < δ} := fun η x => by
    simpa [Real.dist_eq] using abs_squeeze_lt hδ η x
  have hsq0 : squeeze δ 1 0 = 0 := by simp [squeeze]
  obtain ⟨σa, hσa⟩ := FloerAnalysis.Diag.exists_sign_angle ha'
    (κ := fun x => ψ !₂[squeeze δ 1 x, 0, 0])
    (hc.comp (by unfold squeeze; fun_prop))
    (fun x y e => squeeze_injective hδ 1 (by simpa using congrArg (fun v : E3 => v 0) (hψi e)))
    (by rw [hsq0, hz, hs, h0a])
    (fun x => by
      obtain ⟨θ, -, -, hθ⟩ := hax (squeeze δ 1 x)
      exact hra ▸ hθ ▸ mem_range_self _)
    fun x => (hball (hin 1 x)).1
  obtain ⟨σb, hσb⟩ := FloerAnalysis.Diag.exists_sign_angle hb'
    (κ := fun y => ψ !₂[0, squeeze δ 1 y, 0])
    (hc.comp (by unfold squeeze; fun_prop))
    (fun x y e => squeeze_injective hδ 1 (by simpa using congrArg (fun v : E3 => v 1) (hψi e)))
    (by rw [hsq0, hz, ht, h0b])
    (fun y => by
      obtain ⟨θ, -, -, hθ⟩ := hby (squeeze δ 1 y)
      exact hrb ▸ hθ ▸ mem_range_self _)
    fun y => (hball (hin 1 y)).2
  refine ⟨σb * σa, ⟨inferInstance, g, hs'⟩, ha', hb', hra ▸ hasub, hrb ▸ hbsub,
    ψ ∘ shrink δ σa, hψ.comp (contDiff_shrink δ σa).contMDiff, hψi.comp fun v w e => ?_,
    fun v => (hψo _).comp (shrink_preserves hδ σa v) (hψ.mdifferentiable (by simp) _)
      ((contDiff_shrink δ σa).contMDiff.mdifferentiable (by simp) v), ?_, ?_, fun v => ?_,
    fun v => ?_, fun x => ?_, fun y => ?_⟩
  · ext i
    have e' := congrArg (fun u : E3 => u i) e
    fin_cases i <;> exact squeeze_injective hδ _ (by simpa [shrink] using e')
  · simp [shrink, squeeze, hz, h0a, hs]
  · simp [shrink, squeeze, hz, h0b, ht]
  · simp [shrink, h1, squeeze_nonpos hδ]
  · have := squeeze_nonpos hδ (-(v 2))
    simp [shrink, h2, squeeze, Real.arctan_neg] at this ⊢
    exact this
  · obtain ⟨θ, hθ, hsgn, hκ⟩ := hσa (((σa : ℤ) : ℝ) * x)
    refine ⟨θ, hθ, ?_, ?_⟩
    · rcases Int.units_eq_one_or σa with rfl | rfl <;> simpa using hsgn
    · rw [← hκ, squeeze_mul]
      simp [shrink, squeeze]
  · obtain ⟨θ, hθ, hsgn, hκ⟩ := hσb (((σa : ℤ) : ℝ) * y)
    refine ⟨θ, hθ, ?_, ?_⟩
    · push_cast
      linarith [mul_assoc ((σb : ℤ) : ℝ) ((σa : ℤ) : ℝ) y,
        mul_assoc (((σb : ℤ) : ℝ) * ((σa : ℤ) : ℝ)) y θ]
    · rw [← hκ, squeeze_mul]
      simp [shrink, squeeze]

end FloerTheory.GradingDefect

end
