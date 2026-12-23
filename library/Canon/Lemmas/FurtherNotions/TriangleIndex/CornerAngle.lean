/-
The corner angle at a common point of two tori, read in frames along them.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Corner angles in frames

At a common point of the tori of two crossing families the frames along them differ by a rotation
by angles `φ`, none of which is a multiple of `π`.  The tangent lines of the curves there make
the same angles up to half turns and to their order, so the corner angle is
`π (∑ ⌊φ / π⌋ + d) - ∑ φ`.

## Main results

* `FurtherNotions.TriangleIndex.sum_angle_add_cornerAngle`: the corner angle.
-/

open Set Filter HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.IndexBridge FloerAnalysis.Orientation
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherNotions.TriangleIndex

variable {d : ℕ}

/-- Two angles with the same double, one of them between `0` and `π`: they differ by the half turns
in the other. -/
theorem eq_sub_floor_of_exp_eq {θ φ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (h : Complex.exp ((2 * θ : ℝ) * Complex.I) = Complex.exp ((2 * φ : ℝ) * Complex.I)) :
    θ = φ - π * ⌊φ / π⌋ := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
  have e := congrArg Complex.im hn
  simp at e
  have e' : φ = θ + n * π := by linarith
  have hf : ⌊φ / π⌋ = n := by
    rw [e', add_div, mul_div_cancel_right₀ _ Real.pi_ne_zero, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.2 ⟨(div_pos hθ.1 Real.pi_pos).le, (div_lt_one Real.pi_pos).2 hθ.2⟩,
      zero_add]
  rw [hf, e']
  ring

/-- **The sum of the angles.** If a complex basis spans the real vectors, and turned by the angles
`θ` in `(0, π)` the real vectors turned by `φ`, then `θ` are, up to order, the angles `φ` less the
half turns in them. -/
theorem sum_eq_of_basis {θ φ : Fin d → ℝ} (hθ : ∀ k, θ k ∈ Ioo 0 π)
    (e : Module.Basis (Fin d) ℂ (Fin d → ℂ)) (he : ∀ k, e k ∈ realVectors d)
    (hφ : ∀ k, ∃ w ∈ realVectors d,
      Complex.exp (θ k * Complex.I) • e k = TR.endRotation φ 1 w) :
    ∑ k, θ k = ∑ k, φ k - π * ∑ k, ⌊φ k / π⌋ := by
  classical
  -- a nonzero entry makes two of the angles equal
  have key : ∀ j k, e k j ≠ 0 → θ k = φ j - π * ⌊φ j / π⌋ := fun j k hjk => by
    obtain ⟨w, hw, h⟩ := hφ k
    have h1 : Complex.exp (θ k * Complex.I) * e k j = Complex.exp (φ j * Complex.I) * w j := by
      simpa using congrFun h j
    have hr : conj (e k j) = e k j := Complex.conj_eq_iff_im.2 (he k j)
    have hwr : conj (w j) = w j := Complex.conj_eq_iff_im.2 (hw j)
    have h2 := congrArg conj h1
    simp only [map_mul, hr, hwr, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I] at h2
    have h3 : w j = Complex.exp (φ j * Complex.I) * Complex.exp (θ k * -Complex.I) * e k j := by
      rw [mul_assoc, h2, ← mul_assoc, ← Complex.exp_add]
      simp
    refine eq_sub_floor_of_exp_eq (hθ k) (mul_right_cancel₀ hjk ?_)
    have e1 : Complex.exp ((2 * θ k : ℝ) * Complex.I) =
        Complex.exp (θ k * Complex.I) * Complex.exp (θ k * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp ((2 * φ j : ℝ) * Complex.I) =
        Complex.exp (φ j * Complex.I) * Complex.exp (φ j * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e3 : Complex.exp (θ k * Complex.I) * Complex.exp (θ k * -Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [e1, e2, mul_assoc, h1, h3]
    linear_combination (Complex.exp (φ j * Complex.I) * Complex.exp (φ j * Complex.I) * e k j) * e3
  -- some product of entries is not zero
  have hdet : (Matrix.of fun j k => e k j).det ≠ 0 := by
    have h := (Pi.basisFun ℂ (Fin d)).isUnit_det e
    rw [Module.Basis.det_apply] at h
    exact h.ne_zero
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hσ' : ∀ k, e k (σ k) ≠ 0 := fun k h => hσ (by
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simpa using h), smul_zero])
  rw [Finset.sum_congr rfl fun k _ => key (σ k) k (hσ' k),
    Equiv.sum_comp σ fun j => φ j - π * ⌊φ j / π⌋, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b : Fin d → Circle → S} [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]

/-- **The corner angle in frames.** For every framing of two crossing tori the angles of the frames
at a common point and the corner angle there add up to the half turns in the angles and `d` more. -/
theorem sum_angle_add_cornerAngle (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)))
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {Θ : ℝ}
    (hΘ : IsCornerAngle SymmetricProductSpace.mk (range ∘ a) (range ∘ b) x Θ) :
    ∑ k, F.angle x k + Θ = π * (∑ k, ⌊F.angle x k / π⌋ + d) := by
  obtain ⟨σa, hσa⟩ := exists_param_of_mem_torus hx.1
  obtain ⟨σb, hσb⟩ := exists_param_of_mem_torus hx.2
  have hinj := (F.bijective_β x hx.2).1
  have hTa := F.image_α x hx.1
  have hTb := F.image_β x hx.2
  rw [← hσa, tangentVectors_torus ha has, hσa] at hTa
  rw [← hσb, tangentVectors_torus hb hbs, hσb] at hTb
  set K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (F.frameβ x).restrictScalars ℝ with hK
  have hrot := F.rotation x hx
  obtain ⟨θ, Θ', hend, hΘ', hsum⟩ := exists_endAngles SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha hb hab hσa hσb (K := K) hinj
    (fun v => map_smul (F.frameβ x) Complex.I v) (l := atTop)
    (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => (CR.realSubspace d).map (TR.endRotation (F.angle x) 1).toLinearMap)
    (Eventually.of_forall fun _ v => by
      have h : K v ∈ F.frameβ x '' realVectors d ↔ v ∈ realVectors d := hinj.mem_set_image
      rw [hTb] at h
      exact h.symm)
    (Eventually.of_forall fun _ v => by
      have h : K v ∈ F.frameα x '' realVectors d ↔
          v ∈ TR.endRotation (F.angle x) 1 '' realVectors d := by
        constructor
        · rintro ⟨w, hw, e⟩
          exact ⟨w, hw, hinj ((hrot w).symm.trans e)⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w, hw, hrot w⟩
      rw [hTa] at h
      exact h.symm)
  obtain ⟨hθ, e, he⟩ := hasEndAngles_iff.1 hend
  obtain ⟨-, h₀, h₁⟩ := he.exists
  have hφ := sum_eq_of_basis hθ e (φ := F.angle x)
    (fun k => (h₀ ▸ Submodule.subset_span ⟨k, rfl⟩ : e k ∈ CR.realSubspace d)) fun k => by
      have h : Complex.exp (θ k * Complex.I) • e k ∈
          (CR.realSubspace d).map (TR.endRotation (F.angle x) 1).toLinearMap :=
        h₁ ▸ Submodule.subset_span ⟨k, rfl⟩
      obtain ⟨w, hw, hwe⟩ := h
      exact ⟨w, hw, hwe.symm⟩
  obtain ⟨t₁, t₂, t₃⟩ := tangentLines ha hb hab
  rw [MaslovUnique.isCornerAngle_unique (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1)
    ha.disjoint t₁ t₂ t₃ hΘ hΘ']
  linarith

end FurtherNotions.TriangleIndex
