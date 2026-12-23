/-
A surface times the circle is surgered along a curve in a fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.SurgeredSurface

/-!
# Surgery on a surface times the circle

A knot in a fibre of a surface times the circle is surgered along the framing of the fibre.  Then
the fibre gives a surface of genus one less.

## Main results

* `InstantonKnot.exists_compressedSurface`: the new surface.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology Clasper FurtherTheory.NullMove Surface

noncomputable section

namespace FurtherProofs.InstantonKnot

open Canon (IsAnnularBand)
open PropertyP

variable {M N S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {κ : ℝ × ℂ → M} {f : M → N} {ν : ℝ × ℂ → N} {θ : M → ℂ} {g : ℕ} {u : ℝ → ℝ}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {Ψ : (S × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M} {e : ℝ × ℝ → S} {z₀ : Circle}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The projection of a product to the circle is regular. -/
theorem mfderiv_ne_zero_of_prodCircle (hθ : IsCircleMap θ) (hΨ : ∀ s z, θ (Ψ (s, z)) = z₀ * z)
    (y : M) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0 := fun h0 => by
  obtain ⟨⟨s, z⟩, rfl⟩ := Ψ.surjective y
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => Ψ (s, z * Circle.exp t)) 0 :=
    (Ψ.contMDiff.comp (contMDiff_const.prodMk
      (contMDiff_const.mul contMDiff_circleExp))).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) θ (Ψ (s, z * Circle.exp 0)) 0 := by
    rw [Circle.exp_zero, mul_one, ← h0]
    exact (hθ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (h2.comp 0 h1.hasMFDerivAt).congr_of_eventuallyEq
    (f₁ := fun t : ℝ => z₀ * (z * Complex.exp (t * Complex.I))) (.of_forall fun t => by simp [hΨ])
  have h4 : HasDerivAt (fun t : ℝ => z₀ * (z * Complex.exp (t * Complex.I)))
      (z₀ * (z * Complex.I)) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
      Complex.I).cexp).const_mul (z : ℂ)).const_mul (z₀ : ℂ)
  have h5 : (0 : ℂ) = (1 : ℝ) • (z₀ * (z * Complex.I)) :=
    DFunLike.congr_fun (hasMFDerivAt_unique h3 h4.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
  simp at h5

/-- **A surface times the circle is surgered along a band**, and so is the surface. -/
theorem exists_compressedSurface (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν)
    (hθ : IsCircleMap θ) (hΨ : ∀ s z, θ (Ψ (s, z)) = z) (hS : IsOfType S g 0 0)
    (he : IsAnnularBand (𝓡 2) e) (hconn : IsConnected (range fun t : ℝ => e (t, 0))ᶜ)
    (hu : ContDiff ℝ ∞ u) (hu0 : ∀ x, Complex.exp (u x * Complex.I) = 1 ↔ x = 0)
    (hu' : deriv u 0 ≠ 0) (hκ : ∀ (t : ℝ) (v : ℂ),
      κ (t, v) = Ψ (e ((2 * Real.pi)⁻¹ * t, v.re), z₀ * Circle.exp (u v.im))) :
    ∃ η : N → ℂ, IsCircleMap η ∧
      (∀ p ∉ κ '' (univ ×ˢ closedBall 0 (1 / 2)), η (f p) = (z₀⁻¹ : Circle) * θ p) ∧
      HasDegree η (fun t => ν (2 * Real.pi * t, 0)) 0 ∧
      (∀ y, η y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η y ≠ 0) ∧ IsOfType {y | η y = 1} (g - 1) 0 0 := by
  let E : M → ℂ := fun y => (z₀⁻¹ : Circle) * θ y
  have hE : IsCircleMap E := ⟨(contDiff_const.mul contDiff_id).contMDiff.comp hθ.contMDiff,
    fun y => by rw [norm_mul, hθ.norm_eq_one, Circle.norm_coe, one_mul]⟩
  have hEΨ : ∀ s z, E (Ψ (s, z)) = (z₀⁻¹ : Circle) * z := fun s z =>
    congrArg (((z₀⁻¹ : Circle) : ℂ) * ·) (hΨ s z)
  have hE1 : ∀ s z, E (Ψ (s, z)) = 1 ↔ z = z₀ := fun s z => by
    rw [hEΨ, ← Circle.coe_mul, Circle.coe_eq_one, inv_mul_eq_one, eq_comm]
  let Φ : S ≃ₜ {y | E y = 1} :=
    { toFun := fun s => ⟨Ψ (s, z₀), (hE1 s z₀).2 rfl⟩
      invFun := fun y => (Ψ.symm y).1
      left_inv := fun s => by simp
      right_inv := fun y => Subtype.ext <| by
        have h1 : (Ψ.symm y).2 = z₀ :=
          (hE1 (Ψ.symm y).1 _).1 ((congrArg E (Ψ.apply_symm_apply (y : M))).trans y.2)
        exact (congrArg (fun z => Ψ ((Ψ.symm y).1, z)) h1.symm).trans (Ψ.apply_symm_apply (y : M))
      continuous_toFun := (Ψ.continuous.comp (by fun_prop)).subtype_mk _
      continuous_invFun := continuous_fst.comp (Ψ.symm.continuous.comp continuous_subtype_val) }
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hb' : ∀ t x : ℝ, b (Circle.exp t, x) = e ((2 * Real.pi)⁻¹ * t, x) := fun t x => by
    rw [← hbe, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have hu1 : Circle.exp (u 0) = 1 := Circle.ext (by simpa using (hu0 0).2 rfl)
  have hrange : (range fun z : Circle => Φ (b (z, 0))) = Φ '' range fun t : ℝ => e (t, 0) := by
    rw [← range_comp]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨_, congrArg Φ (hb' t 0).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, congrArg Φ (hbe t 0)⟩
  obtain ⟨η, h1, h2, ⟨c, h3⟩, h4, h5⟩ := exists_surgeredSurface h hE
    (fun y _ => mfderiv_ne_zero_of_prodCircle hE hEΨ y) (hS.of_homeomorph Φ) hu hu0 hu'
    (fun p _ => by rw [← Prod.mk.eta (p := p), hκ, hEΨ, ← Circle.coe_mul, inv_mul_cancel_left,
      Circle.coe_exp]) (β := fun z => Φ (b z)) (Φ.isOpenEmbedding.comp hb)
    (fun t x _ => by
      rw [hκ, Complex.ofReal_re, Complex.ofReal_im, hu1, mul_one]
      exact congrArg (fun s => Ψ (s, z₀)) (hb' t x))
    (by
      rw [hrange, ← image_compl_eq Φ.bijective]
      exact hconn.image _ Φ.continuous.continuousOn)
  refine ⟨η, h1, h2, ⟨fun t => (2 * Real.pi)⁻¹ * u (c * Real.sin (2 * Real.pi * t)), ?_,
    fun t => ?_, fun t => ?_⟩, h4, h5⟩
  · have := hu.continuous
    fun_prop
  · simp only [mul_add, mul_one, Real.sin_add_two_pi, Int.cast_zero, add_zero]
  · rw [h3]
    push_cast
    congr 1
    field_simp

end FurtherProofs.InstantonKnot
