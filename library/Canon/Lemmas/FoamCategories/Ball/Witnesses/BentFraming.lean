/-
A union of two framings that has a bend.
-/
import Canon.Lemmas.FoamCategories.Ball.FramedCylinder
import Canon.Lemmas.FoamCategories.Ball.Witnesses.FramedComposite

/-!
# Framings with a bend

The framings of two surfaces that agree along a link, where the surfaces meet, can have different
derivatives there.  Then together they frame no surface.

## Main results

* `FoamCat.UnitBall.normal_ne_bent`: a field over radial annuli that frames no surface.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FoamCat.UnitBall

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Scaled with the radius up to one half and faster from there on, a field over the link frames no
surface. -/
theorem normal_ne_bent (h : IsFrame K ν) (i : Fin n) (S : Lasagna.Surface (𝓡∂ 4) Pt) :
    S.normal ≠ radialNormals K ν (Icc (1 / 4) (1 / 2)) ∪
      Lasagna.rescaleVector BallCobordism.growth '' radialNormals K ν (Icc (1 / 2) 1) := by
  intro hS
  obtain ⟨N, hN, hNS⟩ := exists_field_of_normal S contMDiff_val val_injective
    fun x => (bijective_mfderiv_val x).1
  let w := sphereField K ν i 0
  let f : ℝ → EuclideanSpace ℝ (Fin 4) := fun ρ => N (ρ • sphereCurve K i 0)
  have hx : ∀ {ρ : ℝ}, 0 ≤ ρ → ‖ρ • sphereCurve K i 0‖ = ρ := fun hρ => by
    rw [norm_smul, norm_sphereCurve, mul_one, Real.norm_of_nonneg hρ]
  have hv : ∀ ρ ∈ Icc (0 : ℝ) 1, ∃ v : TangentBundle (𝓡∂ 4) Pt,
      val v.1 = ρ • sphereCurve K i 0 ∧ dVal v.1 v.2 = ρ • w := fun ρ hρ =>
    ⟨_, (lift_eq_iff ((hx hρ.1).trans_le hρ.2) _).1 rfl⟩
  have h1 : ∀ ρ ∈ Icc (1 / 4 : ℝ) (1 / 2), f ρ = ρ • w := fun ρ hρ => by
    obtain ⟨v, e1, e2⟩ := hv ρ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    exact ((congrArg N e1).symm.trans (hNS v (hS.ge (Or.inl ⟨i, 0, ρ, hρ, e1, e2⟩))).symm).trans e2
  have h2 : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, f ρ = ((2 / 3 + 4 / 3 * ρ ^ 2) * ρ) • w := fun ρ hρ => by
    obtain ⟨v, e1, e2⟩ := hv ρ ⟨by linarith [hρ.1], hρ.2⟩
    refine ((congrArg N e1).symm.trans
      (hNS _ (hS.ge (Or.inr ⟨v, ⟨i, 0, ρ, hρ, e1, e2⟩, rfl⟩))).symm).trans ?_
    refine ((dVal v.1).map_smul _ _).trans ?_
    rw [e2, BallCobordism.growth, e1, hx (by linarith [hρ.1]), smul_smul]
  have hf : HasDerivAt f (deriv f (1 / 2)) (1 / 2) :=
    ((hN.comp (contDiff_id.smul contDiff_const)).differentiable (by simp) _).hasDerivAt
  -- the derivatives from the two sides
  have d1 : deriv f (1 / 2) = (1 : ℝ) • w :=
    (uniqueDiffOn_Icc (by norm_num) (1 / 2) (by norm_num)).eq_deriv _ hf.hasDerivWithinAt
      (((hasDerivAt_id (1 / 2 : ℝ)).smul_const w).hasDerivWithinAt.congr h1 (h1 _ (by norm_num)))
  have d2 : deriv f (1 / 2) = (5 / 3 : ℝ) • w := by
    have hg : HasDerivAt (fun ρ : ℝ => (2 / 3 + 4 / 3 * ρ ^ 2) * ρ) (5 / 3) (1 / 2) := by
      have := (((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul (4 / 3)).const_add (2 / 3)).mul
        (hasDerivAt_id (1 / 2 : ℝ))
      refine this.congr_deriv ?_
      norm_num
    exact (uniqueDiffOn_Icc (by norm_num) (1 / 2) (by norm_num)).eq_deriv _ hf.hasDerivWithinAt
      ((hg.smul_const w).hasDerivWithinAt.congr h2 (h2 _ (by norm_num)))
  have hw : w = 0 := by
    have := sub_eq_zero.2 (d2.symm.trans d1)
    rw [← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  exact sphereField_ne h i 0 0 0 (by simpa using hw)

end FoamCat.UnitBall

end
