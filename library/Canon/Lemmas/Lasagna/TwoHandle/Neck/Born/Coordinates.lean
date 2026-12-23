/-
Coordinates about the middle of the arc on which a born sphere is centred.
-/
import Canon.Lemmas.Lasagna.TwoHandle.FoldModel
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Arc

/-!
# Coordinates about the middle of the arc

The coordinates `(w, ζ)` of a born sphere are read from those of a chart of `ℝ⁴` by an affine map
which takes the centre to the middle point, the plane of the first two coordinates at the centre to
`w = 0` and the slice `x₃ = const` to `ζ` real, with one sign for the first and the third and one
for the last coordinate.

## Main definitions and results

* `Lasagna.BornSphere.bornTube`, `Lasagna.BornSphere.bornAffine`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Lasagna.BornSphere

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The coordinates of the handle over those of the arc. -/
def bornTube (p : ℂ × ℂ) : ℂ × ℂ := (p.1, arcTube k i p.2)

theorem contDiff_bornTube : ContDiff ℝ ∞ (bornTube k i) :=
  contDiff_fst.prodMk ((contDiff_arcTube k i).comp contDiff_snd)

/-- The affine coordinates about the middle point. -/
def bornAffine (e e' : ℝ) (c x : FoldModel.Space) : ℂ × ℂ :=
  (⟨e * (x 0 - c 0), x 1 - c 1⟩, ⟨1 / 2 + e * (x 2 - c 2), e' * (x 3 - c 3)⟩)

variable {e e' : ℝ} {c x : FoldModel.Space}

theorem bornAffine_self : bornAffine e e' c c = (0, ((1 / 2 : ℝ) : ℂ)) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [bornAffine]

theorem bornAffine_fst_eq_zero_iff (he : e ≠ 0) :
    (bornAffine e e' c x).1 = 0 ↔ x 0 = c 0 ∧ x 1 = c 1 := by
  simp [bornAffine, Complex.ext_iff, he, sub_eq_zero]

theorem injective_bornAffine (he : e ≠ 0) (he' : e' ≠ 0) :
    Function.Injective (bornAffine e e' c) := fun x y h => by
  simp only [bornAffine, Prod.mk.injEq, Complex.ext_iff, add_right_inj, mul_eq_mul_left_iff, he,
    he', or_false, sub_left_inj] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  ext j
  fin_cases j <;> assumption

theorem contDiff_bornAffine : ContDiff ℝ ∞ (bornAffine e e' c) := by
  have h : ∀ j : Fin 4, ContDiff ℝ ∞ fun x : FoldModel.Space => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hmk : ∀ {f g : FoldModel.Space → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) := fun {f g} hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  exact (hmk (contDiff_const.mul ((h 0).sub contDiff_const)) ((h 1).sub contDiff_const)).prodMk
    (hmk (contDiff_const.add (contDiff_const.mul ((h 2).sub contDiff_const)))
      (contDiff_const.mul ((h 3).sub contDiff_const)))

/-- The differential of the affine coordinates. -/
theorem fderiv_bornAffine_apply (v : FoldModel.Space) :
    fderiv ℝ (bornAffine e e' c) x v = (⟨e * v 0, v 1⟩, ⟨e * v 2, e' * v 3⟩) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  refine ((contDiff_bornAffine.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)).unique ?_
  refine (((hasDerivAt_id (0 : ℝ)).smul_const
    ((⟨e * v 0, v 1⟩, ⟨e * v 2, e' * v 3⟩) : ℂ × ℂ)).const_add (bornAffine e e' c x))
      |>.congr_deriv (one_smul ℝ _) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro t
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [bornAffine] <;> ring

end Lasagna.BornSphere

end
