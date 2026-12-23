/-
A solid torus in the thickened torus.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A solid torus in the thickened torus

The product of the first circle and a half of the second one, thickened, is an open solid torus in
the thickened torus `T² × ℝ`.

## Main definition

* `thickenedTorusKnot`: this solid torus, around the circle `x ↦ ((x, 1), 0)`.

## Main results

* `thickenedTorusKnot_injective`, `isLocalDiffeomorph_thickenedTorusKnot`: it is embedded.
-/

open scoped Manifold ContDiff

noncomputable section

/-- An open solid torus in the thickened torus. -/
def thickenedTorusKnot (q : Circle × ℂ) : (Circle × Circle) × ℝ :=
  ((q.1, Circle.exp (Real.arctan q.2.re)), q.2.im)

theorem thickenedTorusKnot_injective : Function.Injective thickenedTorusKnot := by
  rintro ⟨x, w⟩ ⟨y, w'⟩ h
  have hx : ∀ r, Complex.arg (Circle.exp (Real.arctan r)) = Real.arctan r := fun r =>
    Circle.arg_exp ((neg_lt_neg (half_lt_self Real.pi_pos)).trans (Real.neg_pi_div_two_lt_arctan r))
      ((Real.arctan_lt_pi_div_two r).trans (half_lt_self Real.pi_pos)).le
  have h1 : x = y := congrArg (fun p => p.1.1) h
  have h2 := congrArg (fun p => Complex.arg (p.1.2 : ℂ)) h
  have h3 : w.im = w'.im := congrArg Prod.snd h
  simp only [thickenedTorusKnot, hx, Real.arctan_inj] at h2
  rw [h1, Complex.ext h2 h3]

theorem isLocalDiffeomorph_thickenedTorusKnot :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      thickenedTorusKnot := by
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.arctan := fun r => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun _ => Real.contDiff_arctan.contMDiff _) ?_
    rw [mfderiv_eq_fderiv, (Real.hasDerivAt_arctan r).hasFDerivAt.fderiv]
    exact mulRight_bijective₀ (1 / (1 + r ^ 2)) (by positivity)
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun w : ℂ => (w.re, w.im) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact Complex.equivRealProdCLM.toDiffeomorph.isLocalDiffeomorph
  have h3 := (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap fun w =>
    IsLocalDiffeomorphAt.comp _ _ (h2 w) ((IsLocalDiffeomorph.prodMap (fun r =>
      IsLocalDiffeomorphAt.comp _ _ (h1 r) (Manifold.isLocalDiffeomorph_circleExp (Real.arctan r)))
        (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) (w.re, w.im))
  let e : (Circle × Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ)),
      ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)⟯ (Circle × Circle) × ℝ :=
    { toEquiv := (Equiv.prodAssoc Circle Circle ℝ).symm
      contMDiff_toFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) }
  exact fun q => IsLocalDiffeomorphAt.comp _ _ (h3 q) (e.isLocalDiffeomorph _)
