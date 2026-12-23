/-
Lemmas only: the parallel of the oriented cores of disjoint tubes is isotopic to the link.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Parallels of a link in its tubes

Disjoint tubes in the sphere have the components of a link of space as oriented cores.  The
circles at one point of the discs, if no radius to it meets the pole, form a link of space,
isotopic to the given one with numbering and orientations kept.

## Main results

* `FloerLinks.Detection.exists_parallel_link`
-/

open Set Function Metric Knot
open scoped Manifold ContDiff Real

namespace FloerLinks.Detection

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n : ℕ}

/-- **A parallel of a link in disjoint tubes about its components is isotopic to it.** -/
theorem exists_parallel_link
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {τ : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hsmooth : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i))
    (hd : ∀ i p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ i) p))
    (hinj : ∀ i j p q, τ i p = τ j q → i = j ∧ p = q)
    (hcore : ∀ i t, τ i (Circle.exp t, 0) = stereoInv (L i t)) (w₀ : ℂ)
    (hpole : ∀ i z, ∀ u ∈ Icc (0 : ℝ) 1, τ i (z, u • w₀) ≠ spherePole) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i t, stereoInv (L' i t) = τ i (Circle.exp t, w₀)) ∧ L.IsotopicB L' := by
  set c : ℝ → ℂ := fun u => Real.smoothTransition u • w₀
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    stereoProj (τ i (Circle.exp t, c u) : EuclideanSpace ℝ (Fin 4))
  have hne : ∀ u i t, τ i (Circle.exp t, c u) ≠ spherePole := fun u i t =>
    hpole i _ _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hback : ∀ u i t, stereoInv (Γ u i t) = τ i (Circle.exp t, c u) := fun u i t =>
    stereoInv_stereoProj_of_ne_spherePole (hne u i t)
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := fun i => by
    refine Knot.Link.contMDiff_prod_iff_contDiff.1
      (contMDiffOn_stereoProj_coe.comp_contMDiff ((hsmooth i).comp ?_) fun p => hne p.1 i p.2)
    exact (contMDiff_circleExp.comp contMDiff_snd).prodMk
      ((Real.smoothTransition.contDiff.smul contDiff_const).contMDiff.comp contMDiff_fst)
  have hsm1 : ∀ u i, ContDiff ℝ ∞ (Γ u i) := fun u i =>
    (hsm i).comp (contDiff_const.prodMk contDiff_id)
  have hper : ∀ u i, Periodic (Γ u i) (2 * π) := fun u i t => by
    simp only [Γ, Circle.periodic_exp t]
  have hne' : ∀ u i t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Γ u i) t ≠ 0 := by
    intro u i t h
    have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    have h₁ := mfderiv_comp (I' := (𝓡 1).prod 𝓘(ℝ, ℂ)) (f := fun s : ℝ => (Circle.exp s, c u))
      (g := τ i) t ((hsmooth i).mdifferentiableAt (by simp)) (he.prodMk mdifferentiableAt_const)
    have h₂ := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f := Γ u i)
      (g := stereoInv) t (contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((hsm1 u i).contMDiff.mdifferentiableAt (by simp))
    rw [show stereoInv ∘ Γ u i = τ i ∘ fun s : ℝ => (Circle.exp s, c u) from funext (hback u i), h,
      ContinuousLinearMap.comp_zero] at h₂
    refine Manifold.mfderiv_circleExp_ne_zero t (ContinuousLinearMap.ext fun v => ?_)
    have h₃ := hd i (Circle.exp t, c u) ((DFunLike.congr_fun (h₁.symm.trans h₂) v).trans
      (map_zero _).symm)
    rw [mfderiv_prodMk he mdifferentiableAt_const] at h₃
    exact congrArg Prod.fst h₃
  have hdisj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro u i j s t h
    obtain ⟨rfl, hp⟩ := hinj i j _ _ ((hback u i s).symm.trans
      ((congrArg stereoInv h).trans (hback u j t)))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hp)
    exact ⟨rfl, m, by rw [hm]; ring⟩
  refine ⟨{ toFun := Γ 1
            contMDiff' := fun i => (hsm1 1 i).contMDiff
            periodic' := hper 1
            mfderiv_ne_zero' := hne' 1
            injective' := hdisj 1 }, fun i t => (hback 1 i t).trans (by simp [c]),
    L.isotopic_of_curveFamily _ Γ hsm (fun u _ => hper u)
      (fun u _ i t h => hne' u i t ?_) (fun u _ => hdisj u) (fun i t => stereoInv_injective ?_)
      fun i t => rfl⟩
  · rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    show fderiv ℝ (Γ u i) t 1 = 0
    rw [fderiv_apply_one_eq_deriv, h]
  · rw [hback]
    simp [c, hcore]

end FloerLinks.Detection
