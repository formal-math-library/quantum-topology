/-
The equation of a section of a disc family is the nonlinear Cauchy-Riemann operator in the family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerDefect
import Canon.Published2.DelBar

/-!
# The Cauchy-Riemann operator in a family of charts

A family of charts `Φ (q, ·)` along the strip turns a section `f` with values in `ℂᵈ` into the map
`q ↦ Φ (q, f q)` into a manifold.  The expression `FarFloer.Signs.discEquation Φ J f` is the
operator `∂̄_J` of `Published2.DelBar.delbar` on that map, read in the charts.

## Main results

* `Published2.Links.DiscEquation.delbar_eq`: the derivative of the chart carries the expression to
  the vector field `∂̄_J u` along the map `u`.
* `Published2.Links.DiscEquation.discEquation_eq_zero_iff`: it vanishes where `∂̄_J u` does.
-/

open scoped Manifold
open FloerAnalysis FarFloer.Signs HeegaardFloer Published2.DelBar

noncomputable section

namespace Published2.Links.DiscEquation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {f : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ}

/-- The derivative within the strip of the map given by a section of a family of charts. -/
theorem mfderivWithin_section
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, f q))
    (hf : DifferentiableWithinAt ℝ f strip q) (hq : q ∈ strip) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun p => Φ (p, f p)) strip q v : Fin d → ℂ) =
      GLUB.baseDeriv Φ (q, f q) v + GLUB.fibreDeriv Φ (q, f q) (fderivWithin ℝ f strip q v) := by
  have hU : UniqueDiffWithinAt ℝ strip q := Orientation.uniqueDiffOn_strip q hq
  have hg : DifferentiableWithinAt ℝ (fun p => (p, f p)) strip q :=
    differentiableWithinAt_id.prodMk hf
  have h := DFunLike.congr_fun (mfderiv_comp_mfderivWithin (g := Φ) q hΦ
    hg.mdifferentiableWithinAt hU.uniqueMDiffWithinAt) v
  have h2 := (differentiableWithinAt_id (𝕜 := ℝ) (s := strip) (x := q)).fderivWithin_prodMk hf hU
  rw [fderivWithin_id hU] at h2
  rw [mfderivWithin_eq_fderivWithin] at h
  have hs (L : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (w : Fin d → ℂ) :
      L (v, w) = L (v, 0) + L (0, w) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h3 : GLUB.flatDeriv Φ (q, f q) (fderivWithin ℝ (fun p => (p, f p)) strip q v) =
      GLUB.baseDeriv Φ (q, f q) v + GLUB.fibreDeriv Φ (q, f q) (fderivWithin ℝ f strip q v) :=
    (congrArg (GLUB.flatDeriv Φ (q, f q)) (DFunLike.congr_fun h2 v)).trans (hs _ _)
  exact h.trans h3

/-- The derivative of the chart at a point of the strip carries the equation of a section to the
vector `∂̄_J u`, where `u` is the map given by the section. -/
theorem delbar_eq
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, f q))
    (hi : (GLUB.fibreDeriv Φ (q, f q)).IsInvertible)
    (hf : DifferentiableWithinAt ℝ f strip q) (hq : q ∈ strip) :
    delbar 𝓘(ℝ, Fin d → ℂ) (fun s _ => J s) strip (fun p => Φ (p, f p)) q =
      GLUB.fibreDeriv Φ (q, f q) (discEquation Φ J f q) := by
  have h (v : ℝ × ℝ) := mfderivWithin_section hΦ hf hq v
  have hd : delbar 𝓘(ℝ, Fin d → ℂ) (fun s _ => J s) strip (fun p => Φ (p, f p)) q =
      (GLUB.baseDeriv Φ (q, f q) (1, 0) +
        GLUB.fibreDeriv Φ (q, f q) (fderivWithin ℝ f strip q (1, 0)) : Fin d → ℂ) +
      GLUB.flatPath J q.1 (Φ (q, f q)) (GLUB.baseDeriv Φ (q, f q) (0, 1) +
        GLUB.fibreDeriv Φ (q, f q) (fderivWithin ℝ f strip q (0, 1))) :=
    congrArg₂ (fun a b : Fin d → ℂ => a + GLUB.flatPath J q.1 (Φ (q, f q)) b) (h _) (h _)
  rw [hd]
  simp only [discEquation, GLUB.chartA, GLUB.chartB, map_add, ContinuousLinearMap.comp_apply,
    hi.self_apply_inverse]
  abel

/-- The equation of a section holds at a point exactly when `∂̄_J` of its map vanishes there. -/
theorem discEquation_eq_zero_iff
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, f q))
    (hi : (GLUB.fibreDeriv Φ (q, f q)).IsInvertible)
    (hf : DifferentiableWithinAt ℝ f strip q) (hq : q ∈ strip) :
    discEquation Φ J f q = 0 ↔
      delbar 𝓘(ℝ, Fin d → ℂ) (fun s _ => J s) strip (fun p => Φ (p, f p)) q = 0 := by
  rw [delbar_eq hΦ hi hf hq]
  exact (hi.bijective.1.eq_iff' (map_zero _)).symm

end Published2.Links.DiscEquation
