/-
Tubes of a link with the disc coordinate changed by an embedding of the plane.
-/
import Canon.Lemmas.Knot.TubeScaleLinking

/-!
# Tubes with another disc coordinate

Composing the solid tori of a tube with an embedding `μ` of the plane that fixes the origin gives a
tube of the same link.  If `μ` sends `1` to a positive real number, then the framing is the same.

## Main definitions

* `Knot.Tube.mapDisc`: the tube `(t, w) ↦ T i (t, μ w)`.

## Main results

* `Knot.Tube.sphereLinkingNumber_corePair_mapDisc`: the linking number of a component with its
  parallel is kept.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {μ : ℂ → ℂ}

/-- The tube `(t, w) ↦ T i (t, μ w)` of the same link, for an embedding `μ` of the plane that fixes
the origin. -/
def mapDisc {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {L : Link (𝓡 3) M n} (T : Tube L) (hμ : ContDiff ℝ ∞ μ) (hi : Injective μ)
    (hd : ∀ w, Injective (fderiv ℝ μ w)) (h0 : μ 0 = 0) : Tube L where
  toFun i := T i ∘ Prod.map id μ
  contMDiff' i := by
    have h := (T.contMDiff_self i).comp (contDiff_id.prodMap hμ).contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  periodic' i t _ := T.periodic i t _
  mfderiv_injective' i p := by
    have h : HasFDerivAt (Prod.map id μ)
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ μ p.2)) p :=
      (hasFDerivAt_id p.1).prodMap p (hμ.differentiable (by simp) p.2).hasFDerivAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
        h.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, h.fderiv]
    exact (T.mfderiv_self_injective i _).comp (injective_id.prodMap (hd p.2))
  injective' _ _ _ _ _ _ h :=
    let ⟨h1, h2, h3⟩ := T.injective h
    ⟨h1, hi h2, h3⟩
  core' i t := (congrArg (fun w => T i (t, w)) h0).trans (T.core i t)

/-- **The framing of a tube is kept** when the disc coordinate is changed by an embedding that sends
`1` to a positive real number. -/
theorem sphereLinkingNumber_corePair_mapDisc
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (hμ : ContDiff ℝ ∞ μ) (hi : Injective μ) (hd : ∀ w, Injective (fderiv ℝ μ w)) (h0 : μ 0 = 0)
    {c : ℝ} (hc : 0 < c) (h1 : μ 1 = c) (i : Fin n) :
    ((T.mapDisc hμ hi hd h0).corePair i).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 := by
  rw [← T.sphereLinkingNumber_corePair_scale i hc]
  refine congrArg (fun L : Link _ _ 2 => L.sphereLinkingNumber 0 1) (Link.ext fun j t => ?_)
  show T i (t, μ ((j : ℕ) : ℂ)) = T i (t, (c : ℂ) * ((j : ℕ) : ℂ))
  fin_cases j <;> simp [h0, h1]

end Knot.Tube

end
