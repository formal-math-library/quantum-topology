/-
The second term of the expansion of a parametrix from a connection.
-/
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The second term of a parametrix

A system `∑ aᵢ ∂ᵢ + b` whose symbol changes, to first order, by the commutator with a connection
`P` less a contraction with a symmetric `Γ`, and whose term of order zero is minus the symbol
composed with `P`, is to first order the frozen system in the coordinates and frames that kill
`P` and `Γ`.  So a solution `E₀` of the frozen system gives the next term in closed form: the
action of `P` on it plus its derivative along half the quadratic map of `Γ`.

## Main results

* `Gauge.AxelrodSinger.Parametrix.sum_fderiv_firstOrder`: the closed form solves the equation of
  the second term.
-/

open Filter
open scoped Topology ContDiff

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The second term in closed form.** -/
theorem sum_fderiv_firstOrder {a a' : Fin n → F →L[ℝ] F} {b : F →L[ℝ] F}
    {P : EuclideanSpace ℝ (Fin n) →L[ℝ] F →L[ℝ] F}
    {Γ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {E₀ : EuclideanSpace ℝ (Fin n) → F} {u : EuclideanSpace ℝ (Fin n)}
    (hE : ContDiffAt ℝ 2 E₀ u)
    (hD : ∀ᶠ z in 𝓝 u, ∑ i, a i (fderiv ℝ E₀ z (EuclideanSpace.single i 1)) = 0)
    (ha : ∀ i, a' i = (P u).comp (a i) - (a i).comp (P u) -
      ∑ m, Γ u (EuclideanSpace.single m 1) i • a m)
    (hb : b = -∑ i, (a i).comp (P (EuclideanSpace.single i 1)))
    (hΓ : ∀ v w, Γ v w = Γ w v) :
    (∑ i, a i (fderiv ℝ (fun z => P z (E₀ z) + (1 / 2 : ℝ) • fderiv ℝ E₀ z (Γ z z)) u
        (EuclideanSpace.single i 1))) +
      ((∑ i, a' i (fderiv ℝ E₀ u (EuclideanSpace.single i 1))) + b (E₀ u)) = 0 := by
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1 with he
  set H := fderiv ℝ (fderiv ℝ E₀) u with hH
  have h1 : HasFDerivAt E₀ (fderiv ℝ E₀ u) u := (hE.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ E₀) H u :=
    ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsym : ∀ v w, H v w = H w v := fun v w => hE.isSymmSndFDerivAt (by simp) v w
  have hH0 : ∀ w, ∑ i, a i (H w (e i)) = 0 := fun w => by
    have hd : HasFDerivAt (fun z => ∑ i, a i (fderiv ℝ E₀ z (e i))) _ u :=
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ =>
        (a i).hasFDerivAt.comp u (h2.clm_apply (hasFDerivAt_const (e i) u))
    have := congrArg (fun K => K w)
      (hd.unique ((hasFDerivAt_const (0 : F) u).congr_of_eventuallyEq hD))
    simpa using this
  have hQ : HasFDerivAt (fun z => Γ z z) (Γ u + Γ.flip u) u := by
    simpa using (Γ.hasFDerivAt (x := u)).clm_apply (hasFDerivAt_id u)
  have hcand : HasFDerivAt (fun z => P z (E₀ z) + (1 / 2 : ℝ) • fderiv ℝ E₀ z (Γ z z))
      ((P u).comp (fderiv ℝ E₀ u) + P.flip (E₀ u) +
        (1 / 2 : ℝ) • ((fderiv ℝ E₀ u).comp (Γ u + Γ.flip u) + H.flip (Γ u u))) u :=
    (P.hasFDerivAt.clm_apply h1).add ((h2.clm_apply hQ).const_smul _)
  have hΓe : ∀ i, fderiv ℝ E₀ u (Γ u (e i)) = ∑ m, Γ u (e i) m • fderiv ℝ E₀ u (e m) := fun i => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr (Γ u (e i))]
    simp [map_sum, e]
  have hval : ∀ i, a i (fderiv ℝ (fun z => P z (E₀ z) + (1 / 2 : ℝ) • fderiv ℝ E₀ z (Γ z z)) u
      (e i)) = a i (P u (fderiv ℝ E₀ u (e i))) + a i (P (e i) (E₀ u)) +
        a i (fderiv ℝ E₀ u (Γ u (e i))) + (1 / 2 : ℝ) • a i (H (Γ u u) (e i)) := fun i => by
    rw [hcand.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_add, map_smul, hΓ (e i) u, hsym (e i) (Γ u u)]
    module
  have hswap : ∑ i, ∑ m, Γ u (e m) i • a m (fderiv ℝ E₀ u (e i)) =
      ∑ i, a i (fderiv ℝ E₀ u (Γ u (e i))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp [hΓe, map_sum]
  have hP0 : ∑ i, P u (a i (fderiv ℝ E₀ u (e i))) = 0 := by
    rw [← map_sum, hD.self_of_nhds, map_zero]
  have ha' : ∑ i, a' i (fderiv ℝ E₀ u (e i)) = (∑ i, P u (a i (fderiv ℝ E₀ u (e i)))) -
      (∑ i, a i (P u (fderiv ℝ E₀ u (e i)))) -
        ∑ i, ∑ m, Γ u (e m) i • a m (fderiv ℝ E₀ u (e i)) := by
    simp only [ha, sub_apply, _root_.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Finset.sum_sub_distrib, e]
  have hb' : b (E₀ u) = -∑ i, a i (P (e i) (E₀ u)) := by
    simp only [hb, neg_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, e]
  show (∑ i, a i (fderiv ℝ _ u (e i))) + ((∑ i, a' i (fderiv ℝ E₀ u (e i))) + b (E₀ u)) = 0
  rw [Finset.sum_congr rfl fun i _ => hval i, ha', hb', hswap, hP0, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, hH0, smul_zero]
  abel

end Gauge.AxelrodSinger.Parametrix

end
