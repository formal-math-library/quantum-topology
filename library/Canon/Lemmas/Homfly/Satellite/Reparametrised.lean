/-
Satellites of reparametrised framed links.
-/
import Canon.Lemmas.Homfly.Satellite.TubeIsotopy
import Canon.Lemmas.Knot.Framed

/-!
# Satellites of reparametrised framed links

The parameter of a framed link can be moved to any other one that runs in the same direction, so
satellites do not depend on it.

## Main definitions

* `Knot.FramedLink.reparam`: a framed link with another parameter.

## Main results

* `Homfly.IsTubularFamily.mk_push_eq_of_reparam`: the class of a satellite does not depend on the
  parameter of the companion.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Knot.FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A framed link with another parameter. -/
def reparam (L : FramedLink F n) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hp : ∀ t, χ (t + 2 * Real.pi) = χ t + 2 * Real.pi) (hd : ∀ t, 0 < deriv χ t) :
    FramedLink F n :=
  have hdv : ∀ i t, deriv (fun t => L.toFun i (χ t)) t = deriv χ t • deriv (L.toFun i) (χ t) :=
    fun i t => deriv.scomp t
      (((contMDiff_iff_contDiff.1 (L.contMDiff' i)).differentiable (by simp)) _)
      (hχ.differentiable (by simp) t)
  ofContDiff (fun i t => L.toFun i (χ t)) (fun i t => L.framing i (χ t))
    (fun i => (contMDiff_iff_contDiff.1 (L.contMDiff' i)).comp hχ)
    (fun i t => by simp only [hp, L.periodic' i _])
    (fun i t h => by
      rw [hdv, smul_eq_zero_iff_right (hd t).ne'] at h
      exact L.mfderiv_ne_zero' i (χ t) (by
        rw [mfderiv_eq_fderiv]
        exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, h]; rfl)))
    (fun i j s t h => by
      obtain ⟨hij, m, hm⟩ := L.injective' i j _ _ h
      have hq : Periodic (fun t => χ t - t) (2 * Real.pi) := fun t => by simp only [hp]; ring
      refine ⟨hij, m, ?_⟩
      have := (strictMono_of_deriv_pos hd).injective
        (show χ s = χ (t + m * (2 * Real.pi)) by linarith [hq.int_mul m t])
      linarith)
    (fun i => (L.contDiff_framing' i).comp hχ)
    (fun i t => by simp only [hp, L.periodic_framing' i _])
    fun i t c h => L.not_tangent' i (χ t) (c * deriv χ t) (by rw [h, hdv, smul_smul])

end Knot.FramedLink

namespace Homfly.IsTubularFamily

open Annulus
open Braid.ClosedBraid (cyl)

variable {k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {F : Set ℂ}
  {E E' : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Satellites do not depend on the parameter of the companion.** -/
theorem mk_push_eq_of_reparam (hE : IsTubularFamily L E) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hp : ∀ t, χ (t + 2 * Real.pi) = χ t + 2 * Real.pi) (hd : ∀ t, 0 < deriv χ t)
    (hEF : IsEmbeddingFamily (fun _ => region) F E)
    (hEF' : IsEmbeddingFamily (fun _ => region) F E')
    (hE' : ∀ i t, E' i (cyl (3 / 2, 0) t) = L.toFun i (χ t) ∧ ∃ e b : ℝ, 0 < e ∧
      fderiv ℝ (E' i) (cyl (3 / 2, 0) t) vertical =
        e • L.framing i (χ t) + b • deriv (L.toFun i) (χ t)) (D : Fin k → ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) (hEF.push D) =
      Quot.mk _ (hEF'.push D) := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let X : ℝ → ℝ → ℝ := fun u t => t + Real.smoothTransition u * (χ t - t)
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ => X q.1 q.2 :=
    contDiff_snd.add ((hσ.comp contDiff_fst).mul ((hχ.comp contDiff_snd).sub contDiff_snd))
  have hXs : ∀ u, ContDiff ℝ ∞ (X u) := fun u => hX.comp (contDiff_const.prodMk contDiff_id)
  have hXp : ∀ u t, X u (t + 2 * Real.pi) = X u t + 2 * Real.pi := fun u t => by
    simp only [X, hp]; ring
  have hXd : ∀ u t, 0 < deriv (X u) t := fun u t => by
    have h : HasDerivAt (X u) (1 + Real.smoothTransition u * (deriv χ t - 1)) t :=
      (hasDerivAt_id' t).add ((((hχ.differentiable (by simp)) t).hasDerivAt.sub
        (hasDerivAt_id' t)).const_mul _)
    rw [h.deriv]
    rcases (Real.smoothTransition.le_one u).lt_or_eq with h1 | h1
    · nlinarith [mul_nonneg (Real.smoothTransition.nonneg u) (hd t).le]
    · rw [h1]; linarith [hd t]
  have hc : ∀ i, ContDiff ℝ ∞ (L.toFun i) := fun i => contMDiff_iff_contDiff.1 (L.contMDiff' i)
  have e1 : X 1 = χ := funext fun t => by simp [X]
  refine mk_push_eq_of_family (G := fun u => L.reparam (X u) (hXs u) (hXp u) (hXd u))
    (fun i => (hc i).comp hX) (fun i => (L.contDiff_framing' i).comp hX)
    (fun i u _ θ => ?_) ⟨hE.1, fun i θ => ?_⟩ ⟨⟨hEF'.contDiffOn, hEF'.preservesAt, hEF'.eq_imp,
      fun _ _ _ => by simp [thickening]⟩, fun i θ => ?_⟩ hEF hEF' D
  · exact (hE.2 i (X u θ)).1 ▸ hEF.mapsTo i (mem_thickening_core _)
  · simpa [Knot.FramedLink.reparam, X] using hE.2 i θ
  · obtain ⟨h1, e, b, he, h2⟩ := hE' i θ
    refine ⟨by simpa [Knot.FramedLink.reparam, e1] using h1, e, b / deriv χ θ, he, ?_⟩
    simp only [Knot.FramedLink.reparam, e1, Knot.FramedLink.ofContDiff_toFun,
      Knot.FramedLink.ofContDiff_framing]
    rw [show deriv (fun t => L.toFun i (χ t)) θ = deriv χ θ • deriv (L.toFun i) (χ θ) from
      deriv.scomp θ ((hc i).differentiable (by simp) _) (hχ.differentiable (by simp) θ), smul_smul,
      div_mul_cancel₀ _ (hd θ).ne', h2]

end Homfly.IsTubularFamily
