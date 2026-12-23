/-
The linearised equation of a disc in a frame that comes from a chart of the manifold.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The linearised equation in a chart of the manifold

A chart family `Φ` along a disc reads maps near it as sections, and a chart `θ` of the manifold
reads the part of the disc in its domain as a map `w` with `u = θ ∘ w`.  The two readings differ by
the derivative `F` in the fibre of `(q, e) ↦ Ψ (q, θ e)`, and the linearised equation of `Φ` at the
section `F η` is `F` of the linearised equation of the chart at `η`.

## Main definitions

* `FurtherProofs.FloerNaturality.frameExpr`: the equation in a chart family as a function of jets.

## Main results

* `FurtherProofs.FloerNaturality.frameExpr_comp`: the equation in a chart of the manifold.
* `FurtherProofs.FloerNaturality.fderiv_frameExpr`: the linearised equation there.
-/

open Set Filter Topology FloerAnalysis FloerAnalysis.GLUB ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E E' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace X] [ChartedSpace E X]
  {Φ : (ℝ × ℝ) × E → X}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {θ : E' → X}
  {g : (ℝ × ℝ) × E' → E} {q : ℝ × ℝ} {e : E'}

variable (Φ J q) in
/-- The equation in a chart family, as a function of the value and the two derivatives. -/
def frameExpr (j : E × E × E) : E :=
  j.2.1 + chartA Φ J (q, j.1) j.2.2 + chartB Φ J (q, j.1)

/-- The chain rule for a map of the base and the fibre. -/
theorem baseDeriv_add_fibreDeriv (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (q, g (q, e)))
    (hg : DifferentiableAt ℝ g (q, e)) (h : ∀ᶠ r in 𝓝 (q, e), Φ (r.1, g r) = θ r.2)
    (hθ : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) θ e) (v : ℝ × ℝ) (η : E') :
    baseDeriv Φ (q, g (q, e)) v + fibreDeriv Φ (q, g (q, e)) (fderiv ℝ g (q, e) (v, η)) =
      flatDeriv θ e η := by
  have hH : HasFDerivAt (fun r : (ℝ × ℝ) × E' => (r.1, g r))
      ((fst ℝ (ℝ × ℝ) E').prod (fderiv ℝ g (q, e))) (q, e) :=
    hasFDerivAt_fst.prodMk hg.hasFDerivAt
  have h1 := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × E')) (I' := 𝓘(ℝ, (ℝ × ℝ) × E)) (I'' := 𝓘(ℝ, E))
    (q, e) hΦ hH.differentiableAt.mdifferentiableAt
  have h2 := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × E')) (I' := 𝓘(ℝ, E')) (I'' := 𝓘(ℝ, E))
    (q, e) hθ (differentiableAt_snd (𝕜 := ℝ) (p := (q, e))).mdifferentiableAt
  rw [mfderiv_eq_fderiv, hH.fderiv] at h1
  rw [mfderiv_eq_fderiv, fderiv_snd] at h2
  have h3 := (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, (ℝ × ℝ) × E')) (I' := 𝓘(ℝ, E)) h)
  have h4 := ContinuousLinearMap.ext_iff.1 (h1.symm.trans (h3.trans h2)) (v, η)
  have hsplit : ∀ (L : (ℝ × ℝ) × E →L[ℝ] E) (x : E), L (v, x) = L (v, 0) + L (0, x) :=
    fun L x => by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact (hsplit (flatDeriv Φ (q, g (q, e))) _).symm.trans h4

/-- **The equation in a chart of the manifold**, in which the path is `K`. -/
theorem frameExpr_comp (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (q, g (q, e)))
    (hf : (fibreDeriv Φ (q, g (q, e))).IsInvertible) (hg : DifferentiableAt ℝ g (q, e))
    (h : ∀ᶠ r in 𝓝 (q, e), Φ (r.1, g r) = θ r.2) (hθ : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) θ e)
    {K : E' →L[ℝ] E'} (hK : ∀ η, flatPath J q.1 (θ e) (flatDeriv θ e η) = flatDeriv θ e (K η))
    (a b : E') :
    frameExpr Φ J q (g (q, e), fderiv ℝ g (q, e) ((1, 0), a), fderiv ℝ g (q, e) ((0, 1), b)) =
      fderiv ℝ g (q, e) (0, a + K b) := by
  have h0 := baseDeriv_add_fibreDeriv hΦ hg h hθ
  refine hf.bijective.1 ?_
  have hval : Φ (q, g (q, e)) = θ e := h.self_of_nhds
  have h1 : ∀ (v : ℝ × ℝ) (η : E'), fibreDeriv Φ (q, g (q, e)) (fderiv ℝ g (q, e) (v, η)) =
      flatDeriv θ e η - baseDeriv Φ (q, g (q, e)) v := fun v η => eq_sub_of_add_eq' (h0 v η)
  simp only [frameExpr, chartA, chartB, comp_apply, map_add, hf.self_apply_inverse, h1, map_sub,
    hval, hK, map_zero, sub_zero]
  abel

/-- **The linearised equation in a chart of the manifold.**  If the chart reads the disc as the
solution `w` of `∂w/∂s + K ∂w/∂t = 0`, then at the jet of the section of a variation `η` the
linearised equation is the image of `∂η/∂s + K ∂η/∂t + (dK η) ∂w/∂t`. -/
theorem fderiv_frameExpr {w : E'} {a b : E'} {K : E' → E' →L[ℝ] E'} (hg : ContDiffAt ℝ 2 g (q, w))
    (hK : DifferentiableAt ℝ K w) (h0 : a + K w b = 0)
    (hid : ∀ᶠ e in 𝓝 w, ∀ a b : E', frameExpr Φ J q (g (q, e), fderiv ℝ g (q, e) ((1, 0), a),
      fderiv ℝ g (q, e) ((0, 1), b)) = fderiv ℝ g (q, e) (0, a + K e b))
    (hG : DifferentiableAt ℝ (frameExpr Φ J q)
      (g (q, w), fderiv ℝ g (q, w) ((1, 0), a), fderiv ℝ g (q, w) ((0, 1), b))) (η a' b' : E') :
    fderiv ℝ (frameExpr Φ J q)
        (g (q, w), fderiv ℝ g (q, w) ((1, 0), a), fderiv ℝ g (q, w) ((0, 1), b))
        (fderiv ℝ g (q, w) (0, η),
          fderiv ℝ (fderiv ℝ g) (q, w) ((1, 0), a) (0, η) + fderiv ℝ g (q, w) (0, a'),
          fderiv ℝ (fderiv ℝ g) (q, w) ((0, 1), b) (0, η) + fderiv ℝ g (q, w) (0, b')) =
      fderiv ℝ g (q, w) (0, a' + K w b' + fderiv ℝ K w η b) := by
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) (q, w) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := hg.isSymmSndFDerivAt (by simp)
  -- the curve of jets
  have hl : HasDerivAt (fun r : ℝ => (q, w + r • η)) (0, η) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) q).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add w)
  have hv : HasDerivAt (fun r : ℝ => g (q, w + r • η)) (fderiv ℝ g (q, w) (0, η)) 0 :=
    (hg.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hd : HasDerivAt (fun r : ℝ => fderiv ℝ g (q, w + r • η))
      (fderiv ℝ (fderiv ℝ g) (q, w) (0, η)) 0 :=
    hg2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hp : ∀ (v : ℝ × ℝ) (x x' : E'), HasDerivAt
      (fun r : ℝ => fderiv ℝ g (q, w + r • η) (v, x + r • x'))
      (fderiv ℝ (fderiv ℝ g) (q, w) (v, x) (0, η) + fderiv ℝ g (q, w) (0, x')) 0 := by
    intro v x x'
    have hx : HasDerivAt (fun r : ℝ => (v, x + r • x')) (0, x') 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) v).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x)
    refine (hd.clm_apply hx).congr_deriv ?_
    simp only [zero_smul, add_zero]
    rw [hsymm.eq]
  have hj := hv.prodMk ((hp (1, 0) a a').prodMk (hp (0, 1) b b'))
  have h1 := hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hj (by simp)
  -- the same curve by the equation in the chart
  have hKr : HasDerivAt (fun r : ℝ => K (w + r • η)) (fderiv ℝ K w η) 0 :=
    hK.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add w) (by simp)
  have hb : HasDerivAt (fun r : ℝ => b + r • b') b' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b').const_add b
  have ha : HasDerivAt (fun r : ℝ => a + r • a') a' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a').const_add a
  have hsum : HasDerivAt (fun r : ℝ => ((0 : ℝ × ℝ), a + r • a' + K (w + r • η) (b + r • b')))
      (0, a' + K w b' + fderiv ℝ K w η b) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)).prodMk
      (ha.add (hKr.clm_apply hb))).congr_deriv ?_
    simp only [zero_smul, add_zero]
    exact congrArg (Prod.mk (0 : ℝ × ℝ)) (by abel)
  have h2 := hd.clm_apply hsum
  simp only [zero_smul, add_zero, h0, Prod.mk_zero_zero, map_zero, zero_add] at h2
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hw : Tendsto (fun r : ℝ => w + r • η) (𝓝 0) (𝓝 w) := by
    refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hw.eventually hid] with r hr using hr _ _

end FurtherProofs.FloerNaturality

end
