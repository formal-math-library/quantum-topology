/-
The Liouville form along curves that follow a moving exact subset.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.RegularFibre
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions

/-!
# The Liouville form along a moving subset

On a curve that follows an exact subset in motion the Liouville form is the differential of a
function, up to a multiple of the change of the time.

* `SeidelSmith.IsTwist ι F L k h`: `k` is this function and `h` the factor.
* `SeidelSmith.IsExactMotion.exists_isTwist`: there are such functions.
-/

open Set EmbeddedKahler Function HeegaardFloer
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

section Curves

variable {F X V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
  [ChartedSpace F X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function along a curve. -/
theorem hasDerivAt_along {f : X → V} {c : ℝ → X} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) f (c t)) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c t) :
    HasDerivAt (fun t => f (c t)) (derivAt f (c t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c t (1 : ℝ))) t := by
  have h : HasFDerivAt (fun t => f (c t))
      ((derivAt f (c t) : F →L[ℝ] V).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c t : ℝ →L[ℝ] F)) t :=
    (hf.hasMFDerivAt.comp t hc.hasMFDerivAt).hasFDerivAt
  exact h.hasDerivAt

/-- The derivative of a function of a time and a point along a curve. -/
theorem hasDerivAt_along_prod {f : ℝ × X → V} {r : ℝ → ℝ} {r' t : ℝ} {y : ℝ → X}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) f (r t, y t)) (hr : HasDerivAt r r' t)
    (hy : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) y t) :
    HasDerivAt (fun t => f (r t, y t)) (r' • fderiv ℝ (fun s => f (s, y t)) (r t) 1 +
      derivAt (fun m => f (r t, m)) (y t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) y t (1 : ℝ))) t := by
  let D : ℝ × F →L[ℝ] V := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) f (r t, y t)
  let Y : ℝ →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) y t
  have h : HasFDerivAt (fun t => f (r t, y t))
      (D.comp ((ContinuousLinearMap.toSpanSingleton ℝ r').prod Y)) t :=
    (hf.hasMFDerivAt.comp t (hr.hasFDerivAt.hasMFDerivAt.prodMk hy.hasMFDerivAt)).hasFDerivAt
  refine h.hasDerivAt.congr_deriv ((mfderiv_prod_eq_add_apply hf).trans (congrArg₂ (· + ·) ?_ rfl))
  rw [mfderiv_eq_fderiv]
  exact (map_smul (fderiv ℝ (fun s => f (s, y t)) (r t)) (1 : ℝ) r').trans (by simp)

/-- The derivative in the time of a function of a time and a point is smooth. -/
theorem contMDiff_fderiv_time [IsManifold 𝓘(ℝ, F) ∞ X] {f : ℝ × X → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
      fun q : ℝ × X => fderiv ℝ (fun s => f (s, q.2)) q.1 1 := by
  have h := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ hf.contMDiffOn
  rw [univ_prod_univ, contMDiffOn_univ] at h
  exact h.clm_apply contMDiff_const

end Curves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {F F' : ℝ → M → M}
  {L : Set M}

/-- On the curves that follow the moving subset `F r '' L` the Liouville form is the differential of
the function `k` of the time and the point of `L`, up to the function `h` times the change of the
time. -/
def IsTwist (ι : M → E) (F : ℝ → M → M) (L : Set M) (k h : ℝ × M → ℝ) : Prop :=
  ∀ ⦃r : ℝ → ℝ⦄ ⦃y : ℝ → M⦄ ⦃r' k' : ℝ⦄ ⦃w : E⦄, HasDerivAt r r' 0 →
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ y → range y ⊆ L → r 0 ∈ Icc (0 : ℝ) 1 →
    HasDerivAt (fun t => ι (F (r t) (y t))) w 0 → HasDerivAt (fun t => k (r t, y t)) k' 0 →
    liouvilleForm (ι (F (r 0) (y 0))) w = k' - h (r 0, y 0) * r'

/-- **The Liouville form along a moving exact subset** is a differential up to a twist. -/
theorem IsExactMotion.exists_isTwist [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) (hF : IsExactMotion (d := d) ι F F' L) :
    ∃ k h : ℝ × M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, ℝ) ∞ k ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, ℝ) ∞ h ∧ IsTwist (d := d) ι F L k h := by
  obtain ⟨k, hk, hkL⟩ := hF.exact
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, E) ∞ fun q : ℝ × M => ι (F q.1 q.2) :=
    hι.comp hF.contMDiff
  have hlin : ∀ y v : E, liouvilleForm y v = ((1 / 2 : ℝ) • imInner E) y v := fun y v => by
    rw [liouvilleForm, symplecticForm, smul_apply, smul_apply, imInner_apply, smul_eq_mul,
      one_div_mul_eq_div]
  refine ⟨uncurry k, fun q => fderiv ℝ (fun s => k s q.2) q.1 1 -
    ((1 / 2 : ℝ) • imInner E) (ι (F q.1 q.2)) (fderiv ℝ (fun s => ι (F s q.2)) q.1 1), hk,
    (contMDiff_fderiv_time hk).sub (((((1 / 2 : ℝ) • imInner E).contMDiff.comp hG)).clm_apply
      (contMDiff_fderiv_time hG)), fun r y r' k' w hr hy hL h0 hw hk' => ?_⟩
  have hyd := (hy 0).mdifferentiableAt (by simp)
  rw [hw.unique (hasDerivAt_along_prod ((hG _).mdifferentiableAt (by simp)) hr hyd),
    hk'.unique (hasDerivAt_along_prod ((hk _).mdifferentiableAt (by simp)) hr hyd), hlin, map_add,
    map_smul, ← hlin _ (derivAt _ _ _)]
  refine (congrArg (_ + ·) (hkL _ h0 (y 0) (hL ⟨0, rfl⟩) _ ⟨y, hy, hL, rfl, rfl⟩)).trans ?_
  simp only [smul_eq_mul, uncurry_apply_pair]
  ring

end SeidelSmith
