/-
The shift of the planes is an exact motion.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Injection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Shift

/-!
# The shift of the planes is an exact motion

The shift moves the points of a plane along the diagonal, by a multiple of a function of `x - y`.
So the Liouville form changes by the differential of another function of `x - y`.

## Main results

* `SymplecticKhovanov.isExactMotion_shiftPlanes`
-/

open Set Function HeegaardFloer EmbeddedKahler SeidelSmith
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- The Liouville form of a plane changes by a differential. -/
theorem exists_liouvilleForm_diagonalShift : ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ (r : ℝ) (ζ v : ℂ),
    liouvilleForm (diagonalShift r ζ) (fderiv ℝ (diagonalShift r) ζ v) =
      liouvilleForm ζ v + r * (deriv G (ζ.re - ζ.im) * (v.re - v.im)) := by
  let φ : ℝ → ℝ := fun t => Real.smoothTransition (9 - t ^ 2)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2))
  have hφ' : ContDiff ℝ ∞ fun t => (φ t - t * deriv φ t) / 2 :=
    (hφ.sub (contDiff_id.mul (contDiff_infty_iff_deriv.1 hφ).2)).div_const 2
  have hG : ∀ t, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, (φ u - u * deriv φ u) / 2)
      ((φ t - t * deriv φ t) / 2) t := fun t =>
    (hφ'.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun t => (hG t).differentiableAt, ?_⟩, fun r ζ v => ?_⟩
  · rwa [funext fun t => (hG t).deriv]
  have h1 : HasFDerivAt (fun ζ : ℂ => φ (ζ.re - ζ.im))
      (deriv φ (ζ.re - ζ.im) • (Complex.reCLM - Complex.imCLM)) ζ :=
    (hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt ζ
      (Complex.reCLM.hasFDerivAt.sub Complex.imCLM.hasFDerivAt)
  have h2 : HasFDerivAt (diagonalShift r) _ ζ := (hasFDerivAt_id ζ).sub
    ((Complex.ofRealCLM.hasFDerivAt.comp ζ (h1.const_mul r)).mul_const (1 + Complex.I))
  rw [h2.fderiv, (hG _).deriv]
  generalize deriv φ (ζ.re - ζ.im) = D
  simp [liouvilleForm, symplecticForm, re_diagonalShift, im_diagonalShift, φ]
  ring

variable {d N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E} {s : ℝ}

/-- The Liouville form of the product with scaled planes. -/
theorem liouvilleForm_planePoint (y a : E) (ζ v : Fin N → ℂ) :
    liouvilleForm (planePoint y (s • ζ)) (planePoint a (s • v)) =
      liouvilleForm y a + s ^ 2 * ∑ k, liouvilleForm (ζ k) (v k) := by
  have h (k : Fin N) : (inner ℂ ((s • ζ) k) ((s • v) k)).im = s ^ 2 * (inner ℂ (ζ k) (v k)).im := by
    simp
    ring
  simp only [liouvilleForm, symplecticForm, planePoint, WithLp.prod_inner_apply, Complex.add_im,
    PiLp.inner_apply, Complex.im_sum, ← Finset.sum_div, h, ← Finset.mul_sum]
  ring

attribute [local instance] instChartedSpaceJoined

/-- The derivative of the shift. -/
theorem mfderiv_shiftPlanes (r : ℝ) (p : M × (Fin N → ℂ)) (v : (Fin d → ℂ) × (Fin N → ℂ)) :
    mfderiv 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, Fin (d + N) → ℂ) (shiftPlanes r) p (joinEquiv d N v) =
      joinEquiv d N (v.1, fun k => fderiv ℝ (diagonalShift r) (p.2 k) (v.2 k)) := by
  have h1 : HasFDerivAt (fun (ζ : Fin N → ℂ) k => diagonalShift r (ζ k)) _ p.2 :=
    hasFDerivAt_pi.2 fun k => ((contDiff_diagonalShift.comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt.comp p.2
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k).hasFDerivAt
  have h2 := (hasMFDerivAt_toJoined (d := d) (n := N) (shiftPlanes r p)).comp p
    ((hasMFDerivAt_joinFst (n := N) p).prodMk (h1.hasMFDerivAt.comp p
      (hasMFDerivAt_joinSnd (d := d) p)))
  refine (DFunLike.congr_fun h2.mfderiv (joinEquiv d N v)).trans ?_
  exact congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) =>
    joinEquiv d N (w.1, fun k => fderiv ℝ (diagonalShift r) (p.2 k) (w.2 k)))
      ((joinEquiv d N).symm_apply_apply v)

/-- **The shift is an exact motion.** -/
theorem isExactMotion_shiftPlanes {V : Set (M × (Fin N → ℂ))} (hs : 0 < s)
    (hι : IsKahlerEmbedding (d := d) ι)
    (hV : IsExactSubset (d := d + N) (planesEmbedding s N ι) V) :
    IsExactMotion (d := d + N) (planesEmbedding s N ι) shiftPlanes (fun r => shiftPlanes (-r))
      V := by
  obtain ⟨k₀, hk₀, hk₀V⟩ := hV
  obtain ⟨G, hG, hGs⟩ := exists_liouvilleForm_diagonalShift
  have hF := contMDiff_shiftPlanes (d := d) (N := N) (M := M)
  let H : (Fin N → ℂ) → ℝ := fun ζ => s ^ 2 * ∑ k, G ((ζ k).re - (ζ k).im)
  have hH' : ∀ ζ v, fderiv ℝ H ζ v =
      s ^ 2 * ∑ k, deriv G ((ζ k).re - (ζ k).im) * ((v k).re - (v k).im) := fun ζ v => by
    have h (k : Fin N) := (hG.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt ζ
      ((Complex.reCLM - Complex.imCLM).comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N => ℂ) k)).hasFDerivAt
    have h' : HasFDerivAt H _ ζ := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      h k).const_mul (s ^ 2)
    rw [h'.fderiv]
    simp
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul (ContDiff.sum fun k _ =>
    hG.comp ((Complex.reCLM - Complex.imCLM).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k)).contDiff)
  refine ⟨hF, hF.comp (contMDiff_fst.neg.prodMk contMDiff_snd), shiftPlanes_neg_shiftPlanes,
    fun r p => ?_, fun r p => k₀ p + r * H p.2, ?_, fun r _ p hp v hv => ?_⟩
  · simpa using shiftPlanes_neg_shiftPlanes (-r) p
  · exact (hk₀.comp contMDiff_snd).add (contMDiff_fst.mul
      (hH.contMDiff.comp ((contMDiff_snd.comp contMDiff_ofJoined).comp contMDiff_snd)))
  · obtain ⟨w, rfl⟩ := (joinEquiv d N).surjective v
    have hι' := contMDiff_planesEmbedding (N := N) hs.ne' hι.1.contMDiff
    have h1 : differentialAt (d := d + N) (fun q => planesEmbedding s N ι (shiftPlanes r q)) p
        (joinEquiv d N w) = planePoint (differentialAt (d := d) ι p.1 w.1)
          (s • fun k => fderiv ℝ (diagonalShift r) (p.2 k) (w.2 k)) :=
      (mfderiv_comp_apply (g := shiftPlanes r) hι'
        (hF.comp (contMDiff_const.prodMk contMDiff_id)) p (joinEquiv d N w)).trans
      ((congrArg _ (mfderiv_shiftPlanes r p w)).trans
        (differentialAt_planesEmbedding hs.ne' hι.1.contMDiff _ _))
    have h4 : derivAt (fun p => k₀ p + r * H p.2) p (joinEquiv d N w) =
        derivAt k₀ p (joinEquiv d N w) + r * fderiv ℝ H p.2 w.2 :=
      (DFunLike.congr_fun (((hk₀ p).mdifferentiableAt (by simp)).hasMFDerivAt.add
        (((hH.differentiable (by simp) p.2).hasFDerivAt.const_mul r).hasMFDerivAt.comp p
          (hasMFDerivAt_joinSnd (d := d) p))).mfderiv _).trans
      (congrArg (fun u : (Fin d → ℂ) × (Fin N → ℂ) =>
        derivAt k₀ p (joinEquiv d N w) + r * fderiv ℝ H p.2 u.2)
          ((joinEquiv d N).symm_apply_apply w))
    rw [h4, ← hk₀V p hp _ hv, h1, differentialAt_planesEmbedding hs.ne' hι.1.contMDiff]
    refine (liouvilleForm_planePoint _ _ _ _).trans (((congrArg _ (congrArg _ (Finset.sum_congr rfl
      fun k _ => hGs r (p.2 k) (w.2 k)))).trans ?_).trans (congrArg (· + _)
        (liouvilleForm_planePoint _ _ _ _).symm))
    rw [hH', Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← add_assoc, mul_left_comm]
    rfl

end SymplecticKhovanov
