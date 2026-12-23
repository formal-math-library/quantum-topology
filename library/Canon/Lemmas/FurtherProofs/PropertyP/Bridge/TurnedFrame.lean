/-
Paths of matrices of maps which are changed by a map of a vector space.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# The frame of a changed map

Let `κ` be a local diffeomorphism from an open set of a vector space, and let the frame of the map
`κ ∘ j` be joined to that of its target.  If a map `X` of the vector space is joined to the
identity, and so is its differential, then the frame of `κ ∘ X ∘ j` can be joined to that of the
target, too.

## Main results

* `FurtherProofs.PropertyP.exists_turnedFramePath`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' H' W' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e' : Fin 4 → (y : W') → TangentSpace I' y}
  (he' : IsLocalFrameOn I' E' ∞ e' univ) {f : Fin 4 → V → V} {D : Set V} {κ : V → W'}

/-- The matrix of the differential of `κ`. -/
private def frameMatrix (f : Fin 4 → V → V) (κ : V → W') (p : V) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => he'.coeff k (κ p) (mfderiv 𝓘(ℝ, V) I' κ p (f i p))

variable {he'}

private theorem mfderiv_eq (p : V) (i : Fin 4) : mfderiv 𝓘(ℝ, V) I' κ p (f i p) =
    ∑ k, frameMatrix he' f κ p i k • e' k (κ p) :=
  eq_sum_coeff he' _

private theorem mfderiv_sum (p : V) (v : Fin 4 → ℝ) :
    mfderiv 𝓘(ℝ, V) I' κ p (∑ i, v i • f i p) =
      ∑ k, Matrix.vecMul v (frameMatrix he' f κ p) k • e' k (κ p) := by
  have h1 : mfderiv 𝓘(ℝ, V) I' κ p (∑ i, v i • f i p) =
      ∑ i, v i • mfderiv 𝓘(ℝ, V) I' κ p (f i p) :=
    (map_sum (mfderiv 𝓘(ℝ, V) I' κ p) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  rw [h1]
  simp only [mfderiv_eq (he' := he'), Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct,
    Finset.sum_smul]
  exact Finset.sum_comm

private theorem det_frameMatrix_ne_zero {p : V} (hf : LinearIndependent ℝ fun i => f i p)
    (hκ : Function.Injective (mfderiv 𝓘(ℝ, V) I' κ p)) : (frameMatrix he' f κ p).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hv0 (funext (Fintype.linearIndependent_iff.1 hf v (hκ ?_)))
  refine (mfderiv_sum (he' := he') p v).trans (Eq.trans ?_ (map_zero _).symm)
  rw [hv]
  exact Finset.sum_eq_zero fun k _ => zero_smul _ _

private theorem contMDiffAt_frameMatrix (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hD : IsOpen D)
    (hκ : ∀ p ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, V) I' ∞ κ p) {p : V} (hp : p ∈ D) (i k : Fin 4) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun p => frameMatrix he' f κ p i k) p := by
  have h1 : ContMDiffOn 𝓘(ℝ, V) I' ∞ κ D := fun p hp => (hκ p hp).contMDiffAt.contMDiffWithinAt
  have h2 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ fun p =>
      (⟨p, f i p⟩ : TangentBundle 𝓘(ℝ, V) V) := contMDiff_vectorSpace_iff_contDiff.2 (hf i)
  have h3 := (contMDiff_pi_space.1 (contMDiff_frame_coeff_totalSpace he') k).comp_contMDiffOn
    ((h1.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hD.uniqueMDiffOn).comp
      h2.contMDiffOn (s := D) fun p hp => hp)
  refine (h3.contMDiffAt (hD.mem_nhds hp)).congr_of_eventuallyEq ?_
  filter_upwards [hD.mem_nhds hp] with p hp
  exact congrArg (fun l : V →L[ℝ] E' => he'.coeff k (κ p) (l (f i p)))
    (mfderivWithin_of_isOpen hD hp).symm

/-- The frame of the changed map `κ ∘ X ∘ j` can be joined to the frame of the target. -/
theorem exists_turnedFramePath {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]
    {e : Fin 4 → (w : W) → TangentSpace I w} (he' : IsLocalFrameOn I' E' ∞ e' univ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {U : Set W} {T : Set V} (hU : IsOpen U)
    (hD : IsOpen D) (hT : IsOpen T) (hfl : ∀ p ∈ D, LinearIndependent ℝ fun i => f i p)
    (hκ : ∀ p ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, V) I' ∞ κ p) {j : W → V}
    (hj : ContMDiffOn I 𝓘(ℝ, V) ∞ j U) (hjT : MapsTo j U T) {X : V → V} (hX : ContDiffOn ℝ ∞ X T)
    {c : ℝ × V → V} (hc : ContDiffOn ℝ ∞ c (univ ×ˢ T)) (hcD : ∀ t, ∀ p ∈ T, c (t, p) ∈ D)
    (hc0 : ∀ p ∈ T, c (0, p) = p) (hc1 : ∀ p ∈ T, c (1, p) = X p)
    {M : ℝ × V → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i k, ContDiffOn ℝ ∞ (fun a => M a i k) (univ ×ˢ T))
    (hM0 : ∀ t, ∀ p ∈ T, (M (t, p)).det ≠ 0) (hM1 : ∀ p ∈ T, M (0, p) = 1)
    (hMX : ∀ p ∈ T, ∀ i, fderiv ℝ X p (f i p) = ∑ k, M (1, p) i k • f k (X p))
    {P : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ}
    (hP : ∀ i k, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a => P a i k) (univ ×ˢ U))
    (hP0 : ∀ t, ∀ w ∈ U, (P (t, w)).det ≠ 0) (hP1 : ∀ w ∈ U, P (0, w) = 1)
    (hPe : ∀ i, ∀ w ∈ U, mfderiv I I' (fun w => κ (j w)) w (e i w) =
      ∑ k, P (1, w) i k • e' k (κ (j w))) :
    ∃ Q : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i k, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a => Q a i k) (univ ×ˢ U)) ∧
      (∀ t, ∀ w ∈ U, (Q (t, w)).det ≠ 0) ∧ (∀ w ∈ U, Q (0, w) = 1) ∧
      ∀ i, ∀ w ∈ U, mfderiv I I' (fun w => κ (X (j w))) w (e i w) =
        ∑ k, Q (1, w) i k • e' k (κ (X (j w))) := by
  let A := frameMatrix he' f κ
  have hTD (p) (hp : p ∈ T) : p ∈ D := hc0 p hp ▸ hcD 0 p hp
  have hXD (p) (hp : p ∈ T) : X p ∈ D := hc1 p hp ▸ hcD 1 p hp
  have hκi (p) (hp : p ∈ D) : Function.Injective (mfderiv 𝓘(ℝ, V) I' κ p) :=
    ((hκ p hp).mfderivToContinuousLinearEquiv (by simp)).injective
  have hA0 (p) (hp : p ∈ D) : (A p).det ≠ 0 := det_frameMatrix_ne_zero (hfl p hp) (hκi p hp)
  refine ⟨fun a => P a * (A (j a.2))⁻¹ * M (a.1, j a.2) * A (c (a.1, j a.2)), fun i k => ?_,
    fun t w hw => ?_, fun w hw => ?_, fun i w hw => ?_⟩
  · rintro ⟨t, w⟩ ⟨-, hw⟩
    have h1 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ (fun a : ℝ × W => j a.2) (t, w) :=
      (hj.contMDiffAt (hU.mem_nhds hw)).comp (t, w) contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × V) ∞ (fun a : ℝ × W => (a.1, j a.2)) (t, w) :=
      contMDiffAt_fst.prodMk_space h1
    have h3 : univ ×ˢ T ∈ nhds (t, j w) := (isOpen_univ.prod hT).mem_nhds ⟨trivial, hjT hw⟩
    have h4 (i k) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a : ℝ × W => A (j a.2) i k) (t, w) :=
      (contMDiffAt_frameMatrix hf hD hκ (hTD _ (hjT hw)) i k).comp (t, w) h1
    have h5 (i k) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a : ℝ × W => M (a.1, j a.2) i k)
        (t, w) := ((hM i k).contDiffAt h3).contMDiffAt.comp (t, w) h2
    have h6 (i k) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun a : ℝ × W => A (c (a.1, j a.2)) i k)
        (t, w) := (contMDiffAt_frameMatrix hf hD hκ (hcD t _ (hjT hw)) i k).comp (t, w)
          ((hc.contDiffAt h3).contMDiffAt.comp (t, w) h2)
    have h7 (i k) := (hP i k).contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hw⟩)
    exact (contMDiffAt_mul_apply (contMDiffAt_mul_apply (contMDiffAt_mul_apply h7
      (contMDiffAt_inv_apply h4 (hA0 _ (hTD _ (hjT hw))))) h5) h6 i k).contMDiffWithinAt
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hP0 t w hw) ?_) (hM0 t _ (hjT hw)))
      (hA0 _ (hcD t _ (hjT hw)))
    rw [Matrix.det_nonsing_inv]
    simpa using hA0 _ (hTD _ (hjT hw))
  · show P (0, w) * (A (j w))⁻¹ * M (0, j w) * A (c (0, j w)) = 1
    rw [hP1 w hw, hM1 _ (hjT hw), hc0 _ (hjT hw), one_mul, mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hA0 _ (hTD _ (hjT hw))))]
  · have hp := hjT hw
    have h1 : MDifferentiableAt I 𝓘(ℝ, V) j w :=
      (hj.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
    have h2 (p) (hp : p ∈ D) : MDifferentiableAt 𝓘(ℝ, V) I' κ p :=
      (hκ p hp).contMDiffAt.mdifferentiableAt (by simp)
    have h3 : DifferentiableAt ℝ X (j w) :=
      (hX.contDiffAt (hT.mem_nhds hp)).differentiableAt (by simp)
    set B := P (1, w) * (A (j w))⁻¹ with hB
    have h4 : mfderiv I 𝓘(ℝ, V) j w (e i w) = ∑ k, B i k • f k (j w) := by
      refine hκi _ (hTD _ hp) (Eq.trans ?_ (mfderiv_sum (he' := he') (j w) (B i)).symm)
      have h5 : B * A (j w) = P (1, w) :=
        Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 (hA0 _ (hTD _ hp)))
      refine (mfderiv_comp_apply w (h2 _ (hTD _ hp)) h1 (e i w)).symm.trans ((hPe i w hw).trans ?_)
      rw [← h5]
      rfl
    have h5 : mfderiv I 𝓘(ℝ, V) (fun w => X (j w)) w (e i w) =
        ∑ l, (B * M (1, j w)) i l • f l (X (j w)) := by
      refine (mfderiv_comp_apply w h3.mdifferentiableAt h1 (e i w)).trans ?_
      rw [mfderiv_eq_fderiv, h4]
      refine (map_sum (fderiv ℝ X (j w)) _ _).trans ?_
      simp only [map_smul, hMX _ hp, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    refine (mfderiv_comp_apply w (h2 _ (hXD _ hp)) (h3.mdifferentiableAt.comp w h1)
      (e i w)).trans ((congrArg (mfderiv 𝓘(ℝ, V) I' κ (X (j w))) h5).trans
        ((mfderiv_sum (he' := he') (X (j w)) _).trans (Finset.sum_congr rfl fun k _ => ?_)))
    exact congrArg (fun q => (B * M (1, j w) * A q) i k • e' k (κ (X (j w)))) (hc1 _ hp).symm

end FurtherProofs.PropertyP
