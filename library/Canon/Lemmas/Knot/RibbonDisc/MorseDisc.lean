/-
Ribbon discs are the embedded discs on which the radius is a Morse function without maxima.
-/
import Canon.Knot.RibbonKnot
import Canon.Lemmas.Knot.RibbonDisc
import Canon.Lemmas.Knot.SliceDiscOfSurface
import Canon.Lemmas.Knot.SliceDiscProper
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Ribbon discs and Morse functions

The radius `‖x‖` is smooth on a disc in the ball which misses the centre.  On a parametrisation `d`
of the disc by the closed unit disc of the plane it is the function `‖d z‖`.  The disc is a ribbon
disc when this is a Morse function, with no critical point on the boundary circle, and has no local
maximum inside.

## Main result

* `Knot.isRibbonDisc_iff_exists_morseDisc`: the ribbon discs of a knot are these discs.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))} {d : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}

/-- The derivative of the radius along a map which misses the centre. -/
private theorem norm_mul_fderiv_norm (hd : ContDiff ℝ ∞ d) (hz : d z ≠ 0) (v : ℂ) :
    ‖d z‖ * fderiv ℝ (fun w => ‖d w‖) z v = ⟪d z, fderiv ℝ d z v⟫_ℝ := by
  have h1 : HasFDerivAt (fun w => ‖d w‖) (fderiv ℝ (fun w => ‖d w‖) z) z :=
    ((hd.differentiable (by simp) z).norm ℝ hz).hasFDerivAt
  have h2 := DFunLike.congr_fun ((h1.pow 2).unique
    (hd.differentiable (by simp) z).hasFDerivAt.norm_sq) v
  simp only [smul_apply, ContinuousLinearMap.coe_comp, comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul] at h2
  norm_num at h2
  linarith

/-- A linear isomorphism keeps non-degenerate critical points. -/
private theorem isNondegenerateCriticalPointB_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E ≃L[ℝ] F) {f : F → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f (L x))
    (h : Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, F) f (L x)) :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, E) (f ∘ L) x := by
  obtain ⟨⟨-, h0⟩, hnd⟩ := Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 h
  refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp
    BoundarylessManifold.isInteriorPoint L.contDiff.contDiffAt.contMDiffAt ?_ hf h0 hnd .rfl
  rw [mfderiv_eq_fderiv, L.fderiv]
  exact L.bijective

/-- A form of the non-degeneracy on a vector space. -/
private theorem isNondegenerateCriticalPointB_iff_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, E) f x ↔
      fderiv ℝ f x = 0 ∧ Injective (fderiv ℝ (fderiv ℝ f) x) := by
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv, and_iff_right hf, injective_iff_map_eq_zero]
  refine and_congr Iff.rfl (forall_congr' fun u => ?_)
  rw [← not_imp_not, not_exists]
  simp only [not_not]
  exact imp_congr_left ⟨fun h => ContinuousLinearMap.ext h, fun h v => DFunLike.congr_fun h v⟩

/-- **Ribbon discs.**  The ribbon discs of a knot `K` are the images of the closed unit disc under
the smooth embeddings `d` into the ball without its centre which meet the sphere exactly in the
boundary circle, and this in `K`, such that the radius `‖d z‖` is a Morse function on the disc: its
critical points are non-degenerate, and none is on the boundary circle; and it has no local maximum
inside. -/
theorem isRibbonDisc_iff_exists_morseDisc :
    IsRibbonDisc K S ↔ ∃ d : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ d ∧
      InjOn d (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z)) ∧
      d '' closedBall 0 1 = S ∧ S ⊆ closedBall 0 1 \ {0} ∧ S ∩ sphere 0 1 = d '' sphere 0 1 ∧
      d '' sphere 0 1 = Subtype.val '' K.carrier ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Manifold.IsCriticalPoint 𝓘(ℝ, ℂ) (fun w => ‖d w‖) z →
        z ∈ ball 0 1 ∧ Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ) (fun w => ‖d w‖) z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ¬ IsLocalMax (fun w => ‖d w‖) z := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hsm : ∀ (d : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ), ContDiff ℝ ∞ d → d z ≠ 0 →
      ContDiffAt ℝ 2 (fun w => ‖d w‖) z := fun d z hd hz =>
    (hd.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).norm ℝ hz
  constructor
  · intro hS
    have hdisc := IsSlice.exists_disc_of_isSurface hS.1
    obtain ⟨d, hd, hdi, hdd, hdin, hdK, hdS, hout⟩ := hdisc
    obtain ⟨hdB, hdS', hdK'⟩ := SliceDisc.image_inter_sphere hdin hdK
    have hne : ∀ z ∈ closedBall (0 : ℂ) 1, d z ≠ 0 := fun z hz h => hS.2.1 (hdS ▸ ⟨z, hz, h⟩)
    refine ⟨d, hd, hdi, hdd, hdS, fun x hx => ⟨hdB (hdS.symm ▸ hx), fun h => hS.2.1 (h ▸ hx)⟩,
      hdS ▸ hdS', hdK', fun z hz hc => ?_, fun z hz hmax => ?_⟩
    · have h0 : fderiv ℝ (fun w => ‖d w‖) z = 0 := (Manifold.isCriticalPoint_iff_fderiv.1 hc).2
      have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => by
        have h1 := norm_mul_fderiv_norm hd (hne z hz) z
        rw [h0, zero_apply, mul_zero] at h1
        exact (hout z h).ne h1
      refine ⟨mem_ball_zero_iff.2 hz1, ?_⟩
      have hez : e (e.symm z) = z := e.apply_symm_apply z
      have hc' : fderiv ℝ (fun r => ‖(d ∘ e) r‖) (e.symm z) = 0 := by
        rw [show (fun r => ‖(d ∘ e) r‖) = (fun w => ‖d w‖) ∘ e from rfl, e.comp_right_fderiv, hez,
          h0, ContinuousLinearMap.zero_comp]
      have hinj := hS.2.2.1 (e ⁻¹' ball 0 1) (d ∘ e) (isOpen_ball.preimage e.continuous)
        (hd.comp e.contDiff).contDiffOn
        (fun r hr => hdS ▸ ⟨e r, ball_subset_closedBall hr, rfl⟩) (e.symm z)
        (by rw [mem_preimage, hez]; exact mem_ball_zero_iff.2 hz1)
        (by rw [e.comp_right_fderiv, hez]; exact (hdd z hz).comp e.injective) hc'
      have hsm' : ContDiffAt ℝ 2 (fun r => ‖(d ∘ e) r‖) (e.symm z) :=
        (hsm d _ hd (hez.symm ▸ hne z hz)).comp _ e.contDiff.contDiffAt
      have h := isNondegenerateCriticalPointB_comp e.symm hsm'
        ((isNondegenerateCriticalPointB_iff_injective
          (hsm'.differentiableAt (by norm_num))).2 ⟨hc', hinj⟩)
      rwa [show (fun r => ‖(d ∘ e) r‖) ∘ e.symm = fun w => ‖d w‖ from
        funext fun w => by simp] at h
    · have hzb := ball_subset_closedBall hz
      refine hS.2.2.2 (d z) (hdS ▸ ⟨z, hzb, rfl⟩) (hdin z (mem_ball_zero_iff.1 hz)) ?_
      obtain ⟨N, hN, hN'⟩ := SliceDisc.exists_nhds_param hd.continuous.continuousOn hdi hzb hmax
      rw [hdS] at hN'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with x hx hxN
      obtain ⟨w, hw, rfl⟩ := hN' x ⟨hx, hxN⟩
      exact hw.1
  · rintro ⟨d, hd, hdi, hdd, rfl, hsub, hsph, hK, hcrit, hmax⟩
    have hne : ∀ z ∈ closedBall (0 : ℂ) 1, d z ≠ 0 := fun z hz => (hsub ⟨z, hz, rfl⟩).2
    have hdB : d '' closedBall 0 1 ⊆ closedBall 0 1 := hsub.trans sdiff_subset
    have hin : ∀ z, ‖z‖ < 1 → ‖d z‖ < 1 := fun z => SliceDisc.norm_lt_one hdi hdB hsph
    have hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖d z‖ = 1 := fun z hz =>
      mem_sphere_zero_iff_norm.1 (hsph.superset
        (mem_image_of_mem d (mem_sphere_zero_iff_norm.2 hz))).2
    -- the radius grows along the radii at the boundary, where it is not critical
    have hout : ∀ z, ‖z‖ = 1 → 0 < ⟪d z, fderiv ℝ d z z⟫_ℝ := fun z hz => by
      have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      refine (SliceDisc.inner_fderiv_self_nonneg (hd.differentiable (by simp) z)
        (fun w hw => mem_closedBall_zero_iff.1 (hdB (mem_image_of_mem d hw))) hz
        (hbd z hz)).lt_of_ne fun h => ?_
      have hdiff := (hsm d z hd (hne z hzb)).differentiableAt (by norm_num)
      have h1 : fderiv ℝ (fun w => ‖d w‖) z z = 0 := by
        have h2 := norm_mul_fderiv_norm hd (hne z hzb) z
        rwa [hbd z hz, one_mul, ← h] at h2
      have h2 : fderiv ℝ (fun w => ‖d w‖) z (z * Complex.I) = 0 := by
        have hγ : HasDerivAt (fun θ : ℝ => z * Complex.exp (θ * Complex.I)) (z * Complex.I) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.const_mul z
        refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun w => ‖d w‖)
          (by simpa using hdiff.hasFDerivAt) hγ).unique
          ((hasDerivAt_const 0 1).congr_of_eventuallyEq (.of_eq (funext fun θ => hbd _ ?_)))
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz]
      refine (mem_ball_zero_iff.1 (hcrit z hzb (Manifold.isCriticalPoint_iff_fderiv.2
        ⟨hdiff, ContinuousLinearMap.ext fun v => ?_⟩)).1).ne hz
      have hv : v = (v / z).re • z + (v / z).im • (z * Complex.I) := by
        have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
        rw [Complex.real_smul, Complex.real_smul]
        linear_combination -z * Complex.re_add_im (v / z) - div_mul_cancel₀ v hz0
      rw [hv, map_add, map_smul, map_smul, h1, h2]
      simp
    have hS := isSurface_image_closedBall isOpen_univ (subset_univ _) hd.contDiffOn hdi hdd hin hK
      hout
    have hG : ContDiffOn ℝ ∞ (d ∘ e) (e ⁻¹' ball 0 1) := (hd.comp e.contDiff).contDiffOn
    have hU : IsOpen (e ⁻¹' ball (0 : ℂ) 1) := isOpen_ball.preimage e.continuous
    have hsurj : d '' closedBall 0 1 ∩ ball 0 1 ⊆ (d ∘ e) '' (e ⁻¹' ball 0 1) := by
      rintro _ ⟨⟨z, hz, rfl⟩, hx⟩
      refine ⟨e.symm z, ?_, congrArg d (e.apply_symm_apply z)⟩
      rw [mem_preimage, e.apply_symm_apply, mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.1 hz).lt_of_ne fun h =>
        (mem_ball_zero_iff.1 hx).ne (hbd z h)
    have hF : ∀ q ∈ e ⁻¹' ball (0 : ℂ) 1, ContDiffAt ℝ 2 (fun r => ‖d (e r)‖) q := fun q hq =>
      (hsm d (e q) hd (hne _ (ball_subset_closedBall hq))).comp q e.contDiff.contDiffAt
    refine ⟨hS, fun h => (hsub h).2 rfl, fun V φ => ?_, ?_⟩
    · refine radial_nondegenerate_of_param hS hU hG (fun q hq => ?_) hsurj (fun q hq N hN => ?_)
        (F := fun r => ‖d (e r)‖) (ψ := id) hF (fun q _ => contDiffAt_id) (fun q _ => by simp)
        (fun q _ => rfl) (fun q hq h0 => ?_) V φ
      · rw [e.comp_right_fderiv]
        exact (hdd _ (ball_subset_closedBall hq)).comp e.injective
      · obtain ⟨N', hN', h⟩ := SliceDisc.exists_nhds_param hd.continuous.continuousOn hdi
          (ball_subset_closedBall hq) (e.toHomeomorph.isOpenMap.image_mem_nhds hN)
        refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hN') fun x hx => ?_
        obtain ⟨_, ⟨⟨r, hr, rfl⟩, -⟩, rfl⟩ := h x hx
        exact ⟨r, hr, rfl⟩
      · have hb := ball_subset_closedBall hq
        have h1 : fderiv ℝ (fun w => ‖d w‖) (e q) = 0 := by
          rw [show (fun r => ‖d (e r)‖) = (fun w => ‖d w‖) ∘ e from rfl, e.comp_right_fderiv] at h0
          refine ContinuousLinearMap.ext fun v => ?_
          have := DFunLike.congr_fun h0 (e.symm v)
          simpa using this
        exact ((isNondegenerateCriticalPointB_iff_injective
          ((hF q hq).differentiableAt (by norm_num))).1 (isNondegenerateCriticalPointB_comp e
          (hsm d (e q) hd (hne _ hb)) (hcrit _ hb (Manifold.isCriticalPoint_iff_fderiv.2
            ⟨(hsm d (e q) hd (hne _ hb)).differentiableAt (by norm_num), h1⟩)).2)).2
    · refine not_isLocalMaxOn_of_param hU hG (fun q hq => ⟨e q, ball_subset_closedBall hq, rfl⟩)
        hsurj fun q hq hl => hmax (e q) hq ?_
      have h : IsLocalMax (fun r => ‖(d ∘ e) r‖) (e.symm (e q)) := by rwa [e.symm_apply_apply]
      exact (h.comp_continuous e.symm.continuous.continuousAt).congr (.of_eq (by ext; simp))

end Knot
