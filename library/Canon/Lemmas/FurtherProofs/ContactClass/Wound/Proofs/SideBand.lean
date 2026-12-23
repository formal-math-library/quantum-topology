/-
The band about the side of a tunnel.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurfaceBand
import Canon.Lemmas.FloerAnalysis.SURG.SideCircle

/-!
# The band about the side of a tunnel

The side of a tunnel is an annulus of the surface of a tube with tunnels.  The part at the heights
in an interval is a band of the surface with the angle about the axis of the tunnel as periodic
coordinate and the height as the other one.

## Main results

* `FurtherProofs.ContactClass.contDiffAt_sideSq`: the radius of the side is smooth.
* `FurtherProofs.ContactClass.exists_sideBand_about`: the band about any height.
* `FurtherProofs.ContactClass.exists_sideBand`: the band of the middle half.
-/

open scoped Manifold ContDiff Topology Real
open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.ContactClass

/-- The squared radius of the side of a tunnel depends smoothly on the height. -/
theorem contDiffAt_sideSq {z : ℝ} (hz : |z| < 1) : ContDiffAt ℝ ∞ sideSq z := by
  have h1 : sideSq z < 1 := by
    refine lt_of_le_of_ne (sideSq_mem z).2 fun h => ?_
    have := smoothTransition_sideSq hz.le
    rw [h, Real.smoothTransition.one_of_one_le le_rfl] at this
    nlinarith [(sq_lt_one_iff_abs_lt_one z).2 hz]
  have hd := FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos (sideSq_pos hz.le) h1
  have hs : ContDiffAt ℝ ∞ Real.smoothTransition (sideSq z) :=
    Real.smoothTransition.contDiff.contDiffAt
  have hf : HasFDerivAt Real.smoothTransition
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd.ne') : ℝ →L[ℝ] ℝ) (sideSq z) :=
    ((hs.differentiableAt (by simp)).hasDerivAt.hasFDerivAt).congr_fderiv (by ext; simp)
  set e := hs.toOpenPartialHomeomorph Real.smoothTransition hf (by simp)
  have hz2 : Real.smoothTransition (sideSq z) = (1 + z ^ 2) / 2 := smoothTransition_sideSq hz.le
  have hsym : ContDiffAt ℝ ∞ e.symm ((1 + z ^ 2) / 2) := hz2 ▸ hs.to_localInverse hf (by simp)
  have hq : ContDiffAt ℝ ∞ (fun y : ℝ => (1 + y ^ 2) / 2) z := by fun_prop
  refine (hsym.comp z hq).congr_of_eventuallyEq ?_
  filter_upwards [continuous_sideSq.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds
    (hs.mem_toOpenPartialHomeomorph_source hf (by simp))),
    continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hz)] with y hy hy1
  rw [comp_apply, ← smoothTransition_sideSq (le_of_lt hy1)]
  exact (e.left_inv hy).symm

/-- The height of the band stays strictly inside the tunnel. -/
theorem abs_clampParam_lt (t : ℝ) : |clampParam t| < 2 := by
  rcases lt_or_ge |t| 2 with h | h
  · have a0 := Real.smoothTransition.nonneg ((t - -2) / (-1 - -2))
    have a1 := Real.smoothTransition.le_one ((t - -2) / (-1 - -2))
    have b0 := Real.smoothTransition.nonneg ((t - 1) / (2 - 1))
    have b1 := Real.smoothTransition.le_one ((t - 1) / (2 - 1))
    have h1 : |Real.smoothStep (-2) (-1) t * (1 - Real.smoothStep 1 2 t)| ≤ 1 := by
      unfold Real.smoothStep
      exact abs_le.2 ⟨by nlinarith, (mul_le_of_le_one_right a0 (sub_le_self _ b0)).trans a1⟩
    rw [clampParam, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) h1).trans_lt h
  · rcases le_abs.1 h with h | h
    · simp [clampParam, Real.smoothStep_of_ge (by norm_num : (1 : ℝ) < 2) h]
    · simp [clampParam, Real.smoothStep_of_le (by norm_num : (-2 : ℝ) < -1) (le_neg_of_le_neg h)]

/-- The coordinates of the band about the height `c`, of half width `r`, in the model of a tunnel:
angle and height. -/
def bandSide (c r : ℝ) (x : ℝ × ℝ) : E3 :=
  sidePoint (c + r * clampParam x.2) (Circle.exp x.1)

variable {c r : ℝ}

/-- The height of the band is below that of the end of the tunnel. -/
theorem abs_bandHeight_lt (hr : 0 < r) (hc : |c| + 2 * r ≤ 1) (t : ℝ) :
    |c + r * clampParam t| < 1 := by
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos hr]
  linarith [mul_lt_mul_of_pos_left (abs_clampParam_lt t) hr]

/-- The coordinates of the band, written out. -/
theorem bandSide_eq (x : ℝ × ℝ) : bandSide c r x = WithLp.toLp 2
    ![√(sideSq (c + r * clampParam x.2)) * Real.cos x.1,
      √(sideSq (c + r * clampParam x.2)) * Real.sin x.1, c + r * clampParam x.2] := by
  rw [bandSide, sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The coordinates of the band are smooth. -/
theorem contDiff_bandSide (hr : 0 < r) (hc : |c| + 2 * r ≤ 1) : ContDiff ℝ ∞ (bandSide c r) := by
  have hz : ContDiff ℝ ∞ fun x : ℝ × ℝ => c + r * clampParam x.2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_clampParam.comp contDiff_snd))
  have hq : ContDiff ℝ ∞ fun x : ℝ × ℝ => √(sideSq (c + r * clampParam x.2)) :=
    contDiff_iff_contDiffAt.2 fun x => ContDiffAt.sqrt
      (ContDiffAt.comp (g := sideSq) (f := fun x : ℝ × ℝ => c + r * clampParam x.2) x
        (contDiffAt_sideSq (abs_bandHeight_lt hr hc x.2)) hz.contDiffAt)
      (sideSq_pos (abs_bandHeight_lt hr hc x.2).le).ne'
  rw [funext bandSide_eq, contDiff_piLp]
  intro k
  fin_cases k
  · exact hq.mul (Real.contDiff_cos.comp contDiff_fst)
  · exact hq.mul (Real.contDiff_sin.comp contDiff_fst)
  · exact hz

/-- On the strip the differential of the coordinates of the band is injective. -/
theorem injective_fderiv_bandSide (hr : 0 < r) (hc : |c| + 2 * r ≤ 1) {x : ℝ × ℝ}
    (hx : |x.2| < 1) : Injective (fderiv ℝ (bandSide c r) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : ∀ k, HasDerivAt (fun τ : ℝ => bandSide c r (x + τ • v) k) 0 0 := fun k => by
    have h1 : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasFDerivAt (bandSide c r) (fderiv ℝ (bandSide c r) x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_bandSide hr hc).differentiable (by simp) x).hasFDerivAt
    have h3 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h2.comp_hasDerivAt (0 : ℝ) h1)
    rwa [hv, map_zero] at h3
  have hsm : ∀ᶠ τ : ℝ in 𝓝 0, |(x + τ • v).2| ≤ 1 := by
    have : ContinuousAt (fun τ : ℝ => |(x + τ • v).2|) 0 := by fun_prop
    filter_upwards [this.preimage_mem_nhds (Iio_mem_nhds (by simpa using hx))] with τ hτ
    exact le_of_lt hτ
  have hv2 : v.2 = 0 := by
    have h := (hd 2).congr_of_eventuallyEq (f₁ := fun τ : ℝ => c + r * (x.2 + τ * v.2)) (by
      filter_upwards [hsm] with τ hτ
      have e : clampParam (x.2 + τ * v.2) = x.2 + τ * v.2 := clampParam_of_abs_le hτ
      simp [bandSide_eq, e])
    have h' : HasDerivAt (fun τ : ℝ => c + r * (x.2 + τ * v.2)) (r * v.2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add x.2).const_mul r).const_add c
    exact (mul_eq_zero.1 (h.unique h').symm).resolve_left hr.ne'
  have hq : √(sideSq (c + r * clampParam x.2)) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (sideSq_pos (abs_bandHeight_lt hr hc x.2).le)
  have h1 : HasDerivAt (fun τ : ℝ => x.1 + τ * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x.1
  have hcos := (h1.cos.const_mul √(sideSq (c + r * clampParam x.2))).unique
    ((hd 0).congr_of_eventuallyEq (.of_forall fun τ => by simp [bandSide_eq, hv2]))
  have hsin := (h1.sin.const_mul √(sideSq (c + r * clampParam x.2))).unique
    ((hd 1).congr_of_eventuallyEq (.of_forall fun τ => by simp [bandSide_eq, hv2]))
  refine Prod.ext ?_ hv2
  by_contra h0
  replace h0 : v.1 ≠ 0 := h0
  have e1 : Real.sin x.1 = 0 := by simpa [hq, h0] using hcos
  have e2 : Real.cos x.1 = 0 := by simpa [hq, h0] using hsin
  have := Real.sin_sq_add_cos_sq x.1
  rw [e1, e2] at this
  norm_num at this

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {t : ℕ} {φ : Fin t → E3 → Y}
  {T : Knot.Tube K} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **The band about the side of a tunnel**, about any height: the angle about the axis and the
height are coordinates of a band on the Riemann surface. -/
theorem exists_sideBand_about (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (i : Fin t) (hr : 0 < r) (hc : |c| + 2 * r ≤ 1) :
    ∃ G : ℝ × ℝ → S, IsBand G ∧ ∀ p : ℝ × ℝ, |p.2| < 1 →
      level C (Φ (G p)) = φ i (Surgery.sidePoint (c + r * p.2) (Circle.exp p.1)) := by
  have hb := contDiff_bandSide hr hc
  have hφs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (φ i ∘ bandSide c r) :=
    (hφ.1 i).1.contMDiff.comp hb.contMDiff
  obtain ⟨γ, hγs, hγ⟩ := exists_contMDiff_lift (X := X) h.isLocalDiffeomorph h.injective hφs (by
    rw [h.range_level]
    exact range_subset_iff.2 fun x => sideCircle_mem_frontier hφ i (abs_bandHeight_lt hr hc x.2) _)
  have hinj : ∀ x : ℝ × ℝ, |x.2| < 1 →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (φ i ∘ bandSide c r) x) := fun x hx => by
    rw [mfderiv_comp x ((hφ.1 i).1.mdifferentiable (by simp) _)
      (hb.contMDiff.mdifferentiable (by simp) _), mfderiv_eq_fderiv]
    refine Injective.comp (g := mfderiv (𝓡 3) (𝓡 3) (φ i) (bandSide c r x)) ?_
      (injective_fderiv_bandSide hr hc hx)
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe ((hφ.1 i).1 _) (by simp)]
    exact (((hφ.1 i).1 _).mfderivToContinuousLinearEquiv (by simp)).injective
  set G : ℝ × ℝ → S := Φ.symm ∘ γ with hG
  have hGs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G := Φ.symm.contMDiff.comp hγs
  have hlev : ∀ x, level C (Φ (G x)) = φ i (bandSide c r x) := fun x => by
    rw [hG, comp_apply, Φ.apply_symm_apply, hγ, comp_apply]
  have hlevi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  refine ⟨G, ⟨hGs, fun s u => ?_, fun x hx => ?_, fun x y hx hy e => ?_⟩, fun p hp => ?_⟩
  · refine Φ.injective (hlevi ?_)
    refine (hlev _).trans (Eq.trans ?_ (hlev _).symm)
    simp only [bandSide, Circle.periodic_exp s]
  · have hGi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x) := by
      rw [hG, mfderiv_comp x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (hγs.mdifferentiable (by simp) _)]
      refine Injective.comp (g := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) Φ.symm (γ x)) ?_
        (injective_mfderiv_of_level h.isLocalDiffeomorph hγ (hγs.mdifferentiable (by simp) _)
          (hinj x hx))
      rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (γ x)).injective
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hGs y) ?_
    set A : (ℝ × ℝ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x
    exact ⟨hGi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hGi⟩
  · have e' := congrArg (fun p => level C (Φ p)) e
    simp only [hlev, bandSide] at e'
    obtain ⟨h1, h2⟩ := sidePoint_injective (abs_bandHeight_lt hr hc x.2).le ((hφ.1 i).2 e')
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    rw [clampParam_of_abs_le hx.le, clampParam_of_abs_le hy.le] at h1
    exact ⟨mul_left_cancel₀ hr.ne' (add_left_cancel h1), m, sub_eq_iff_eq_add'.2 hm⟩
  · rw [hlev, bandSide, clampParam_of_abs_le hp.le]

/-- The middle half of the side of a tunnel is a band on the Riemann surface, with the angle about
the axis and the doubled height as coordinates. -/
theorem exists_sideBand (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (i : Fin t) :
    ∃ G : ℝ × ℝ → S, IsBand G ∧ ∀ p : ℝ × ℝ, |p.2| < 1 →
      level C (Φ (G p)) = φ i (Surgery.sidePoint (p.2 / 2) (Circle.exp p.1)) := by
  obtain ⟨G, hG, h⟩ := exists_sideBand_about h hφ Φ i (c := 0) (r := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨G, hG, fun p hp => ?_⟩
  rw [h p hp, zero_add, one_div_mul_eq_div]

end FurtherProofs.ContactClass
