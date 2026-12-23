/-
Bands on the surface of a tube frame given by angles of the boundary torus.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.FractionalLoop

/-!
# Bands of angles

A function of two variables that is strictly monotone in the second one gives coordinates of the
boundary torus, the first variable running `q` times along the longitude.  Where these points miss
the feet of the tunnels they lift to the surface, and they are a band there if the angles of two
heights differ by a period only over a whole period of the first variable.  The band is positive
if the angle increases with the height.

## Main results

* `KnotFloer.SurgeryFormula.exists_angleBand`: the band.
* `KnotFloer.SurgeryFormula.bandArea_pos_of_angle`: it is positive.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {q : ℕ} {N : ℤ} {A : ℝ × ℝ → ℝ}

section Existence

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

omit [T2Space X] in
/-- **The band of angles** `A` when its points miss the feet. -/
theorem exists_angleBand (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hA : ContDiff ℝ ∞ A) (hq : 0 < q) (hper : ∀ y u, A (y + 2 * π, u) = A (y, u) + N * (2 * π))
    (hoff : ∀ p : ℝ × ℝ, torusPoint T ((q : ℝ) * p.1) (A p) ∉ ⋃ i, φ i '' closedFeet)
    (hslope : ∀ p : ℝ × ℝ, |p.2| < 1 → ∃ a ≠ 0, HasDerivAt (fun u => A (p.1, u)) a p.2)
    (hsep : ∀ p p' : ℝ × ℝ, |p.2| < 1 → |p'.2| < 1 → ∀ k l : ℤ,
      (q : ℝ) * p'.1 = q * p.1 + k * (2 * π) → A p' = A p + l * (2 * π) →
      p.2 = p'.2 ∧ (q : ℤ) ∣ k) :
    ∃ G : ℝ × ℝ → S, IsBand G ∧
      ∀ p, level C (Φ (G p)) = torusPoint T ((q : ℝ) * p.1) (A p) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  set plane : ℝ × ℝ → Y := fun p => torusPoint T ((q : ℝ) * p.1) (A p) with hplane
  set z : ℝ × ℝ → ℂ := fun p => (Circle.exp (A p) : ℂ) with hz
  have hzs : ContDiff ℝ ∞ z := by
    simp only [hz, Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hA).mul contDiff_const)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ plane :=
    (T.contMDiff 0).comp (ContMDiff.prodMk (contDiff_const.mul contDiff_fst).contMDiff
      hzs.contMDiff)
  obtain ⟨γ, hγs, hγ⟩ := exists_contMDiff_lift (X := X) h.isLocalDiffeomorph h.injective hsm (by
    rw [h.range_level, frontier_tunnelBody hφ]
    rintro _ ⟨x, rfl⟩
    exact Or.inl ⟨torusPoint_mem_boundaryTorus _ _, fun hm => hoff x
      (iUnion_mono (fun i => image_mono fun y (hy : y ∈ tunnelFeet) =>
        (⟨hy.1, hy.2.le⟩ : y ∈ closedFeet)) hm)⟩)
  set G : ℝ × ℝ → S := Φ.symm ∘ γ with hGd
  have hGs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G := Φ.symm.contMDiff.comp hγs
  have hlev : ∀ x, level C (Φ (G x)) = plane x := fun x => by
    rw [hGd, comp_apply, Φ.apply_symm_apply, hγ]
  have hlevi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  refine ⟨G, ⟨hGs, fun s u => Φ.injective (hlevi ?_), fun x hx => ?_, fun x y hx hy e => ?_⟩,
    hlev⟩
  · refine (hlev _).trans (Eq.trans ?_ (hlev _).symm)
    refine torusPoint_eq_iff.2 ⟨⟨q, ?_⟩, N, hper s u⟩
    push_cast
    ring
  · obtain ⟨a, ha, hda⟩ := hslope x hx
    have hDA := (hA.differentiable (by simp) x).hasFDerivAt
    set L := fderiv ℝ A x
    have hL : L (0, 1) = a :=
      (hDA.comp_hasDerivAt_of_eq x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
        rfl).unique hda
    have hZ : HasFDerivAt z
        ((ContinuousLinearMap.toSpanSingleton ℝ (z x * Complex.I)).comp L) x := by
      have h1 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ))
          ((Circle.exp (A x) : ℂ) * Complex.I) (A x) := by
        simpa only [Circle.coe_exp, id_eq, Complex.ofReal_one, one_mul] using
          (((hasDerivAt_id (A x)).ofReal_comp).mul_const Complex.I).cexp
      exact h1.hasFDerivAt.comp x hDA
    have hcomp := ((T.contMDiff 0).mdifferentiable (by simp) ((q : ℝ) * x.1, z x)).hasMFDerivAt.comp
      x (((hasFDerivAt_fst (p := x)).const_mul (q : ℝ)).hasMFDerivAt.prodMk hZ.hasMFDerivAt)
    have hinjY : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) plane x) := by
      rw [show plane = T 0 ∘ fun p : ℝ × ℝ => ((q : ℝ) * p.1, z p) from rfl, hcomp.mfderiv]
      refine Injective.comp (g := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0)
        ((q : ℝ) * x.1, z x)) (T.mfderiv_injective 0 _) ?_
      intro v w hvw
      have hvw' : ((q : ℝ) * (v : ℝ × ℝ).1, L v • (z x * Complex.I)) =
          ((q : ℝ) * (w : ℝ × ℝ).1, L w • (z x * Complex.I)) := hvw
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw'
      have h3 := smul_left_injective ℝ
        (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero) h2
      have h4 : (v : ℝ × ℝ).1 = (w : ℝ × ℝ).1 := mul_left_cancel₀ hq' h1
      have hlin : ∀ p : ℝ × ℝ, L p = p.1 * L (1, 0) + p.2 * L (0, 1) := fun p => by
        conv_lhs => rw [show p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) by simp]
        simp only [map_add, map_smul, smul_eq_mul]
      have h5 := (hlin v).symm.trans (h3.trans (hlin w))
      rw [h4, hL] at h5
      exact Prod.ext h4 (mul_right_cancel₀ ha (by linarith))
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x) := by
      rw [hGd, mfderiv_comp x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (hγs.mdifferentiable (by simp) _)]
      refine Injective.comp (g := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) Φ.symm (γ x)) ?_
        (injective_mfderiv_of_level h.isLocalDiffeomorph hγ (hγs.mdifferentiable (by simp) _) hinjY)
      rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (γ x)).injective
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hGs y) ?_
    set D : (ℝ × ℝ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩
  · have e' := congrArg (fun p => level C (Φ p)) e
    simp only [hlev, hplane] at e'
    obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 e'
    obtain ⟨h0, c, rfl⟩ := hsep _ _ hy hx k l hk hl
    refine ⟨h0.symm, c, mul_left_cancel₀ hq' ?_⟩
    push_cast at hk
    linarith

end Existence

section Positive

variable [RiemannSurface S] {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {a : ℝ}
  {G : ℝ × ℝ → S}

/-- **The band of angles is positive** if the angle increases with the height somewhere on the
meridian. -/
theorem bandArea_pos_of_angle (hG : IsBand G)
    (hA : ∀ p : ℝ × ℝ, |p.2| < 1 → ι (G p) = torusPoint T ((q : ℝ) * p.1) (A p))
    (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Injective ι) (hq : (0 : ℝ) < q) (ha : 0 < a)
    (hd : HasDerivAt (fun u => A (a₀ / q, u)) a 0) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    0 < HS.bandArea G (G p) p := by
  have hδ := W.pos
  set y₀ := a₀ / q with hy₀
  set p₀ : ℝ × ℝ := (y₀, 0) with hp₀
  set B := F.band F.μ with hB
  obtain ⟨z, hz⟩ : ∃ z, G p₀ = B (z, 0) := ⟨A p₀, hι (by
    rw [hA p₀ (by simp [hp₀]), W.level_band _ (by simp), W.angle_zero, mul_zero, sub_zero,
      hp₀, hy₀, mul_div_cancel₀ _ hq.ne']
    rfl)⟩
  have hloc := (F.isBand F.μ).isLocalDiffeomorphAt (z, 0) (by simp)
  set R : ℝ × ℝ → ℝ × ℝ := fun r => hloc.localInverse (G r) with hRd
  have hsrc : G p₀ ∈ hloc.localInverse.source := hz ▸ hloc.localInverse_mem_source
  have hR0 : R p₀ = (z, 0) := by
    simp only [hRd, hz, hB]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hRs : ContDiffAt ℝ ∞ R p₀ := contMDiffAt_iff_contDiffAt.1
    ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp p₀ (hG.contMDiff p₀))
  have hRc := hRs.continuousAt
  have hnear : ∀ᶠ r in 𝓝 p₀, G r = B (R r) := by
    filter_upwards [hG.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with r hr
    exact (hloc.localInverse_right_inv hr).symm
  -- the two coordinates
  have hc1 : ∀ᶠ r in 𝓝 p₀, |(R r).2| < 1 / 2 ∧ |r.2| < 1 / 2 ∧
      |(q : ℝ) * r.1 - a₀| < 1 := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact (continuous_abs.comp continuous_snd).continuousAt.comp hRc
        |>.preimage_mem_nhds (Iio_mem_nhds (by simp [comp_apply, hR0]))
    · exact (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp [comp_apply, hp₀]))
    · exact (by fun_prop : Continuous fun r : ℝ × ℝ => |(q : ℝ) * r.1 - a₀|).continuousAt
        |>.preimage_mem_nhds (Iio_mem_nhds (by simp [hp₀, hy₀, mul_div_cancel₀ _ hq.ne']))
  have heq : ∀ᶠ r in 𝓝 p₀, (R r).2 = -((q : ℝ) * r.1 - a₀) / δ₀ ∧
      ∃ l : ℤ, σ (R r) = A r + l * (2 * π) := by
    filter_upwards [hnear, hc1] with r hr ⟨h1, h2, h3⟩
    have e := hA r (h2.trans (by norm_num))
    rw [hr, hB, W.level_band _ (h1.trans (by norm_num))] at e
    obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 e
    have hk0 : k = 0 := by
      have hb : |δ₀ * (R r).2| < 1 := by
        rw [abs_mul, abs_of_pos hδ]
        nlinarith [W.le_one, abs_nonneg (R r).2]
      obtain ⟨a1, a2⟩ := abs_lt.1 hb
      obtain ⟨b1, b2⟩ := abs_lt.1 h3
      have k1 : (k : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
      have k2 : (-1 : ℝ) < k := by nlinarith [Real.pi_gt_three]
      have k1' : k < 1 := by exact_mod_cast k1
      have k2' : -1 < k := by exact_mod_cast k2
      omega
    refine ⟨?_, l, hl⟩
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    rw [eq_div_iff hδ.ne']
    linarith
  set DR := fderiv ℝ R p₀
  have hDR : HasFDerivAt R DR p₀ := (hRs.differentiableAt (by simp)).hasFDerivAt
  have hd2 : (DR (1, 0)).2 = -(q : ℝ) / δ₀ ∧ (DR (0, 1)).2 = 0 := by
    have h1 : HasFDerivAt (fun r => (R r).2)
        ((-(q : ℝ) / δ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ := by
      have h2 : HasFDerivAt (fun r : ℝ × ℝ => -((q : ℝ) * r.1 - a₀) * (1 / δ₀))
          ((1 / δ₀) • -((q : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p₀ :=
        ((hasFDerivAt_fst.const_mul (q : ℝ)).sub_const a₀).neg.mul_const (1 / δ₀)
      refine (h2.congr_fderiv ?_).congr_of_eventuallyEq ?_
      · ext <;> simp; ring
      · filter_upwards [heq] with r hr
        rw [hr.1]
        ring
    have e := (hasFDerivAt_snd.comp p₀ hDR).unique h1
    have e1 := DFunLike.congr_fun e (1, 0)
    have e2 := DFunLike.congr_fun e (0, 1)
    exact ⟨by simpa using e1, by simpa using e2⟩
  have hd1 : (DR (0, 1)).1 = a := by
    have hline : HasDerivAt (fun u : ℝ => (R (y₀, u)).1) (DR (0, 1)).1 0 :=
      (hasFDerivAt_fst (p := R p₀)).comp_hasDerivAt (f := fun u : ℝ => R (y₀, u)) 0
        (hDR.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 y₀).prodMk (hasDerivAt_id 0)) rfl)
    set g : ℝ → ℝ := fun u => ((R (y₀, u)).1 - A (y₀, u)) / (2 * π) with hgd
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∃ l : ℤ, g u = l := by
      filter_upwards [((by fun_prop : Continuous fun u : ℝ => (y₀, u)).tendsto' 0 p₀ rfl).eventually
        heq] with u ⟨hu, l, hl⟩
      have hu0 : (R (y₀, u)).2 = 0 := by
        rw [hu]
        simp [hy₀, mul_div_cancel₀ _ hq.ne']
      refine ⟨l, ?_⟩
      rw [show R (y₀, u) = ((R (y₀, u)).1, 0) from Prod.ext rfl hu0, W.angle_zero] at hl
      rw [hgd, div_eq_iff Real.two_pi_pos.ne']
      linarith
    have hgc : ContinuousAt g 0 := (hline.continuousAt.sub hd.continuousAt).div_const _
    have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
      filter_upwards [hev, hgc.preimage_mem_nhds (Ioo_mem_nhds (by linarith : g 0 - 1 / 2 < g 0)
        (by linarith : g 0 < g 0 + 1 / 2))] with u ⟨l, hl⟩ hu
      obtain ⟨l₀, hl₀⟩ := hev.self_of_nhds
      simp only [mem_preimage, mem_Ioo, hl, hl₀] at hu ⊢
      have k1 : ((l - l₀ : ℤ) : ℝ) < 1 := by push_cast; linarith [hu.2]
      have k2 : (-1 : ℝ) < ((l - l₀ : ℤ) : ℝ) := by push_cast; linarith [hu.1]
      have k1' : l - l₀ < 1 := by exact_mod_cast k1
      have k2' : -1 < l - l₀ := by exact_mod_cast k2
      rw [show l = l₀ by omega]
    have h2 : HasDerivAt (fun u : ℝ => (R (y₀, u)).1) a 0 := by
      refine (hd.const_add (2 * π * g 0)).congr_of_eventuallyEq ?_
      filter_upwards [hconst] with u hu
      rw [← hu, hgd]
      field_simp
      ring
    exact hline.unique h2
  -- the area
  rw [hG.bandArea_pos_iff hp, ← hG.bandArea_pos_iff (p := p₀) (by simp [hp₀]),
    HS.bandArea]
  have hcomp : fderiv ℝ (fun r => chartAt ℂ (G p₀) (G r)) p₀ =
      (bandDeriv B (z, 0)).comp DR := by
    refine HasFDerivAt.fderiv ?_
    have hb := (F.isBand F.μ).hasFDerivAt_bandDeriv (z, 0)
    rw [← hB, ← hz] at hb
    refine (HasFDerivAt.comp (g := chartAt ℂ (G p₀) ∘ B) (g' := bandDeriv B (z, 0)) p₀
      (by rw [hR0]; exact hb) hDR).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with r hr
    rw [comp_apply, comp_apply, hr]
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    FloerAnalysis.Isotopy.signedArea_map, hd2.1, hd2.2, hd1]
  refine mul_pos ?_ (F.band_pos F.μ (z, 0) (by simp))
  have : 0 < (q : ℝ) / δ₀ * a := mul_pos (div_pos hq hδ) ha
  rw [neg_div]
  linarith

end Positive

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
