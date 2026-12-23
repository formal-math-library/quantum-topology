/-
The bundle of the solid torus along the odd neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Near
import Canon.Lemmas.FurtherProofs.SplitCircles.PoleMap

/-!
# The bundle along the neck near the solid torus

The odd neck is the product of the circle with a 2-sphere.  Near its poles, and in fact off a ball,
it runs along the solid torus, whose bundle is that of the two coordinates.  There this bundle
corresponds to that of the neck, which is also given by two functions.

## Main result

* `FurtherProofs.SingularCube.exists_isCoveredAt_torus`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter Metric

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace SplitCircles
open Manifold3 (realLine)

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The complex coordinate of the sphere that vanishes at the poles. -/
private def poleCoord (u : Circle × S2) : ℂ := ⟨u.2.1 1, u.2.1 2⟩

/-- Near a pole the coordinate takes all values of the form `r` and `r * I` with positive `r`. -/
private theorem frequently_poleCoord {u : Circle × S2} (hu : |u.2.1 0| = 1) {d : ℂ}
    (hd : d = 1 ∨ d = Complex.I) : ∃ᶠ v in 𝓝 u, ∃ r : ℝ, 0 < r ∧ poleCoord v = r * d := by
  have h0 := EuclideanSpace.real_norm_sq_eq u.2.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, ← sq_abs (u.2.1 0), hu] at h0
  have h1 : u.2.1 1 = 0 := by nlinarith [sq_nonneg (u.2.1 1), sq_nonneg (u.2.1 2)]
  have h2 : u.2.1 2 = 0 := by nlinarith [sq_nonneg (u.2.1 1), sq_nonneg (u.2.1 2)]
  let v (r : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[u.2.1 0, r * d.re, r * d.im]
  have hv (r) : v r ≠ 0 := fun h => by
    have h3 : u.2.1 0 = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    simp [h3] at hu
  have hv0 : v 0 = u.2.1 := by
    ext i
    fin_cases i <;> simp [v, h1, h2]
  let γ (r : ℝ) : Circle × S2 := (u.1, ⟨‖v r‖⁻¹ • v r, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv r))]⟩)
  have hvc : Continuous v := by fun_prop
  have hγ : Continuous γ := continuous_const.prodMk (.subtype_mk
    ((hvc.norm.inv₀ fun r => norm_ne_zero_iff.2 (hv r)).smul hvc) _)
  have hγ0 : γ 0 = u := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show ‖v 0‖⁻¹ • v 0 = _
    rw [hv0, norm_eq_of_mem_sphere, inv_one, one_smul]
  refine ((hγ0 ▸ hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).frequently
    (Eventually.frequently (eventually_mem_nhdsWithin.mono fun r hr => ?_))
  refine ⟨‖v r‖⁻¹ * r, mul_pos (inv_pos.2 (norm_pos_iff.2 (hv r))) hr, ?_⟩
  show (⟨‖v r‖⁻¹ * (r * d.re), ‖v r‖⁻¹ * (r * d.im)⟩ : ℂ) = _
  obtain rfl | rfl := hd <;> exact Complex.ext (by simp) (by simp)

/-- A function which near a pole is a negative multiple of the coordinate is not a multiple of its
conjugate. -/
private theorem re_neg_of_pole {u : Circle × S2} (hu : |u.2.1 0| = 1) {b : Circle × S2 → ℂ}
    (hb : ContinuousAt b u) (hb0 : b u ≠ 0) {f : Circle × S2 → ℂ}
    (hf : ∀ᶠ v in 𝓝 u, ∃ κ : ℝ, 0 < κ ∧ f v = -(κ * poleCoord v))
    (h : (∀ᶠ v in 𝓝 u, f v = b v * poleCoord v) ∨ ∀ᶠ v in 𝓝 u, f v = b v * conj (poleCoord v)) :
    (b u).re < 0 ∧ ¬∀ᶠ v in 𝓝 u, f v = b v * conj (poleCoord v) := by
  have h1 : ∃ᶠ v in 𝓝 u, ∃ κ : ℝ, 0 < κ ∧ b v = -κ := by
    refine ((frequently_poleCoord hu (.inl rfl)).and_eventually (hf.and (h.elim
      (·.mono fun v h => Or.inl h) (·.mono fun v h => Or.inr h)))).mono ?_
    rintro v ⟨⟨r, hr, hv⟩, ⟨κ, hκ, h1⟩, h2⟩
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    refine ⟨κ, hκ, mul_right_cancel₀ hr' ?_⟩
    obtain h2 | h2 := h2 <;> simpa [hv, h1, eq_comm] using h2
  have him : (b u).im = 0 := by
    by_contra h2
    obtain ⟨v, ⟨κ, -, h3⟩, h4⟩ := (h1.and_eventually
      ((Complex.continuous_im.continuousAt.comp hb).eventually_ne h2)).exists
    exact h4 (by simp [h3])
  have hre : (b u).re ≤ 0 := by
    by_contra! h2
    obtain ⟨v, ⟨κ, hκ, h3⟩, h4⟩ := (h1.and_eventually
      (continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hb) h2)).exists
    simp only [Function.comp_apply, h3] at h4
    simp at h4
    linarith
  have hre' : (b u).re < 0 := hre.lt_of_ne fun h2 => hb0 (Complex.ext h2 him)
  refine ⟨hre', fun h => ?_⟩
  obtain ⟨v, ⟨⟨⟨r, hr, hv⟩, κ, hκ, h1⟩, h2⟩, h3⟩ := (((frequently_poleCoord hu
    (.inr rfl)).and_eventually hf).and_eventually h |>.and_eventually
      ((Complex.continuous_re.continuousAt.comp hb).eventually_lt continuousAt_const hre')).exists
  have hr' : (r : ℂ) * Complex.I ≠ 0 := by simp [hr.ne']
  have h4 : b v = κ := mul_right_cancel₀ hr' (by
    rw [h1, hv] at h2
    simpa using h2.symm)
  simp only [Function.comp_apply, h4] at h3
  simp at h3
  linarith

/-- Off the poles the coordinate is not a negative multiple of the function that vanishes on the
circles, except inside of these circles. -/
private theorem mul_inv_mem_slitPlane {κ t : ℝ} {z : ℂ} (hκ : 0 < κ) (ht : 0 ≤ t)
    (h : z - ‖z‖ * t ≠ 0) (h1 : 0 < z.re → z.im = 0 → t < 1) :
    κ * z * (z - ‖z‖ * t)⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h2
  obtain ⟨w, hw⟩ : ∃ w, w = κ * z * (z - ‖z‖ * t)⁻¹ := ⟨_, rfl⟩
  rw [← hw] at h2
  have h3 : w * (z - ‖z‖ * t) = κ * z := by rw [hw, inv_mul_cancel_right₀ h]
  have h4 := congrArg Complex.re h3
  have h5 := congrArg Complex.im h3
  simp only [← Complex.ofReal_mul, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, h2.2] at h4 h5
  have h6 : z.im = 0 := by
    have h7 : (κ - w.re) * z.im = 0 := by linarith
    exact (mul_eq_zero.1 h7).resolve_left (by linarith)
  have h7 : 0 ≤ z.re := by
    have h8 : 0 ≤ -w.re * (‖z‖ * t) := mul_nonneg (by linarith) (by positivity)
    by_contra! h9
    nlinarith
  have h8 : 0 < z.re := h7.lt_of_ne fun h9 => h (by
    rw [show z = 0 from Complex.ext h9.symm h6]
    simp)
  have h9 : ‖z‖ = z.re := by
    rw [← abs_of_pos h8]
    exact (Complex.abs_re_eq_norm.2 h6).symm
  have h10 := h1 h8 h6
  rw [h9] at h4
  nlinarith [mul_pos hκ h8, mul_nonneg (mul_nonneg (neg_nonneg.2 h2.1) h8.le) (sub_pos.2 h10).le]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Z : Type*}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z] [T2Space Z] [CompactSpace Z]
  [OrbifoldSpace I Z] {T : MetricFrame I Z 3} {F : QuaternionBundle T} {K : Set ℝ} {r R : ℝ}
  {g : ℝ × ℝ → ℝ}
  {a : Z → Circle × S2} {U : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {o : Manifold.Orientation I Z}
  [OrbifoldSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)]
  {T' : MetricFrame ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) 3} {F' : QuaternionBundle T'}
  {U' : Circle × ℂ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {o' : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}

/-- **The bundle along the neck** near the solid torus. -/
theorem exists_isCoveredAt_torus (hg : IsRowBump K r R g) (hR : R < 1)
    (ha : ContMDiff I ((𝓡 1).prod (𝓡 2)) ∞ a)
    (hF : F.IsHopfOver o (fun z => poleMap g (a z)) U)
    (hF' : F'.IsHopfOver o' (fun x => (x.2, x.1)) U')
    {c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)} (hc : ∀ p : ℝ × Z, p.1 ∈ Ioo (-1 : ℝ) 1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
        (fun p => c (p.1, a p.2)) p ∧
      (realLine.prod o).PreservesAt (realLine.prod o') (fun p => c (p.1, a p.2)) p)
    {A : Set (Circle × S2)} (hA : IsClosed A)
    (h0 : ∀ᶠ u in 𝓝ˢ A, (c (0, u)).2.1 = u.1 ∧
      ∃ κ : ℝ, 0 < κ ∧ (c (0, u)).2.2 = -(κ * ⟨u.2.1 1, u.2.1 2⟩))
    (h1 : ∀ u ∈ A, 0 < u.2.1 1 → u.2.1 2 = 0 → g (Complex.arg u.1, u.2.1 0) < 1)
    (hconf : ∀ u ∈ A, |u.2.1 0| = 1 → IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)))
      (fun p => (c p).2.2) (fun p => (poleMap g p.2).1) (0, u)) :
    ∃ V : ℝ × Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      ∀ᶠ p in 𝓝ˢ ({0} ×ˢ (a ⁻¹' A)), F.cylinder.toMetricBundle.IsCoveredAt
        F'.cylinder.toMetricBundle (fun p => c (p.1, a p.2)) V p := by
  have hK : IsCompact ({(0 : ℝ)} ×ˢ (a ⁻¹' A)) :=
    isCompact_singleton.prod (hA.preimage ha.continuous).isCompact
  refine hF'.toIsHopfBy.cylinder.exists_isCoveredAt hF'.isHopfMap.cylinder hF'.isHopfSpace.cylinder
    hF'.isOver.cylinder hF.isHopfSpace.cylinder hF.isOver.cylinder hF.toIsHopfBy.cylinder hK ?_ ?_
  · filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ univ)).mem_nhdsSet.2
      (prod_mono (singleton_subset_iff.2 (by norm_num)) (subset_univ _))] with p hp using hc p hp.1
  rintro ⟨t, z⟩ ⟨ht, hz : a z ∈ A⟩
  obtain rfl : t = 0 := ht
  have hz0 : ∀ᶠ v in 𝓝 (a z), _ := h0.filter_mono (nhds_le_nhdsSet hz)
  have hC : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContMDiffAt (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ (fun p => c (p.1, a p.2)) p :=
    (eventually_mem_nhds_iff.2 (prod_mem_nhds (Ioo_mem_nhds (by norm_num) one_pos) univ_mem)).mono
      fun p hp => (hc p (mem_of_mem_nhds hp).1).1.contMDiffAt
  obtain ⟨b, hb, hb0, hbf⟩ : ∃ b : ℝ × Z → ℂ, (∀ᶠ p in 𝓝 ((0 : ℝ), z),
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ b p) ∧ -b (0, z) ∈ Complex.slitPlane ∧
        ∀ᶠ p in 𝓝 ((0 : ℝ), z), (c (p.1, a p.2)).2.2 = b p * (poleMap g (a p.2)).1 := by
    by_cases hu : |(a z).2.1 0| = 1
    · obtain ⟨b, hb, hb0, hbf⟩ := hconf _ hz hu
      have he (p : ℝ × Z) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2))) ∞
          (fun p : ℝ × Z => (p.1, a p.2)) p :=
        contMDiffAt_fst.prodMk ((ha _).comp p contMDiffAt_snd)
      have he' := (he (0, z)).continuousAt
      have h2 : Continuous fun v : Circle × S2 => ((0 : ℝ), v) := by fun_prop
      have h3 : ∀ᶠ v in 𝓝 (a z), (poleMap g v).1 = poleCoord v := by
        have h4 : Continuous fun u : Circle × S2 => |u.2.1 0| := by fun_prop
        filter_upwards [h4.continuousAt.eventually_const_lt (hR.trans_eq hu.symm)] with v hv
        refine sub_eq_self.2 ?_
        rw [hg.eq_zero _ fun c _ => .inr hv.le, Complex.ofReal_zero, mul_zero]
      have h4 := re_neg_of_pole hu (hb.self_of_nhds.continuousAt.comp h2.continuousAt) hb0
        (hz0.mono fun v hv => hv.2) (hbf.imp
          (fun h => ((h2.tendsto _).eventually h).mp (h3.mono fun v hv h4 =>
            h4.trans (congrArg (b (0, v) * ·) hv)))
          (fun h => ((h2.tendsto _).eventually h).mp (h3.mono fun v hv h4 =>
            h4.trans (congrArg (b (0, v) * conj ·) hv))))
      refine ⟨fun p => b (p.1, a p.2), ?_, .inl (by simpa using h4.1),
        he'.eventually (hbf.resolve_right fun h => h4.2 ?_)⟩
      · exact (he'.eventually hb).mono fun p hp => hp.comp p (he p)
      · exact ((h2.tendsto _).eventually h).mp (h3.mono fun v hv h4 =>
          h4.trans (congrArg (b (0, v) * conj ·) hv))
    · have h2 : (poleMap g (a z)).1 ≠ 0 := fun h2 =>
        ((poleMap_fst_eq_zero_iff hg).1 h2).elim hu fun h3 => (h1 _ hz h3.1 h3.2.1).ne h3.2.2
      have h3 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Z => (poleMap g (a p.2)).1 :=
        contDiff_fst.contMDiff.comp (hF.isHopfMap.contMDiff.comp contMDiff_snd)
      have h4 := h3.continuous.continuousAt.eventually_ne h2 (x := ((0 : ℝ), z))
      refine ⟨fun p => (c (p.1, a p.2)).2.2 * (poleMap g (a p.2)).1⁻¹, ?_, ?_, h4.mono fun p hp =>
        (inv_mul_cancel_right₀ hp _).symm⟩
      · filter_upwards [hC, h4] with p hp hp0
        exact (contDiffAt_fst.mul (contDiffAt_snd.inv hp0) : ContDiffAt ℝ ∞
          (fun q : ℂ × ℂ => q.1 * q.2⁻¹) (_, _)).contMDiffAt.comp p ((contMDiffAt_snd.comp p
            (contMDiffAt_snd.comp p hp)).prodMk_space (h3 p))
      · obtain ⟨-, κ, hκ, h5⟩ := hz0.self_of_nhds
        simp only [h5]
        rw [neg_mul, neg_neg]
        exact mul_inv_mem_slitPlane hκ (hg.nonneg _) h2 (h1 _ hz)
  have h1 (p : ℝ × Z) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (fun p => ((a p.2).1 : ℂ)) p :=
    Manifold.contMDiff_circle_coe.contMDiffAt.comp p
      (contMDiffAt_fst.comp p ((ha _).comp p contMDiffAt_snd))
  refine ⟨fun p => (b p, ((c (p.1, a p.2)).2.1 : ℂ) * ((a p.2).1 : ℂ)⁻¹), ?_, hb0, ?_, ?_⟩
  · filter_upwards [hb, hC] with p hp hp'
    refine hp.prodMk_space ?_
    exact (contDiffAt_fst.mul (contDiffAt_snd.inv (a p.2).1.coe_ne_zero) : ContDiffAt ℝ ∞
      (fun q : ℂ × ℂ => q.1 * q.2⁻¹) (_, _)).contMDiffAt.comp p
        ((Manifold.contMDiff_circle_coe.contMDiffAt.comp p (contMDiffAt_fst.comp p
          (contMDiffAt_snd.comp p hp'))).prodMk_space (h1 p))
  · simp only [hz0.self_of_nhds.1]
    rw [mul_inv_cancel₀ (a z).1.coe_ne_zero]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hbf] with p hp
    exact Prod.ext hp (inv_mul_cancel_right₀ (a p.2).1.coe_ne_zero _).symm

end FurtherProofs.SingularCube
