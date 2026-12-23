/-
Coordinates about a level disc in which the zeros of the function form an upright cylinder.
-/
import Canon.Lemmas.Links2.Proofs.Manifold3.LevelDiscSmooth

/-!
# Cylinder coordinates about level discs

A level disc is a topologically embedded disc that a function `G` cuts out of the side `0 ≤ H`,
transversally to the zeros of `H`.  It has a neighbourhood with smooth coordinates in the plane
times the line in which `H` vanishes exactly on the cylinder over the unit circle.  The coordinates
can be chosen to run through a box of fixed size.

## Main results

* `Published2.Links.Manifold3.exists_boxCoordinates`: coordinates of a box of fixed size about the
  unit disc.
* `Published2.Links.Manifold3.exists_cylinderChart`: cylinder coordinates about a level disc.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

/-- About the unit disc at height zero there are smooth coordinates of a box of fixed size that keep
the cylinder over the unit circle and its points at height zero. -/
theorem exists_boxCoordinates {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hKU : closedBall 0 1 ×ˢ {0} ⊆ U) :
    ∃ Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) (ℂ × ℝ),
      Θ.source = ball 0 2 ×ˢ Ioo (-1) 1 ∧ Θ.target ⊆ U ∧ ContDiffOn ℝ ∞ Θ Θ.source ∧
      ContDiffOn ℝ ∞ Θ.symm Θ.target ∧ (∀ p, ‖(Θ p).1‖ = 1 ↔ ‖p.1‖ = 1) ∧
      ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Θ (v, 0) = (Complex.orthonormalBasisOneI.repr.symm v, 0) := by
  obtain ⟨a, ha, haU⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open hU hKU
  set L := Complex.orthonormalBasisOneI.repr.symm
  -- the plane onto the disc of radius `1 + a`, by a map that fixes the unit circle
  set b : ℝ := √((1 + a) ^ 2 - 1)
  have hb : 0 < b := Real.sqrt_pos.2 (by nlinarith)
  have hb2 : b ^ 2 = (1 + a) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have ha1 : (1 + a : ℝ) ≠ 0 := by positivity
  let Θ₀ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) (ℂ × ℝ) :=
    ((L.toHomeomorph.trans (Homeomorph.smulOfNeZero b⁻¹ (inv_ne_zero hb.ne'))).prodCongr
      (Homeomorph.smulOfNeZero a ha.ne')).toOpenPartialHomeomorph.trans
      ((OpenPartialHomeomorph.univUnitBall.trans
        (Homeomorph.smulOfNeZero (1 + a) ha1).toOpenPartialHomeomorph).prod
          (OpenPartialHomeomorph.refl ℝ))
  have hΘ₀ : ∀ p, Θ₀ p = ((1 + a) • (√(1 + ‖b⁻¹ • L p.1‖ ^ 2))⁻¹ • b⁻¹ • L p.1, a • p.2) :=
    fun p => rfl
  have hs : Θ₀.source = univ := by
    ext p
    simp [Θ₀, OpenPartialHomeomorph.univUnitBall]
  have hB : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ×ˢ Ioo (-1 : ℝ) 1) :=
    isOpen_ball.prod isOpen_Ioo
  have hnorm : ∀ p, ‖(Θ₀ p).1‖ ^ 2 * (b ^ 2 + ‖p.1‖ ^ 2) = (1 + a) ^ 2 * ‖p.1‖ ^ 2 := fun p => by
    have h1 : (0 : ℝ) < 1 + ‖b⁻¹ • L p.1‖ ^ 2 := by positivity
    rw [hΘ₀, norm_smul, norm_smul, mul_pow, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt h1.le, norm_smul, LinearIsometryEquiv.norm_map,
      norm_inv, Real.norm_eq_abs, abs_of_pos hb]
    field_simp
  refine ⟨Θ₀.restrOpen _ hB, by simp [hs], ?_, ?_, ?_, fun p => ?_, fun v hv => ?_⟩
  · rintro y hy
    set p := Θ₀.symm y
    have hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ×ˢ Ioo (-1 : ℝ) 1 := hy.2
    have hpy : Θ₀ p = y := Θ₀.right_inv hy.1
    have h1 : ‖y.1‖ < 1 + a := by
      have := hnorm p
      rw [hpy] at this
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      by_contra! hle
      nlinarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ b ^ 2 + ‖p.1‖ ^ 2),
        mul_pos (pow_pos (by positivity : 0 < 1 + a) 2) (pow_pos hb 2)]
    have h2 : |y.2| < a := by
      rw [← hpy, hΘ₀, smul_eq_mul, abs_mul, abs_of_pos ha]
      exact mul_lt_of_lt_one_right ha (abs_lt.2 hp.2)
    have h3 : y.1 ∈ thickening a (closedBall (0 : ℂ) 1) := by
      rw [thickening_closedBall ha zero_le_one, mem_ball_zero_iff, add_comm]
      exact h1
    obtain ⟨w, hw, hyw⟩ := mem_thickening_iff.1 h3
    exact haU (mem_thickening_iff.2 ⟨(w, 0), ⟨hw, rfl⟩, max_lt hyw (by
      rw [Real.dist_eq, sub_zero]; exact h2)⟩)
  · show ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ((1 + a) • OpenPartialHomeomorph.univUnitBall (b⁻¹ • L p.1), a • p.2)) _
    exact (((OpenPartialHomeomorph.contDiff_univUnitBall.comp
      ((L.contDiff.comp contDiff_fst).const_smul b⁻¹)).const_smul (1 + a)).prodMk
        (contDiff_snd.const_smul a)).contDiffOn
  · show ContDiffOn ℝ ∞ (fun y : ℂ × ℝ => (L.symm ((b⁻¹)⁻¹ •
      OpenPartialHomeomorph.univUnitBall.symm ((1 + a)⁻¹ • y.1)), a⁻¹ • y.2)) _
    refine ContDiffOn.prodMk (L.symm.contDiff.comp_contDiffOn (ContDiffOn.const_smul _
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
        (contDiff_fst.const_smul _).contDiffOn fun y hy => ?_)))
      (contDiff_snd.const_smul _).contDiffOn
    exact hy.1.1.1.2
  · have h1 : ‖(Θ₀ p).1‖ ^ 2 * (b ^ 2 + ‖p.1‖ ^ 2) = (b ^ 2 + 1) * ‖p.1‖ ^ 2 := by
      rw [hnorm, hb2]
      ring
    show ‖(Θ₀ p).1‖ = 1 ↔ _
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (Θ₀ p).1) two_ne_zero,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg p.1) two_ne_zero]
    have hb' := pow_pos hb 2
    constructor <;> intro h <;> rw [h] at h1
    · nlinarith
    · have h2 : (‖(Θ₀ p).1‖ ^ 2 - 1) * (b ^ 2 + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
  · have h1 : √(1 + ‖b⁻¹ • L v‖ ^ 2) = (1 + a) / b := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 hv, mul_one, norm_inv,
        Real.norm_eq_abs, abs_of_pos hb, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      field_simp
      linarith
    show Θ₀ (v, 0) = _
    rw [hΘ₀, h1, smul_smul, smul_smul, smul_zero]
    congr 1
    rw [show (1 + a) * ((1 + a) / b)⁻¹ * b⁻¹ = 1 by field_simp, one_smul]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]

/-- A smooth function on the domain of a chart agrees near a compact set with a smooth function on
the whole manifold. -/
theorem exists_contMDiff_eqOn_chart {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) {f : N → ℝ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f e.target) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hKe : K ⊆ e.source) :
    ∃ (h : N → ℝ) (U : Set N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ IsOpen U ∧ U ⊆ e.target ∧
      e '' K ⊆ U ∧ EqOn h f U := by
  classical
  obtain ⟨χ, hχ, hχ1, hχc, hχe⟩ := Canon.exists_contDiff_bump hK e.open_source hKe
  set V : Set (ℂ × ℝ) := interior {p | χ p = 1} ∩ e.source
  set h : N → ℝ := fun y => if y ∈ e.target then χ (e.symm y) * f y else 0
  refine ⟨h, e '' V, fun y => ?_, e.isOpen_image_of_subset_source
    (isOpen_interior.inter e.open_source) inter_subset_right, ?_, image_mono fun p hp =>
      ⟨mem_interior_iff_mem_nhds.2 (hχ1.filter_mono (nhds_le_nhdsSet hp)), hKe hp⟩, ?_⟩
  · by_cases hy : y ∈ e.target
    · refine ContMDiffAt.congr_of_eventuallyEq (f := fun z => χ (e.symm z) * f z) ?_ ?_
      · exact (hχ.contMDiff.contMDiffAt.comp y (he'.contMDiffAt (e.open_target.mem_nhds hy))).mul
          (hf.contMDiffAt (e.open_target.mem_nhds hy))
      · filter_upwards [e.open_target.mem_nhds hy] with z hz
        exact if_pos hz
    · have hc : IsClosed (e '' tsupport χ) :=
        (hχc.isCompact.image_of_continuousOn (e.continuousOn.mono hχe)).isClosed
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hc.isOpen_compl.mem_nhds fun ⟨p, hp, hpy⟩ =>
        hy (hpy ▸ e.map_source (hχe hp))] with z hz
      by_cases hzt : z ∈ e.target
      · have h0 : χ (e.symm z) = 0 := by
          by_contra hn
          exact hz ⟨e.symm z, subset_tsupport _ hn, e.right_inv hzt⟩
        simp [h, h0]
      · exact if_neg hzt
  · rintro _ ⟨p, hp, rfl⟩
    exact e.map_source hp.2
  · rintro _ ⟨p, hp, rfl⟩
    have h1 : χ p = 1 := (interior_subset hp.1 : p ∈ {q | χ q = 1}).out
    simp [h, e.map_source hp.2, e.left_inv hp.2, h1]

variable [IsManifold (𝓡 3) ∞ N]

/-- **Cylinder coordinates.**  About a disc that `G` cuts out of the side `0 ≤ H`, transversally to
the zeros of `H`, there are smooth coordinates in which `H` vanishes exactly on the cylinder over
the unit circle, and this circle at height zero is the boundary circle of the disc. -/
theorem exists_cylinderChart {O : Set N} (hO : IsOpen O) {G H : N → ℝ}
    (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N} (hφ : Continuous φ) (hinj : Injective φ)
    (hrange : range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y})
    (hrim : ∀ p, H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (hdG : ∀ y ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ))
    (hind : ∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ))
    (hdH : ∀ y ∈ range φ, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ closedBall 0 1 ×ˢ {0} ⊆ e.source ∧
      e.target ⊆ O ∧ (∀ p ∈ e.source, H (e p) = 0 ↔ ‖p.1‖ = 1) ∧
      (fun z => e (z, 0)) '' sphere 0 1 =
        φ '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  set R := range φ
  have hR : IsCompact R := isCompact_range hφ
  have hRmem : ∀ {y}, y ∈ R ↔ y ∈ O ∧ G y = 0 ∧ 0 ≤ H y := fun {y} => Set.ext_iff.1 hrange y
  have hRO : R ⊆ O := fun y hy => (hRmem.1 hy).1
  -- a flow along the disc that changes the heights near the boundary circle
  have hC : IsCompact (R ∩ {y | H y = 0}) := hR.of_isClosed_subset
    ((hH.continuousOn.mono hRO).preimage_isClosed_of_isClosed hR.isClosed isClosed_singleton)
    inter_subset_left
  obtain ⟨Φ, V, η, hη, hΦ, hΦ0, hadd, hV, hCV, hmove⟩ :=
    exists_slideFlow (G := fun y => (G y, H y)) hO (hG.prodMk_space hH) hC (fun y hy => hRO hy.1)
      (fun y hy => surjective_mfderiv_pair
        ((hG.contMDiffAt (hO.mem_nhds (hRO hy.1))).mdifferentiableAt (by simp))
        ((hH.contMDiffAt (hO.mem_nhds (hRO hy.1))).mdifferentiableAt (by simp))
        (hind y hy.1 hy.2) (hdH y hy.1 hy.2)) ((0 : ℝ), (1 : ℝ))
  have hVO : V ⊆ O := fun x hx => by
    simpa [hΦ0] using (hmove x hx 0 (by simpa using hη.le)).1
  obtain ⟨ε₁, hε₁, hlow⟩ : ∃ ε₁ > (0 : ℝ), ∀ y ∈ R, H y < ε₁ → y ∈ V := by
    obtain ⟨b, hb, hle⟩ := (hR.diff hV).exists_forall_le'
      (hH.continuousOn.mono (sdiff_subset.trans hRO)) (a := 0)
      fun y hy => (hRmem.1 hy.1).2.2.lt_of_ne fun h0 => hy.2 (hCV ⟨hy.1, h0.symm⟩)
    exact ⟨b, hb, fun y hy hlt => by_contra fun hn => (hle y ⟨hy, hn⟩).not_gt hlt⟩
  obtain ⟨ε₀, hε₀, hdisc⟩ := Canon.Chartwise.exists_discChart hO hG hH hφ hinj hrange hrim hdG hind
    (fun y hy h0 => by
      by_contra! hall
      exact hdH y hy h0 (ContinuousLinearMap.ext hall)) isOpen_univ fun _ _ _ => mem_univ _
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hε₀ (lt_min (half_pos hε₁) hη))
  obtain ⟨hεε₀, hεε₁, hεη⟩ : ε < ε₀ ∧ ε < ε₁ / 2 ∧ ε < η := by simpa using hεlt
  obtain ⟨j, e, hj, hjr, hjeq, hjlt, -, hjd, hej, heO, -, hes, hes'⟩ := hdisc ε hε hεε₀
  have hjmem : ∀ z, j z ∈ R := fun z => by
    have h1 := hjr.subset (mem_range_self z)
    exact hRmem.2 ⟨h1.1, h1.2.1, h1.2.2.le⟩
  -- coordinates for the part above the height `ε`
  set K : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ {0}
  have hKe : K ⊆ e.source := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    exact (hej z (mem_closedBall_zero_iff.1 hz)).1
  obtain ⟨h, U, hh, hU, hUe, hKU, hhU⟩ := exists_contMDiff_eqOn_chart hes'
    (f := fun y => H y - ε) ((hH.mono heO).sub contMDiffOn_const)
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_singleton) hKe
  have hjU : ∀ z, ‖z‖ ≤ 1 → j z ∈ U := fun z hz => (hej z hz).2 ▸
    hKU (mem_image_of_mem e ⟨mem_closedBall_zero_iff.2 hz, rfl⟩)
  have hval : ∀ z, ‖z‖ ≤ 1 → h (e (z, 0)) = H (j z) - ε := fun z hz => by
    rw [(hej z hz).2, hhU (hjU z hz)]
  obtain ⟨e₁, hes₁, hes₁', hK₁, hsign, -, hdisc₁, hrim₁⟩ :=
    Canon.Chartwise.exists_straightened_chart hh hes hes' hKe
      (fun z hz => by
        rw [hval z hz.le, sub_pos]
        exact (hjlt z).2 hz)
      (fun z hz => by rw [hval z hz.le, (hjeq z).2 hz, sub_self])
      fun z hz => by
        have hzc : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
        have hd : DifferentiableAt ℝ (fun w => h (e (w, 0))) z :=
          (hh.contMDiffAt.comp z ((hes.contMDiffAt (e.open_source.mem_nhds (hej z hz.le).1)).comp z
            (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)).contDiffAt.differentiableAt
            (by simp)
        have hjz : DifferentiableAt ℝ (H ∘ j) z :=
          by_contra fun hn => hjd z hz (fderiv_zero_of_not_differentiableAt hn)
        have huniq : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
          uniqueDiffOn_convex (convex_closedBall 0 1)
            (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) z hzc
        rw [huniq.eq hd.hasFDerivAt.hasFDerivWithinAt
          ((hjz.hasFDerivAt.sub_const ε).hasFDerivWithinAt.congr
            (fun w hw => hval w (mem_closedBall_zero_iff.1 hw)) (hval z hz.le))]
        exact hjd z hz
  -- the part above the height is moved onto the whole disc
  obtain ⟨k, hk, hk', hkm, hkε, hk2, hkle, -⟩ := exists_lowering hε
  have hk0 : k.symm 0 = ε := by rw [← hkε, k.symm_apply_apply]
  have hkle' : ∀ s, |k.symm s - s| ≤ ε := fun s => by
    have := hkle (k.symm s)
    rwa [k.apply_symm_apply, abs_sub_comm] at this
  have hk2' : ∀ s, 2 * ε ≤ s → k.symm s = s := fun s hs => by
    conv_lhs => rw [← hk2 s hs, k.symm_apply_apply]
  set Ψ : N → N := fun x => Φ (k (H x) - H x) x
  set Ψ' : N → N := fun x => Φ (k.symm (H x) - H x) x
  set W : Set N := V ∪ O ∩ H ⁻¹' Ioi (2 * ε)
  have hW : IsOpen W := hV.union (hH.continuousOn.isOpen_inter_preimage hO isOpen_Ioi)
  have hWO : W ⊆ O := union_subset hVO inter_subset_left
  have hRW : R ⊆ W := fun y hy => (lt_or_ge (H y) ε₁).imp (hlow y hy)
    fun h1 => ⟨hRO hy, (by linarith : 2 * ε < ε₁).trans_le h1⟩
  have hΨ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ W := hΦ.comp_contMDiffOn
    (((hk.contMDiff.comp_contMDiffOn (hH.mono hWO)).sub (hH.mono hWO)).prodMk contMDiffOn_id)
  have hΨ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ' W := hΦ.comp_contMDiffOn
    (((hk'.contMDiff.comp_contMDiffOn (hH.mono hWO)).sub (hH.mono hWO)).prodMk contMDiffOn_id)
  have hmoveΨ : ∀ x ∈ W, Ψ x ∈ O ∧ G (Ψ x) = G x ∧ H (Ψ x) = k (H x) := fun x hx => by
    rcases hx with hx | hx
    · obtain ⟨h1, h2⟩ := hmove x hx _ ((hkle (H x)).trans hεη.le)
      exact ⟨h1, by simpa using congrArg Prod.fst h2, by simpa using congrArg Prod.snd h2⟩
    · have h1 : Ψ x = x := by simp only [Ψ, hk2 _ (le_of_lt hx.2), sub_self, hΦ0]
      rw [h1, hk2 _ (le_of_lt hx.2)]
      exact ⟨hx.1, rfl, rfl⟩
  have hmoveΨ' : ∀ x ∈ W, Ψ' x ∈ O ∧ G (Ψ' x) = G x ∧ H (Ψ' x) = k.symm (H x) := fun x hx => by
    rcases hx with hx | hx
    · obtain ⟨h1, h2⟩ := hmove x hx _ ((hkle' (H x)).trans hεη.le)
      exact ⟨h1, by simpa using congrArg Prod.fst h2, by simpa using congrArg Prod.snd h2⟩
    · have h1 : Ψ' x = x := by simp only [Ψ', hk2' _ (le_of_lt hx.2), sub_self, hΦ0]
      rw [h1, hk2' _ (le_of_lt hx.2)]
      exact ⟨hx.1, rfl, rfl⟩
  have hleft : ∀ x ∈ W, Ψ' (Ψ x) = x := fun x hx => by
    show Φ (k.symm (H (Ψ x)) - H (Ψ x)) (Φ (k (H x) - H x) x) = x
    rw [← hadd, (hmoveΨ x hx).2.2, k.symm_apply_apply, sub_add_sub_cancel, sub_self, hΦ0]
  have hright : ∀ x ∈ W, Ψ (Ψ' x) = x := fun x hx => by
    show Φ (k (H (Ψ' x)) - H (Ψ' x)) (Φ (k.symm (H x) - H x) x) = x
    rw [← hadd, (hmoveΨ' x hx).2.2, k.apply_symm_apply, sub_add_sub_cancel, sub_self, hΦ0]
  let θ : OpenPartialHomeomorph N N :=
    { toFun := Ψ
      invFun := Ψ'
      source := W ∩ Ψ ⁻¹' W ∩ U
      target := W ∩ Ψ' ⁻¹' (W ∩ U)
      map_source' := fun x hx => ⟨hx.1.2, by
        rw [mem_preimage, hleft x hx.1.1]; exact ⟨hx.1.1, hx.2⟩⟩
      map_target' := fun x hx => ⟨⟨hx.2.1, by rw [mem_preimage, hright x hx.1]; exact hx.1⟩, hx.2.2⟩
      left_inv' := fun x hx => hleft x hx.1.1
      right_inv' := fun x hx => hright x hx.1
      open_source := (hΨ.continuousOn.isOpen_inter_preimage hW hW).inter hU
      open_target := hΨ'.continuousOn.isOpen_inter_preimage hW (hW.inter hU)
      continuousOn_toFun := hΨ.continuousOn.mono fun x hx => hx.1.1
      continuousOn_invFun := hΨ'.continuousOn.mono inter_subset_left }
  have hΨR : ∀ y ∈ R, ε ≤ H y → Ψ y ∈ R := fun y hy hεy => by
    obtain ⟨h1, h2, h3⟩ := hmoveΨ y (hRW hy)
    refine hRmem.2 ⟨h1, h2.trans (hRmem.1 hy).2.1, ?_⟩
    rw [h3, ← hkε]
    exact hkm.monotone hεy
  have hlevel : ∀ z, ‖z‖ ≤ 1 → ε ≤ H (j z) := fun z hz =>
    hz.lt_or_eq.elim (fun h1 => ((hjlt z).2 h1).le) fun h1 => ((hjeq z).2 h1).ge
  refine ⟨e₁.trans θ, ?_, ?_, ?_, fun y hy => hWO hy.1.1, fun p hp => ?_, ?_⟩
  · exact hΨ.comp (hes₁.mono inter_subset_left) fun p hp => hp.2.1.1
  · exact hes₁'.comp (hΨ'.mono fun y hy => hy.1.1) fun y hy => hy.2
  · rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    obtain ⟨w, hw, hwz⟩ := hdisc₁ z hz
    have hw1 := mem_closedBall_zero_iff.1 hw
    refine ⟨hK₁ ⟨hz, rfl⟩, ?_⟩
    show e₁ (z, 0) ∈ θ.source
    rw [hwz, (hej w hw1).2]
    exact ⟨⟨hRW (hjmem w), hRW (hΨR _ (hjmem w) (hlevel w hw1))⟩, hjU w hw1⟩
  · have h1 : H (Ψ (e₁ p)) = k (H (e₁ p)) := (hmoveΨ _ hp.2.1.1).2.2
    have h2 : h (e₁ p) = H (e₁ p) - ε := hhU hp.2.2
    rw [← (hsign p hp.1).2, h2, sub_eq_zero]
    show H (Ψ (e₁ p)) = 0 ↔ _
    rw [h1, ← hkε, k.injective.eq_iff]
  · have h1 : (fun z => (e₁.trans θ) (z, 0)) '' sphere 0 1 =
        Ψ '' ((fun z => e₁ (z, 0)) '' sphere 0 1) := by
      rw [image_image]
      rfl
    rw [h1, hrim₁, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      obtain ⟨p, hp⟩ := hΨR _ (hjmem z) (hlevel z hz1.le)
      refine ⟨p, (hrim p).1 ?_, hp.trans (congrArg Ψ (hej z hz1.le).2.symm)⟩
      rw [hp, (hmoveΨ _ (hRW (hjmem z))).2.2, (hjeq z).2 hz1, hkε]
    · rintro _ ⟨p, hp, rfl⟩
      have hpW := hRW (mem_range_self p)
      obtain ⟨h2, h3, h4⟩ := hmoveΨ' _ hpW
      rw [(hrim p).2 hp, hk0] at h4
      obtain ⟨z, hz⟩ := hjr.superset
        ⟨h2, h3.trans (hRmem.1 (mem_range_self p)).2.1, h4 ▸ hε⟩
      have hz1 : ‖z‖ = 1 := (hjeq z).1 (hz ▸ h4)
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz1,
        (congrArg Ψ ((hej z hz1.le).2.trans hz)).trans (hright _ hpW)⟩

end Published2.Links.Manifold3
