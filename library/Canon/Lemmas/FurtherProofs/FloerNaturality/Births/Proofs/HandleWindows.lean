/-
A band through a foot of a handle that meets the arc of a dual circle on one side.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Parameter
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ArcTube
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedHandles

/-!
# A window below a foot of a handle

The second foot of a handle is pushed round a circle. A band about the circle is turned near the
foot until the arc of a given dual circle leaves it upwards. Then the parameters of the band are
changed so that a large part of its lower half is near the foot, off the arc.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.IsStraight.eventually_mem_arc`: the arc near the foot;
* `FurtherProofs.FloerNaturality.Cut.Dual.IsStraight.exists_hasWindow`: the band.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F : BasedSurface} {L : Cut F} {d : L.Dual}

/-- **Near the second new point** the arc of a straight dual circle is a ray in the cap. -/
theorem Dual.IsStraight.eventually_mem_arc (hd : d.IsStraight) {N : Set ℝ} (hN : N ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (L.cap.disc₂ 0 : L.base), y ∈ d.arc →
      ∃ r ∈ N, 0 ≤ r ∧ y = L.cap.disc₂ !₂[r, 0] := by
  obtain ⟨T, hT, hinj, -, harc, -, hT2⟩ := Dual.exists_tube hd isOpen_univ (subset_univ _)
  set κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => !₂[1 - v 0, v 1] with hκ
  have hκκ : ∀ v, κ (κ v) = v := fun v => by
    ext i
    fin_cases i <;> simp [hκ]
  have hκc : Continuous κ := by
    rw [hκ]
    fun_prop
  have hfst : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (𝓝 0) (𝓝 0) :=
    (show Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 by fun_prop).tendsto' _ _ rfl
  have h1 : ∀ᶠ u in 𝓝 (κ 0), T (κ (κ u)) = L.cap.disc₂ (κ u) ∧ (κ u) 0 ∈ N :=
    (hκc.tendsto' _ _ (hκκ 0)).eventually (hT2.and (hfst.eventually hN))
  have h2 : T (κ 0) = L.cap.disc₂ 0 := hT2.self_of_nhds
  rw [← h2, ← hT.isLocalHomeomorph.map_nhds_eq (κ 0), eventually_map]
  filter_upwards [h1] with u hu huarc
  rw [← harc] at huarc
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := huarc
  obtain rfl := hinj hv
  rw [hκκ] at hu
  refine ⟨_, hu.2, by simpa [hκ] using hv0.2, hu.1.trans (congrArg L.cap.disc₂ ?_)⟩
  ext i
  fin_cases i <;> simp [hκ, hv1]

/-- A linear map of the plane that is injective raises some direction. -/
theorem exists_angle {M : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hM : ∀ v, M v = 0 → v = 0) :
    ∃ θ : ℝ, 0 < (M (Real.cos θ, Real.sin θ)).2 := by
  have hv : ∀ x y : ℝ, M (x, y) = x • M (1, 0) + y • M (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  set z : ℂ := ⟨(M (1, 0)).2, (M (0, 1)).2⟩ with hz
  have hz0 : z ≠ 0 := fun h => by
    have h1 : (M (1, 0)).2 = 0 := congrArg Complex.re h
    have h2 : (M (0, 1)).2 = 0 := congrArg Complex.im h
    have h3 := hM ((M (0, 1)).1, -(M (1, 0)).1) (by
      rw [hv]
      ext
      · simp
        ring
      · simp [h1, h2])
    have h4 := hM (1, 0) (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h3)) h1)
    simp at h4
  refine ⟨z.arg, ?_⟩
  have h5 : (M (Real.cos z.arg, Real.sin z.arg)).2 = ‖z‖ := by
    rw [hv, Complex.cos_arg hz0, Complex.sin_arg]
    have h6 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := (Complex.sq_norm z).trans z.normSq_apply
    show z.re / ‖z‖ * z.re + z.im / ‖z‖ * z.im = ‖z‖
    field_simp
    linarith
  exact h5 ▸ norm_pos_iff.2 hz0

/-- A map of the plane whose differential raises a direction raises the points there. -/
theorem eventually_snd_pos {φ : ℝ × ℝ → ℝ × ℝ} (hφ : DifferentiableAt ℝ φ 0) (h0 : φ 0 = 0)
    {v : ℝ × ℝ} (hv : 0 < (fderiv ℝ φ 0 v).2) : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → 0 < (φ (r • v)).2 := by
  have h1 : HasDerivAt (fun r : ℝ => r • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h3 : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v) := (zero_smul ℝ v).symm ▸ hφ.hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => (φ (r • v)).2) (fderiv ℝ φ 0 v).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h3.comp_hasDerivAt (0 : ℝ) h1)
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (h2.deriv.symm ▸ hv)
    (by simp [h0])] with r hr hr0
  rw [sub_zero, sign_pos hr0] at hr
  exact sign_eq_one_iff.1 hr

/-- **The window below a foot.** A circle through the second foot of a handle has a band, about a
homotopic circle, that meets the arc of a straight dual circle on its upper side near the foot. -/
theorem Dual.IsStraight.exists_hasWindow (hd : d.IsStraight) {δ : SimpleClosedCurve (𝓡 2) L.base}
    {γ : Path (L.cap.disc₂ 0 : L.base) (L.cap.disc₂ 0)} (hγ : ∀ t, γ t = δ t)
    (hδ : δ.range ⊆ L.offFoot) :
    ∃ (B : ℝ × ℝ → L.base) (β : Path (L.cap.disc₂ 0 : L.base) (L.cap.disc₂ 0)) (H : β.Homotopy γ),
      d.HasWindow B ∧ (∀ t, β t = B (1 / 4 + t, 0)) ∧ ∀ z, H z ∈ L.offFoot := by
  obtain ⟨b, hb, hbc, hbU⟩ := δ.exists_band_subset L.base.surface.orientation L.offFoot.isOpen hδ
  have hq : δ 0 = L.cap.disc₂ 0 := (hγ 0).symm.trans γ.source
  have hb0 : b (0, 0) = L.cap.disc₂ 0 := (hbc 0).trans hq
  have hqU : L.cap.disc₂ 0 ∈ L.offFoot := hq ▸ hδ ⟨0, rfl⟩
  -- the direction that goes up in the band
  obtain ⟨φ, hφ0, hφ, hφb, hφd⟩ := exists_transition (hb.isLocalDiffeomorph (0, 0))
    (f' := L.disc false ∘ planeEquiv.symm) (p' := 0)
    ((planeEquiv.symm.toDiffeomorph.isLocalDiffeomorph 0).comp _ _
      (L.isLocalDiffeomorph_disc false _)) (by
        rw [comp_apply, map_zero]
        exact hb0)
  obtain ⟨θ, hθ⟩ := exists_angle hφd
  -- the cap is turned until the arc goes up
  set D : ℂ → L.base := L.disc false ∘ Complex.orthonormalBasisOneI.repr
  have hD : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D := (L.isLocalDiffeomorph_disc false).comp
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  have hDi : Injective D := fun z w h =>
    Complex.orthonormalBasisOneI.repr.injective (L.disc_inj h).2
  have hD0 : D 0 = L.cap.disc₂ 0 := congrArg (L.disc false) (map_zero _)
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1
    (hD.contMDiff.continuous.continuousAt.eventually_mem (x := 0)
      (L.offFoot.isOpen.mem_nhds (hD0 ▸ hqU)))
  obtain ⟨A, hA, hr, hpos, hAθ, -⟩ := exists_turnFun (Y := fun _ => -θ) contDiff_const (u := 1)
    (by simp) hε
  obtain ⟨g, hgD, -, hiso⟩ := exists_isotopy_turnDisc hD hDi hA hr hpos
  replace hiso := hiso (insert (L.cap.disc₂ 0 : L.base) (L.offFoot : Set L.base)ᶜ) fun z hz => by
    rcases hz with hz | hz
    · exact .inl (hDi (hz.trans hD0.symm))
    · exact .inr (hr z (not_lt.1 fun h => hz (hεU (by simpa using h))))
  obtain ⟨ψ, rfl⟩ := hiso.exists_diffeomorph
  obtain ⟨G, G', hG, -, hG'G, -, hfix, hG0, hG1⟩ := hiso
  have hψ0 : ψ (L.cap.disc₂ 0) = L.cap.disc₂ 0 :=
    (hG1 _).symm.trans (hfix 1 _ (mem_insert _ _))
  have hGU : ∀ t, ∀ x ∈ L.offFoot, G (t, x) ∈ L.offFoot := fun t x hx => by_contra fun h => by
    have h1 := congrArg (fun y => G' (t, y)) (hfix t _ (mem_insert_of_mem _ h))
    simp only [hG'G] at h1
    exact h (h1.symm ▸ hx)
  have hb' := hb.diffeomorph_comp ψ
  have hb0' : ψ (b (0, 0)) = L.cap.disc₂ 0 := (congrArg ψ hb0).trans hψ0
  -- near the foot the arc is above the core
  have key : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), p.2 ≤ 0 → ψ (b p) ∈ d.arc →
      ψ (b p) = L.cap.disc₂ 0 := by
    have hc : Tendsto (fun r : ℝ => (r * Real.cos θ, r * Real.sin θ)) (𝓝 0) (𝓝 0) :=
      (show Continuous fun r : ℝ => (r * Real.cos θ, r * Real.sin θ) by fun_prop).tendsto' _ _
        (by simp)
    have h1 : ∀ᶠ r : ℝ in 𝓝 0, ψ (b (φ (r * Real.cos θ, r * Real.sin θ))) =
        L.cap.disc₂ !₂[r, 0] := by
      have h2 : Tendsto (fun r : ℝ => (r * Complex.exp (θ * Complex.I) : ℂ)) (𝓝 0) (𝓝 0) :=
        (show Continuous fun r : ℝ => (r * Complex.exp (θ * Complex.I) : ℂ) by fun_prop).tendsto'
          _ _ (by simp)
      filter_upwards [hc.eventually hφb, h2.eventually hAθ] with r hr1 hr2
      have h3 : planeEquiv.symm (r * Real.cos θ, r * Real.sin θ) =
          Complex.orthonormalBasisOneI.repr (r * Complex.exp (θ * Complex.I)) := by
        rw [ContinuousLinearEquiv.symm_apply_eq]
        ext <;> simp [planeEquiv, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have h4 : r * Complex.exp (θ * Complex.I) * Complex.exp ((-θ : ℝ) * Complex.I) = r := by
        rw [mul_assoc, ← Complex.exp_add]
        simp
      have h5 := hgD (r * Complex.exp (θ * Complex.I))
      rw [hr2, h4] at h5
      refine (congrArg ψ (hr1.trans (congrArg (L.disc false) h3))).trans (h5.trans ?_)
      refine congrArg (L.disc false) ?_
      ext i
      fin_cases i <;> simp
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → 0 < (φ (r * Real.cos θ, r * Real.sin θ)).2 :=
      eventually_snd_pos (hφ.self_of_nhds.differentiableAt (by simp)) hφ0 hθ
    filter_upwards [(hb'.contMDiff.continuous.tendsto' (0, 0) _ hb0').eventually
      (hd.eventually_mem_arc (h1.and h3))] with p hp hp2 harc
    obtain ⟨r, ⟨hr1, hr2⟩, hr0, hr⟩ := hp harc
    rcases hr0.eq_or_lt with rfl | hr0
    · refine hr.trans (congrArg L.cap.disc₂ ?_)
      ext i
      fin_cases i <;> simp
    · have h4 := (hb'.injective_mod _ _ (hr.trans hr1.symm)).1
      exact absurd (hr2 hr0) (h4 ▸ hp2).not_gt
  obtain ⟨η, hη, hkey⟩ := Metric.eventually_nhds_iff.1 key
  -- the parameters are changed
  set η' := min (η / 2) (1 / 4)
  have hη0 : 0 < η' := lt_min (half_pos hη) (by norm_num)
  have hη1 : η' < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  obtain ⟨τ, hτ, hτd, hτ1, hτ0, hτ2⟩ := BranchedCover.exists_foldTime hη0
    ((min_le_right _ _).trans_lt (by norm_num))
  have hmono := strictMono_of_deriv_pos hτd
  set u : ℝ → ℝ := fun x => τ (x + 1 / 2) - τ (3 / 4) with hu
  have hB : IsAnnularBand (𝓡 2) ((ψ ∘ b) ∘ Prod.map u fun s => η' / 2 * s) :=
    Band.isAnnularBand_comp_prod hb' ((hτ.comp (by fun_prop)).sub contDiff_const)
      (fun x => by
        rw [hu]
        simp only
        rw [add_right_comm, hτ1]
        ring)
      (fun x => by
        rw [hu, deriv_sub_const, deriv_comp_add_const]
        exact hτd _) (by fun_prop) fun s => by
        rw [deriv_const_mul_id']
        exact half_pos hη0
  have hu0 : u (1 / 4) = 0 := by
    rw [hu]
    norm_num
  have hq1 : (ψ ∘ b) (Prod.map u (fun s => η' / 2 * s) (1 / 4, 0)) = L.cap.disc₂ 0 := by
    rw [Prod.map_apply, hu0, mul_zero]
    exact hb0'
  have hu1 : u (1 / 4 + 1) = 1 := by
    rw [hu]
    simp only
    rw [add_right_comm, hτ1]
    norm_num
  let β : Path (L.cap.disc₂ 0 : L.base) (L.cap.disc₂ 0) :=
    ⟨⟨fun t => ((ψ ∘ b) ∘ Prod.map u fun s => η' / 2 * s) (1 / 4 + t, 0),
      hB.contMDiff.continuous.comp (by fun_prop)⟩,
      (congrArg (fun x => ((ψ ∘ b) ∘ Prod.map u fun s => η' / 2 * s) (x, 0)) (add_zero _)).trans
        hq1,
      (hB.periodic _ _).trans hq1⟩
  let H : β.Homotopy γ :=
    { toFun := fun z => G (1 - z.1, δ ((1 - z.1) * u (1 / 4 + z.2) + z.1 * z.2))
      continuous_toFun := by
        have hδc : Continuous δ := δ.contMDiff_toFun.continuous
        have huc : Continuous u := (hτ.continuous.comp (by fun_prop)).sub continuous_const
        exact hG.continuous.comp ((by fun_prop : Continuous fun z : I × I => 1 - (z.1 : ℝ)).prodMk
          (hδc.comp (by fun_prop)))
      map_zero_left := fun t => by
        show G (1 - (0 : ℝ), δ ((1 - 0) * u (1 / 4 + t) + 0 * t)) = ψ (b (u (1 / 4 + t), _ * 0))
        rw [sub_zero, hG1, one_mul, zero_mul, add_zero, mul_zero, hbc]
      map_one_left := fun t => by
        show G (1 - (1 : ℝ), δ ((1 - 1) * u (1 / 4 + t) + 1 * t)) = γ t
        rw [sub_self, hG0, zero_mul, zero_add, one_mul, hγ]
      prop' := fun t x hx => by
        have h1 : δ ((1 - t) * u (1 / 4 + x) + t * x) = L.cap.disc₂ 0 := by
          rcases hx with rfl | rfl
          · rw [Icc.coe_zero, add_zero, hu0, mul_zero, mul_zero, add_zero, hq]
          · rw [Icc.coe_one, hu1, mul_one, mul_one, sub_add_cancel, ← hq,
              ← δ.periodic 0, zero_add]
        show G (1 - (t : ℝ), δ ((1 - t) * u (1 / 4 + x) + t * x)) = β x
        rw [h1, hfix _ _ (mem_insert _ _)]
        rcases hx with rfl | rfl
        exacts [β.source.symm, β.target.symm] }
  refine ⟨_, β, H, ⟨hB, ?_, hq1, ?_⟩, fun t => rfl, fun z => hGU _ _ (hδ ⟨_, rfl⟩)⟩
  · rintro _ ⟨p, rfl⟩
    exact mem_of_eq_of_mem (hG1 _).symm (hGU 1 _ (hbU ⟨_, rfl⟩))
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨.inl (.inr rfl), (1 / 4, 0), ?_, hq1⟩)
    · rintro _ ⟨hy, ⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      have h1 : τ 1 = 1 := by simpa [hτ0] using hτ1 0
      have h2 : |u x| ≤ η' := by
        have h3 := hmono.monotone (show 1 / 2 ≤ x + 1 / 2 by linarith [hx.1])
        have h4 := hmono.monotone (show x + 1 / 2 ≤ 1 by linarith [hx.2])
        have h5 := hmono.monotone (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)
        have h6 := hmono.monotone (show (3 / 4 : ℝ) ≤ 1 by norm_num)
        exact abs_le.2 ⟨by simp only [hu]; linarith, by simp only [hu]; linarith⟩
      refine hkey (y := (u x, η' / 2 * s)) ?_ (by nlinarith [hs.2]) hy
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero]
      exact ⟨h2.trans_lt hη1, (abs_le.2 ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩).trans_lt hη1⟩
    · norm_num

end FurtherProofs.FloerNaturality.Cut

end
