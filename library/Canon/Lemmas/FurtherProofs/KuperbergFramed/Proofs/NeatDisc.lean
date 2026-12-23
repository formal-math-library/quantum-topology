/-
Discs which are smooth at every point have one smooth equation.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurnChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotorLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SmoothSheet
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TwistQuaternion

/-!
# The equation of a neat disc

The discs of a fan are smooth at each of their points, transverse to the Heegaard surface along the
rim. Near each point such a disc has an equation which is smooth in a neighbourhood. Two equations
have proportional differentials on the disc, so they can be given signs which agree along a
continuous direction across the disc, and be added with a partition of unity. So the disc lies in a
regular level of one function on the manifold.

## Main results

* `FurtherProofs.KuperbergFramed.exists_global_equation`: the equation of the disc.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsNeatAt)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

/-- The plane is retracted to the unit disc. -/
theorem exists_discRetraction :
    ∃ r : ℂ → closedBall (0 : ℂ) 1, Continuous r ∧ ∀ z : closedBall (0 : ℂ) 1, r z = z := by
  have hr0 : ∀ w : ℂ, (max 1 ‖w‖)⁻¹ • w ∈ closedBall (0 : ℂ) 1 := fun w => by
    have h1 : (0 : ℝ) < max 1 ‖w‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_le_one₀ h1]
    exact le_max_right _ _
  refine ⟨fun w => ⟨(max 1 ‖w‖)⁻¹ • w, hr0 w⟩, Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun w =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id) _, fun z => ?_⟩
  have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  exact Subtype.ext (by simp [max_eq_left h1])

/-- **A continuous direction** in a family of lines over a simply connected space. -/
theorem exists_continuous_direction {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {N : A → VecThree} (hN0 : ∀ z, N z ≠ 0)
    (hN : ∀ z₀, ∃ ν : A → VecThree, ContinuousAt ν z₀ ∧ ν z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, ∃ c : ℝ, N z = c • ν z) :
    ∃ W : A → VecThree, Continuous W ∧ ∀ z, ∃ c : ℝ, c ≠ 0 ∧ W z = c • N z := by
  have hunit : ∀ {v : VecThree}, v ≠ 0 → Quaternion.normSq (imag (‖v‖⁻¹ • v)) = 1 := by
    intro v hv
    rw [Quaternion.normSq_eq_norm_mul_self, ← sq, norm_sq_eq, vec_imag, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    simp
  obtain ⟨Q, hQ, hQN⟩ := exists_lift_rotor (R := fun z => rotor (imag (‖N z‖⁻¹ • N z)))
    (continuous_iff_continuousAt.2 fun z₀ => by
      obtain ⟨ν, hν, hν0, hev⟩ := hN z₀
      have h1 : ContinuousAt (fun z => rotor (imag (‖ν z‖⁻¹ • ν z))) z₀ :=
        (continuous_rotor.comp contDiff_imag.continuous).continuousAt.comp
          ((hν.norm.inv₀ (norm_ne_zero_iff.2 hν0)).smul hν)
      refine h1.congr (hev.mono fun z ⟨c, hc⟩ => ?_)
      have hc0 : c ≠ 0 := fun h => hN0 z (by rw [hc, h, zero_smul])
      have h2 : ‖N z‖⁻¹ • N z = (|c|⁻¹ * c) • ‖ν z‖⁻¹ • ν z := by
        rw [hc, norm_smul, mul_inv, smul_smul, smul_smul, Real.norm_eq_abs]
        ring_nf
      show rotor (imag (‖ν z‖⁻¹ • ν z)) = rotor (imag (‖N z‖⁻¹ • N z))
      rcases abs_choice c with h3 | h3
      · rw [h2, h3, inv_mul_cancel₀ hc0, one_smul]
      · rw [h2, h3, inv_neg, neg_mul, inv_mul_cancel₀ hc0, neg_one_smul,
          show ∀ v : VecThree, imag (-v) = -imag v from fun v => by ext <;> simp, rotor_neg])
    fun z => ⟨_, hunit (hN0 z), rfl⟩
  refine ⟨fun z => vec (Q z), vec.continuous.comp hQ, fun z => ?_⟩
  have h1 : ‖N z‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hN0 z))
  rcases eq_or_eq_neg_of_rotor_eq (hQN z).1 (hunit (hN0 z)) (hQN z).2.symm with h | h
  · exact ⟨_, h1, (congrArg vec h).trans (vec_imag _)⟩
  · exact ⟨_, neg_ne_zero.2 h1, (congrArg vec h).trans (by rw [map_neg, vec_imag, neg_smul])⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h f : M → ℝ} {p : M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The points of a disc are limits of its interior points. -/
theorem frequently_interior {d : closedBall (0 : ℂ) 1 → M} (hd : Continuous d)
    (hpos : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → 0 < h (d w)) (z : closedBall (0 : ℂ) 1) :
    ∃ᶠ p in 𝓝 (d z), p ∈ range d ∧ 0 < h p := by
  have h1 : z ∈ closure {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h2 : (Subtype.val '' {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} : Set ℂ) = ball 0 1 := by
      ext w
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_closedBall_zero_iff,
        mem_ball_zero_iff]
      exact ⟨fun ⟨a, _, h1, h2⟩ => h2 ▸ h1, fun h => ⟨w, h.le, h, rfl⟩⟩
    rw [h2, closure_ball _ one_ne_zero]
    exact z.2
  exact (hd.tendsto z).frequently ((mem_closure_iff_frequently.1 h1).mono fun w hw =>
    ⟨mem_range_self w, hpos w hw⟩)

/-- The derivative of a function in a chart. -/
theorem fderiv_comp_chart {χ : EuclideanSpace ℝ (Fin 3) → M}
    (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ) {y : EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (χ y)) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (f ∘ χ) y v = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (χ y) (mfderiv (𝓡 3) (𝓡 3) χ y v) := by
  have h1 := mfderiv_comp_apply y hf (hχ.contMDiff.mdifferentiableAt (by simp)) v
  rwa [mfderiv_eq_fderiv] at h1

/-- The differential of a function does not vanish if the one in a chart does not. -/
theorem exists_fderiv_comp_ne_zero {χ : EuclideanSpace ℝ (Fin 3) → M}
    (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ) {y : EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (χ y))
    (hf0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (χ y) ≠ 0) : ∃ v, fderiv ℝ (f ∘ χ) y v ≠ 0 := by
  by_contra! hall
  refine hf0 (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨v, rfl⟩ := (hχ.mfderivToContinuousLinearEquiv (by simp) y).surjective w
  exact (fderiv_comp_chart hχ hf v).symm.trans (hall v)

variable [IsManifold (𝓡 3) ∞ M]

/-- A chart around a point of a sheet in which the side of the surface is a half space and the sheet
is crossed in a direction parallel to its edge. -/
theorem exists_sheetChart (o : Manifold.Orientation (𝓡 3) M) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f p)
    (hf0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p ≠ 0) (hp : 0 ≤ h p)
    (hc : h p ≤ 0 → ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c ∧ (∀ t, h (c t) = 0) ∧ c 0 = p ∧
      deriv (f ∘ c) 0 ≠ 0) :
    ∃ (χ : EuclideanSpace ℝ (Fin 3) → M) (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (e v : EuclideanSpace ℝ (Fin 3)) (a : ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ ∧
      Injective χ ∧ χ 0 = p ∧ ℓ e = 1 ∧ ℓ v = 0 ∧ a ≤ 0 ∧
      (∀ᶠ y in 𝓝 0, (a ≤ ℓ y ↔ 0 ≤ h (χ y)) ∧ (a < ℓ y ↔ 0 < h (χ y))) ∧
      fderiv ℝ (f ∘ χ) 0 v ≠ 0 ∧ (h p = 0 → fderiv ℝ (h ∘ χ) 0 v = 0) := by
  rcases hp.eq_or_lt with h0 | h0
  · obtain ⟨c, hcs, hch, hcp, hcf⟩ := hc h0.ge
    obtain ⟨χ, ⟨hχs, hχi, hχo, hχh⟩, hχ0⟩ := exists_isSurfaceChart o hh h0.symm (hreg p h0.symm)
    have hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ :=
      Manifold.Orientation.Preserves.isLocalDiffeomorph hχo hχs
    have hinv : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun χ) (c 0) :=
      contMDiffAt_invFun_of_isLocalDiffeomorph hχ hχi (hcp ▸ hχ0 ▸ mem_range_self 0)
    set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => invFun χ (c t) with hγ
    have hγ0 : γ 0 = 0 := by
      show invFun χ (c 0) = 0
      rw [hcp, ← hχ0, leftInverse_invFun hχi]
    have hγd : DifferentiableAt ℝ γ 0 :=
      ((hinv.comp (0 : ℝ) hcs.contMDiffAt).contDiffAt).differentiableAt (by simp)
    have hχγ : ∀ᶠ t in 𝓝 (0 : ℝ), χ (γ t) = c t := by
      have h1 : range χ ∈ 𝓝 (c 0) := by
        rw [hcp, ← hχ0]
        exact hχ.isOpen_range.mem_nhds (mem_range_self 0)
      exact (hcs.continuous.continuousAt.eventually h1).mono fun t ht => invFun_eq ht
    have key : ∀ {k : M → ℝ}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ k p →
        deriv (k ∘ c) 0 = fderiv ℝ (k ∘ χ) 0 (deriv γ 0) := fun {k} hk => by
      have h1 : ContDiffAt ℝ ∞ (k ∘ χ) (γ 0) := by
        rw [hγ0]
        exact ((hχ0.symm ▸ hk : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ k (χ 0)).comp 0
          hχs.contMDiffAt).contDiffAt
      have h2 : k ∘ c =ᶠ[𝓝 0] (k ∘ χ) ∘ γ := hχγ.mono fun t ht => congrArg k ht.symm
      rw [h2.deriv_eq, ((h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hγd.hasDerivAt).deriv, hγ0]
    refine ⟨χ, EuclideanSpace.proj 2, EuclideanSpace.single 2 1, deriv γ 0, 0, hχ, hχi, hχ0,
      by simp, ?_, le_rfl, Eventually.of_forall fun y => ?_, key hf ▸ hcf, fun _ => ?_⟩
    · have h1 : HasDerivAt (fun t => γ t 2) (deriv γ 0 2) 0 :=
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
          |>.comp_hasDerivAt (0 : ℝ) hγd.hasDerivAt
      have h2 : (fun t => γ t 2) =ᶠ[𝓝 0] fun _ => 0 := hχγ.mono fun t ht => by
        have := hχh (γ t)
        rw [ht, hch, sign_zero] at this
        exact sign_eq_zero_iff.1 this.symm
      exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const 0 0)
    · have h1 := hχh y
      constructor
      · show 0 ≤ y 2 ↔ _
        rw [← sign_nonneg_iff, ← h1, sign_nonneg_iff]
      · show 0 < y 2 ↔ _
        rw [← sign_eq_one_iff, ← h1, sign_eq_one_iff]
    · rw [← key hh.contMDiffAt]
      simp [comp_def, hch]
  · obtain ⟨χ, hχ, hχi, rfl⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) p
    have hχs : ContMDiff (𝓡 3) (𝓡 3) ∞ χ := hχ.contMDiff
    obtain ⟨v, hv⟩ := exists_fderiv_comp_ne_zero hχ (hf.mdifferentiableAt (by simp)) hf0
    obtain ⟨u, hu0, huv⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧ inner ℝ u v = 0 := by
      by_cases h1 : v 0 = 0
      · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [EuclideanSpace.inner_single_left, h1]⟩
      · refine ⟨!₂[-v 1, v 0, 0], fun h2 => h1 (by simpa using congrArg (fun w => w 1) h2), ?_⟩
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp
        ring
    have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), 0 < h (χ y) :=
      (hh.continuous.comp hχs.continuous).continuousAt.eventually (lt_mem_nhds h0)
    refine ⟨χ, (‖u‖ ^ 2)⁻¹ • innerSL ℝ u, u, v, -1, hχ, hχi, rfl, ?_, ?_, by norm_num, ?_, hv,
      fun h1 => absurd h1 h0.ne'⟩
    · simp [hu0]
    · simp [huv]
    · have h1 : ContinuousAt ((‖u‖ ^ 2)⁻¹ • innerSL ℝ u) (0 : EuclideanSpace ℝ (Fin 3)) :=
        ContinuousLinearMap.continuous _ |>.continuousAt
      filter_upwards [hev, h1.eventually (lt_mem_nhds (by simp : (-1 : ℝ) < _))] with y h2 h3
      exact ⟨⟨fun _ => h2.le, fun _ => h3.le⟩, ⟨fun _ => h2, fun _ => h3⟩⟩

variable {d : closedBall (0 : ℂ) 1 → M}

/-- **Two equations of a neat disc** have proportional differentials at its points. -/
theorem mfderiv_mul_mfderiv_comm {f' : M → ℝ} (hh : Continuous h) (hd : Continuous d)
    (hpos : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → 0 < h (d w)) (hp : p ∈ range d)
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f p) (hf' : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f' p)
    (hfD : ∀ᶠ q in 𝓝 p, 0 ≤ h q → (q ∈ range d ↔ f q = 0))
    (hf'D : ∀ᶠ q in 𝓝 p, 0 ≤ h q → (q ∈ range d ↔ f' q = 0))
    {A A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hA : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p = A)
    (hA' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f' p = A') (u v : EuclideanSpace ℝ (Fin 3)) :
    A u * A' v = A v * A' u := by
  obtain ⟨z, hz⟩ := hp
  have hfreq := frequently_interior hd hpos z
  rw [hz] at hfreq
  obtain ⟨χ, hχ, hχi, rfl⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) p
  have hχs : ContMDiff (𝓡 3) (𝓡 3) ∞ χ := hχ.contMDiff
  have hopen : IsOpenEmbedding χ := hχ.isLocalHomeomorph.isOpenEmbedding_of_injective hχi
  have hcomp : ∀ {k : M → ℝ} {y}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 k (χ y) →
      ContDiffAt ℝ 1 (k ∘ χ) y := fun hk =>
    (hk.comp _ (hχs.contMDiffAt.of_le (by simp))).contDiffAt
  obtain ⟨u, rfl⟩ := (hχ.mfderivToContinuousLinearEquiv (by simp) 0).surjective u
  obtain ⟨v, rfl⟩ := (hχ.mfderivToContinuousLinearEquiv (by simp) 0).surjective v
  have h1 := fderiv_mul_fderiv_comm_of_frequently (hcomp hf) (hcomp hf') ?_ u v
  · have h2 := fderiv_comp_chart hχ (hf.mdifferentiableAt one_ne_zero)
    have h3 := fderiv_comp_chart hχ (hf'.mdifferentiableAt one_ne_zero)
    rw [hA] at h2
    rw [hA'] at h3
    exact (congrArg₂ (· * ·) (h2 u) (h3 v)).symm.trans
      (h1.trans (congrArg₂ (· * ·) (h2 v) (h3 u)))
  · rw [← hopen.map_nhds_eq, frequently_map] at hfreq
    refine (hfreq.and_eventually ((hχs.continuous.continuousAt.eventually
      hfD.eventually_nhds).and (hχs.continuous.continuousAt.eventually
        hf'D.eventually_nhds))).mono ?_
    rintro y ⟨⟨h8, h9⟩, h10, h11⟩
    refine ⟨(h10.self_of_nhds h9.le).1 h8, ?_⟩
    filter_upwards [hχs.continuous.continuousAt.eventually h10,
      hχs.continuous.continuousAt.eventually h11,
      (hh.comp hχs.continuous).continuousAt.eventually (lt_mem_nhds h9)] with w h12 h13 h14 h15
    exact (h13 h14.le).1 ((h12 h14.le).2 h15)

variable [T2Space M] [CompactSpace M]

/-- **A smooth equation of a neat disc** near one of its points. -/
theorem exists_local_equation (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hd : Continuous d)
    (hd0 : ∀ z, 0 ≤ h (d z)) (hpos : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → 0 < h (d w))
    (hneat : ∀ z, IsNeatAt (𝓡 3) {p | 0 ≤ h p} {p | h p ≤ 0} (range d) (d z))
    (z : closedBall (0 : ℂ) 1) :
    ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ᶠ q in 𝓝 (d z), 0 ≤ h q → (q ∈ range d ↔ g q = 0)) ∧
      ∃ u, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (d z) u ≠ 0 ∧
        (h (d z) = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (d z) u = 0) := by
  obtain ⟨f, hf, hf0, hfD, hfc⟩ := hneat z
  have hz0 := hd0 z
  obtain ⟨p, hp⟩ : ∃ p, d z = p := ⟨_, rfl⟩
  have hpD : p ∈ range d := ⟨z, hp⟩
  rw [hp] at hf hf0 hfD hfc hz0 ⊢
  obtain ⟨χ, ℓ, e, v, a, hχ, hχi, rfl, he, hv, ha, hside, hfv, hhv⟩ :=
    exists_sheetChart o hh hreg hf hf0 hz0 fun h1 => by
      obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hfc h1
      exact ⟨c, hc1, fun t => le_antisymm (hc2 t).2 (hc2 t).1, hc3, hc4⟩
  have hχs : ContMDiff (𝓡 3) (𝓡 3) ∞ χ := hχ.contMDiff
  have hopen : IsOpenEmbedding χ := hχ.isLocalHomeomorph.isOpenEmbedding_of_injective hχi
  have hcomp : ∀ {k : M → ℝ} {y}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ k (χ y) →
      ContDiffAt ℝ ∞ (k ∘ χ) y := fun hk => (hk.comp _ hχs.contMDiffAt).contDiffAt
  have hset : ∀ {k : M → ℝ} {y}, (∀ᶠ w in 𝓝 y, (a ≤ ℓ w ↔ 0 ≤ h (χ w)) ∧ (a < ℓ w ↔ 0 < h (χ w))) →
      (∀ᶠ q in 𝓝 (χ y), q ∈ {p | 0 ≤ h p} → (q ∈ range d ↔ k q = 0)) →
      ∀ᶠ w in 𝓝 y, a ≤ ℓ w → (w ∈ χ ⁻¹' range d ↔ (k ∘ χ) w = 0) := fun h1 h2 => by
    filter_upwards [h1, hχs.continuous.continuousAt.eventually h2] with w h3 h4 h5
    exact h4 (h3.1.1 h5)
  have hfZ := hset hside hfD
  have hf1 : ContDiffAt ℝ 1 (f ∘ χ) 0 := (hcomp hf).of_le (by simp)
  obtain ⟨g, O, hO, h0O, hg, hgv, hgZ⟩ := exists_smooth_equation ℓ he hv (by simpa using ha)
    (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ χ ⁻¹' range d from hpD) (hcomp hf) hfv hfZ <| by
      have h1 : ∀ᶠ q in 𝓝 0, fderiv ℝ (f ∘ χ) q v ≠ 0 :=
        ((hf1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
          continuousAt_const).eventually_ne hfv
      have hf' : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f (χ 0) := hf.of_le (by simp)
      filter_upwards [hside.eventually_nhds, hχs.continuous.continuousAt.eventually
        hfD.eventually_nhds, hχs.continuous.continuousAt.eventually
          ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf'), h1]
        with q h2 h3 h4 h5 hqZ hqa
      obtain ⟨z', hz'⟩ := hqZ
      obtain ⟨f', hf', hf'0, hf'D, -⟩ := hneat z'
      rw [hz'] at hf' hf'0 hf'D
      have hf'Z := hset h2 hf'D
      refine ⟨f' ∘ χ, hcomp hf', fun h6 => ?_, hf'Z⟩
      obtain ⟨w, hw⟩ := exists_fderiv_comp_ne_zero hχ (hf'.mdifferentiableAt (by simp)) hf'0
      have h7 : fderiv ℝ (f ∘ χ) q v * fderiv ℝ (f' ∘ χ) q w =
          fderiv ℝ (f ∘ χ) q w * fderiv ℝ (f' ∘ χ) q v := by
        rw [fderiv_comp_chart hχ (h4.mdifferentiableAt one_ne_zero),
          fderiv_comp_chart hχ (h4.mdifferentiableAt one_ne_zero),
          fderiv_comp_chart hχ (hf'.mdifferentiableAt (by simp)),
          fderiv_comp_chart hχ (hf'.mdifferentiableAt (by simp))]
        exact mfderiv_mul_mfderiv_comm hh.continuous hd hpos ⟨z', hz'⟩ h4 (hf'.of_le (by simp))
          h3 hf'D rfl rfl _ _
      rw [h6, mul_zero] at h7
      exact mul_ne_zero h5 hw h7
  -- the equation in the manifold
  have hV : IsOpen (χ '' O) := hopen.isOpenMap O hO
  obtain ⟨K, hK, hKc, hKV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds (mem_image_of_mem χ h0O))
  have hinv : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g ∘ invFun χ) (χ '' O) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.comp (χ y) ?_
      (contMDiffAt_invFun_of_isLocalDiffeomorph hχ hχi (mem_range_self y)))
    rw [leftInverse_invFun hχi]
    exact (hg.contDiffAt (hO.mem_nhds hy)).contMDiffAt
  obtain ⟨G, hG, hGK⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡 3) hKc
    (f := g ∘ invFun χ) fun x hx => ⟨χ '' O, hV.mem_nhds (hKV hx), g ∘ invFun χ, hinv,
      fun _ _ => rfl⟩
  have hGχ : G ∘ χ =ᶠ[𝓝 0] g := (hχs.continuous.continuousAt.eventually hK).mono fun y hy => by
    rw [comp_apply, hGK hy, comp_apply, leftInverse_invFun hχi]
  refine ⟨G, hG, ?_, mfderiv (𝓡 3) (𝓡 3) χ 0 v, ?_, fun h1 => ?_⟩
  · rw [← hopen.map_nhds_eq, eventually_map]
    filter_upwards [hside, hGχ, hO.mem_nhds h0O] with y h1 h2 h3 h4
    rw [show G (χ y) = g y from h2]
    exact hgZ y h3 (h1.1.2 h4)
  · rw [← fderiv_comp_chart hχ (hG.mdifferentiableAt (by simp)), hGχ.fderiv_eq]
    exact hgv
  · rw [← fderiv_comp_chart hχ (hh.mdifferentiableAt (by simp))]
    exact hhv h1

omit [T2Space M] [CompactSpace M] in
/-- The gradient of a sum of products at a point where the second factors vanish, or the first ones
near it. -/
theorem gradVec_sum_mul {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {ι : Type} [Fintype ι] {ρ g : ι → M → ℝ} (hρ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hg : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g i)) (h0 : ∀ i, g i p = 0 ∨ ∀ᶠ x in 𝓝 p, ρ i x = 0) :
    gradVec F (fun x => ∑ i, ρ i x * g i x) p = ∑ i, ρ i p • gradVec F (g i) p := by
  obtain ⟨χ, hχ, -, rfl⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) p
  have hd : ∀ {k : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k →
      HasFDerivAt (k ∘ χ) (fderiv ℝ (k ∘ χ) 0) 0 := fun hk =>
    ((hk.comp hχ.contMDiff).contDiff.differentiable (by simp) 0).hasFDerivAt
  have hi : ∀ i, HasFDerivAt (fun y => ρ i (χ y) * g i (χ y))
      (ρ i (χ 0) • fderiv ℝ (g i ∘ χ) 0) 0 := fun i => by
    rcases h0 i with h1 | h1
    · have h2 := (hd (hρ i)).mul (hd (hg i))
      rw [comp_apply, comp_apply, h1, zero_smul, add_zero] at h2
      exact h2
    · rw [h1.self_of_nhds, zero_smul]
      exact (hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq
        ((hχ.contMDiff.continuous.continuousAt.eventually h1).mono fun y hy => by simp [hy])
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ∑ i, ρ i x * g i x :=
    ContMDiff.sum fun i _ => (hρ i).mul (hg i)
  ext k
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) χ 0 u =
      F (χ 0) (EuclideanSpace.single k 1) :=
    (hχ.mfderivToContinuousLinearEquiv (by simp) 0).surjective _
  have hk : ∀ {k' : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k' →
      gradVec F k' (χ 0) k = fderiv ℝ (k' ∘ χ) 0 u := fun hk' => by
    rw [gradVec_apply, frameGradient, ← hu]
    exact (fderiv_comp_chart hχ (hk'.mdifferentiableAt (by simp)) u).symm
  rw [hk hG, show (fun x => ∑ i, ρ i x * g i x) ∘ χ = fun y => ∑ i, ρ i (χ y) * g i (χ y) from rfl,
    (HasFDerivAt.fun_sum fun i _ => hi i).fderiv]
  simp [hk (hg _)]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The derivative of a function along a vector, in the coordinates of a frame. -/
theorem mfderiv_eq_inner_gradVec
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (f : M → ℝ) (p : M)
    (w : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p w = inner ℝ ((F p).symm w) (gradVec F f p) := by
  rw [mfderiv_eq_sum_frameGradient F, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gradVec_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

/-- **An equation of a neat disc** on the whole manifold. -/
theorem exists_global_equation {o : Manifold.Orientation (𝓡 3) M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hd : IsEmbedding d)
    (hd0 : ∀ z, 0 ≤ h (d z)) (hpos : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → 0 < h (d w))
    (hneat : ∀ z, IsNeatAt (𝓡 3) {p | 0 ≤ h p} {p | h p ≤ 0} (range d) (d z)) :
    ∃ G : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ z, G (d z) = 0 ∧
      ∃ V : VecThree, inner ℝ V (gradVec F G (d z)) ≠ 0 ∧
        (h (d z) = 0 → inner ℝ V (gradVec F h (d z)) = 0) := by
  choose g hg hgD hgV using exists_local_equation o hh hreg hd.continuous hd0 hpos hneat
  have hgV' : ∀ z, ∃ V : VecThree, inner ℝ V (gradVec F (g z) (d z)) ≠ 0 ∧
      (h (d z) = 0 → inner ℝ V (gradVec F h (d z)) = 0) := fun z => by
    obtain ⟨u, hu, hu'⟩ := hgV z
    rw [mfderiv_eq_inner_gradVec F] at hu
    exact ⟨_, hu, fun h0 => (mfderiv_eq_inner_gradVec F h _ u).symm.trans (hu' h0)⟩
  have hgrad : ∀ z, Continuous fun p => gradVec F (g z) p := fun z => continuous_gradVec hF (hg z)
  have hprop : ∀ z z' w, (∀ᶠ q in 𝓝 (d w), 0 ≤ h q → (q ∈ range d ↔ g z q = 0)) →
      (∀ᶠ q in 𝓝 (d w), 0 ≤ h q → (q ∈ range d ↔ g z' q = 0)) → ∀ V V' : VecThree,
      inner ℝ V (gradVec F (g z) (d w)) * inner ℝ V' (gradVec F (g z') (d w)) =
        inner ℝ V' (gradVec F (g z) (d w)) * inner ℝ V (gradVec F (g z') (d w)) := by
    intro z z' w h1 h2 V V'
    have h3 := mfderiv_mul_mfderiv_comm hh.continuous hd.continuous hpos (mem_range_self w)
      ((hg z).contMDiffAt.of_le (by simp)) ((hg z').contMDiffAt.of_le (by simp)) h1 h2 rfl rfl
      (F (d w) V) (F (d w) V')
    have h4 : ∀ (k : M → ℝ) (U : VecThree),
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (d w) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (F (d w) U) =
          inner ℝ U (gradVec F k (d w)) := fun k U => by
      refine (mfderiv_eq_inner_gradVec F k (d w) (F (d w) U)).trans ?_
      rw [LinearEquiv.symm_apply_apply]
    exact (congrArg₂ (fun a b : ℝ => a * b) (h4 (g z) V) (h4 (g z') V')).symm.trans
      (h3.trans (congrArg₂ (fun a b : ℝ => a * b) (h4 (g z) V') (h4 (g z') V)))
  -- a continuous direction across the disc
  obtain ⟨r, hr, hrz⟩ := exists_discRetraction
  have hN0 : ∀ z, gradVec F (g z) (d z) ≠ 0 := fun z h0 => by
    obtain ⟨V, hV, -⟩ := hgV' z
    exact hV (by rw [h0, inner_zero_right])
  have hdr : Continuous fun w => d (r w) := hd.continuous.comp hr
  obtain ⟨W, hW, hWN⟩ := exists_continuous_direction (N := fun w => gradVec F (g (r w)) (d (r w)))
    (fun w => hN0 _) fun w₀ => by
      have h1 : Continuous fun w => gradVec F (g (r w₀)) (d (r w)) := (hgrad _).comp hdr
      refine ⟨_, h1.continuousAt, hN0 _, ?_⟩
      filter_upwards [hdr.continuousAt.eventually (hgD (r w₀)).eventually_nhds,
        h1.continuousAt.eventually_ne (hN0 (r w₀))] with w h2 h3
      refine ⟨inner ℝ (gradVec F (g (r w₀)) (d (r w))) (gradVec F (g (r w)) (d (r w))) /
        ‖gradVec F (g (r w₀)) (d (r w))‖ ^ 2, ext_inner_left ℝ fun V => ?_⟩
      have h4 := hprop (r w) (r w₀) (r w) (hgD _) h2 V (gradVec F (g (r w₀)) (d (r w)))
      have h5 : ‖gradVec F (g (r w₀)) (d (r w))‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h3)
      rw [real_inner_self_eq_norm_sq] at h4
      rw [inner_smul_right, div_mul_eq_mul_div, eq_div_iff h5, h4]
  set s : closedBall (0 : ℂ) 1 → ℝ := fun z => inner ℝ (W z) (gradVec F (g z) (d z))
  have hs : ∀ z, s z ≠ 0 := fun z => by
    obtain ⟨c, hc, hWc⟩ := hWN z
    simp only [hrz] at hWc
    simp only [s, hWc, inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_ne_zero hc (pow_ne_zero 2 (norm_ne_zero_iff.2 (hN0 z)))
  -- the equations with signs
  have hU : ∀ z, ∃ U : Set M, IsOpen U ∧ d z ∈ U ∧ ∀ w, d w ∈ U →
      (∀ᶠ q in 𝓝 (d w), 0 ≤ h q → (q ∈ range d ↔ g z q = 0)) ∧
        0 < s z * inner ℝ (W w) (gradVec F (g z) (d w)) := fun z => by
    have h1 : Continuous fun w : closedBall (0 : ℂ) 1 =>
        s z * inner ℝ (W w) (gradVec F (g z) (d w)) := continuous_const.mul
      ((hW.comp continuous_subtype_val).inner ((hgrad z).comp hd.continuous))
    obtain ⟨B, hB, hdB⟩ := hd.isInducing.isOpen_iff.1 (isOpen_lt continuous_const h1)
    have hdB' : ∀ w, d w ∈ B ↔ 0 < s z * inner ℝ (W w) (gradVec F (g z) (d w)) := fun w =>
      Set.ext_iff.1 hdB w
    exact ⟨_, isOpen_setOfPred_eventually_nhds.inter hB,
      ⟨hgD z, (hdB' z).2 (mul_self_pos.2 (hs z))⟩, fun w hw => ⟨hw.1, (hdB' w).1 hw.2⟩⟩
  choose U hUo hdU hUw using hU
  have hcomp : IsCompact (range d) := isCompact_range hd.continuous
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hUo (range_subset_iff.2 fun z => mem_iUnion.2
    ⟨z, hdU z⟩)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) hcomp.isClosed
    (fun i : t => U i) (fun i => hUo i) (ht.trans (iUnion₂_subset fun i hi =>
      subset_iUnion (fun i : t => U i) ⟨i, hi⟩))
  have hoff : ∀ (i : t) p, p ∉ U i → ∀ᶠ x in 𝓝 p, ρ i x = 0 := fun i p hp =>
    notMem_tsupport_iff_eventuallyEq.1 fun h1 => hp (hρ i h1)
  have hρs : ∀ i : t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ρ i x * s i := fun i =>
    (ρ i).contMDiff.mul contMDiff_const
  have hzero : ∀ (i : t) z, d z ∈ U i → g i (d z) = 0 := fun i z hz =>
    ((hUw i z hz).1.self_of_nhds (hd0 z)).1 (mem_range_self z)
  refine ⟨fun x => ∑ i : t, ρ i x * s i * g i x, ContMDiff.sum fun i _ => (hρs i).mul (hg i),
    fun z => ⟨Finset.sum_eq_zero fun i _ => ?_, ?_⟩⟩
  · by_cases hi : d z ∈ U i
    · rw [hzero i z hi, mul_zero]
    · rw [(hoff i _ hi).self_of_nhds, zero_mul, zero_mul]
  obtain ⟨V, hV, hVh⟩ := hgV' z
  refine ⟨V, ?_, hVh⟩
  rw [gradVec_sum_mul hρs (fun i => hg i) fun i => ?_, inner_sum]
  · have h1 : 0 < ∑ i : t, ρ i (d z) * (s i * inner ℝ (W z) (gradVec F (g i) (d z))) := by
      obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_range_self z)
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, mul_pos hi ?_⟩
      · by_cases hj : d z ∈ U j
        · exact mul_nonneg (ρ.nonneg j _) (hUw j z hj).2.le
        · rw [(hoff j _ hj).self_of_nhds, zero_mul]
      · refine (hUw i z ?_).2
        by_contra hi'
        exact hi.ne' (hoff i _ hi').self_of_nhds
    have h2 : (∑ i : t, inner ℝ V ((ρ i (d z) * s i) • gradVec F (g i) (d z))) * s z =
        (∑ i : t, ρ i (d z) * (s i * inner ℝ (W z) (gradVec F (g i) (d z)))) *
          inner ℝ V (gradVec F (g z) (d z)) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : d z ∈ U i
      · have h3 := hprop i z z (hUw i z hi).1 (hgD z) V (W z)
        rw [inner_smul_right]
        linear_combination (ρ i (d z) * s i) * h3
      · rw [(hoff i _ hi).self_of_nhds]
        simp
    intro h3
    rw [h3, zero_mul] at h2
    exact mul_ne_zero h1.ne' hV h2.symm
  · by_cases hi : d z ∈ U i
    · exact .inl (hzero i z hi)
    · exact .inr ((hoff i _ hi).mono fun x hx => by rw [hx, zero_mul])

end FurtherProofs.KuperbergFramed
