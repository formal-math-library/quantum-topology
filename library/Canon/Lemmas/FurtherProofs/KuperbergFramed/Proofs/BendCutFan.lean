/-
The fan of a handlebody before the neck of a bend is joined.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ImplantedIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.MovedSurface
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedZeros
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SideFunction

/-!
# The fan before the neck is joined

A flat surface is moved to the two ends of the neck of a bend, which are not joined yet. A framing
which is constant in the chart is never normal to the moving surface there, so its fan up to
homotopy survives.

## Main results

* `exists_frameGradient_chart`: the derivatives along a framing which is constant in a chart.
* `HasLooseFan.exists_bendCut`: the fan for the surface with the two ends.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open Canon.BirthModel (Space flat)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M} {ψ : OpenPartialHomeomorph M Space} {u : Space → ℝ}
  {y : Space}

/-- **The derivatives along a framing which is constant in a chart**, for a function which has the
signs of a function of the chart. -/
theorem exists_frameGradient_chart (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hy : y ∈ ψ.target)
    (hF : ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (ψ.symm y))
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ.symm y) ≠ 0) (hu : DifferentiableAt ℝ u y)
    (hureg : fderiv ℝ u y ≠ 0)
    (hs : ∀ᶠ z in 𝓝 y, SignType.sign (h (ψ.symm z)) = SignType.sign (u z)) (h0 : u y = 0) :
    ∃ r : ℝ, 0 < r ∧ frameGradient F h (ψ.symm y) 0 = r * fderiv ℝ u y (EuclideanSpace.single 1 1) ∧
      frameGradient F h (ψ.symm y) 1 = r * fderiv ℝ u y (EuclideanSpace.single 2 1) ∧
      frameGradient F h (ψ.symm y) 2 = r * fderiv ℝ u y (EuclideanSpace.single 0 1) := by
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun z => h (ψ.symm z)) y := (hh.comp y hψd).differentiableAt
  obtain ⟨r, hr, e⟩ := exists_pos_smul_mfderiv (M := Space) hu.mdifferentiableAt
    hd.mdifferentiableAt hs h0 (by rwa [mfderiv_eq_fderiv]) fun h1 =>
      hreg (mfderiv_eq_zero_of_chart hψ hy hh (mfderiv_eq_fderiv.symm.trans h1))
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at e
  have key : ∀ i, frameGradient F h (ψ.symm y) i = r * fderiv ℝ u y
      !₂[(EuclideanSpace.single i 1 : VecThree) 2, (EuclideanSpace.single i 1 : VecThree) 0,
        (EuclideanSpace.single i 1 : VecThree) 1] := fun i => by
    rw [frameGradient, hF, ← fderiv_comp_chart_symm hψ hy hh, e]
    rfl
  refine ⟨r, hr, (key 0).trans ?_, (key 1).trans ?_, (key 2).trans ?_⟩ <;>
  · congr 2
    ext i
    fin_cases i <;> simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- Functions with the same signs and regular zeros have the same sides. -/
theorem hasSameSides_of_sign {h' : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h')
    (hreg' : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0)
    (hs : ∀ p, SignType.sign (h' p) = SignType.sign (h p)) : HasSameSides (𝓡 3) h h' :=
  ⟨hs, fun p hp => exists_pos_smul_mfderiv (hh.mdifferentiableAt (by simp))
    (hh'.mdifferentiableAt (by simp)) (.of_forall hs) hp (hreg p hp)
    (hreg' p (by rw [← sign_eq_zero_iff, hs, hp, sign_zero]))⟩

/-- **The fan before the neck is joined.** -/
theorem HasLooseFan.exists_bendCut [T2Space M] (hF : HasLooseFan o h (-1) γ χ F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall 0 128 ⊆ ψ.target)
    (hs : ∀ y ∈ closedBall (0 : Space) 128,
      SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y))
    (hFψ : ∀ y ∈ closedBall (0 : Space) 60, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hχ : IsSurfaceChart o h χ) (hγc : ∀ j, Continuous (γ j)) (hγ : ∀ v j z, χ v ≠ γ j z)
    (hψχ : ψ.symm '' closedBall 0 64 ⊆ range χ)
    (hdisj : Disjoint (ψ.symm '' closedBall 0 64) (χ '' closedBall 0 1)) :
    ∃ χ', IsSurfaceChart o (bendMix ψ (bendCut 1) h) χ' ∧
      (∀ᶠ v in 𝓝ˢ (closedBall 0 1), χ' v = χ v) ∧ ψ.symm '' closedBall 0 64 ⊆ range χ' ∧
      (∀ v j z, χ' v ≠ γ j z) ∧ HasLooseFan o (bendMix ψ (bendCut 1) h) (-1) γ χ F := by
  obtain ⟨H, Ψ, hH, hH0, hH1, hΨ, hΨ0, hout, hsign, hHreg⟩ := exists_bendCut_isotopy
  rw [bendCut_one, ← hH1]
  have hHt : ∀ t, ContDiff ℝ ∞ (H t) := fun t => hH.comp (contDiff_const.prodMk contDiff_id)
  have hflat : ∀ t y, 47 ≤ ‖y‖ → H t y = flat 1 (-1) y := fun t y hy => by
    rw [(hout t y hy).2, hH0]
  have hHreg' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, H t y = 0 → fderiv ℝ (H t) y ≠ 0 := fun t ht y hy h0 =>
    hHreg t ht y hy (by rw [h0]; rfl) (by rw [h0]; rfl)
  have hsm : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (bendMix ψ (H t) h) := fun t =>
    contMDiff_bendMix hψ hball (hHt t) hh
  have hmreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, bendMix ψ (H t) h p = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (bendMix ψ (H t) h) p ≠ 0 := fun t ht p =>
    mfderiv_bendMix_ne_zero hψ hball hs (hHt t) (hflat t) (fun y _ => hHreg' t ht y) hh hreg
  -- the isotopy of the manifold
  have hK : (closedBall (0 : Space) 47) ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  obtain ⟨Φ, hΦ, hΦ0, hΦK, hΦψ⟩ := exists_implanted_isotopy (I := 𝓡 3) (e := ψ.symm)
    (contMDiffOn_symm_of_mem_maximalAtlas hψ) (contMDiffOn_of_mem_maximalAtlas hψ)
    (isCompact_closedBall (0 : Space) 47) hK (σ := fun q => Ψ q.1 q.2) (by
      have h1 := hΨ
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
      exact h1.contDiff) (fun t p hp => (hout t p (le_of_not_ge fun h1 =>
        hp (mem_closedBall_zero_iff.2 h1))).1) hΨ0
    fun t => ⟨(Ψ t).symm, (Ψ t).symm.contMDiff.contDiff, (Ψ t).symm_apply_apply,
      (Ψ t).apply_symm_apply⟩
  have hnorm : ∀ t {y : Space}, ‖y‖ ≤ 128 → ‖Ψ t y‖ ≤ 128 := fun t y hy => by
    by_contra! h1
    have h2 : Ψ t y = y := (Ψ t).injective (hout t _ (by linarith)).1
    rw [h2] at h1
    exact absurd hy (not_le.2 h1)
  -- the signs of the functions on the manifold
  have hmix : ∀ t {y : Space}, ‖y‖ ≤ 128 →
      SignType.sign (bendMix ψ (H t) h (ψ.symm y)) = SignType.sign (H t y) := fun t y =>
    sign_bendMix hball hs (hflat t)
  have hside0 : ∀ p, SignType.sign (bendMix ψ (H 0) h p) = SignType.sign (h p) := fun p => by
    by_cases hp : p ∈ ψ.symm '' closedBall 0 60
    · obtain ⟨y, hy, rfl⟩ := hp
      have hy' : ‖y‖ ≤ 128 := (mem_closedBall_zero_iff.1 hy).trans (by norm_num)
      rw [hmix 0 hy', hH0, hs y (mem_closedBall_zero_iff.2 hy')]
    · rw [bendMix_of_notMem hp]
  have hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
      SignType.sign (bendMix ψ (H t) h (Φ t p)) = SignType.sign (bendMix ψ (H 0) h p) :=
    fun t ht p => by
      by_cases hp : p ∈ ψ.symm '' closedBall 0 60
      · obtain ⟨y, hy, rfl⟩ := hp
        have hy' : ‖y‖ ≤ 128 := (mem_closedBall_zero_iff.1 hy).trans (by norm_num)
        rw [hΦψ t y (hball (mem_closedBall_zero_iff.2 hy')), hmix t (hnorm t hy'), hmix 0 hy',
          hsign t ht]
      · rw [hΦK t p fun h1 => hp (image_mono (closedBall_subset_closedBall (by norm_num)) h1),
          bendMix_of_notMem hp, bendMix_of_notMem hp]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the circles and the unit ball of the chart are far away
  have hγ0 : ∀ j z, h (γ j z) = 0 := by
    obtain ⟨_, _, _, hΘ⟩ := hF
    exact fun j z => eq_zero_of_isFan (by norm_num) hΘ j z
  have hγψ : ∀ j z, γ j z ∉ ψ.symm '' closedBall 0 64 := fun j z h1 => by
    obtain ⟨v, hv⟩ := hψχ h1
    exact hγ v j z hv
  have hχψ : ∀ v ∈ closedBall (0 : VecThree) 1, χ v ∉ ψ.symm '' closedBall 0 64 := fun v hv h1 =>
    disjoint_left.1 hdisj h1 (mem_image_of_mem χ hv)
  have hclosed : ∀ r ≤ 64, IsClosed (ψ.symm '' closedBall (0 : Space) r) := fun r hr =>
    ((isCompact_closedBall (0 : Space) r).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by linarith)).trans hball))).isClosed
  have hball' : ∀ r ≤ 64, ψ.symm '' closedBall (0 : Space) r ⊆ ψ.symm '' closedBall 0 64 :=
    fun r hr => image_mono (closedBall_subset_closedBall hr)
  obtain ⟨-, δ, hδ, hp⟩ := hF.exists_isSidePinned
  have hfan := ((hasSameSides_of_sign hh hreg (hsm 0) (hmreg 0 h01) hside0).hasLooseFan
    (fun j => hγ0 j 1) (.inr rfl) hF).move_surface (.inr rfl) hγc hsm hmreg rfl hΦ hΦ0 hside ?_ ?_
  · refine ⟨Φ 1 ∘ χ, ⟨(Φ 1).contMDiff.comp hχ.1, (Φ 1).injective.comp hχ.2.1, ?_, fun v => ?_⟩, ?_,
      ?_, fun v j z => ?_, hfan⟩
    · exact fun v => Manifold.Orientation.PreservesAt.comp
        (o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext hΦ0) 1 (χ v)) (hχ.2.2.1 v)
        ((Φ 1).contMDiff.mdifferentiableAt (by simp)) (hχ.1.mdifferentiableAt (by simp))
    · exact (hside 1 h11 (χ v)).trans ((hside0 _).trans (hχ.2.2.2 v))
    · filter_upwards [((hclosed 47 (by norm_num)).isOpen_compl.preimage
        hχ.1.continuous).mem_nhdsSet.2 fun v hv h1 => hχψ v hv (hball' 47 (by norm_num) h1)]
        with v hv
      exact hΦK 1 _ hv
    · intro p hp'
      obtain ⟨q, rfl⟩ : ∃ q, Φ 1 q = p := (Φ 1).surjective p
      have hq : q ∈ ψ.symm '' closedBall 0 64 := by
        by_contra h1
        rw [hΦK 1 q fun h2 => h1 (hball' 47 (by norm_num) h2)] at hp'
        exact h1 hp'
      obtain ⟨v, rfl⟩ := hψχ hq
      exact ⟨v, rfl⟩
    · intro h1
      refine hγ v j z ((Φ 1).injective (h1.trans (hΦK 1 _ fun h2 => hγψ j z ?_).symm))
      exact hball' 47 (by norm_num) h2
  · filter_upwards [(hclosed 47 (by norm_num)).isOpen_compl.mem_nhdsSet.2 (by
      rintro p ((⟨j, rfl⟩ | ⟨v, hv, rfl⟩) | h1) h2
      · exact hγψ j 1 (hball' 47 (by norm_num) h2)
      · exact hχψ v (mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall (.inr rfl) hv))
          (hball' 47 (by norm_num) h2)
      · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 h1
        exact hγψ j z (hball' 47 (by norm_num) h2))] with p hp t
    exact hΦK t p hp
  · intro t ht p hp0 hz hpos
    by_cases hpψ : p ∈ ψ.symm '' closedBall 0 60
    · obtain ⟨y, hy, rfl⟩ := hpψ
      have hy' : ‖y‖ < 128 := (mem_closedBall_zero_iff.1 hy).trans_lt (by norm_num)
      have hy0 : H t y = 0 := by rw [← sign_eq_zero_iff, ← hmix t hy'.le, hp0, sign_zero]
      obtain ⟨r, hr, -, e1, e2⟩ := exists_frameGradient_chart hψ
        (hball (mem_closedBall_zero_iff.2 hy'.le)) (hFψ y hy)
        ((hsm t).mdifferentiableAt (by simp)) (hmreg t ht _ hp0)
        ((hHt t).differentiable (by simp) y) (hHreg' t ht y hy0)
        ((continuous_norm.continuousAt.eventually (gt_mem_nhds hy')).mono fun z hz => hmix t hz.le)
        hy0
      rw [IsCombingZero, e1, e2] at hz
      exact absurd ((mul_eq_zero.1 hz.1).resolve_left hr.ne')
        (hHreg t ht y hy0 ((mul_eq_zero.1 hz.2).resolve_left hr.ne'))
    · have h1 : bendMix ψ (H t) h =ᶠ[𝓝 p] h := by
        filter_upwards [(hclosed 60 (by norm_num)).isOpen_compl.mem_nhds hpψ] with q hq
        exact bendMix_of_notMem hq
      have h2 : frameGradient F (bendMix ψ (H t) h) p = frameGradient F h p := funext fun i => by
        rw [frameGradient, h1.mfderiv_eq]
        rfl
      rw [IsCombingZero, h2] at hz
      rw [h2] at hpos
      exact hp.mem p (h1.eq_of_nhds ▸ hp0) hz hpos

end FurtherProofs.KuperbergFramed

end
