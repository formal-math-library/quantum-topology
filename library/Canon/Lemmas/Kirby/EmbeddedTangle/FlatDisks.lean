/-
Disjoint disks in space are moved to flat horizontal ones.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyUnion
import Canon.Lemmas.RibbonGraph.AxisGerm
import Canon.Lemmas.RibbonGraph.GermStraighten
import Canon.Lemmas.Tangle.Unfolding
import Mathlib.Analysis.Complex.Basic

/-!
# Flat disks

Finitely many disjoint disks in an open subset of space are carried to flat round horizontal disks
by an isotopy with compact support in this set.  Each disk is first contracted, in a tube around it,
to a small neighbourhood of its centre, and then straightened there.  The same works for embeddings
of any star-shaped compact set.

## Main definitions

* `Kirby.diskTube Δ`: the tube around the disk `Δ`, along its normal vectors.

## Main results

* `Kirby.exists_isSupportedFamily_homotheties`: the isotopy for star-shaped sets.
* `Kirby.exists_isSupportedFamily_flatDisks`: the isotopy for disks.
-/

open Set Function Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace Kirby

variable {Δ : ℂ → ℝ × ℝ × ℝ}

/-- The horizontal coordinates of a point of space, as a complex number. -/
def planeCLM : ℝ × ℝ × ℝ →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem planeCLM_apply (p : ℝ × ℝ × ℝ) : planeCLM p = ⟨p.1, p.2.1⟩ := rfl

/-- The normal vector of the disk `Δ` at the point `Δ w`. -/
def diskNormal (Δ : ℂ → ℝ × ℝ × ℝ) (w : ℂ) : ℝ × ℝ × ℝ :=
  TangleB.cross (fderiv ℝ Δ w 1) (fderiv ℝ Δ w Complex.I)

/-- The tube around the disk `Δ`: the point `(x, y, z)` goes to the point at the distance `z` from
`Δ (x + i y)` along the normal. -/
def diskTube (Δ : ℂ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  Δ (planeCLM p) + p.2.2 • diskNormal Δ (planeCLM p)

theorem contDiff_diskNormal (hΔ : ContDiff ℝ ∞ Δ) : ContDiff ℝ ∞ (diskNormal Δ) := by
  have hd : ∀ v : ℂ, ContDiff ℝ ∞ fun w => fderiv ℝ Δ w v := fun v =>
    (hΔ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h1 := hd 1
  have h2 := hd Complex.I
  unfold diskNormal TangleB.cross
  fun_prop

theorem contDiff_diskTube (hΔ : ContDiff ℝ ∞ Δ) : ContDiff ℝ ∞ (diskTube Δ) :=
  (hΔ.comp planeCLM.contDiff).add
    (contDiff_snd.snd.smul ((contDiff_diskNormal hΔ).comp planeCLM.contDiff))

/-- On the disk the tube keeps the orientation of space. -/
theorem det_fderiv_diskTube_pos (hΔ : ContDiff ℝ ∞ Δ) {p : ℝ × ℝ × ℝ} (hp : p.2.2 = 0)
    (hinj : Injective (fderiv ℝ Δ (planeCLM p))) :
    0 < LinearMap.det (fderiv ℝ (diskTube Δ) p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  have hN := ((contDiff_diskNormal hΔ).differentiable (by simp) (planeCLM p)).hasFDerivAt
  have h : HasFDerivAt (diskTube Δ) ((fderiv ℝ Δ (planeCLM p)).comp planeCLM +
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (diskNormal Δ (planeCLM p)))) p := by
    have h1 := ((hΔ.differentiable (by simp) (planeCLM p)).hasFDerivAt.comp p
      planeCLM.hasFDerivAt).add ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := p)).smul
          (hN.comp p planeCLM.hasFDerivAt))
    refine h1.congr_fderiv ?_
    ext <;> simp [hp]
  have hli : LinearIndependent ℝ ![fderiv ℝ Δ (planeCLM p) 1, fderiv ℝ Δ (planeCLM p) Complex.I] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      rw [← map_smul, ← map_smul, ← map_add] at e
      have e' := hinj (e.trans (map_zero _).symm)
      exact ⟨by simpa using congrArg Complex.re e', by simpa using congrArg Complex.im e'⟩
  have hpos := TangleB.dotL_cross_self_pos hli
  rw [h.fderiv, ← RibbonGraphB.det3_eq_det]
  have e1 : planeCLM (1, 0, 0) = 1 := rfl
  have e2 : planeCLM (0, 1, 0) = Complex.I := rfl
  have e3 : planeCLM (0, 0, 1) = 0 := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply, e1, e2, e3, map_zero,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', zero_smul, add_zero,
    one_smul, zero_add, diskNormal]
  rw [TangleB.dotL_apply] at hpos
  refine hpos.trans_eq ?_
  simp only [RibbonGraphB.det3, TangleB.cross]
  ring

/-- The flat closed unit disk in space. -/
def flatDisk : Set (ℝ × ℝ × ℝ) :=
  (fun w : ℂ => (w.re, w.im, (0 : ℝ))) '' closedBall 0 1

theorem isCompact_flatDisk : IsCompact flatDisk :=
  (isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)

theorem smul_mem_flatDisk {p : ℝ × ℝ × ℝ} (hp : p ∈ flatDisk) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r • p ∈ flatDisk := by
  obtain ⟨w, hw, rfl⟩ := hp
  refine ⟨r • w, ?_, by simp⟩
  rw [mem_closedBall_zero_iff] at hw ⊢
  rw [norm_smul, Real.norm_of_nonneg hr.1]
  exact mul_le_one₀ hr.2 (norm_nonneg w) hw

/-- A smooth map that embeds a compact set with bijective differentials embeds a neighbourhood. -/
theorem exists_isOpen_embedded {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K O : Set (ℝ × ℝ × ℝ)}
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hO : IsOpen O) (hinj : InjOn f K) (hKO : MapsTo f K O)
    (hdet : ∀ p ∈ K, LinearMap.det (fderiv ℝ f p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ≠ 0) :
    ∃ Ω, IsOpen Ω ∧ K ⊆ Ω ∧ InjOn f Ω ∧ MapsTo f Ω O ∧ ∀ p ∈ Ω, Bijective (fderiv ℝ f p) := by
  have hbij : ∀ p, (fderiv ℝ f p).det ≠ 0 → Bijective (fderiv ℝ f p) := fun p h =>
    ((fderiv ℝ f p).toContinuousLinearEquivOfDetNeZero h).bijective
  obtain ⟨t, ht, hinjt⟩ := hinj.exists_mem_nhdsSet hK (fun p _ => hf.continuous.continuousAt)
    fun p hp => by
      have hc : ContDiffAt ℝ ∞ f p := hf.contDiffAt
      have he : HasFDerivAt f ((fderiv ℝ f p).toContinuousLinearEquivOfDetNeZero (hdet p hp) :
          (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p := (hf.differentiable (by simp) p).hasFDerivAt
      exact ⟨_, (OpenPartialHomeomorph.open_source _).mem_nhds
        (hc.mem_toOpenPartialHomeomorph_source he (by simp)),
        (hc.toOpenPartialHomeomorph f he (by simp)).injOn⟩
  have hcd : Continuous fun p => (fderiv ℝ f p).det :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))
  obtain ⟨Ω, hΩ, hKΩ, h⟩ := mem_nhdsSet_iff_exists.1 (inter_mem ht (inter_mem
    ((hO.preimage hf.continuous).mem_nhdsSet.2 hKO)
    ((isOpen_ne_fun hcd continuous_const).mem_nhdsSet.2 hdet)))
  exact ⟨Ω, hΩ, hKΩ, hinjt.mono fun p hp => (h hp).1, fun p hp => (h hp).2.1,
    fun p hp => hbij p (h hp).2.2⟩

/-- Disjoint compact sets in an open set have disjoint neighbourhoods in this set: the points that
are nearer to one of them than to the others. -/
theorem exists_isOpen_disjoint {ι X : Type*} [Finite ι] [PseudoMetricSpace X] {K : ι → Set X}
    {O : Set X} (hO : IsOpen O) (hK : ∀ i, IsClosed (K i)) (hne : ∀ i, (K i).Nonempty)
    (hd : Pairwise (Disjoint on K)) (hKO : ∀ i, K i ⊆ O) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ U i ⊆ O) ∧ Pairwise (Disjoint on U) := by
  refine ⟨fun i => O ∩ ⋂ j ∈ {j | j ≠ i}, {p | infDist p (K i) < infDist p (K j)},
    fun i => ⟨hO.inter ((toFinite _).isOpen_biInter fun j _ =>
      isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)), fun p hp =>
        ⟨hKO i hp, mem_iInter₂.2 fun j hj => ?_⟩, inter_subset_left⟩,
    fun i j hij => disjoint_left.2 fun p hi hj => lt_asymm (a := infDist p (K i))
      (b := infDist p (K j)) (mem_iInter₂.1 hi.2 j hij.symm) (mem_iInter₂.1 hj.2 i hij)⟩
  rw [mem_ofPred_eq, infDist_zero_of_mem hp]
  exact ((hK j).notMem_iff_infDist_pos (hne j)).1 fun h => disjoint_left.1 (hd hj) h hp

/-- An embedded star-shaped set becomes small and straight inside an open set that contains it. -/
theorem exists_isSupportedFamily_homothety {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K O : Set (ℝ × ℝ × ℝ)}
    {c : ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hK : IsCompact K) (hc : c ∈ K) (hs : StarConvex ℝ c K)
    (hinj : InjOn Φ K)
    (hdet : ∀ p ∈ K, 0 < LinearMap.det (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))
    (hO : IsOpen O) (hKO : MapsTo Φ K O) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ε : ℝ), Manifold.IsSupportedFamily O Θ ∧ 0 < ε ∧
      ∀ᶠ p in 𝓝ˢ K, Θ 1 (Φ p) = Φ c + ε • (p - c) := by
  obtain ⟨Ω, hΩ, hKΩ, hΩinj, hΩO, hΩbij⟩ := exists_isOpen_embedded hΦ hK hO hinj hKO
    fun p hp => (hdet p hp).ne'
  -- the germ at the centre is straightened
  obtain ⟨G, hG, hG1⟩ := RibbonGraphB.exists_straighten_germ hΩ (hKΩ hc) hΦ.contDiffOn
    (hdet c hc) hO (hΩO (hKΩ hc))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hG1
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 c
  obtain ⟨ε, ⟨hε0, hε1⟩, hερ⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, ε * r ≤ ρ :=
    ⟨min (ρ / r) 1, ⟨by positivity, min_le_right _ _⟩,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans_eq (div_mul_cancel₀ _ hr.ne')⟩
  -- the set is contracted
  let g : ℝ → ℝ := fun s => 1 - s * (1 - ε)
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (0 : ℝ) 1 ∧ g s ≠ 0 := fun s hs => by
    have h1 : ε ≤ g s := by simp only [g]; nlinarith [hs.1, hs.2]
    have h2 : g s ≤ 1 := by simp only [g]; nlinarith [hs.1, hs.2]
    exact ⟨⟨hε0.le.trans h1, h2⟩, (hε0.trans_le h1).ne'⟩
  have hgd : ∀ s p, fderiv ℝ (fun p : ℝ × ℝ × ℝ => c + g s • (p - c)) p =
      g s • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun s p =>
    ((((hasFDerivAt_id p).sub_const c).const_smul (g s)).const_add c).fderiv
  obtain ⟨C, τ, hC, -, -, -, hτ1, -, hCτ⟩ := Manifold.exists_supportedFamily_extending
    hK isOpen_univ (subset_univ _) (f := fun s p => c + g s • (p - c)) (O := Ω) (V := ∅)
    (by simp only [g]; fun_prop) (fun p _ => by simp [g]) hΩ isOpen_empty (by simp)
    (fun s hs => ((add_right_injective c).comp ((smul_right_injective _ (hg s hs).2).comp
      (sub_left_injective (b := c)))).injOn) (fun s hs p _ => by
      rw [hgd]
      exact ⟨smul_right_injective _ (hg s hs).2, fun q => ⟨(g s)⁻¹ • q,
        smul_inv_smul₀ (hg s hs).2 q⟩⟩)
    fun s hs' p hp => Or.inl (hKΩ (hs.add_smul_sub_mem hp (hg s hs').1.1 (hg s hs').1.2))
  obtain ⟨R, hR, hRC⟩ := hC.exists_conj hΩ hΦ.contDiffOn hΩinj hΩbij
  refine ⟨fun t p => G t (R t p), ε, hG.comp (hR.mono hΩO.image_subset), hε0, ?_⟩
  filter_upwards [hCτ, hΩ.mem_nhdsSet.2 hKΩ, isOpen_ball.mem_nhdsSet.2 hKr] with p hp hpΩ hpr
  rw [hRC 1 p hpΩ, hp 1, hτ1]
  simp only [g, one_mul, sub_sub_cancel]
  rw [hball _ ?_, add_sub_cancel_left]
  rw [mem_ball_iff_norm] at hpr ⊢
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le]
  exact (mul_lt_mul_of_pos_left hpr hε0).trans_le hερ

/-- **Embedded star-shaped sets become small and straight**: an isotopy with compact support in an
open set carries disjoint embeddings of a star-shaped set in this set to homotheties. -/
theorem exists_isSupportedFamily_homotheties {ι : Type*} [Finite ι]
    {Φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K O : Set (ℝ × ℝ × ℝ)} {c : ℝ × ℝ × ℝ} (hO : IsOpen O)
    (hK : IsCompact K) (hc : c ∈ K) (hs : StarConvex ℝ c K) (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i))
    (hinj : ∀ i j, ∀ p ∈ K, ∀ q ∈ K, Φ i p = Φ j q → i = j ∧ p = q)
    (hdet : ∀ i, ∀ p ∈ K, 0 < LinearMap.det (fderiv ℝ (Φ i) p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))
    (hKO : ∀ i, MapsTo (Φ i) K O) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ε : ι → ℝ), Manifold.IsSupportedFamily O Θ ∧
      ∀ i, 0 < ε i ∧ ∀ᶠ p in 𝓝ˢ K, Θ 1 (Φ i p) = Φ i c + ε i • (p - c) := by
  obtain ⟨U, hU, hUd⟩ := exists_isOpen_disjoint (K := fun i => Φ i '' K) hO
    (fun i => (hK.image (hΦ i).continuous).isClosed) (fun i => ⟨_, mem_image_of_mem _ hc⟩)
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
      exact hij (hinj i j p hp q hq h.symm).1))
    (fun i => (hKO i).image_subset)
  have hKU : ∀ i, MapsTo (Φ i) K (U i) := fun i p hp => (hU i).2.1 (mem_image_of_mem _ hp)
  choose Θ ε hΘ hε hΘε using fun i => exists_isSupportedFamily_homothety (hΦ i) hK hc hs
    (fun p hp q hq h => (hinj i i p hp q hq h).2) (hdet i) (hU i).1 (hKU i)
  obtain ⟨Θ', hΘ', h⟩ := Manifold.exists_supportedFamily_iUnion hUd hΘ
  refine ⟨Θ', ε, hΘ'.mono (iUnion_subset fun i => (hU i).2.2), fun i => ⟨hε i, ?_⟩⟩
  filter_upwards [hΘε i, ((hU i).1.preimage (hΦ i).continuous).mem_nhdsSet.2 (hKU i)] with p h1 h2
  rw [h i 1 _ h2, h1]

/-- **Disjoint disks become flat**: an isotopy with compact support in an open set carries disjoint
disks in this set to flat round horizontal ones. -/
theorem exists_isSupportedFamily_flatDisks {m : ℕ} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hΔ : ∀ i, ContDiff ℝ ∞ (Δ i))
    (hinj : ∀ i j, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) 1,
      Δ i w = Δ j w' → i = j ∧ w = w')
    (hder : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ (Δ i) w) ∧ Δ i w ∈ O) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ε : Fin m → ℝ), Manifold.IsSupportedFamily O Θ ∧
      ∀ i, 0 < ε i ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
        Θ 1 (Δ i w) = Δ i 0 + ε i • (w.re, w.im, 0) := by
  have hj : ∀ i, ∀ w : ℂ, diskTube (Δ i) (w.re, w.im, 0) = Δ i w := fun i w => by
    simp [diskTube, planeCLM_apply]
  have hdet : ∀ i, ∀ p ∈ flatDisk,
      0 < LinearMap.det (fderiv ℝ (diskTube (Δ i)) p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
    rintro i _ ⟨w, hw, rfl⟩
    exact det_fderiv_diskTube_pos (hΔ i) rfl (hder i w hw).1
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ flatDisk := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨Θ, ε, hΘ, h⟩ := exists_isSupportedFamily_homotheties hO isCompact_flatDisk h0
    (starConvex_zero_iff.2 fun p hp r hr hr' => smul_mem_flatDisk hp ⟨hr, hr'⟩)
    (fun i => contDiff_diskTube (hΔ i)) (by
      rintro i j _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
      rw [hj, hj] at h
      obtain ⟨rfl, rfl⟩ := hinj i j w hw w' hw' h
      exact ⟨rfl, rfl⟩) hdet (by
      rintro i _ ⟨w, hw, rfl⟩
      rw [hj]
      exact (hder i w hw).2)
  refine ⟨Θ, ε, hΘ, fun i => ⟨(h i).1, fun w hw => ?_⟩⟩
  have h1 := (h i).2.self_of_nhdsSet _ ⟨w, hw, rfl⟩
  have h2 : diskTube (Δ i) 0 = Δ i 0 := hj i 0
  rwa [hj, h2, sub_zero] at h1

end Kirby

end
