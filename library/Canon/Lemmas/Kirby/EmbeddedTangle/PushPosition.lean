/-
Kirby tangles before and after an arc is pushed through a disk.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ArcIsotopy
import Canon.Lemmas.Kirby.EmbeddedTangle.LevelSlab
import Canon.Lemmas.Kirby.EmbeddedTangle.ParallelDisk
import Canon.Lemmas.Kirby.EmbeddedTangle.Rim

/-!
# Pushing an arc through a disk

When an arc of a Kirby tangle is pushed through a disk, the two Kirby tangles can be moved to one
framed tangle with two different systems of disks: these differ in one disk, which is replaced by a
parallel one at another height.

## Main results

* `Kirby.CubeTangle.IsPush.exists_isSupportedFamily`: the arcs are moved to the same place.
* `Kirby.CubeTangle.IsPush.exists_isInLevels`: pushes in level position.
-/

open Filter Function Manifold Metric Set TangleB Topology
open RibbonGraphB (discCoords)
open scoped ContDiff

noncomputable section

namespace Kirby

/-- An isotopy of the box carries every framed tangle, with its half planes, to a framed tangle. -/
theorem exists_halfPlanes_eq {a c : ℕ} {T : FramedTangleB a c} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily (openBox T.width T.height) Θ) :
    ∃ T₁ : FramedTangleB a c, Carries Θ T.toTangleB T₁.toTangleB ∧
      T₁.framing = pushPair (Θ 1) '' T.framing ∧ pushPair (Θ 1) '' halfPlanes T = halfPlanes T₁ ∧
        T₁.carrier = Θ 1 '' T.carrier := by
  obtain ⟨T₁, hT, hf⟩ := exists_framedCarries hΘ
  refine ⟨T₁, hT, hf, image_halfPlanes (hΘ.bijective 1).1 hT.orientedCarrier_eq.symm hf.symm, ?_⟩
  rw [← image_fst_orientedCarrier, hT.orientedCarrier_eq, image_image, ← image_fst_orientedCarrier,
    image_image]
  rfl

namespace CubeTangle

variable {X Y : Finset ℝ} {K K' : CubeTangle X Y} {p : ℝ × ℝ → ℝ × ℝ × ℝ} {f g h : ℝ → ℝ}
  {Θ Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Two Kirby tangles which differ in an arc in a piece of a surface have the same half planes after
these arcs have been moved to the same place. -/
theorem pushPair_image_halfPlanes_eq
    (hA : K.AgreeOutside K' p (Icc (-1) 1) (graphOver 1 f) (graphOver 1 g))
    (hΘ : IsSupportedFamily (openBox 1 1) Θ) (hΘ' : IsSupportedFamily (openBox 1 1) Θ')
    (he : ∀ x ∈ Icc (-1 : ℝ) 1, Θ 1 (p (x, f x)) = p (x, h x))
    (he' : ∀ x ∈ Icc (-1 : ℝ) 1, Θ' 1 (p (x, g x)) = p (x, h x))
    (hid : ∀ q ∈ K.undotted, q ∉ p '' Icc (-1) 1 → Θ 1 q = q)
    (hid' : ∀ q ∈ K'.undotted, q ∉ p '' Icc (-1) 1 → Θ' 1 q = q)
    (hd : ∀ q ∈ K.undotted, fderiv ℝ (Θ 1) q (0, 1, 0) = (0, 1, 0))
    (hd' : ∀ q ∈ K'.undotted, fderiv ℝ (Θ' 1) q (0, 1, 0) = (0, 1, 0)) :
    pushPair (Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB =
      pushPair (Θ' 1) '' halfPlanes K'.toKirbyTangle.toFramedTangleB := by
  have key : ∀ {K : CubeTangle X Y} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ},
      K.undotted ∩ p '' Icc (-1) 1 = p '' graphOver 1 f → IsSupportedFamily (openBox 1 1) Θ →
      (∀ x ∈ Icc (-1 : ℝ) 1, Θ 1 (p (x, f x)) = p (x, h x)) →
      (∀ q ∈ K.undotted, q ∉ p '' Icc (-1) 1 → Θ 1 q = q) →
      (∀ q ∈ K.undotted, fderiv ℝ (Θ 1) q (0, 1, 0) = (0, 1, 0)) →
      ∃ (a c : ℕ) (T : FramedTangleB a c), T.width = 1 ∧ T.height = 1 ∧
        pushPair (Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB = halfPlanes T ∧
        T.carrier = K.undotted \ p '' Icc (-1) 1 ∪ p '' graphOver 1 h ∧
        ∀ q ∈ T.carrier, (q, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ halfPlanes T := by
    intro K Θ f hK hΘ he hid hd
    obtain ⟨T, hT, -, hp, hc⟩ := exists_halfPlanes_eq (T := K.toKirbyTangle.toFramedTangleB)
      (Θ := Θ) (by rwa [K.width_eq, K.height_eq])
    refine ⟨_, _, T, hT.width_eq.trans K.width_eq, hT.height_eq.trans K.height_eq, hp, ?_,
      fun q hq => ?_⟩
    · rw [hc]
      have h1 : K.toKirbyTangle.carrier = K.undotted \ p '' Icc (-1) 1 ∪ p '' graphOver 1 f := by
        rw [← hK]
        exact (sdiff_union_inter _ _).symm
      rw [h1, image_union]
      congr 1
      · exact (image_congr fun q hq => hid q hq.1 hq.2).trans (image_id _)
      · simp only [graphOver, image_image]
        exact image_congr he
    · rw [hc] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      rw [← hp]
      refine ⟨_, mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hq, Prod.ext rfl ?_⟩
      have h1 : ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = -(0, 1, 0) := by simp
      show fderiv ℝ (Θ 1) q (0, -1, 0) = (0, -1, 0)
      rw [h1, map_neg, hd q hq]
  obtain ⟨h1, h2, h3⟩ := hA
  obtain ⟨_, _, T, hw, hh, hp, hc, hv⟩ := key h2 hΘ he hid hd
  obtain ⟨_, _, T', hw', hh', hp', hc', hv'⟩ := key h3 hΘ' he' hid' hd'
  have h4 : T.carrier = T'.carrier := by rw [hc, hc', h1]
  rw [hp, hp']
  exact halfPlanes_eq_of_carrier_eq (hw.trans hw'.symm) (hh.trans hh'.symm) h4 fun q hq =>
    ⟨_, hv q hq, hv' q (h4 ▸ hq)⟩

/-- The points of a disk which do not lie on the dotted unknots are carried to inner points of a
flat disk. -/
theorem exists_mem_ball_of_notMem_dotted {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hi : Injective φ) (hd : ∀ p, Injective (fderiv ℝ φ p)) {Δ : Set (ℝ × ℝ × ℝ)}
    (hΔ : Δ ∈ K.disks) {H r : ℝ} (hr : 0 < r) {x : ℂ}
    (e : φ '' Δ = (fun u => discCoords (H, u)) '' closedBall x r) {q : ℝ × ℝ × ℝ} (hq : q ∈ Δ)
    (hq' : q ∉ K.dotted) : ∃ u ∈ ball x r, φ q = discCoords (H, u) := by
  obtain ⟨i, rfl⟩ := hΔ
  obtain ⟨w, hw, rfl⟩ := hq
  have hw' : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).lt_of_ne fun h =>
    hq' (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h)⟩)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hf : IsDiskEmbedding fun w : ℂ => discCoords (H, x + r * w) := by
    have hc : ContDiff ℝ ∞ fun w : ℂ => (H, x + r * w) := by fun_prop
    refine ⟨discCoords.contDiff.comp hc, fun v _ w _ h => ?_, fun w _ v v' h => ?_⟩
    · have h1 := congrArg Prod.snd (discCoords.injective h)
      exact mul_left_cancel₀ hr' (add_left_cancel h1)
    · have h1 : HasFDerivAt (fun w : ℂ => discCoords (H, x + r * w))
          ((discCoords : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ).comp
            ((0 : ℂ →L[ℝ] ℝ).prod ((r : ℂ) • ContinuousLinearMap.id ℝ ℂ))) w := by
        refine discCoords.hasFDerivAt.comp w ((hasFDerivAt_const _ _).prodMk ?_)
        exact ((hasFDerivAt_id w).const_smul (r : ℂ)).const_add x
      rw [h1.fderiv] at h
      exact mul_left_cancel₀ hr' (congrArg Prod.snd (discCoords.injective h))
  have h0 : (fun w : ℂ => discCoords (H, x + r * w)) '' closedBall 0 1 =
      (fun u => discCoords (H, u)) '' closedBall x r := by
    rw [← affinity_unitClosedBall hr.le x]
    ext y
    simp [mem_vadd_set, mem_smul_set]
  obtain ⟨w', hw₁, e'⟩ := (e.trans h0.symm).subset (mem_image_of_mem φ (mem_image_of_mem _ hw))
  have h1 := hf.norm_lt_one ((K.isDiskEmbedding i).comp hφ hi hd)
    (by rw [image_comp, h0, ← e]) hw' hw₁ e'.symm
  refine ⟨x + r * w', ?_, e'.symm⟩
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  nlinarith

/-- **Moving two arcs to the same place.**  An arc of `K` is pushed through a disk, which gives
`K'`, and the isotopy `Φ` makes the disks flat.  Then the two arcs are moved to the same place over
one of the disks and close to it.  The isotopy of `K` moves no disk.  The one of `K'` moves only
this disk, and it fixes a parallel one. -/
theorem IsPush.exists_isSupportedFamily (h : K.IsPush K') {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : IsSupportedFamily (openBox 1 1) Φ) {ι : Type*} {H x r : ι → ℝ} (hH : Injective H)
    (hr : ∀ i, 0 < r i)
    (hD : (Φ 1 '' ·) '' K'.disks = range fun i => levelDisk (H i) (x i) (r i)) :
    ∃ i, ∀ δ > 0, ∃ (z : ℝ) (A : Set (ℝ × ℝ × ℝ)) (Θ R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      (z ≠ H i ∧ |z - H i| < δ) ∧ (IsCompact A ∧
        ∀ q ∈ A, |q.1 - x i| < r i ∧ |q.2.2 - H i| < |z - H i| ∧ q.2.2 ≠ H i) ∧
      (IsSupportedFamily (openBox 1 1) Θ ∧ (Θ 1 '' ·) '' K.disks = (Φ 1 '' ·) '' K'.disks) ∧
      (IsSupportedFamily (openBox 1 1) R ∧ (∀ q ∈ levelDisk z (x i) (r i), R 1 q = q) ∧
        (∀ k ≠ i, ∀ q ∈ levelDisk (H k) (x k) (r k), R 1 q = q) ∧
        ∀ q ∈ K'.undotted, R 1 (Φ 1 q) ∈ A ∨ ∀ᶠ y in 𝓝 (Φ 1 q), R 1 y = y) ∧
      pushPair (Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB =
        pushPair (R 1) '' (pushPair (Φ 1) '' halfPlanes K'.toKirbyTangle.toFramedTangleB) := by
  obtain ⟨p, f, g, Δ, hΔ, hp, hd, hdot, hpΔ, hpd, hf, hg, hfg, hfgI, -, hA⟩ := h
  obtain ⟨hps, hpi, hpm, -⟩ := id hp
  have hΦi := (hΦ.bijective 1).1
  obtain ⟨i, hi⟩ : Φ 1 '' Δ ∈ range fun i => levelDisk (H i) (x i) (r i) :=
    hD ▸ mem_image_of_mem _ (hd ▸ hΔ)
  have hmem : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (s, t) ∈ Icc (-1 : ℝ × ℝ) 1 :=
    fun s hs t ht => ⟨⟨hs.1, ht.1⟩, hs.2, ht.2⟩
  -- the piece meets the disk in a segment
  have hp0 : ∀ q ∈ Icc (-1 : ℝ × ℝ) 1, p q ∈ Δ → q.2 = 0 := fun q hq hqΔ => by
    obtain ⟨q', hq', e⟩ := hpΔ.subset ⟨mem_image_of_mem p hq, hqΔ⟩
    rw [← hpi hq'.1 hq e]
    exact hq'.2
  have hseg : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ u ∈ ball (x i : ℂ) (r i), (Φ 1 ∘ p) (s, 0) =
      discCoords (H i, u) := fun s hs => by
    have hs0 := hmem s hs 0 (by norm_num)
    exact exists_mem_ball_of_notMem_dotted (hΦ.contDiff 1) hΦi
      (fun q => (hΦ.bijective_fderiv 1 q).1) hΔ (hr i) hi.symm
      (hpΔ.symm.subset ⟨_, ⟨hs0, rfl⟩, rfl⟩).2 (disjoint_right.1 hdot (mem_image_of_mem p hs0))
  have hoff : ∀ q ∈ Icc (-1 : ℝ × ℝ) 1, q.2 ≠ 0 → ∀ u ∈ closedBall (x i : ℂ) (r i),
      (Φ 1 ∘ p) q ≠ discCoords (H i, u) := fun q hq hq0 u hu e => by
    obtain ⟨q', hq', e'⟩ := hi.subset ⟨u, hu, rfl⟩
    exact hq0 (hp0 q hq (hΦi (e'.trans e.symm) ▸ hq'))
  -- the arc of the first Kirby tangle keeps a distance from the segment
  obtain ⟨μ, hμ, hfμ⟩ : ∃ μ > 0, ∀ s ∈ Icc (-1 : ℝ) 1, f s ≤ -μ := by
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) hf.continuous.continuousOn
    exact ⟨-f s, neg_pos.2 (hfgI s hs).1.2, fun s' hs' => by simpa using hmax hs'⟩
  refine ⟨i, fun δ hδ => ?_⟩
  obtain ⟨z, τ, hz, hzδ, hτ, hP⟩ := exists_parallel_disk ((hΦ.contDiff 1).continuous.comp
    hps.continuous) hseg hoff hδ hμ
  -- the new place of the arcs
  obtain ⟨h, J, hh, hJ, hJI, hJg, hJτ, hJh⟩ := exists_cut_off hg hτ.1 fun s hs hs' => by
    rw [← hfg s hs']
    linarith [hfμ s hs, hτ.2]
  have hI1 : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hJ1 : J ⊆ Icc (-1) 1 := (hJI.trans hI1).trans Ioo_subset_Icc_self
  have hhI : ∀ s ∈ Icc (-1 : ℝ) 1, h s ∈ Ioo (-1) 0 := fun s hs => by
    by_cases hsJ : s ∈ J
    · obtain ⟨h1, h2⟩ := (hJh s hsJ).2
      exact ⟨by linarith [hfμ s hs, (hfgI s hs).1.1, hτ.2], by linarith [hτ.1]⟩
    · rw [hJg s hsJ]
      exact ⟨(hfgI s hs).2.1, by linarith [hJτ s hs hsJ, hτ.1]⟩
  have hI0 : Ioo (-1 : ℝ) 0 ⊆ Icc (-1) 1 := fun s hs => ⟨hs.1.le, by linarith [hs.2]⟩
  have hcl : ∀ 𝒟 ⊆ K.disks, IsOpen (⋃₀ 𝒟)ᶜ := fun 𝒟 h𝒟 => by
    rw [sUnion_eq_biUnion]
    exact (((finite_range _).subset h𝒟).isClosed_biUnion fun Δ' h' =>
      (isCompact_of_mem_disks (h𝒟 h')).isClosed).isOpen_compl
  obtain ⟨Θ₀, hΘ₀, hΘ₀e, hΘ₀i, hΘ₀d⟩ := exists_isSupportedFamily_arc hp hf hh hA.2.1
    (fun s hs => ⟨hI0 (hfgI s hs).1, hI0 (hhI s hs)⟩) isClosed_Icc hI1 (fun s hs => by
      rw [hJg s fun h' => hs (hJI h')]
      exact hfg s (by
        by_contra! h'
        exact hs (abs_le.1 h'.le))) (hcl K.disks Subset.rfl) fun q hq => by
      rintro ⟨Δ', hΔ', hqΔ⟩
      have hq1 := Ioo_subset_Icc_self (hI1 hq.1)
      have h1 : q.2 ∈ Ioo (-1) 0 := ordConnected_Ioo.uIcc_subset (hfgI _ hq1).1 (hhI _ hq1) hq.2
      have hq' : q ∈ Icc (-1 : ℝ × ℝ) 1 := hmem _ hq1 _ (hI0 h1)
      by_cases e : Δ' = Δ
      · exact h1.2.ne (hp0 q hq' (e ▸ hqΔ))
      · exact disjoint_left.1 (hpd Δ' hΔ' e) hqΔ (mem_image_of_mem p hq')
  let O : Set (ℝ × ℝ × ℝ) := (⋃₀ (K.disks \ {Δ}))ᶜ ∩ (Φ 1 ⁻¹' levelDisk z (x i) (r i))ᶜ
  have hO : IsOpen O := by
    refine (hcl _ sdiff_subset).inter (IsClosed.preimage (hΦ.contDiff 1).continuous ?_).isOpen_compl
    exact ((isCompact_closedBall _ _).image (by fun_prop)).isClosed
  obtain ⟨G, hG, hGe, hGi, hGd⟩ := exists_isSupportedFamily_arc hp hg hh hA.2.2
    (fun s hs => ⟨Ioo_subset_Icc_self (hfgI s hs).2, hI0 (hhI s hs)⟩) hJ (hJI.trans hI1)
    (fun s hs => (hJg s hs).symm) hO fun q hq => by
      have hq1 := hJ1 hq.1
      obtain ⟨h1, h2⟩ : q.2 ∈ Icc (-τ) 1 := ordConnected_Icc.uIcc_subset
        ⟨(hJh _ hq.1).1, (hfgI _ hq1).2.2.le⟩
        ⟨(hJh _ hq.1).2.1, by linarith [(hhI _ hq1).2]⟩ hq.2
      have hq' : q ∈ Icc (-1 : ℝ × ℝ) 1 := hmem _ hq1 _
        ⟨by linarith [hτ.2, hfμ _ hq1, (hfgI _ hq1).1.1], h2⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨Δ', hΔ', hqΔ⟩
        exact disjoint_left.1 (hpd Δ' hΔ'.1 hΔ'.2) hqΔ (mem_image_of_mem p hq')
      · rintro ⟨u, hu, e⟩
        exact (hP _ hq1).2 _ ⟨h1, h2⟩ u hu e.symm
  -- the second isotopy, after the disks have become flat
  obtain ⟨R, hR, hRG⟩ := hG.exists_conj (hO.inter (isOpen_openBox 1 1))
    (hΦ.contDiff 1).contDiffOn hΦi.injOn fun y _ => hΦ.bijective_fderiv 1 y
  have hRΦ : ∀ y, R 1 (Φ 1 y) = Φ 1 (G 1 y) := fun y => by
    by_cases hy : y ∈ O ∩ openBox 1 1
    · exact hRG 1 y hy
    · rw [hG.eq_of_notMem 1 hy, hR.eq_of_notMem 1 fun h' => hy (hΦi.mem_set_image.1 h')]
  refine ⟨z, (fun s => Φ 1 (p (s, h s))) '' J, fun t q => Φ t (Θ₀ t q), R, ⟨hz, hzδ⟩, ⟨?_, ?_⟩,
    ⟨hΦ.comp (hΘ₀.mono inter_subset_right), ?_⟩, ⟨hR.mono (image_subset_iff.2 fun y hy =>
      hΦ.mapsTo 1 hy.2), fun q hq => hR.eq_of_notMem 1 ?_, fun k hk q hq => hR.eq_of_notMem 1 ?_,
      fun q hq => ?_⟩, ?_⟩
  · exact (isCompact_Icc.of_isClosed_subset hJ hJI).image ((hΦ.contDiff 1).continuous.comp
      (hps.continuous.comp (continuous_id.prodMk hh.continuous)))
  · rintro _ ⟨s, hs, rfl⟩
    have h3 := hhI s (hJ1 hs)
    have h4 := hmem s (hJ1 hs) _ (hI0 h3)
    obtain ⟨h5, h6⟩ := (hP s (hJ1 hs)).1 (h s) ⟨(hJh s hs).2.1, h3.2.le⟩
    have h7 := hoff _ h4 h3.2.ne
    obtain ⟨⟨y, u⟩, e⟩ := discCoords.surjective (Φ 1 (p (s, h s)))
    simp only [comp_apply, ← e, ContinuousLinearEquiv.symm_apply_apply] at h5
    simp only [comp_apply, ← e, RibbonGraphB.discCoords_apply] at h6 h7 ⊢
    refine ⟨?_, h6.trans (half_lt_self (abs_pos.2 (sub_ne_zero.2 hz))), ?_⟩
    · simpa using (Complex.abs_re_le_norm (u - x i)).trans_lt (mem_ball_iff_norm.1 h5)
    · rintro rfl
      exact h7 u (ball_subset_closedBall h5) rfl
  · rw [hd]
    refine image_congr fun Δ' hΔ' => image_congr fun q hq => congrArg (Φ 1) ?_
    exact hΘ₀.eq_of_notMem 1 fun h' => h'.1 ⟨Δ', hΔ', hq⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy.1.2 hq
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨Δ', hΔ', e⟩ := hD.symm.subset (mem_range_self k)
    obtain ⟨y', hy', e'⟩ := e.symm.subset hq
    obtain rfl := hΦi e'
    refine hy.1.1 ⟨Δ', ⟨hd ▸ hΔ', ?_⟩, hy'⟩
    rintro rfl
    exact hk (hH ((snd_snd_of_mem_levelDisk hq).symm.trans
      (snd_snd_of_mem_levelDisk (hi.symm.subset ⟨_, hy', rfl⟩))))
  · by_cases hqJ : q ∈ (fun s => p (s, g s)) '' J
    · obtain ⟨s, hs, rfl⟩ := hqJ
      exact Or.inl ⟨s, hs, by simp only [hRΦ, hGe s (hJ1 hs)]⟩
    · right
      obtain ⟨Φ', hΦ', hinv⟩ := hΦ.exists_inverse
      have h1 := (hΦ'.contDiff 1).continuous.tendsto (Φ 1 q)
      rw [(hinv 1 q).1] at h1
      filter_upwards [h1.eventually (hGi q hq hqJ)] with y hy
      have h2 := hRΦ (Φ' 1 y)
      rwa [hy, id, (hinv 1 y).2] at h2
  · have hd1 : ∀ {U : Set (ℝ × ℝ × ℝ)} {F : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, IsSupportedFamily U F →
        Differentiable ℝ (F 1) := fun h => (h.contDiff 1).differentiable (by simp)
    have h1 : pushPair (Θ₀ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB =
        pushPair (G 1) '' halfPlanes K'.toKirbyTangle.toFramedTangleB := by
      refine pushPair_image_halfPlanes_eq hA (hΘ₀.mono inter_subset_right)
        (hG.mono inter_subset_right) hΘ₀e hGe (fun q hq hqp => ?_) (fun q hq hqp => ?_) hΘ₀d hGd
      · refine (hΘ₀i q hq ?_).self_of_nhds
        rintro ⟨s, hs, rfl⟩
        have hs' := Ioo_subset_Icc_self (hI1 hs)
        exact hqp ⟨_, hmem s hs' _ (hI0 (hfgI s hs').1), rfl⟩
      · refine (hGi q hq ?_).self_of_nhds
        rintro ⟨s, hs, rfl⟩
        exact hqp ⟨_, hmem s (hJ1 hs) _ (Ioo_subset_Icc_self (hfgI s (hJ1 hs)).2), rfl⟩
    have h2 : pushPair (Φ 1) ∘ pushPair (G 1) = pushPair (R 1) ∘ pushPair (Φ 1) := by
      rw [← pushPair_comp (hd1 hG) (hd1 hΦ), ← pushPair_comp (hd1 hΦ) (hd1 hR)]
      exact congrArg pushPair (funext fun y => (hRΦ y).symm)
    have h3 : pushPair (fun q => Φ 1 (Θ₀ 1 q)) = pushPair (Φ 1) ∘ pushPair (Θ₀ 1) :=
      pushPair_comp (hd1 hΘ₀) (hd1 hΦ)
    rw [h3, image_comp, h1, ← image_comp, h2, image_comp]

/-- **Pushes in level position.**  An arc of `K` is pushed through a disk, which gives `K'`.  Then
both Kirby tangles are moved to one framed tangle in level position.  Their disks become the same,
except for one disk of each: these two lie one above the other, and between them the tangle does not
meet the cylinder over their rims. -/
theorem IsPush.exists_isInLevels (h : K.IsPush K') :
    ∃ (a c m : ℕ) (T : FramedTangleB a c) (H x r : Option (Fin m) → ℝ) (i : Fin m)
      (Θ Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsInLevels T H x r ∧
      (x none = x (some i) ∧ r none = r (some i)) ∧
      (∀ k ≠ i, H (some k) ∉ uIcc (H (some i)) (H none)) ∧
      (∀ p ∈ T.carrier, p.2.2 ∈ uIcc (H (some i)) (H none) → |p.1 - x none| ≠ r none) ∧
      (IsSupportedFamily (openBox 1 1) Θ ∧
        pushPair (Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB = halfPlanes T ∧
        (Θ 1 '' ·) '' K.disks = (fun k => levelDisk (H k) (x k) (r k)) '' {none}ᶜ) ∧
      IsSupportedFamily (openBox 1 1) Θ' ∧
        pushPair (Θ' 1) '' halfPlanes K'.toKirbyTangle.toFramedTangleB = halfPlanes T ∧
        (Θ' 1 '' ·) '' K'.disks = (fun k => levelDisk (H k) (x k) (r k)) '' {some i}ᶜ := by
  obtain ⟨a, c, m, T₁, H, x, r, hT₁, hw, hh, Φ, hΦ, ho, hΦp, hΦd⟩ := K'.exists_isInLevels
  rw [K'.width_eq, K'.height_eq] at hΦ
  obtain ⟨i, hi⟩ := h.exists_isSupportedFamily hΦ hT₁.injective
    (fun i => (hT₁.radius_mem i).1.1) hΦd
  obtain ⟨δ, hδ, hs, hW⟩ := hT₁.exists_slab i
  obtain ⟨z, A, Θ, R, ⟨hzi, hzδ⟩, ⟨hA, hAq⟩, ⟨hΘ, hΘd⟩, ⟨hR, hRz, hRk, hRA⟩, hp⟩ := hi δ hδ
  have hI : ∀ y, |y - H i| < δ → y ∈ Ioo (H i - δ) (H i + δ) := fun y hy => by
    have h1 := abs_sub_lt_iff.1 hy
    constructor <;> linarith
  have hz := hI z hzδ
  have hiz : uIcc (H i) z ⊆ Ioo (H i - δ) (H i + δ) :=
    ordConnected_Ioo.uIcc_subset (hI _ (by simpa using hδ)) hz
  obtain ⟨W, hW, hWp, hWd⟩ := hW z hz
  obtain ⟨T, hT, hTf, hTp, -⟩ := exists_halfPlanes_eq (T := T₁) (Θ := R)
    (by rwa [hT₁.width_eq, hT₁.height_eq])
  obtain ⟨hTl, hwall⟩ := hT₁.option_elim hs hz hzi hT hTf hA (by
      rw [← image_fst_orientedCarrier, ← ho]
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact hRA _ (K'.toKirbyTangle.image_fst_orientedCarrier.subset (mem_image_of_mem _ hq)))
    fun q hq => by
      obtain ⟨h1, h2, h3⟩ := hAq q hq
      exact ⟨h1, hI _ (h2.trans hzδ), h3, fun e => h2.ne (e ▸ rfl)⟩
  refine ⟨a, c, m, T, _, _, _, i, Θ, fun t q => R t (W t (Φ t q)), hTl, ⟨rfl, rfl⟩,
    fun k hk h' => (hs _ (hiz h')).2.1 k hk rfl, fun q hq hqz => hwall q hq (hiz hqz),
    ⟨hΘ, by rw [hp, hΦp, hTp], ?_⟩, hR.comp ((hW.mono ?_).comp hΦ), ?_, ?_⟩
  · rw [hΘd, hΦd, ← compl_range_some, compl_compl, ← range_comp]
    rfl
  · rintro _ ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩
    exact discCoords_mem_openBox.2 ⟨hu, (hs y hy).1⟩
  · have hd1 : ∀ {U : Set (ℝ × ℝ × ℝ)} {F : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, IsSupportedFamily U F →
        Differentiable ℝ (F 1) := fun h => (h.contDiff 1).differentiable (by simp)
    have h1 : pushPair (fun q => R 1 (W 1 (Φ 1 q))) =
        pushPair (R 1) ∘ pushPair (W 1) ∘ pushPair (Φ 1) := by
      rw [← pushPair_comp (hd1 hΦ) (hd1 hW), ← pushPair_comp ((hd1 hW).comp (hd1 hΦ)) (hd1 hR)]
      rfl
    rw [h1, image_comp, image_comp, hΦp, hWp, hTp]
  · have h1 : (fun Δ' => (fun q => R 1 (W 1 (Φ 1 q))) '' Δ') '' K'.disks =
        range fun k => R 1 '' (W 1 '' levelDisk (H k) (x k) (r k)) := by
      rw [range_comp' (fun Δ' => R 1 '' (W 1 '' Δ')), ← hΦd, image_image]
      simp only [image_image]
    have h2 : ∀ k ≠ i, R 1 '' (W 1 '' levelDisk (H k) (x k) (r k)) = levelDisk (H k) (x k) (r k) :=
      fun k hk => by
        rw [image_image]
        refine (image_congr fun q hq => ?_).trans (image_id _)
        rw [hW.eq_of_notMem 1, hRk k hk q hq, id]
        rintro ⟨⟨y, u⟩, hu, rfl⟩
        refine (hs y hu.1).2.1 k hk ?_
        rw [← snd_snd_of_mem_levelDisk hq, RibbonGraphB.discCoords_apply]
    have h3 : R 1 '' (W 1 '' levelDisk (H i) (x i) (r i)) = levelDisk z (x i) (r i) := by
      rw [hWd]
      exact (image_congr hRz).trans (image_id _)
    refine h1.trans (Subset.antisymm ?_ ?_)
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k = i
      · exact ⟨none, by simp, hk ▸ h3.symm⟩
      · exact ⟨some k, by simpa using hk, (h2 k hk).symm⟩
    · rintro _ ⟨_ | k, hk, rfl⟩
      · exact ⟨i, h3⟩
      · exact ⟨k, h2 k (by simpa using hk)⟩

end CubeTangle

end Kirby

end
