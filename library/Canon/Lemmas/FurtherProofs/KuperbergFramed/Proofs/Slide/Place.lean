/-
Every handleslide on a surface takes place in a ring.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.FrameExists
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.LINK.Moves.DiscComposition
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.CircleRays
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.ClearRing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.RayCrossings
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlidePicture

/-!
# The place of a handleslide

The pants of a handleslide lie in a disc, in which the circle that stays has a ring with the
standard picture of a slide: the circle before the slide is a line, and the one after it is isotopic
to the line pushed over the disc. The circles of the other system leave the part of the ring where
the line is, cross the kept circle on the other side and are moved onto rays there.

## Main results

* `isSystem_of_isSmoothCircleIsotopy`: a system stays one in an isotopy.
* `exists_isSlidePlace`: the ring and the isotopies.
-/

open Set Metric Function
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy FloerAnalysis.MOV
open HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {w : Set S} {n : ℕ}
  {a b b' γ γ' : Fin n → Circle → S}

/-- A circle of the plane in the domain of a disc is a circle of the surface. -/
theorem isSmoothEmbedding_comp_disc {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) {c : Circle → ℂ}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hO : range c ⊆ O) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ψ ∘ c) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  have hmem : ∀ u, c u ∈ O := fun u => hO (mem_range_self u)
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨fun u => (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hmem u))).comp u (h1 u),
      fun u v huv => h2 (h.injOn (hmem u) (hmem v) huv), fun u => ?_⟩
  rw [mfderiv_comp u (h.mdifferentiableAt (hmem u)) (h1.mdifferentiable (by simp) u)]
  exact (BP.bijective_of_det_ne_zero (h.det_pos _ (hmem u)).ne').1.comp (h3 u)

omit [RiemannSurface S] in
/-- A disc after a disc of the plane. -/
private theorem isDisc_comp {c : ℂ → S} {V O : Set ℂ} {α : ℂ → ℂ} (hc : BP.IsDisc c V)
    (hα : BP.IsDisc α O) : BP.IsDisc (c ∘ α) (O ∩ α ⁻¹' V) :=
  ⟨hα.contMDiffOn.continuousOn.isOpen_inter_preimage hα.isOpen hc.isOpen,
    hc.contMDiffOn.comp (hα.contMDiffOn.mono inter_subset_left) fun _ hz => hz.2,
    fun _ ha _ hb e => hα.injOn ha.1 hb.1 (hc.injOn ha.2 hb.2 e), fun z hz =>
      BP.det_mfderiv_comp_pos (hα.mdifferentiableAt hz.1) (hc.mdifferentiableAt hz.2)
        (hα.det_pos z hz.1) (hc.det_pos _ hz.2)⟩

/-- A system stays one in an isotopy. -/
theorem isSystem_of_isSmoothCircleIsotopy [CompactSpace S] (hw : IsClosed w) (hγ : IsSystem w γ)
    (h : IsSmoothCircleIsotopy w γ γ')
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' i))
    (hdis : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j))) : IsSystem w γ' := by
  obtain ⟨Φ, -, -, -, hfix, hcarry⟩ :=
    BP.exists_diffeotopy_of_isSmoothCircleIsotopy hw isCompact_univ (subset_univ _) h
  have hU : (⋃ i, range (γ' i)) = Φ 1 '' ⋃ i, range (γ i) := by
    rw [← sUnion_range, image_iUnion, ← sUnion_range fun i => Φ 1 '' range (γ i), hcarry]
    rfl
  refine ⟨hemb, hdis, fun i => disjoint_left.2 ?_, ?_⟩
  · intro x hx hxw
    obtain ⟨y, hy, hyx⟩ := hU.subset (mem_iUnion.2 ⟨i, hx⟩)
    obtain rfl : y = x := (Φ 1).injective (hyx.trans (hfix 1 x hxw).symm)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact disjoint_left.1 (hγ.disjoint_avoid k) hk hxw
  · rw [hU, ← image_compl_eq (f := Φ 1) (Φ 1).bijective]
    exact hγ.isPreconnected_compl.image _ (Φ 1).continuous.continuousOn

/-- **Every handleslide takes place in a ring**, after the circles have been moved by isotopies. -/
theorem exists_isSlidePlace [CompactSpace S] (hw : IsClosed w) (ha : IsSystem w a)
    (hb : IsSystem w b) (hb' : IsSystem w b') (hs : IsSmoothHandleslide w b b') :
    ∃ (a₁ b₁ b₁' : Fin n → Circle → S) (m j : Fin n) (κ : ℂ → S),
      IsSystem w a₁ ∧ IsSystem w b₁ ∧ IsSystem w b₁' ∧ IsSmoothCircleIsotopy w a a₁ ∧
      range (range ∘ b₁) = range (range ∘ b) ∧ IsSmoothCircleIsotopy w b₁' b' ∧
      Crosses a₁ b ∧ Crosses a₁ b' ∧ Crosses a₁ b₁ ∧ Crosses a₁ b₁' ∧
      IsSlidePlace (range ∘ a₁) (range ∘ b₁) (range ∘ b₁') m j κ ∧
      Disjoint w (closure (κ '' slideRing)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  obtain ⟨B, π, hπ, hout, hcore⟩ := FarFloer.Signs.exists_slideFrame hw hb.isSmoothEmbedding
    hb.disjoint hb.disjoint_avoid hs
  obtain ⟨g, f, hg, hgw, hgK, hgO, hf, hft, hf0, hf1⟩ := exists_slidePicture B.shape B.small
  set L : Set ℂ := {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12} with hL
  have hLo : IsOpen L := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hgL : ∀ v ∈ L, g v ∈ B.window := fun v hv => B.enlarge_subset (hgw v hv.1 hv.2).1
  set κ : ℂ → S := B.chart ∘ g with hκdef
  have hκ : BP.IsDisc κ L := (isDisc_comp B.isDisc hg).mono hLo fun v hv =>
    ⟨mem_ball_zero_iff.2 hv.2, B.window_subset (hgL v hv)⟩
  have hring : slideRing ⊆ L := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hwκ : Disjoint w (κ '' L) := by
    refine (B.disjoint_avoid.mono_left ?_).symm
    rintro _ ⟨v, hv, rfl⟩
    exact mem_image_of_mem _ (hgL v hv)
  have hclosure : closure (κ '' slideRing) ⊆ κ '' L := by
    set K : Set ℂ := {v | 1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 10}
    have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 10).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun v hv => mem_closedBall_zero_iff.2 hv.2
    have hKL : K ⊆ L := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hKs : slideRing ⊆ K := fun v hv => ⟨hv.1.le, hv.2.le⟩
    exact (closure_minimal (image_mono hKs)
      (hK.image_of_continuousOn (hκ.contMDiffOn.continuousOn.mono hKL)).isClosed).trans
        (image_mono hKL)
  -- the circles before the slide in the ring
  have hslid : range (B.coreCurve B.slid) =
      B.chart '' roundCircle B.shape.oldLeft B.shape.oldRight := by
    rw [B.range_coreCurve, B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos]
  have hkept : range (B.coreCurve B.kept) =
      B.chart '' roundCircle B.shape.keptLeft B.shape.keptRight := by
    rw [B.range_coreCurve, B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos]
  have hKκ : range (B.coreCurve B.kept) = κ '' sphere 0 1 := by rw [hkept, ← hgK, image_comp]
  have hrest : ∀ l, l ≠ B.kept → l ≠ B.slid →
      Disjoint (range (B.coreCurve l)) (B.chart '' B.window) := fun l h1 h2 => by
    rw [B.range_coreCurve, disjoint_left]
    rintro _ ⟨θ, rfl⟩
    exact B.shell_window l h1 h2 _ (by simp)
  have hpants : ∀ {z}, z ∈ B.shape.pants → z ∈ B.window := fun hz => B.pants_subset_window hz
  have hOw : roundCircle B.shape.oldLeft B.shape.oldRight ⊆ B.window := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
    have := B.δ_pos
    rw [← range_roundCurve B.shape.old_lt]
    exact B.range_roundCurve_subset_window B.shape.old_lt
      (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hOutw : roundCircle B.shape.outLeft B.shape.outRight ⊆ B.window := by
    rw [← hf1]
    exact fun z hz => hpants ((hft 1 h01.2).2 hz).1
  have hmem : ∀ v ∈ L, ∀ {T : Set ℂ}, T ⊆ B.window → (κ v ∈ B.chart '' T ↔ g v ∈ T) :=
    fun v hv T hT => B.isDisc.injOn.mem_image_iff (hT.trans B.window_subset)
      (B.window_subset (hgL v hv))
  have hmemκ : ∀ v ∈ L, ∀ {T : Set ℂ}, T ⊆ L → (κ v ∈ κ '' T ↔ v ∈ T) := fun v hv T hT =>
    hκ.injOn.mem_image_iff hT hv
  have hsphere : sphere (0 : ℂ) 1 ⊆ slideRing := fun v hv => by
    rw [mem_sphere_zero_iff_norm] at hv
    exact ⟨by rw [hv]; norm_num, by rw [hv]; norm_num⟩
  -- the new circle
  set N : ℝ → Circle → S := fun t u => B.chart (f (t, u)) with hN
  have hNr : ∀ t, range (N t) = B.chart '' range fun u => f (t, u) := fun t => by
    rw [← range_comp]
    rfl
  have hNe : ∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (N t) :=
    fun t ht => isSmoothEmbedding_comp_disc B.isDisc (hft t ht).1 fun z hz =>
      B.window_subset (hpants ((hft t ht).2 hz).1)
  have hNw : ∀ t ∈ Icc (0 : ℝ) 1, range (N t) ⊆ B.chart '' B.window := fun t ht => by
    rw [hNr]
    exact image_mono fun z hz => hpants ((hft t ht).2 hz).1
  have hNd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l ≠ B.slid, Disjoint (range (N t)) (range (B.coreCurve l)) :=
    fun t ht l hl => by
      by_cases hk : l = B.kept
      · subst hk
        rw [hNr, hkept, disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
        have hKw : z' ∈ B.window := by
          obtain ⟨v, hv, rfl⟩ := hgK.ge hz'
          exact hgL v (hring (hsphere hv))
        obtain rfl := B.isDisc.injOn (B.window_subset hKw)
          (B.window_subset (hpants ((hft t ht).2 hz).1)) he
        exact ((hft t ht).2 hz).2 hz'
      · exact ((hrest l hk hl).mono_right (hNw t ht)).symm
  have hcs : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B.coreCurve l) :=
    B.isSmoothEmbedding_coreCurve
  have hcd : Pairwise fun i j => Disjoint (range (B.coreCurve i)) (range (B.coreCurve j)) := by
    rw [hπ]
    exact fun i j hij => hb.disjoint (π.injective.ne hij)
  have hcw : ∀ l, Disjoint (range (B.coreCurve l)) w := fun l => by
    rw [hπ]
    exact hb.disjoint_avoid (π l)
  -- the families with the new circle
  set c : ℝ → Fin n → Circle → S := fun t => update B.coreCurve B.slid (N t) with hc
  have hcself : ∀ t, c t B.slid = N t := fun t => update_self _ _ _
  have hcne : ∀ t, ∀ l ≠ B.slid, c t l = B.coreCurve l := fun t l hl => update_of_ne hl _ _
  have hcsys : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c t l)) ∧
      (∀ l, Disjoint (range (c t l)) w) ∧
      Pairwise fun i j => Disjoint (range (c t i)) (range (c t j)) := fun t ht => by
    refine ⟨fun l => ?_, fun l => ?_, fun i j hij => ?_⟩
    · by_cases hl : l = B.slid
      · rw [hl, hcself]
        exact hNe t ht
      · rw [hcne t l hl]
        exact hcs l
    · by_cases hl : l = B.slid
      · rw [hl, hcself]
        exact B.disjoint_avoid.mono_left (hNw t ht)
      · rw [hcne t l hl]
        exact hcw l
    · show Disjoint (range (c t i)) (range (c t j))
      by_cases hi : i = B.slid
      · rw [hi, hcself, hcne t j fun h => hij (hi.trans h.symm)]
        exact hNd t ht j fun h => hij (hi.trans h.symm)
      · by_cases hj : j = B.slid
        · rw [hj, hcself, hcne t i hi]
          exact (hNd t ht i hi).symm
        · rw [hcne t i hi, hcne t j hj]
          exact hcd hij
  have hT : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hc1 : ∀ l, range (c 1 l) = range (b' l) := fun l => by
    by_cases hl : l = B.slid
    · rw [hl, hcself, hNr, hf1, hout]
    · rw [hcne 1 l hl, B.range_coreCurve, hcore l hl]
  have hiso : IsSmoothCircleIsotopy w (c 0) b' := by
    refine ⟨fun l q => c (Real.smoothTransition q.1) l q.2, fun l => ?_, ?_, ?_, fun t ht => ?_⟩
    · by_cases hl : l = B.slid
      · simp only [hl, hcself]
        exact B.isDisc.contMDiffOn.comp_contMDiff (hf.comp
          ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
          fun q => B.window_subset (hpants ((hft _ (hT q.1)).2 (mem_range_self q.2)).1)
      · simp only [hcne _ l hl]
        exact (hcs l).contMDiff.comp contMDiff_snd
    · simp only [Real.smoothTransition.zero]
      rfl
    · simp only [Real.smoothTransition.one]
      exact congrArg range (funext hc1)
    · obtain ⟨h1, h2, h3⟩ := hcsys _ (hT t)
      exact ⟨fun l => ⟨h1 l, h2 l⟩, h3⟩
  have hsys : IsSystem w (c 0) := isSystem_of_isSmoothCircleIsotopy hw hb'
    (isSmoothCircleIsotopy_symm hiso) (hcsys 0 h01.1).1 (hcsys 0 h01.1).2.2
  -- the circles which are crossed, on the left of the ring
  have hleft : ∀ γ : Circle → S, (∃ l, range γ = range (b l) ∨ range γ = range (b' l) ∨
      range γ = range (c 0 l)) → range γ ∩ κ '' {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12 ∧ |v.im| < -v.re} ⊆
      κ '' {v ∈ slideRing | ‖v‖ = 1 ∨ v.re = -2} := by
    rintro γ ⟨l, hl⟩ _ ⟨hv, v, ⟨hv1, hv2, hv3⟩, rfl⟩
    have hvL : v ∈ L := ⟨hv1, hv2⟩
    have hre : v.re < 0 := by linarith [abs_nonneg v.im]
    refine ⟨v, ?_, rfl⟩
    have hcore' : ∀ l, κ v ∈ range (B.coreCurve l) → v ∈ slideRing ∧ (‖v‖ = 1 ∨ v.re = -2) := by
      intro l hl
      by_cases h1 : l = B.kept
      · rw [h1, hKκ, hmemκ v hvL (hsphere.trans hring)] at hl
        exact ⟨hsphere hl, .inl (mem_sphere_zero_iff_norm.1 hl)⟩
      by_cases h2 : l = B.slid
      · rw [h2, hslid, hmem v hvL hOw, hgO v (mem_ball_zero_iff.2 hv2)] at hl
        linarith
      · exact absurd (mem_image_of_mem B.chart (hgL v hvL)) (disjoint_left.1 (hrest l h1 h2) hl)
    have hf0w : (range fun u => f (0, u)) ⊆ B.window := fun z hz => hpants ((hft 0 h01.1).2 hz).1
    rcases hl with hl | hl | hl <;> rw [hl] at hv
    · refine hcore' (π.symm l) ?_
      rwa [hπ, comp_apply, π.apply_symm_apply]
    · by_cases h : l = B.slid
      · rw [h, hout, hmem v hvL hOutw] at hv
        exact absurd hv (hgw v hv1 hv2).2
      · exact hcore' l (by rwa [B.range_coreCurve, ← hcore l h])
    · by_cases h : l = B.slid
      · rw [h, hcself, hNr, hmem v hvL hf0w, hf0] at hv
        rcases hv with hv | ⟨v', hv', he⟩
        · have := (hgO v (mem_ball_zero_iff.2 hv2)).1 hv.1
          linarith
        · obtain rfl := hg.injOn (mem_ball_zero_iff.2 (hring hv'.1).2) (mem_ball_zero_iff.2 hv2) he
          refine ⟨hv'.1, .inr ?_⟩
          have h2 := hv'.2
          have h3 := (slideProfile_mem v'.im).1
          rw [h2, slideProfile_of_le (by linarith)]
      · exact hcore' l (by rwa [← hcne 0 l h])
  -- the lower circles
  obtain ⟨a₂, ha₂, ha₂d, ha₂w, hiso₂, hoff, hx⟩ := exists_circles_off_slideRing hκ hw hwκ
    ha.isSmoothEmbedding ha.disjoint ha.disjoint_avoid
    (b := Sum.elim b (Sum.elim b' (c 0))) fun j => by
      rcases j with j | j | j
      exacts [(hb.isSmoothEmbedding j).contMDiff, (hb'.isSmoothEmbedding j).contMDiff,
        (hsys.isSmoothEmbedding j).contMDiff]
  obtain ⟨C, hC, hCκ, Φ, hΦ⟩ := exists_ambientIsotopy_rays hκ ha₂ ha₂d hoff (hcs B.kept) hKκ
    fun i s t h => by
      have := hx i (.inl (π B.kept)) s t
      simp only [Sum.elim_inl] at this
      rw [hπ] at h ⊢
      exact this h
  choose T hTf hT1 hT2 hTa using hΦ
  have hCL : C ⊆ L := fun v hv => ⟨(hCκ hv).1, (hCκ hv).2.1⟩
  have hfix : ∀ t, ∀ x ∈ w, Φ.map t x = x := fun t x hx => Φ.map_eq_self t x fun h =>
    disjoint_left.1 hwκ hx (image_mono hCL h)
  have ha₂s : IsSystem w a₂ := isSystem_of_isSmoothCircleIsotopy hw ha hiso₂ ha₂ ha₂d
  set a₁ : Fin n → Circle → S := fun i u => Φ.map 1 (a₂ i u) with ha₁
  have ha₁s : IsSystem w a₁ := by
    have h := ha₂s.map (Φ.map 1)
    rwa [show Φ.map 1 '' w = w from (image_congr (hfix 1)).trans (image_id' w)] at h
  have hiso₁ : IsSmoothCircleIsotopy w a₂ a₁ := by
    refine ⟨fun i q => Φ.map q.1 (a₂ i q.2), fun i => Φ.contMDiff_map.comp
      (contMDiff_fst.prodMk ((ha₂ i).contMDiff.comp contMDiff_snd)), ?_, rfl,
      fun t _ => ⟨fun i => ⟨(ha₂ i).diffeomorph_comp (Φ.map t), disjoint_left.2 ?_⟩,
        fun i j hij => ?_⟩⟩
    · simp only [Φ.map_zero]
      rfl
    · rintro _ ⟨u, rfl⟩ hu
      exact disjoint_left.1 (ha₂w i) (mem_range_self u)
        ((Φ.map t).injective (hfix t _ hu) ▸ hu)
    · simp only [range_comp' (Φ.map t)]
      exact disjoint_image_of_injective (Φ.map t).injective (ha₂d hij)
  have hcross : ∀ i j, ∀ γ : Circle → S, (γ = b j ∨ γ = b' j ∨ γ = c 0 j) → ∀ s t, a₁ i s = γ t →
      ((starRingEnd ℂ) (velocity (a₁ i) s) * velocity γ t).im ≠ 0 := by
    intro i j γ hγ s t hst
    refine crosses_of_rays hκ hC hCκ Φ (ha₂ i) ?_ (hTf i) (hT1 i) (hTa i) (hleft γ ⟨j, ?_⟩) ?_ s t
      hst
    · rcases hγ with rfl | rfl | rfl
      exacts [hb.isSmoothEmbedding j, hb'.isSmoothEmbedding j, hsys.isSmoothEmbedding j]
    · rcases hγ with rfl | rfl | rfl
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
    · rcases hγ with rfl | rfl | rfl
      exacts [hx i (.inl j), hx i (.inr (.inl j)), hx i (.inr (.inr j))]
  refine ⟨a₁, B.coreCurve, c 0, B.kept, B.slid, κ, ha₁s, ?_, hsys,
    isSmoothCircleIsotopy_trans hiso₂ hiso₁, ?_, hiso, fun i j => hcross i j _ (.inl rfl),
    fun i j => hcross i j _ (.inr (.inl rfl)), fun i j => ?_,
    fun i j => hcross i j _ (.inr (.inr rfl)), ?_, hwκ.mono_right hclosure⟩
  · refine ⟨hcs, hcd, hcw, ?_⟩
    rw [hπ, show (⋃ i, range ((b ∘ π) i)) = ⋃ i, range (b i) from
      π.surjective.iUnion_comp fun i => range (b i)]
    exact hb.isPreconnected_compl
  · rw [hπ, ← comp_assoc, π.surjective.range_comp]
  · rw [hπ]
    exact hcross i (π j) _ (.inl rfl)
  refine ⟨B.kept_ne, hκ.mono ?_ hring, hKκ, ?_, fun l h1 h2 => ?_, fun l hl => ?_, ?_, fun l =>
    ⟨T l, hT1 l, hT2 l, ?_⟩⟩
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  · ext x
    constructor
    · rintro ⟨hx, v, hv, rfl⟩
      have hx' : κ v ∈ range (B.coreCurve B.slid) := hx
      rw [hslid, hmem v (hring hv) hOw, hgO v (mem_ball_zero_iff.2 (hring hv).2)] at hx'
      exact ⟨v, ⟨hv, hx'⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hre⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem κ hv⟩
      show κ v ∈ range (B.coreCurve B.slid)
      rwa [hslid, hmem v (hring hv) hOw, hgO v (mem_ball_zero_iff.2 (hring hv).2)]
  · refine (hrest l h1 h2).mono_right ?_
    rintro _ ⟨v, hv, rfl⟩
    exact mem_image_of_mem _ (hgL v (hring hv))
  · exact congrArg range (hcne 0 l hl)
  · show range (c 0 B.slid) = _
    have hA : g '' {v ∈ slideRing | v.re = 2} ⊆
        roundCircle B.shape.oldLeft B.shape.oldRight := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hgO v (mem_ball_zero_iff.2 (hring hv.1).2)).2 hv.2
    rw [hcself, hNr, hf0, image_union, (B.isDisc.injOn.mono
      (hOw.trans B.window_subset)).image_sdiff_subset hA, ← image_comp, ← image_comp, ← hslid]
    rfl
  · rw [← hTa l, ← range_comp]
    rfl

end FurtherProofs.KuperbergFramed
