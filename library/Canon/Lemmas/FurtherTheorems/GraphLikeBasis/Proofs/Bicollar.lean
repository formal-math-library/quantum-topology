/-
The collar of a handlebody in a thickened surface, continued across its boundary.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.CGP.EndFlow
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Retraction
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.StatementNotions.Manifold.ArcCoordinates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation

/-!
# The collar of a planar handlebody continued across its boundary

A planar handlebody lies in a thickened surface.  The collar of its boundary is the restriction to
the heights `s ≥ 0` of an embedding of a product with an interval `|s| < δ`, which stays at level
zero over the middle parts of the banded points.  If the collar is horizontal near the rim, so is
this embedding.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_contMDiff_eq_halfLineMk`: smooth extension to negative
  heights.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_bicollar`,
  `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_levelBicollar`: the continued collar.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A smooth map of the product of the half-line and a manifold into a vector space extends to the
product of the line and the manifold. -/
theorem exists_contMDiff_eq_halfLineMk {m : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N] [T2Space N]
    [SigmaCompactSpace N] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : EuclideanHalfSpace 1 × N → V} (hf : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, V) ∞ f) :
    ∃ g : ℝ × N → V, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, V) ∞ g ∧
      ∀ s, 0 ≤ s → ∀ x, g (s, x) = f (Manifold.halfLineMk s, x) := by
  set C : Set (ℝ × N) := {q | 0 ≤ q.1} with hC
  have hCcl : IsClosed C := isClosed_le continuous_const continuous_fst
  have hf₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, V) ∞
      (fun q : ℝ × N => f (Manifold.halfLineMk q.1, q.2)) C :=
    hf.comp_contMDiffOn ((CGP.contMDiffOn_halfLineMk_Ici.comp contMDiffOn_fst fun q hq => hq).prodMk
      contMDiffOn_snd)
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) hCcl (f := fun q : ℝ × N => f (Manifold.halfLineMk q.1, q.2))
    fun x _ => by
      set φ := extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) x with hφ
      have hT : φ.target ∈ 𝓝 (φ x) := extChartAt_target_mem_nhds x
      have hfst : ∀ y, (φ.symm y).1 = y.1 := fun _ => rfl
      obtain ⟨g, O, hO, hxO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))) (e := (1, 0)) rfl (a := 0)
        (f := fun y => f (Manifold.halfLineMk (φ.symm y).1, (φ.symm y).2))
        (contMDiffOn_iff_contDiffOn.1 (hf₁.comp
          ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
          fun y hy => hy.2)) hT
      refine ⟨φ.source ∩ φ ⁻¹' O, inter_mem (extChartAt_source_mem_nhds x)
        ((continuousAt_extChartAt x).preimage_mem_nhds (hO.mem_nhds hxO)), g ∘ φ,
        (contMDiffOn_iff_contDiffOn.2 hg).comp (contMDiffOn_extChartAt.mono fun y hy => ?_)
          fun y hy => hy.2, fun y hy => ?_⟩
      · rw [← extChartAt_source (𝓘(ℝ, ℝ).prod (𝓡 m))]
        exact hy.1
      · have hl : φ.symm (φ y) = y := φ.left_inv hy.1.1
        have h0 : 0 ≤ (φ y).1 := by
          rw [← hfst, hl]
          exact hy.2
        simp only [comp_apply]
        rw [hgf _ hy.1.2 h0, hl]
  exact ⟨g, hg, fun s hs x => hgf (show (s, x) ∈ C from hs)⟩

/-- An open set around the bottom of the product of the line and a compact space contains a thin
slab. -/
theorem exists_pos_forall_mem_of_isOpen {N : Type*} [TopologicalSpace N] [CompactSpace N]
    {O : Set (ℝ × N)} (hO : IsOpen O) (h0 : ∀ x, ((0 : ℝ), x) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ × N, |p.1| < δ → p ∈ O := by
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma (s := {(0 : ℝ)}) isCompact_singleton
    (t := univ) isCompact_univ hO (by rintro ⟨s, x⟩ ⟨rfl : s = 0, -⟩; exact h0 x)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  exact ⟨δ, hδ, fun p hp => huv ⟨hball (by simpa using hp), hv (mem_univ _)⟩⟩

/-- A smooth map of the product of the half-line and a closed manifold into a surface extends a
little to negative heights. -/
theorem exists_contMDiffOn_eq_halfLineMk {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {m : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
    [T2Space N] [CompactSpace N] [Nonempty N] {f : EuclideanHalfSpace 1 × N → F}
    (hf : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡 2) ∞ f) :
    ∃ (g : ℝ × N → F) (δ : ℝ), 0 < δ ∧
      (∀ p : ℝ × N, |p.1| < δ → ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 2) ∞ g p) ∧
      ∀ s, 0 ≤ s → s < δ → ∀ x, g (s, x) = f (Manifold.halfLineMk s, x) := by
  have : Nonempty F := ⟨f (Manifold.halfLineMk 0, Classical.arbitrary N)⟩
  have hcont : Continuous fun q : ℝ × N => f (Manifold.halfLineMk q.1, q.2) :=
    hf.continuous.comp ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
  set K : Set F := (fun q : ℝ × N => f (Manifold.halfLineMk q.1, q.2)) '' (Icc 0 1 ×ˢ univ) with hKd
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).image hcont
  obtain ⟨n, ι, W, r, K', hι, hW, hr, -, hKK', hrι⟩ :=
    Manifold.exists_smooth_retraction_near_isCompact (I := 𝓡 2) hK
  obtain ⟨G, hG, hGf⟩ := exists_contMDiff_eq_halfLineMk (hι.comp hf)
  have hmem : ∀ s, 0 ≤ s → s ≤ 1 → ∀ x, f (Manifold.halfLineMk s, x) ∈ K := fun s h0 h1 x =>
    ⟨(s, x), ⟨⟨h0, h1⟩, mem_univ _⟩, rfl⟩
  obtain ⟨δ, hδ, hδW⟩ := exists_pos_forall_mem_of_isOpen (hW.preimage hG.continuous) fun x => by
    show G (0, x) ∈ W
    rw [hGf 0 le_rfl]
    exact (hrι _ (hKK' (hmem 0 le_rfl zero_le_one x))).1
  refine ⟨r ∘ G, min δ 1, lt_min hδ one_pos, fun p hp => ?_, fun s h0 h1 x => ?_⟩
  · exact (hr.contMDiffAt (hW.mem_nhds (hδW p (hp.trans_le (min_le_left _ _))))).comp p (hG p)
  · rw [comp_apply, hGf s h0]
    exact (hrι _ (hKK' (hmem s h0 (h1.le.trans (min_le_right _ _)) x))).2

/-- A function on the product of the line and a surface, which vanishes over banded points at small
non-negative heights, agrees over their middle parts with one which vanishes at these heights. -/
theorem exists_contMDiff_eq_interval {S : ExtendedSurface} (P : BandedPoints S)
    {g : ℝ × S.surface.carrier → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ g) {δ : ℝ}
    (h0 : ∀ i, ∀ s ∈ Ico 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, g (s, P.interval i t) = 0) {t₀ : ℝ}
    (ht₀ : t₀ < 1) :
    ∃ w : ℝ × S.surface.carrier → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ w ∧
      (∀ s ∈ Ico 0 δ, ∀ y, w (s, y) = 0) ∧
      ∀ i s t, |t| ≤ t₀ → w (s, P.interval i t) = g (s, P.interval i t) := by
  classical
  choose ℓ hℓ hℓγ using fun i => StatementNotions.exists_arc_parameter (P.contMDiffOn_interval i)
    (P.mfderivWithin_interval_ne_zero i)
    fun t ht t' ht' h => (P.interval_injective i i t ht t' ht' h).2
  have hsub : Icc (-t₀) t₀ ⊆ Icc (-1) 1 := Icc_subset_Icc (by linarith) ht₀.le
  have hK : ∀ i, ∀ T ⊆ Icc (-1 : ℝ) 1, IsCompact T → IsClosed (P.interval i '' T) :=
    fun i T hT hTc => (hTc.image_of_continuousOn
      ((P.contMDiffOn_interval i).continuousOn.mono hT)).isClosed
  choose χ hχ0 hχ1 _ using fun i => exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2)
    (n := (⊤ : ℕ∞)) (s := (ℓ i ⁻¹' Ioo (-1) 1)ᶜ ∪ ⋃ j, ⋃ (_ : j ≠ i), P.interval j '' Icc (-1) 1)
    (t := P.interval i '' Icc (-t₀) t₀)
    ((isOpen_Ioo.preimage (hℓ i).continuous).isClosed_compl.union
      (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        hK j _ subset_rfl isCompact_Icc))
    (hK i _ hsub isCompact_Icc) (by
      rw [Set.disjoint_left]
      rintro _ hx ⟨t, ht, rfl⟩
      rcases hx with hx | hx
      · refine hx ?_
        show ℓ i (P.interval i t) ∈ Ioo (-1 : ℝ) 1
        rw [hℓγ i t (hsub ht)]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · simp only [mem_iUnion] at hx
        obtain ⟨j, hj, t', ht', he⟩ := hx
        exact hj (P.interval_injective j i t' ht' t (hsub ht) he).1)
  have hz : ∀ i y, ℓ i y ∉ Ioo (-1 : ℝ) 1 → χ i y = 0 := fun i y hy =>
    (hχ0 i).self_of_nhdsSet y (Or.inl hy)
  refine ⟨fun q => ∑ i, χ i q.2 * g (q.1, P.interval i (ℓ i q.2)), fun q => ?_, fun s hs y => ?_,
    fun i s t ht => ?_⟩
  · refine contMDiffAt_finsetSum fun i _ => ?_
    by_cases hq : ℓ i q.2 ∈ Ioo (-1 : ℝ) 1
    · refine ((χ i).contMDiff.comp contMDiff_snd q).mul ((hg _).comp q (contMDiffAt_fst.prodMk
        (((P.contMDiffOn_interval i).contMDiffAt (Icc_mem_nhds hq.1 hq.2)).comp q
          ((hℓ i).comp contMDiff_snd q))))
    · have h : (fun q : ℝ × S.surface.carrier =>
          χ i q.2 * g (q.1, P.interval i (ℓ i q.2))) =ᶠ[𝓝 q] fun _ => 0 := by
        have h1 : ∀ᶠ y in 𝓝 q.2, χ i y = 0 :=
          (hχ0 i).filter_mono (nhds_le_nhdsSet (mem_union_left _ (show q.2 ∈ _ᶜ from hq)))
        filter_upwards [continuous_snd.continuousAt.eventually h1] with q' hq'
        rw [hq', zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq h
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hy : ℓ i y ∈ Ioo (-1 : ℝ) 1
    · rw [h0 i s hs _ (Ioo_subset_Icc_self hy), mul_zero]
    · rw [hz i y hy, zero_mul]
  · have ht' : t ∈ Icc (-t₀) t₀ := abs_le.1 ht
    show ∑ j, χ j (P.interval i t) * g (s, P.interval j (ℓ j (P.interval i t))) = _
    rw [Finset.sum_eq_single i]
    · rw [hℓγ i t (hsub ht'), (hχ1 i).self_of_nhdsSet _ ⟨t, ht', rfl⟩, one_mul]
    · intro j _ hj
      rw [(hχ0 j).self_of_nhdsSet _ (Or.inr (mem_iUnion₂.2 ⟨i, hj.symm, t, hsub ht', rfl⟩)),
        zero_mul]
    · exact fun h => (h (Finset.mem_univ i)).elim

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} [T2Space F] [IsManifold (𝓡 2) ∞ F]
  {S E : ExtendedSurface} {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

/-- A smooth continuation of the collar of a planar handlebody across its boundary is embedded near
the boundary, and outside the handlebody at negative heights. -/
theorem IsFlatPresentation.exists_bicollar_of_continuation (hκ : IsFlatPresentation G o point P H κ)
    {β : ℝ × S.surface.carrier → F × ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hβs : ∀ p : ℝ × S.surface.carrier, |p.1| < δ₁ →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p)
    (hβf : ∀ s, 0 ≤ s → s < δ₁ → ∀ y,
      β (s, y) = κ (H.toBordismB.outCollar (Manifold.halfLineMk s, y))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧
      (∀ p : ℝ × S.surface.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p) ∧
      InjOn β {p | |p.1| < δ} ∧
      (∀ p : ℝ × S.surface.carrier, |p.1| < δ →
        (Manifold.lineOrientation.prod S.surface.orientation).PreservesAt
          (-Skein.thickenedOrientation o) β p) ∧
      ∀ p : ℝ × S.surface.carrier, |p.1| < δ → (β p ∈ range κ ↔ 0 ≤ p.1) := by
  set c := H.toBordismB.outCollar with hc
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c :=
    H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff
  -- the orientation at height zero
  have hor0 : ∀ y, (Manifold.lineOrientation.prod S.surface.orientation).PreservesAt
      (-Skein.thickenedOrientation o) β (0, y) := fun y => by
    have h1 : (BordismB.halfLine.prod S.surface.orientation).PreservesAt
        (-Skein.thickenedOrientation o) (κ ∘ c) (Manifold.halfLineMk 0, y) :=
      Manifold.Orientation.PreservesAt.comp (hκ.preserves _).neg
        (H.toBordismB.reverses_outCollar _) (hκ.contMDiff.mdifferentiableAt (by simp))
        (hcs.mdifferentiableAt (by simp))
    have h2 : (κ ∘ c) =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] β ∘ Prod.map Manifold.halfLineCoord id := by
      have h3 : ∀ᶠ q : EuclideanHalfSpace 1 × S.surface.carrier in 𝓝 (Manifold.halfLineMk 0, y),
          Manifold.halfLineCoord q.1 < δ₁ :=
        (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt
          continuousAt_const (by simpa using hδ₁)
      filter_upwards [h3] with q hq
      exact ((hβf _ (Manifold.halfLineCoord_nonneg _) hq q.2).trans (by simp)).symm
    have h4 := Manifold.Orientation.PreservesAt.of_comp_right (ψ := β)
      (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.preservesAt_halfLineCoord (Manifold.halfLineMk 0))
        (Manifold.Orientation.preservesAt_id S.surface.orientation y)
        ((Manifold.contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp))
        mdifferentiableAt_id)
      (h1.congr_of_eventuallyEq h2)
      ((hβs _ (by simpa using hδ₁)).mdifferentiableAt (by simp))
      (((Manifold.contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp)).prodMap
        mdifferentiableAt_id)
    rwa [show Prod.map Manifold.halfLineCoord id (Manifold.halfLineMk 0, y) = ((0 : ℝ), y) from
      Prod.ext (by simp) rfl] at h4
  obtain ⟨δ₃, hδ₃, hor⟩ := exists_pos_forall_mem_of_isOpen (N := S.surface.carrier)
    (isOpen_setOfPred_eventually_nhds (p := fun q : ℝ × S.surface.carrier =>
      (Manifold.lineOrientation.prod S.surface.orientation).PreservesAt
        (-Skein.thickenedOrientation o) β q))
    fun y => (hor0 y).eventually ((hβs _ (by simpa using hδ₁)).of_le (by simp))
  have hloc : ∀ p : ℝ × S.surface.carrier, |p.1| < min δ₁ δ₃ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p := fun p hp => by
    obtain ⟨A, hA, -⟩ := (hor p (hp.trans_le (min_le_right _ _))).self_of_nhds
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [(continuous_fst.abs.continuousAt (x := p)).eventually_lt continuousAt_const
        (hp.trans_le (min_le_left _ _))] with q hq using hβs q hq
    · rw [← show (A : _ → _) = _ from funext hA]
      exact A.bijective
  -- injectivity near the boundary
  have hδ₁₃ : 0 < min δ₁ δ₃ := lt_min hδ₁ hδ₃
  have hbot : ∀ y, β (0, y) = κ (c (Manifold.halfLineMk 0, y)) := hβf 0 le_rfl hδ₁
  have hinj0 : InjOn β ({0} ×ˢ univ) := by
    rintro ⟨s, y⟩ ⟨rfl : s = 0, -⟩ ⟨s', y'⟩ ⟨rfl : s' = 0, -⟩ h
    rw [hbot, hbot] at h
    exact Prod.ext rfl (Prod.mk.inj (H.toBordismB.injective_outCollar (hκ.injective h))).2
  obtain ⟨T, hT, hTinj⟩ := hinj0.exists_mem_nhdsSet (isCompact_singleton.prod isCompact_univ)
    (by rintro ⟨s, y⟩ ⟨rfl : s = 0, -⟩; exact (hβs _ (by simpa using hδ₁)).continuousAt)
    (by
      rintro ⟨s, y⟩ ⟨rfl : s = 0, -⟩
      obtain ⟨Φ, hΦ, hΦβ⟩ := hloc (0, y) (by simpa using hδ₁₃)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb h =>
        Φ.injOn ha hb (by rw [← hΦβ ha, ← hΦβ hb, h])⟩)
  obtain ⟨δ₄, hδ₄, hT₄⟩ := exists_pos_forall_mem_of_isOpen (isOpen_interior (s := T)) fun y =>
    subset_interior_iff_mem_nhdsSet.2 hT ⟨rfl, mem_univ _⟩
  set δ₅ := min δ₁ (min δ₃ δ₄) with hδ₅
  have hδ₅0 : 0 < δ₅ := lt_min hδ₁ (lt_min hδ₃ hδ₄)
  have h5₁ : δ₅ ≤ δ₁ := min_le_left _ _
  have h5₃ : δ₅ ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h5₄ : δ₅ ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hinj : InjOn β {p | |p.1| < δ₅} := fun p hp q hq h =>
    hTinj (interior_subset (hT₄ p (lt_of_lt_of_le hp h5₄)))
      (interior_subset (hT₄ q (lt_of_lt_of_le hq h5₄))) h
  -- outside the thin collar the handlebody is away from the boundary
  set V : Set H.toBordismB.carrier := c '' {q | Manifold.halfLineCoord q.1 < δ₅} with hV
  have hVo : IsOpen V := H.toBordismB.isLocalDiffeomorph_outCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hfar : IsClosed (κ '' Vᶜ) :=
    (hVo.isClosed_compl.isCompact.image hκ.contMDiff.continuous).isClosed
  obtain ⟨δ₆, hδ₆, hδV⟩ := exists_pos_forall_mem_of_isOpen (N := S.surface.carrier)
    (ContinuousOn.isOpen_inter_preimage (s := {p : ℝ × S.surface.carrier | |p.1| < δ₁})
      (fun p hp => (hβs p hp).continuousAt.continuousWithinAt)
      (isOpen_lt continuous_fst.abs continuous_const) hfar.isOpen_compl) fun y => by
        refine ⟨by simpa using hδ₁, ?_⟩
        rintro ⟨z, hz, he⟩
        rw [hbot] at he
        exact hz ⟨(Manifold.halfLineMk 0, y), by simpa using hδ₅0, (hκ.injective he).symm⟩
  have hle₅ : min δ₅ δ₆ ≤ δ₅ := min_le_left _ _
  have hle : ∀ {x : ℝ}, x < min δ₅ δ₆ → x < δ₁ := fun hx => hx.trans_le (hle₅.trans h5₁)
  refine ⟨min δ₅ δ₆, lt_min hδ₅0 hδ₆, hle₅.trans h5₁, fun p hp => hloc p (lt_min
    (hle hp) (hp.trans_le (hle₅.trans h5₃))), hinj.mono fun p hp => lt_of_lt_of_le hp hle₅,
    fun p hp => (hor p (hp.trans_le (hle₅.trans h5₃))).self_of_nhds, fun p hp => ⟨?_, fun h0 => ?_⟩⟩
  · rintro ⟨z, hz⟩
    have hzV : z ∈ V := by
      by_contra h
      exact (hδV p (hp.trans_le (min_le_right _ _))).2 ⟨z, h, hz⟩
    obtain ⟨q, hq, rfl⟩ := hzV
    have hq' : |Manifold.halfLineCoord q.1| < δ₅ := by
      rwa [abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
    have he : β (Manifold.halfLineCoord q.1, q.2) = β p := by
      rw [hβf _ (Manifold.halfLineCoord_nonneg _) (lt_of_lt_of_le hq h5₁), ← hz]
      simp
    rw [← hinj hq' (hp.trans_le hle₅) he]
    exact Manifold.halfLineCoord_nonneg _
  · have h := hβf p.1 h0 (hle (lt_of_abs_lt hp)) p.2
    exact ⟨_, h.symm⟩

/-- **The collar of a planar handlebody continued across its boundary**, at level zero over the
middle parts of the banded points. -/
theorem IsFlatPresentation.exists_bicollar (hκ : IsFlatPresentation G o point P H κ) {t₀ : ℝ}
    (ht₀ : t₀ < 1) :
    ∃ (β : ℝ × S.surface.carrier → F × ℝ) (δ : ℝ), 0 < δ ∧
      (∀ p : ℝ × S.surface.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p) ∧
      InjOn β {p | |p.1| < δ} ∧
      (∀ p : ℝ × S.surface.carrier, |p.1| < δ →
        (Manifold.lineOrientation.prod S.surface.orientation).PreservesAt
          (-Skein.thickenedOrientation o) β p) ∧
      (∀ s, 0 ≤ s → s < δ → ∀ y,
        β (s, y) = κ (H.toBordismB.outCollar (Manifold.halfLineMk s, y))) ∧
      (∀ p : ℝ × S.surface.carrier, |p.1| < δ → (β p ∈ range κ ↔ 0 ≤ p.1)) ∧
      ∀ i s t, |s| < δ → |t| ≤ t₀ → (β (s, P.interval i t)).2 = 0 := by
  rcases isEmpty_or_nonempty S.surface.carrier with hS | hS
  · exact ⟨fun p => isEmptyElim p.2, 1, one_pos, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2, fun _ _ _ y => isEmptyElim y, fun p => isEmptyElim p.2,
      fun i _ t => isEmptyElim (P.interval i t)⟩
  have hf : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (κ ∘ H.toBordismB.outCollar) :=
    hκ.contMDiff.comp H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff
  obtain ⟨g₁, δ₁, hδ₁, hg₁, hg₁f⟩ := exists_contMDiffOn_eq_halfLineMk (contMDiff_fst.comp hf)
  obtain ⟨g₂, hg₂, hg₂f⟩ := exists_contMDiff_eq_halfLineMk (contMDiff_snd.comp hf)
  obtain ⟨δ₂, hδ₂, hlevel⟩ := hκ.level
  obtain ⟨w, hw, hw0, hwP⟩ := exists_contMDiff_eq_interval P hg₂ (δ := δ₂)
    (fun i s hs t ht => by rw [hg₂f s hs.1]; exact hlevel i s hs t ht) ht₀
  set β : ℝ × S.surface.carrier → F × ℝ := fun p => (g₁ p, g₂ p - w p) with hβ
  have hβf : ∀ s, 0 ≤ s → s < min δ₁ δ₂ → ∀ y,
      β (s, y) = κ (H.toBordismB.outCollar (Manifold.halfLineMk s, y)) := fun s h0 h1 y => by
    refine Prod.ext (hg₁f s h0 (h1.trans_le (min_le_left _ _)) y) ?_
    show g₂ (s, y) - w (s, y) = _
    rw [hw0 s ⟨h0, h1.trans_le (min_le_right _ _)⟩, sub_zero, hg₂f s h0]
    rfl
  obtain ⟨δ, hδ, hδ', hloc, hinj, hor, hr⟩ := hκ.exists_bicollar_of_continuation (β := β)
    (lt_min hδ₁ hδ₂) (fun p hp => (hg₁ p (hp.trans_le (min_le_left _ _))).prodMk
      ((hg₂ p).sub (hw p))) hβf
  refine ⟨β, δ, hδ, hloc, hinj, hor, fun s h0 h1 => hβf s h0 (h1.trans_le hδ'), hr,
    fun i s t hs ht => ?_⟩
  show g₂ _ - w _ = 0
  rw [hwP i s t ht, sub_self]

/-- **The collar of a planar handlebody continued across its boundary**, horizontal near the rim, if
the collar is so. -/
theorem IsFlatPresentation.exists_levelBicollar (hκ : IsFlatPresentation G o point P H κ)
    (hlev : ∃ d : ℝ, 0 < d ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < d →
      |(κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, q.2))).2| < d →
        (κ (H.toBordismB.outCollar q)).2 =
          (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, q.2))).2) :
    ∃ (β : ℝ × S.surface.carrier → F × ℝ) (δ : ℝ), 0 < δ ∧
      (∀ p : ℝ × S.surface.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p) ∧
      InjOn β {p | |p.1| < δ} ∧
      (∀ p : ℝ × S.surface.carrier, |p.1| < δ →
        (Manifold.lineOrientation.prod S.surface.orientation).PreservesAt
          (-Skein.thickenedOrientation o) β p) ∧
      (∀ s, 0 ≤ s → s < δ → ∀ y,
        β (s, y) = κ (H.toBordismB.outCollar (Manifold.halfLineMk s, y))) ∧
      (∀ p : ℝ × S.surface.carrier, |p.1| < δ → (β p ∈ range κ ↔ 0 ≤ p.1)) ∧
      ∀ p : ℝ × S.surface.carrier, |(β (0, p.2)).2| < δ → (β p).2 = (β (0, p.2)).2 := by
  rcases isEmpty_or_nonempty S.surface.carrier with hS | hS
  · exact ⟨fun p => isEmptyElim p.2, 1, one_pos, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2, fun _ _ _ y => isEmptyElim y, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2⟩
  have hf : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (κ ∘ H.toBordismB.outCollar) :=
    hκ.contMDiff.comp H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff
  obtain ⟨g₁, δ₁, hδ₁, hg₁, hg₁f⟩ := exists_contMDiffOn_eq_halfLineMk (contMDiff_fst.comp hf)
  obtain ⟨g₂, hg₂, hg₂f⟩ := exists_contMDiff_eq_halfLineMk (contMDiff_snd.comp hf)
  obtain ⟨d, hd, hlevel⟩ := hlev
  set v : S.surface.carrier → ℝ := fun y =>
    (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y))).2 with hv
  have hvs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v :=
    contMDiff_snd.comp (hf.comp (contMDiff_const.prodMk contMDiff_id))
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (1 - (t / d) ^ 2)) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.div_const d).pow 2)))
  have hχ1 : ∀ t, |t| < d / 2 → χ t = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : (t / d) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (by
      rw [abs_div, abs_of_pos hd, abs_of_pos (one_half_pos : (0 : ℝ) < 1 / 2), div_le_iff₀ hd]
      linarith)
    linarith
  have hχ0 : ∀ t, χ t ≠ 0 → |t| < d := fun t ht => by
    by_contra h
    refine ht (Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.2 ?_)))
    rw [div_pow, one_le_div (by positivity), ← sq_abs t]
    exact pow_le_pow_left₀ hd.le (not_lt.1 h) 2
  set β : ℝ × S.surface.carrier → F × ℝ :=
    fun p => (g₁ p, g₂ p - χ (v p.2) * (g₂ p - v p.2)) with hβ
  have hβf : ∀ s, 0 ≤ s → s < min δ₁ d → ∀ y,
      β (s, y) = κ (H.toBordismB.outCollar (Manifold.halfLineMk s, y)) := fun s h0 h1 y => by
    refine Prod.ext (hg₁f s h0 (h1.trans_le (min_le_left _ _)) y) ?_
    have h2 : g₂ (s, y) = (κ (H.toBordismB.outCollar (Manifold.halfLineMk s, y))).2 := hg₂f s h0 y
    show g₂ (s, y) - χ (v y) * (g₂ (s, y) - v y) = _
    rw [← h2, sub_eq_self, mul_eq_zero, or_iff_not_imp_left]
    intro h3
    rw [h2, hlevel (Manifold.halfLineMk s, y) (by
      rw [Manifold.halfLineCoord_mk_of_nonneg h0]; exact h1.trans_le (min_le_right _ _)) (hχ0 _ h3),
      sub_self]
  obtain ⟨δ, hδ, hδ', hloc, hinj, hor, hr⟩ := hκ.exists_bicollar_of_continuation (β := β)
    (lt_min hδ₁ hd) (fun p hp => (hg₁ p (hp.trans_le (min_le_left _ _))).prodMk
      ((hg₂ p).sub ((hχs.contMDiff.comp (hvs.comp contMDiff_snd) p).mul
        ((hg₂ p).sub (hvs.comp contMDiff_snd p))))) hβf
  have hv0 : ∀ y, (β (0, y)).2 = v y := fun y =>
    congrArg Prod.snd (hβf 0 le_rfl (lt_min hδ₁ hd) y)
  have hle : min δ (d / 2) ≤ δ := min_le_left _ _
  refine ⟨β, min δ (d / 2), lt_min hδ (half_pos hd), fun p hp => hloc p (hp.trans_le hle),
    hinj.mono fun p hp => lt_of_lt_of_le hp hle, fun p hp => hor p (hp.trans_le hle),
    fun s h0 h1 => hβf s h0 ((h1.trans_le hle).trans_le hδ'), fun p hp => hr p (hp.trans_le hle),
    fun p hp => ?_⟩
  rw [hv0] at hp ⊢
  show g₂ p - χ (v p.2) * (g₂ p - v p.2) = v p.2
  rw [hχ1 _ (hp.trans_le (min_le_right _ _)), one_mul, sub_sub_cancel]

end FurtherTheorems.GraphLikeBasis
