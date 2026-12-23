/-
Smoothing topological cell systems.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.Straighten
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.TopSystem
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SmoothBallSuperset

/-!
# Topological cell systems are made smooth

In a smooth three-manifold a topological cell system gives one in which the chart, the slabs and
the balls are local diffeomorphisms: first the chart is straightened by a homeomorphism of the
manifold, then the slabs are straightened relative to their annuli by a homeomorphism that fixes
the chart, and each ball is replaced by a smooth one containing its unit ball.

## Main definitions

* `LatticeConjectures.Skein.IsRegularCellSystem`: cell systems without orientations.

## Main results

* `LatticeConjectures.Skein.IsTopCellSystem.exists_isRegularCellSystem`: the smoothing.
-/

open CombinatorialMapB Set Filter Topology TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- Euclidean space in the three coordinates. -/
private def euclidTriple : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).trans spaceCoord.symm.toContinuousLinearEquiv

/-- The norm of Euclidean space in the coordinates. -/
private theorem spaceNorm_euclidTriple (y : EuclideanSpace ℝ (Fin 3)) :
    spaceNorm (euclidTriple y) = ‖y‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [spaceNorm, euclidTriple, spaceCoord, Fin.sum_univ_three, Real.norm_eq_abs]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Open embeddings of an open set of space with disjoint images, regular on closed sets, are
made regular on compact sets by one homeomorphism of the target that moves only the images of the
given neighbourhoods off the closed sets. -/
theorem exists_regularise {ι : Type*} [Finite ι] {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {f : ι → ℝ × ℝ × ℝ → M} (hf : ∀ i, IsOpenEmbedding (W.domRestrict (f i)))
    (hdisj : Pairwise fun i i' => Disjoint (f i '' W) (f i' '' W))
    {C K U : Set (ℝ × ℝ × ℝ)} (hC : IsCompact C) (hK : IsClosed K) (hU : IsOpen U) (hCU : C ⊆ U)
    (hUW : U ⊆ W)
    (hKr : ∀ i, ∀ x ∈ W ∩ K, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (f i) x) :
    ∃ Ψ : M ≃ₜ M, (∀ y, (∀ i, y ∉ f i '' (U \ K)) → Ψ y = y) ∧
      ∀ i, ∀ x ∈ W ∩ (C ∪ K), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (Ψ ∘ f i) x := by
  let t := euclidTriple
  have ht : ∀ y, IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ t y :=
    t.toDiffeomorph.isLocalDiffeomorph
  let W' : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨t ⁻¹' W, hW.preimage t.continuous⟩
  let g : ι → W' → M := fun i y => f i (t y)
  let e : W' ≃ₜ W := t.toHomeomorph.subtype fun _ => Iff.rfl
  have hg : ∀ i, IsOpenEmbedding (g i) := fun i => (hf i).comp e.isOpenEmbedding
  have hiff : ∀ (φ : ℝ × ℝ × ℝ → M) (y : W'),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : W' => φ (t z)) y ↔
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ φ (t y) := by
    intro φ y
    have hp : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun z : W' => t z.1) y :=
      (W'.isLocalDiffeomorph_val y).comp (K := 𝓘(ℝ, ℝ × ℝ × ℝ)) (P := ℝ × ℝ × ℝ) (ht y.1)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine (hp.localInverse_isLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M)
        (g := fun z : W' => φ (t z.1)) ?_).congr_of_eventuallyEq ?_
      · rwa [hp.localInverse_left_inv hp.localInverse_mem_target]
      · filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with w hw
        exact (congrArg φ (hp.localInverse_right_inv hw)).symm
    · exact hp.comp (K := 𝓡 3) (P := M) h
  have hC' : IsCompact ((fun y : W' => t y.1) ⁻¹' C) := by
    refine W'.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' (K := t ⁻¹' C)
      (t.toHomeomorph.isCompact_preimage.2 hC) fun z hz => ?_
    rw [Subtype.range_coe_subtype]
    exact hUW (hCU hz)
  obtain ⟨Ψ, Z, -, hZ, hΨ, hreg⟩ := exists_homeomorph_regular_family hg
    (C := fun _ => (fun y : W' => t y.1) ⁻¹' C) (K := fun _ => (fun y : W' => t y.1) ⁻¹' K)
    (U := fun _ => (fun y : W' => t y.1) ⁻¹' U)
    (fun _ => hC')
    (fun _ => hK.preimage (t.continuous.comp continuous_subtype_val))
    (fun i y hy => (hiff (f i) y).2 (hKr i _ ⟨y.2, hy⟩))
    (fun _ => hU.preimage (t.continuous.comp continuous_subtype_val))
    (fun _ y hy => hCU hy)
    fun i i' hne => (hdisj hne).mono (by rintro _ ⟨y, -, rfl⟩; exact mem_image_of_mem _ y.2)
      (by rintro _ ⟨y, -, rfl⟩; exact mem_image_of_mem _ y.2)
  refine ⟨Ψ, fun y hy => hΨ y fun hyZ => ?_, fun i x hx => ?_⟩
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (hZ hyZ)
    exact hy i ⟨t z.1, hz, rfl⟩
  · have hmem : t.symm x ∈ W' := by
      change t (t.symm x) ∈ W
      rw [t.apply_symm_apply]
      exact hx.1
    have h := (hiff (Ψ ∘ f i) ⟨t.symm x, hmem⟩).1 (hreg i (by
      simpa only [mem_union, mem_preimage, t.apply_symm_apply] using hx.2))
    rwa [t.apply_symm_apply] at h

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {P ι : Type*}
  {Γ : CombinatorialMapB D V E F}

/-- A cell system without orientations: the chart, the slabs and the balls are injective local
diffeomorphisms. -/
structure IsRegularCellSystem (G : ThickGraph Γ) (tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (Ω : Set (ℝ × ℝ × ℝ)) (chart : ℝ × ℝ × ℝ → M) (slab : P → ℝ × ℝ × ℝ → M)
    (ball : ι → ℝ × ℝ × ℝ → M) : Prop where
  isOpen_kept : IsOpen Ω
  subset_region : Ω ⊆ G.region
  core_subset : G.core ⊆ Ω
  chart_injOn : InjOn chart Ω
  chart_regular : ∀ x ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ chart x
  tube_positive : ∀ p, IsPositiveMap (tube p) {q ∈ slabDom | 1 < planarNorm q}
  slab_injOn : ∀ p, InjOn (slab p) slabDom
  slab_regular : ∀ p, ∀ x ∈ slabDom,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (slab p) x
  slab_disjoint : Pairwise fun p p' => Disjoint (slab p '' slabDom) (slab p' '' slabDom)
  slab_annulus : ∀ p, ∀ q ∈ slabDom, 1 < planarNorm q →
    tube p q ∈ Ω ∧ slab p q = chart (tube p q)
  slab_inner : ∀ p, Disjoint (slab p '' {q ∈ slabDom | planarNorm q ≤ 1}) (chart '' Ω)
  tube_core : ∀ p, ∀ q ∈ slabDom, 1 < planarNorm q → tube p q ∉ G.core
  ball_injective : ∀ i, Function.Injective (ball i)
  ball_regular : ∀ i x, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (ball i) x
  ball_disjoint : Pairwise fun i i' => Disjoint (range (ball i)) (range (ball i'))
  ball_core : ∀ i, Disjoint (range (ball i)) (chart '' G.core)
  covered : ∀ y, y ∈ thinPart chart Ω slab ∨ ∃ i, y ∈ ball i '' {q | spaceNorm q ≤ 1}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The slabs of a topological cell system are regular on their annuli once the chart is regular
on the part. -/
theorem IsTopCellSystem.isLocalDiffeomorphAt_slab {G : ThickGraph Γ}
    {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N K Ω : Set (ℝ × ℝ × ℝ)} {j : ℝ × ℝ × ℝ → M}
    {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M}
    (hs : IsTopCellSystem G tube N K Ω j slab ball) (Ψ : M ≃ₜ M)
    (hreg : ∀ x ∈ N ∩ K, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (Ψ ∘ j) x) {p : P}
    {x : ℝ × ℝ × ℝ} (hx : x ∈ slabWide) (hx' : 3 / 4 ≤ planarNorm x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (Ψ ∘ slab p) x := by
  have hAo : IsOpen {q ∈ slabWide | 1 / 2 < planarNorm q} :=
    isOpen_slabWide.inter (isOpen_lt continuous_const continuous_planarNorm)
  have hxA : x ∈ {q ∈ slabWide | 1 / 2 < planarNorm q} := ⟨hx, by linarith⟩
  have hT := (hs.tube_positive p).isSpaceChart hAo
  have hld : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (tube p) x :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hAo.mem_nhds hxA) fun y hy =>
        hT.contMDiffOn.contMDiffAt (hAo.mem_nhds hy)) (hT.bijective_mfderiv hxA)
  exact (hld.comp (K := 𝓡 3) (P := M) (hreg _
    ⟨hs.tube_mem p x hxA.1 hxA.2, hs.tube_part p x hx hx'⟩)).congr_of_eventuallyEq
    (eventually_of_mem (hAo.mem_nhds hxA) fun y hy =>
      congrArg Ψ (hs.slab_annulus p y hy.1 hy.2))

/-- **Smoothing**: a topological cell system of a smooth manifold gives a regular one with the
same tubes, whose chart is the topological one on a given closed set where that one is regular
already. -/
theorem IsTopCellSystem.exists_isRegularCellSystem [Finite P] {G : ThickGraph Γ}
    {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N K Ω : Set (ℝ × ℝ × ℝ)} {j : ℝ × ℝ × ℝ → M}
    {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M}
    (hs : IsTopCellSystem G tube N K Ω j slab ball) {K₀ : Set (ℝ × ℝ × ℝ)} (hK₀ : IsClosed K₀)
    (hreg₀ : ∀ x ∈ N ∩ K₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ j x) :
    ∃ chart slab' ball', IsRegularCellSystem (M := M) (ι := ι) G tube Ω chart slab' ball' ∧
      ∀ x ∈ N ∩ K₀, chart x = j x := by
  -- the chart
  obtain ⟨Ψ₁, hfix₁, hreg₁⟩ := exists_regularise (ι := Unit) (f := fun _ => j) (C := K)
    (K := K₀) (U := N) hs.isOpen_nhd (fun _ => hs.chart_isOpenEmbedding)
    (fun i i' h => (h (Subsingleton.elim i i')).elim) hs.isCompact_part hK₀
    hs.isOpen_nhd hs.part_subset Subset.rfl (fun _ x hx => hreg₀ x hx)
  have hs₁ := hs.map Ψ₁
  -- the slabs
  obtain ⟨Ψ₂, hfix, hreg₂⟩ := exists_regularise (f := fun p => Ψ₁ ∘ slab p)
    (C := {q | planarNorm q ≤ 3 / 4 ∧ |q.2.2| ≤ 1}) (K := {q | 3 / 4 ≤ planarNorm q})
    (U := slabWide ∩ {q | planarNorm q < 1}) isOpen_slabWide hs₁.slab_isOpenEmbedding
    hs₁.slab_disjoint (isCompact_planarNorm_le (3 / 4) 1)
    (isClosed_le continuous_const continuous_planarNorm)
    (isOpen_slabWide.inter (isOpen_lt continuous_planarNorm continuous_const))
    (fun q hq => ⟨⟨hq.1.trans_lt (by norm_num), by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hq.2
      exact ⟨by linarith, by linarith⟩⟩, show planarNorm q < 1 from hq.1.trans_lt (by norm_num)⟩)
    inter_subset_left (fun p x hx => hs.isLocalDiffeomorphAt_slab Ψ₁
      (fun z hz => hreg₁ () z ⟨hz.1, .inl hz.2⟩) hx.1 hx.2)
  have hfixΩ : ∀ x ∈ Ω, Ψ₂ (Ψ₁ (j x)) = Ψ₁ (j x) := fun x hx => hfix _ fun p ⟨q, hq, he⟩ =>
    disjoint_left.1 (hs₁.slab_inner p) (mem_image_of_mem _ ⟨hq.1.1, le_of_lt hq.1.2⟩)
      ⟨x, hx, he.symm⟩
  have hs₂ := hs₁.map Ψ₂
  have hchart : ∀ s ⊆ Ω, (Ψ₂ ∘ Ψ₁ ∘ j) '' s = (Ψ₁ ∘ j) '' s := fun s hsub =>
    image_congr fun x hx => hfixΩ x (hsub hx)
  -- the balls
  let t := euclidTriple
  choose g R hg hgl hR hsub hrange using fun i =>
    Canon.Smoothing.exists_isLocalDiffeomorph_closedBall_superset
      (f := fun y => Ψ₂ (Ψ₁ (ball i (t y))))
      ((hs₂.ball_isOpenEmbedding i).comp t.toHomeomorph.isOpenEmbedding)
  let ball' : ι → ℝ × ℝ × ℝ → M := fun i q => g i (R i • t.symm q)
  have hrange' : ∀ i, range (ball' i) ⊆ range (Ψ₂ ∘ Ψ₁ ∘ ball i) := fun i => by
    rintro _ ⟨q, rfl⟩
    obtain ⟨y, hy⟩ := hrange i (mem_range_self (R i • t.symm q))
    exact ⟨t y, hy⟩
  have hsub' : {q ∈ slabDom | 1 < planarNorm q} ⊆ {q ∈ slabWide | 1 / 2 < planarNorm q} :=
    fun q hq => ⟨slabDom_subset_slabWide hq.1, lt_trans (by norm_num) hq.2⟩
  refine ⟨Ψ₁ ∘ j, fun p => Ψ₂ ∘ Ψ₁ ∘ slab p, ball', ?_, fun x hx => hfix₁ (j x) ?_⟩
  rotate_left
  · rintro _ ⟨z, hz, he⟩
    exact hz.2 (injOn_iff_injective.2 hs.chart_isOpenEmbedding.injective hz.1 hx.1 he ▸ hx.2)
  exact
  { isOpen_kept := hs.isOpen_kept
    subset_region := hs.kept_subset.trans (hs.part_subset.trans hs.nhd_subset)
    core_subset := hs.core_subset
    chart_injOn := (injOn_iff_injective.2 hs₁.chart_isOpenEmbedding.injective).mono
      (hs.kept_subset.trans hs.part_subset)
    chart_regular := fun x hx => hreg₁ () x
      ⟨hs.part_subset (hs.kept_subset hx), .inl (hs.kept_subset hx)⟩
    tube_positive := fun p =>
      ⟨(hs.tube_positive p).contDiffOn.mono hsub', (hs.tube_positive p).injOn.mono hsub',
        fun q hq => (hs.tube_positive p).det_pos q (hsub' hq)⟩
    slab_injOn := fun p => (injOn_iff_injective.2 (hs₂.slab_isOpenEmbedding p).injective).mono
      slabDom_subset_slabWide
    slab_regular := fun p x hx => hreg₂ p x ⟨slabDom_subset_slabWide hx,
      (le_total (planarNorm x) (3 / 4)).imp (fun h => ⟨h, (abs_lt.2 hx.2).le⟩) id⟩
    slab_disjoint := fun p p' hne => (hs₂.slab_disjoint hne).mono
      (image_mono slabDom_subset_slabWide) (image_mono slabDom_subset_slabWide)
    slab_annulus := fun p q hq hr => by
      refine ⟨hs.tube_kept p q hq hr, ?_⟩
      change Ψ₂ (Ψ₁ (slab p q)) = Ψ₁ (j (tube p q))
      rw [hs.slab_annulus p q (slabDom_subset_slabWide hq) (by linarith),
        hfixΩ _ (hs.tube_kept p q hq hr)]
    slab_inner := fun p => by
      rw [← hchart Ω Subset.rfl]
      exact (hs₂.slab_inner p).mono_left
        (image_mono fun q (hq : q ∈ slabDom ∧ planarNorm q ≤ 1) =>
          (⟨slabDom_subset_slabWide hq.1, hq.2⟩ : q ∈ slabWide ∧ planarNorm q ≤ 1))
    tube_core := hs.tube_core
    ball_injective := fun i a b h =>
      t.symm.injective (smul_right_injective _ (hR i).ne' ((hg i).injective h))
    ball_regular := fun i x => ((t.symm.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (R i) (hR i).ne'))
      ).toDiffeomorph.isLocalDiffeomorph
        x).comp (K := 𝓡 3) (P := M) (hgl i _)
    ball_disjoint := fun i i' hne => (hs₂.ball_disjoint hne).mono (hrange' i) (hrange' i')
    ball_core := fun i => by
      rw [← hchart G.core hs.core_subset]
      exact (hs₂.ball_core i).mono_left (hrange' i)
    covered := fun y => (hs₂.covered y).imp (fun hy => by
        rw [thinPart, ← hchart Ω Subset.rfl]
        exact hy) fun ⟨i, q, hq, he⟩ => by
      obtain ⟨z, hz, hzy⟩ := hsub i ⟨t.symm q, by
        rwa [mem_closedBall_zero_iff, ← spaceNorm_euclidTriple, t.apply_symm_apply], rfl⟩
      refine ⟨i, t ((R i)⁻¹ • z), ?_, ?_⟩
      · change spaceNorm (t _) ≤ 1
        rw [spaceNorm_euclidTriple, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hR i),
          inv_mul_le_iff₀ (hR i), mul_one]
        exact mem_closedBall_zero_iff.1 hz
      · change g i (R i • t.symm (t _)) = y
        rw [t.symm_apply_apply, smul_inv_smul₀ (hR i).ne', hzy, ← he]
        simp }

end LatticeConjectures.Skein
