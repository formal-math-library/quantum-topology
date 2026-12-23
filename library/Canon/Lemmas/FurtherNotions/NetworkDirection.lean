/-
Directions of graphs in connecting manifolds.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.NearMark

/-!
# Directions in the connecting manifold

At a marked point of the double of a world sheet the ribbon of a graph is directed into the
connecting manifold, and the ribbon of a boundary field starts at its insertion.  So a graph that
follows a network runs in the direction of its ribbons there.  As in
`Canon.Lemmas.FurtherTheory.FRSCorrelator.NearMark` the cobordisms of the construction are not used,
so that the file can be read next to wrong variants of their definition.

## Main result

* `FurtherTheory.FRSCorrelator.exists_velocity_ne`: at a boundary field the graph of a connecting
  manifold does not run against the ribbons of a network.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR BordismB RibbonGraphB Manifold Filter
open DefectTQFT DefectTQFT.FRS
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

/-- A boundary field has a ribbon that starts at its insertion. -/
theorem exists_strand_zero {N : Network X} (hN : N.IsFRS D) (b : X.Bdry) :
    ∃ r, N.strand r 0 = (X.bdryPt b, 0) := by
  obtain ⟨c, hc, -⟩ := hN.1.2.2.2.1 b
  obtain ⟨bot, top, ⟨hbot, -⟩, hcol, -, -⟩ := hN.1.1 c
  rw [hc] at hcol
  have hlen := congrArg List.length hcol
  simp only [List.length_map, CouponKind.bottom, List.length_cons, List.length_nil] at hlen
  obtain ⟨r₁, r₂, rfl⟩ := List.length_eq_two.1 hlen
  exact ⟨r₂, (hN.2.1.2.2.1 b r₂ ⟨c, hc, by rw [hbot]; rfl⟩).1⟩

/-- A function with positive rate along a regular curve of a surface times the line at its start. -/
theorem exists_rate_pos {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [IsManifold (𝓡∂ 2) ∞ X] {f : ℝ → X × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)) (h0 : curveVelocity f 0 ≠ 0) :
    ∃ φ : X × ℝ → ℝ, (∀ᶠ p in 𝓝 (f 0),
      MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) φ p) ∧ ∃ σ ∈ Ioo (0 : ℝ) 1,
        (∀ s ∈ Icc 0 σ, (0 : ℝ) < (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) φ (f s)
          (curveVelocity f s) : ℝ)) ∧ StrictMonoOn (fun s => φ (f s)) (Icc 0 σ) := by
  let I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  have : IsManifold (𝓡∂ 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hsrc : (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) (f 0)).source ∈ 𝓝 (f 0) :=
    chart_source_mem_nhds _ (f 0)
  have hinv := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) (f 0))
  let w : EuclideanSpace ℝ (Fin 2) × ℝ := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
    (extChartAt I (f 0)) (f 0) (curveVelocity f 0)
  have hw : w ≠ 0 := fun h => h0 (hinv.injective (h.trans (map_zero _).symm))
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw
  let φ : X × ℝ → ℝ := fun p => ℓ (extChartAt I (f 0) p)
  have hφ : ∀ p ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) (f 0)).source,
      HasMFDerivAt I 𝓘(ℝ, ℝ) φ p
        (ℓ.comp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (extChartAt I (f 0)) p)) :=
    fun p hp => ℓ.hasFDerivAt.hasMFDerivAt.comp p (mdifferentiableAt_extChartAt hp).hasMFDerivAt
  refine ⟨φ, Filter.mem_of_superset hsrc fun p hp => (hφ p hp).mdifferentiableAt, ?_⟩
  -- the rate along the curve is continuous near its start
  obtain ⟨σ₁, hσ₁, hsub⟩ : ∃ σ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc 0 σ,
      f s ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) (f 0)).source := by
    have h1 := (hf.continuousOn 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin hsrc
    rw [nhdsWithin_Icc_eq_nhdsGE one_pos] at h1
    obtain ⟨d, hd, hd'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h1
    exact ⟨min d (1 / 2), ⟨lt_min hd (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      fun s hs => hd' ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  have hI : Icc 0 σ₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hσ₁.2.le
  have hder : ∀ s ∈ Icc 0 σ₁, HasDerivWithinAt (fun s => φ (f s))
      (mfderiv I 𝓘(ℝ, ℝ) φ (f s) (curveVelocity f s)) (Icc 0 σ₁) s := fun s hs => by
    let L : ℝ →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) φ (f s)).comp
      (mfderivWithin 𝓘(ℝ, ℝ) I f (Icc 0 1) s)
    have h1 : HasFDerivWithinAt (fun s => φ (f s)) L (Icc 0 σ₁) s :=
      (((hφ _ (hsub s hs)).mdifferentiableAt.hasMFDerivAt.comp_hasMFDerivWithinAt s
        ((hf s (hI hs)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mono
          hI).hasFDerivWithinAt
    exact h1.hasDerivWithinAt
  have huniq := uniqueDiffOn_Icc hσ₁.1
  have hcont : ContinuousOn (derivWithin (fun s => φ (f s)) (Icc 0 σ₁)) (Icc 0 σ₁) := by
    refine ContDiffOn.continuousOn_derivWithin (n := 1) ?_ huniq le_rfl
    have h1 := (contMDiffOn_extChartAt (I := I) (n := 1) (x := f 0)).comp
      ((hf.mono hI).of_le (by simp)) hsub
    exact ℓ.contDiff.comp_contDiffOn h1.contDiffOn
  have h1 : 0 < derivWithin (fun s => φ (f s)) (Icc 0 σ₁) 0 := by
    rw [(hder 0 ⟨le_rfl, hσ₁.1.le⟩).derivWithin (huniq 0 ⟨le_rfl, hσ₁.1.le⟩),
      (hφ _ (mem_of_mem_nhds hsrc)).mfderiv]
    exact hℓ ▸ one_pos
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ ∈ Ioo 0 σ₁, ∀ s ∈ Icc 0 σ,
      0 < derivWithin (fun s => φ (f s)) (Icc 0 σ₁) s := by
    have h2 := (hcont 0 ⟨le_rfl, hσ₁.1.le⟩).preimage_mem_nhdsWithin (Ioi_mem_nhds h1)
    rw [nhdsWithin_Icc_eq_nhdsGE hσ₁.1] at h2
    obtain ⟨d, hd, hd'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h2
    exact ⟨min d (σ₁ / 2), ⟨lt_min hd (half_pos hσ₁.1),
      (min_le_right _ _).trans_lt (half_lt_self hσ₁.1)⟩,
      fun s hs => hd' ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  have hsub' : Icc 0 σ ⊆ Icc 0 σ₁ := Icc_subset_Icc_right hσ.2.le
  refine ⟨σ, ⟨hσ.1, hσ.2.trans hσ₁.2⟩, fun s hs => ?_, ?_⟩
  · rw [← (hder s (hsub' hs)).derivWithin (huniq s (hsub' hs))]
    exact hpos s hs
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 σ)
      (fun s hs => ((hder s (hsub' hs)).continuousWithinAt.mono hsub'))
      (fun s hs => ((hder s (hsub' (interior_subset hs))).mono
        (interior_subset.trans hsub'))) fun s hs => ?_
    rw [← (hder s (hsub' (interior_subset hs))).derivWithin (huniq s (hsub' (interior_subset hs)))]
    exact hpos s (interior_subset hs)

/-- **The direction near a boundary field**: in a connecting manifold some ribbon of the graph does
not run against the ribbons of a network. -/
theorem exists_velocity_ne (he : D.IsConnectingManifold W e)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) W) (b : X.Bdry)
    {N : Network X} (hN : N.IsFRS D) :
    ∃ z ∈ T.figure.1, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ≤ (0 : ℝ), e z.1 = N.strand r s →
      (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ) ≠
        a • curveVelocity (N.strand r) s := by
  by_contra! h
  obtain ⟨r₀, hr₀⟩ := exists_strand_zero hN b
  obtain ⟨m, hm, hpt, hneg, -⟩ := D.marks_bdry b
  obtain ⟨ε, hε, -, hfig, -⟩ := T.exists_isStraightBelow_outCollar
  obtain ⟨φ, hφ, σ, hσ, hrate, hmono⟩ := exists_rate_pos (N.strand_contMDiffOn r₀)
    ((N.framing_independent r₀ 0 ⟨le_rfl, zero_le_one⟩).ne_zero 0)
  -- the line of the collar over the marked point
  let ρ : ℝ → X.carrier × ℝ := fun t => e (W.outCollar (halfLineMk t, m.pt))
  have hρ : Continuous ρ := he.contMDiff.continuous.comp
    (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const))
  have hρ0 : ρ 0 = N.strand r₀ 0 := ((he.outEnd m.pt).trans hpt).trans hr₀.symm
  -- it stays away from the other parts of the network
  let K : Set (X.carrier × ℝ) := (⋃ r, ⋃ (_ : r ≠ r₀), N.strand r '' Icc 0 1) ∪
    N.strand r₀ '' Icc σ 1
  have hK : IsClosed K := by
    refine IsClosed.union ?_ ?_
    · refine isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ => ?_
      exact (isCompact_Icc.image_of_continuousOn (N.strand_contMDiffOn r).continuousOn).isClosed
    · exact (isCompact_Icc.image_of_continuousOn ((N.strand_contMDiffOn r₀).continuousOn.mono
        (Icc_subset_Icc_left hσ.1.le))).isClosed
  have h0K : N.strand r₀ 0 ∉ K := by
    rintro (hr | ⟨s, hs, hs'⟩)
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hr
      obtain ⟨hne, s, hs, hs'⟩ := mem_iUnion.1 hr
      exact hne (N.strand_injective _ _ s hs 0 ⟨le_rfl, zero_le_one⟩ hs').1
    · have := (N.strand_injective _ _ s ⟨hσ.1.le.trans hs.1, hs.2⟩ 0 ⟨le_rfl, zero_le_one⟩ hs').2
      exact absurd (this ▸ hs.1) (not_le.2 hσ.1)
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ ∈ Ioo 0 ε, ∀ t ∈ Icc 0 δ, ρ t ∉ K ∧
      MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) φ (ρ t) := by
    have h2 := (hK.isOpen_compl.eventually_mem h0K).and hφ
    rw [← hρ0] at h2
    have h1 := (hρ.tendsto 0).eventually h2
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (d / 2) (ε / 2), ⟨by positivity, by
      have := min_le_right (d / 2) (ε / 2); linarith⟩, fun t ht => hd' ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have := min_le_left (d / 2) (ε / 2)
    linarith [ht.2]
  -- there it runs along the ribbon of the field, backwards
  let g : ℝ → ℝ := fun s => mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) φ (N.strand r₀ s)
    (curveVelocity (N.strand r₀) s)
  have key : ∀ t ∈ Ioc 0 δ, ∃ s ∈ Ico 0 σ, ρ t = N.strand r₀ s ∧ ∃ a ≤ (0 : ℝ),
      HasDerivAt (fun t => φ (ρ t)) (a * g s) t := by
    intro t ht
    let Ψ := DGGPR.collarLine W.outCollar true
    have hz : (⟨Ψ (-t, m.pt),
        (1 * outward m.positive) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, m.pt)) (-t) 1,
        (1 : ℝ) • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (-t, y)) m.pt m.vec +
          (0 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, m.pt)) (-t) 1, m.colour⟩ :
        Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈
        ribbonsOver Ψ D.surface.marks {v | -outward true * v ∈ Ioo 0 ε} :=
      mem_ribbonsOver_iff.2 ⟨m, hm, -t, by simpa [outward] using ⟨ht.1, ht.2.trans_lt hδ.2⟩,
        1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨r, s, hs, a, ha, hes, hv⟩ := h _ (hfig.superset hz).1
    have hρt : ρ t = N.strand r s := by
      rw [← hes]
      exact congrArg (fun u => e (W.outCollar (halfLineMk u, m.pt))) (by simp [outward])
    obtain ⟨hnK, hd⟩ := hδK t ⟨ht.1.le, ht.2⟩
    obtain rfl : r = r₀ := by
      by_contra hne
      exact hnK (Or.inl (mem_iUnion₂.2 ⟨r, hne, s, hs, hρt.symm⟩))
    have hsσ : s < σ := by
      by_contra hle
      exact hnK (Or.inr ⟨s, ⟨not_lt.1 hle, hs.2⟩, hρt.symm⟩)
    refine ⟨s, ⟨hs.1, hsσ⟩, hρt, a, ha, ?_⟩
    have hp : e (Ψ (-t, m.pt)) = ρ t := hes.trans hρt.symm
    have hΨ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, m.pt)) (-t) :=
      MDifferentiableAt.comp (g := Ψ) (f := fun t : ℝ => (t, m.pt)) (-t)
        (mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar (by simpa [outward] using ht.1)
          m.pt) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have he' := (he.contMDiff.mdifferentiable (by simp)) (Ψ (-t, m.pt))
    have hneg' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) t
        (-ContinuousLinearMap.id ℝ ℝ) := (hasFDerivAt_id t).neg.hasMFDerivAt
    let dφ : X.carrier × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ := fun p =>
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) φ p
    let v : EuclideanSpace ℝ (Fin 2) × ℝ := mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e
      (Ψ (-t, m.pt)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, m.pt)) (-t) (-1 : ℝ))
    have hv' : v = a • curveVelocity (N.strand r) s := by
      refine Eq.trans (congrArg (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (Ψ (-t, m.pt))) ?_) hv
      rw [hneg]
      refine (map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, m.pt)) (-t)) (1 : ℝ)).trans ?_
      simp [outward]
      rfl
    let L : ℝ →L[ℝ] ℝ := (dφ (e (Ψ (-t, m.pt)))).comp ((mfderiv (𝓡∂ (2 + 1))
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (Ψ (-t, m.pt))).comp ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun t => Ψ (t, m.pt)) (-t)).comp (-ContinuousLinearMap.id ℝ ℝ)))
    have hL : HasFDerivAt (fun t => φ (e (Ψ (-t, m.pt)))) L t :=
      ((hp ▸ hd).hasMFDerivAt.comp t (he'.hasMFDerivAt.comp t
        (hΨ.hasMFDerivAt.comp t hneg'))).hasFDerivAt
    have hval : L 1 = a * g s := by
      show dφ (e (Ψ (-t, m.pt))) v = _
      rw [hv', hes]
      exact map_smul (dφ (N.strand r s)) a _
    have hfun : (fun t => φ (ρ t)) = fun t => φ (e (Ψ (-t, m.pt))) := funext fun t =>
      congrArg (fun u => φ (e (W.outCollar (halfLineMk u, m.pt)))) (by simp [outward])
    rw [hfun, ← hval]
    exact hL.hasDerivAt
  have hanti : AntitoneOn (fun t => φ (ρ t)) (Icc 0 δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) (fun t ht => ?_) (fun t ht => ?_)
      fun t ht => ?_
    · exact ((hδK t ht).2.continuousAt.comp hρ.continuousAt).continuousWithinAt
    all_goals
      rw [interior_Icc] at ht
      obtain ⟨s, hs, -, a, ha, hd⟩ := key t ⟨ht.1, ht.2.le⟩
    · exact hd.differentiableAt.differentiableWithinAt
    · rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg ha (hrate s ⟨hs.1, hs.2.le⟩).le
  obtain ⟨s, hs, hst, -⟩ := key δ ⟨hδ.1, le_rfl⟩
  have h1 := hanti ⟨le_rfl, hδ.1.le⟩ ⟨hδ.1.le, le_rfl⟩ hδ.1.le
  simp only [hst, hρ0] at h1
  have h2 : s = 0 := le_antisymm ((hmono.le_iff_le ⟨hs.1, hs.2.le⟩ ⟨le_rfl, hσ.1.le⟩).1 h1) hs.1
  rw [h2, ← hρ0] at hst
  have h3 := congrArg (fun q => halfLineCoord q.1) (W.injective_outCollar (he.injective hst))
  simp only [halfLineCoord_mk_of_nonneg hδ.1.le, halfLineCoord_mk_of_nonneg le_rfl] at h3
  exact hδ.1.ne' h3

end FurtherTheory.FRSCorrelator

end
