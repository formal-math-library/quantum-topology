/-
A morphism of linked balls read as a link cobordism.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.SlabCobordism
import Canon.Lemmas.FloerLinks.BallCoordinates.SlabMap
import Canon.Lemmas.FloerLinks.BallCoordinates.SurfacePairs

/-!
# Morphisms as link cobordisms

In product coordinates and a chart of the sphere whose segment misses the surface, a morphism of
linked balls is a link cobordism of `ℝ³` between the links seen in the two charts at the ends.

## Main results

* `FloerLinks.Ball.mem_pairs_end`: the orientation at either end.
* `FloerLinks.Ball.exists_isCobordismInCoordinates`: that cobordism.
-/

open Set Function Filter Metric Module Manifold FoamCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- Equal entries give the same pair. -/
theorem mem_pairs_congr {P : Set (E₄ × E₄ × E₄)} {z z' u u' v v' : E₄} (hz : z = z')
    (hu : u = u') (hv : v = v') (h : (z, u, v) ∈ P) : (z', u', v') ∈ P := by
  subst hz hu hv
  exact h

/-- **The orientation at an end.**  Where a collared surface is read on the slab at the height
`t₀`, the pair (upward vector, velocity) is positive, if up is the side `σ` of that end. -/
theorem mem_pairs_end {S : OrientedSurface (𝓡∂ 4) W} {R bd : Set W} {n : ℕ} {γ : Fin n → ℝ → W}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hcol : IsCollaredAlong R bd γ σ S) {J : W → E₄}
    (hJ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ J) {F C : Set E₄} {P : Set (E₄ × E₄ × E₄)}
    (hF : F = J '' S.carrier) (hC : C = J '' S.boundary) (hCF : C ⊆ F)
    (hP : ∀ y (u v : TangentSpace (𝓡∂ 4) y),
      ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) ∈ S.frames ↔
        (J y, (mfderiv (𝓡∂ 4) (𝓡 4) J y u : E₄), (mfderiv (𝓡∂ 4) (𝓡 4) J y v : E₄)) ∈ P)
    (hpar : ∀ z ∈ F, ∃ (D : Set E₂) (e : E₂ → E₄) (q : E₂), q ∈ D ∧ 0 ≤ q 0 ∧ e q = z ∧
      LinkedBall.IsSurfaceParam F C P D e)
    {M : E₃ × ℝ → E₄} {L : Knot.Link (𝓡 3) E₃ n} {t₀ : ℝ} (i : Fin n) (s : ℝ)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hbd : γ i s ∈ bd) (hγb : ∀ r, γ i r ∈ S.boundary)
    (hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i)) (hγM : ∀ r, J (γ i r) = M (L i r, t₀))
    (hM : DifferentiableAt ℝ M (L i s, t₀)) (hMi : Injective (fderiv ℝ M (L i s, t₀)))
    (hside : σ ∈ posTangentConeAt (Icc (0 : ℝ) 1) t₀)
    (hev : ∀ᶠ r in 𝓝[Icc 0 1] t₀, M (L i s, r) ∈ F) :
    (M (L i s, t₀), fderiv ℝ M (L i s, t₀) (0, 1),
      fderiv ℝ M (L i s, t₀) (deriv (L i) s, 0)) ∈ P := by
  obtain ⟨ε, c, hε, hcs, -, -, hbdc, -, -, hprod, hfr⟩ := hcol
  rw [← hbdc] at hbd
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, hp⟩ := hbd
  obtain rfl : t = 0 := ht
  set D : Set (sphere (0 : E₄) 1 × ℝ) := univ ×ˢ Ico 0 ε
  have hp0 : (p, (0 : ℝ)) ∈ D := ⟨mem_univ _, le_rfl, hε⟩
  -- the collar
  have hc1 := ((hcs (p, 0) hp0).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp (0 : ℝ)
    ((hasMFDerivWithinAt_const p (Ico 0 ε) (0 : ℝ) (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3)).prodMk
      (hasMFDerivWithinAt_id (I := 𝓘(ℝ, ℝ)) (Ico 0 ε) (0 : ℝ)))
    (fun r hr => ⟨mem_univ _, hr⟩)
  have hu := hasDerivWithinAt_read hJ hc1.mdifferentiableWithinAt
  rw [hc1.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩))] at hu
  -- the velocity
  have hv0 := hasDerivWithinAt_read hJ (A := univ)
    ((hγs s).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  rw [mfderivWithin_univ] at hv0
  have hv1 := hv0.hasDerivAt univ_mem
  have hLd : HasDerivAt (L i) (deriv (L i) s) s :=
    ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hv' : HasDerivAt (J ∘ γ i) (fderiv ℝ M (L i s, t₀) (deriv (L i) s, 0)) s := by
    rw [show J ∘ γ i = fun r => M (L i r, t₀) from funext hγM]
    exact hM.hasFDerivAt.comp_hasDerivAt s (hLd.prodMk (hasDerivAt_const s t₀))
  -- the upward vector
  have hw : HasDerivWithinAt (fun r => M (L i s, r)) (fderiv ℝ M (L i s, t₀) (0, 1))
      (Icc 0 1) t₀ :=
    (hM.hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ (L i s)).prodMk (hasDerivAt_id t₀))).hasDerivWithinAt
  rw [← hγM]
  refine LinkedBall.mem_pairs_of_edge hpar hσ hu (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩) ?_
    (congrArg J hp) ?_ hv' rfl ?_ hw (uniqueDiffOn_Icc zero_lt_one t₀ ht₀) hside (hγM s).symm hev
    (fun r e => ?_) ?_
  · refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    simpa using ⟨hr.1.le, hr.2⟩
  · refine eventually_of_mem self_mem_nhdsWithin fun r hr => ?_
    rw [hF]
    exact mem_image_of_mem J (hprod.ge ⟨(p, r), ⟨⟨mem_univ _, hr⟩, i, s, hp⟩, rfl⟩).1
  · refine Eventually.of_forall fun r => ?_
    have hC' : J (γ i r) ∈ C := hC ▸ mem_image_of_mem J (hγb r)
    exact ⟨hCF hC', hC'⟩
  · rw [← map_smul] at e
    simpa using congrArg Prod.snd (hMi e)
  · have h := (hP _ _ _).1 (hfr p i s hp)
    have key : ∀ (y : W) (u : EuclideanSpace ℝ (Fin 4)), y = γ i s →
        σ • (mfderiv (𝓡∂ 4) (𝓡 4) J y u : E₄) = mfderiv (𝓡∂ 4) (𝓡 4) J (γ i s) (σ • u) := by
      rintro _ u rfl
      exact (ContinuousLinearMap.map_smul (mfderiv (𝓡∂ 4) (𝓡 4) J (γ i s)) σ u).symm
    rw [← hv1.unique hv']
    exact mem_pairs_congr rfl (key _ _ hp).symm rfl h

/-- **A morphism as a link cobordism.** -/
theorem exists_isCobordismInCoordinates {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : E₄) 1 × ℝ → Y.space} (hΘ : f.IsAnnulusChart Θ) {q : sphere (0 : E₄) 1}
    {τ : E₃ → sphere (0 : E₄) 1} (hτ : IsSphereChart q τ)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) {c : LinkChart X} {c' : LinkChart Y}
    (hc : ∀ x, f.embedding (c.toFun x) = Θ (τ x, 0)) (hc' : ∀ x, c'.toFun x = Θ (τ x, 1)) :
    ∃ S : Knot.LinkCobordism c.link c'.link, f.IsCobordismInCoordinates Θ τ S := by
  obtain ⟨Pd, M, hMΘ, hMs, hMs', hMd⟩ := exists_slabMap hΘ hτ
  obtain ⟨hΘs, hΘi, -, hΘim, hΘtop, hΘbot, ε₀, hε₀, hprod⟩ := id hΘ
  set J : Y.space → E₄ := UnitBall.val ∘ Pd.symm with hJdef
  have hJ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ J := UnitBall.contMDiff_val.comp Pd.symm.contMDiff
  have hJi : Injective J := UnitBall.val_injective.comp Pd.symm.injective
  have hJd : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡 4) J y) := fun y => by
    rw [hJdef, mfderiv_comp y ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
      ((Pd.symm.contMDiff y).mdifferentiableAt (by simp))]
    exact (UnitBall.bijective_mfderiv_val _).1.comp
      (Pd.symm.mfderivToContinuousLinearEquiv (by simp) y).injective
  obtain ⟨F, C, P, hFc, hF, hC, hCF, hP, hpar⟩ := exists_readSurface f.surface hJ hJi hJd
  have hsub : f.surface.boundary ⊆ f.surface.carrier := by
    intro y hy
    obtain ⟨z, hz, e⟩ : J y ∈ J '' f.surface.carrier := hF ▸ hCF (hC ▸ mem_image_of_mem J hy)
    rwa [← hJi e]
  have hmem : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (M (x, t) ∈ F ↔ Θ (τ x, t) ∈ f.surface.carrier) :=
    fun x t ht => by rw [(hMΘ x t ht).2, hF]; exact hJi.mem_set_image
  -- the links in the two charts
  have hK : ∀ i s, Θ (τ (c.link i s), 0) = f.embedding (X.link i s) := fun i s => by
    rw [← hc, c.isLinkInChart'.2 i s]
  have hK' : ∀ i s, Θ (τ (c'.link i s), 1) = Y.link i s := fun i s => by
    rw [← hc', c'.isLinkInChart'.2 i s]
  have hKmem : ∀ x, Θ (τ x, 0) ∈ f.embedding '' X.link.carrier ↔ x ∈ c.link.carrier := by
    intro x
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨_, ⟨i, s, rfl⟩, e⟩
      rw [← hK] at e
      exact ⟨i, s, c.isChart'.2.2.2.1 (f.injective_embedding' (by rw [hc, hc]; exact e))⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨_, ⟨i, s, rfl⟩, (hK i s).symm⟩
  have hKmem' : ∀ x, Θ (τ x, 1) ∈ Y.link.carrier ↔ x ∈ c'.link.carrier := by
    intro x
    simp only [Knot.Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, e⟩
      rw [← hK'] at e
      exact ⟨i, s, c'.isChart'.2.2.2.1 (by rw [hc', hc']; exact e)⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, s, (hK' i s).symm⟩
  set ε := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε' : ε ≤ 1 / 2 := min_le_right _ _
  have hbot : ∀ x, ∀ t ∈ Ico 0 ε, (M (x, t) ∈ F ↔ x ∈ c.link.carrier) := fun x t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    rw [hmem x t ht', (hprod (τ x) t ht').1 (ht.2.trans_le (min_le_left _ _)), hKmem]
  have htop : ∀ x, ∀ t ∈ Ioc (1 - ε) 1, (M (x, t) ∈ F ↔ x ∈ c'.link.carrier) := fun x t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [hmem x t ht', (hprod (τ x) t ht').2 (by linarith [ht.1, min_le_left ε₀ (1 / 2)]), hKmem']
  have hcov : ∀ z ∈ F, ∃ x, ∃ t ∈ Icc (0 : ℝ) 1, M (x, t) = z := fun z hz => by
    rw [hF] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hΘim.symm ▸ f.surface_subset' hy
    obtain ⟨x, rfl⟩ : p ∈ range τ := by
      rw [hτ.2.2.1]
      exact fun h => hq t ht (by obtain rfl : p = q := h; exact hy)
    exact ⟨x, t, ht, (hMΘ x t ht).2⟩
  have hCt : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, M (x, t) ∉ C := fun x t ht h => by
    have hD : (τ x, t) ∈ (univ ×ˢ Icc 0 1 : Set (sphere (0 : E₄) 1 × ℝ)) :=
      ⟨mem_univ _, Ioo_subset_Icc_self ht⟩
    rw [(hMΘ x t (Ioo_subset_Icc_self ht)).2, hC] at h
    have h' : Θ (τ x, t) ∈ Y.link.carrier ∪ f.embedding '' X.link.carrier :=
      f.boundary_eq' ▸ hJi.mem_set_image.1 h
    rcases h' with h' | h'
    · obtain ⟨p, hp⟩ : Θ (τ x, t) ∈ range fun p => Θ (p, 1) := by
        obtain ⟨-, -, hr, -⟩ := hΘtop
        exact hr ▸ Y.link_subset_boundary' h'
      exact ht.2.ne (congrArg Prod.snd
        (hΘi ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩ hD hp)).symm
    · obtain ⟨⟨p, r⟩, ⟨-, hr⟩, hp⟩ : Θ (τ x, t) ∈ Θ '' (univ ×ˢ {0}) :=
        hΘbot ▸ image_mono X.link_subset_boundary' h'
      obtain rfl : r = 0 := hr
      exact ht.1.ne (congrArg Prod.snd (hΘi ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩ hD hp))
  have hend : ∀ {t₀ : ℝ}, t₀ ∈ Icc (0 : ℝ) 1 → ∀ x, DifferentiableAt ℝ M (x, t₀) ∧
      Injective (fderiv ℝ M (x, t₀)) := fun {t₀} ht x =>
    ⟨(hMs.contDiffAt (M.open_source.mem_nhds (hMΘ x t₀ ht).1)).differentiableAt (by simp),
      (hMd _ (hMΘ x t₀ ht).1).1⟩
  have hcone : ∀ {t σ : ℝ}, t ∈ Icc (0 : ℝ) 1 → t + σ ∈ Icc (0 : ℝ) 1 →
      σ ∈ posTangentConeAt (Icc (0 : ℝ) 1) t := fun ht hσ =>
    mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 1).segment_subset ht hσ)
  obtain ⟨S, hS, hSφ⟩ := LinkedBall.exists_linkCobordism_of_slab hpar hMs hMs' hMd
    (fun x t ht => (hMΘ x t ht).1) hFc hcov hCt hε hε' hbot htop
    (fun i s => mem_pairs_end (Or.inl rfl) f.collar_inner' hJ hF hC hCF hP hpar i s
      (left_mem_Icc.2 zero_le_one) (mem_image_of_mem _ (X.link_subset_boundary'
        (mem_iUnion.2 ⟨i, s, rfl⟩)))
      (fun r => f.boundary_eq' ▸ Or.inr (mem_image_of_mem _ (mem_iUnion.2 ⟨i, r, rfl⟩)))
      (f.contMDiff_embedding'.comp (X.link.contMDiff i))
      (fun r => by rw [(hMΘ _ 0 (left_mem_Icc.2 zero_le_one)).2, hK]; rfl)
      (hend (left_mem_Icc.2 zero_le_one) _).1 (hend (left_mem_Icc.2 zero_le_one) _).2
      (hcone (left_mem_Icc.2 zero_le_one) (by norm_num))
      (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)]
          with r hr hr'
        exact (hbot _ r ⟨hr.1, hr'⟩).2 (mem_iUnion.2 ⟨i, s, rfl⟩)))
    (fun i s => mem_pairs_end (Or.inr rfl) f.collar_outer' hJ hF hC hCF hP hpar i s
      (right_mem_Icc.2 zero_le_one) (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, s, rfl⟩))
      (fun r => f.boundary_eq' ▸ Or.inl (mem_iUnion.2 ⟨i, r, rfl⟩))
      (Y.link.contMDiff i)
      (fun r => by rw [(hMΘ _ 1 (right_mem_Icc.2 zero_le_one)).2, hK']; rfl)
      (hend (right_mem_Icc.2 zero_le_one) _).1 (hend (right_mem_Icc.2 zero_le_one) _).2
      (hcone (right_mem_Icc.2 zero_le_one) (by norm_num))
      (by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show 1 - ε < 1 by linarith))] with r hr hr'
        exact (htop _ r ⟨hr', hr.2⟩).2 (mem_iUnion.2 ⟨i, s, rfl⟩)))
  refine ⟨S, hΘ, ⟨q, hτ, hq⟩, hK, hK',
    fun x t ht => (hS x t ht).trans (hmem x t ht), fun V φ hφ v hv ht => ?_⟩
  intro G
  -- the two chain rules
  have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) G v := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E₃ × ℝ) (𝓡∂ 4) (fun w : E₃ × ℝ => Θ (τ w.1, w.2)) (φ v) :=
      ((hΘs.contMDiffAt (prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2))).comp (φ v)
        ((hτ.1.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff (φ v))).mdifferentiableAt
          (by simp)
    exact h1.comp v (hφ.differentiableAt hv).mdifferentiableAt
  have hev : J ∘ G =ᶠ[𝓝 v] M ∘ φ := by
    filter_upwards [(hφ.differentiableAt hv).continuousAt.preimage_mem_nhds
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds (show φ v ∈ Prod.snd ⁻¹' Ioo 0 1 from ht))]
      with w hw
    exact (hMΘ _ _ (Ioo_subset_Icc_self hw)).2.symm
  have hd : ∀ u, (mfderiv (𝓡∂ 4) (𝓡 4) J (G v) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) G v u) : E₄) =
      fderiv ℝ M (φ v) (fderiv ℝ φ v u) := fun u => by
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 4) (J ∘ G) v =
        (mfderiv (𝓡∂ 4) (𝓡 4) J (G v)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) G v) :=
      mfderiv_comp v ((hJ _).mdifferentiableAt (by simp)) hGd
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv, fderiv_comp v
      (hend (Ioo_subset_Icc_self ht) _).1 (hφ.differentiableAt hv)] at h1
    exact (DFunLike.congr_fun h1 u).symm
  refine (hP _ _ _).2 ?_
  exact mem_pairs_congr hev.self_of_nhds.symm (hd (0, 1)).symm (hd (1, 0)).symm
    (hSφ V φ hφ v hv ht)

end FloerLinks.Ball

end
