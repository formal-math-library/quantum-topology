/-
A sphere compressed along a disc consists of two spheres.
-/
import Canon.Lemmas.Port.Manifold.Chartwise.LevelSphere
import Canon.Lemmas.Port.Manifold.Sphere.Discs
import Canon.Lemmas.Port.Manifold.ThreeSurface.Compress

/-!
# Compressed spheres

A topological sphere that meets a product of a disc and an interval in the rim times the interval
is cut by a circle there into two discs.  The disc above the circle is closed off by one of the two
discs of the compressed sphere; when the compressed sphere is a regular level, so is this part.

## Main results

* `FurtherProofs.TightWeb.exists_outerDisc`: the disc above a circle.
* `FurtherProofs.TightWeb.exists_half`: the part of the compressed sphere above the cut.
* `FurtherProofs.TightWeb.exists_halves`: both parts of the compressed sphere.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open Port

/-- The Euclidean plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [T2Space N] {S : Set N}
  {c : OpenPartialHomeomorph (Plane × ℝ) N}

/-- The circle of a product over a height cuts a sphere that is a cylinder in the product into two
discs.  The upper one meets the product in the upper part of the cylinder. -/
theorem exists_outerDisc (hS : Nonempty (S ≃ₜ sphere (0 : E3) 1))
    (hsrc : c.source = ball 0 2 ×ˢ Ioo (-1) 1) (hc : ∀ p ∈ c.source, c p ∈ S ↔ ‖p.1‖ = 1) {a : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) :
    ∃ f : planeDisc → N, IsEmbedding f ∧ range f ⊆ S ∧
      f '' {p | ‖p.1‖ = 1} = c '' sphere 0 1 ×ˢ {a} ∧
      (∀ p ∈ c.source, c p ∈ range f ↔ ‖p.1‖ = 1 ∧ a ≤ p.2) ∧
      ∃ V, IsOpen V ∧ S ∩ V = range f \ c '' sphere 0 1 ×ˢ {a} := by
  have hmem : ∀ x : Plane, ‖x‖ = 1 → ∀ t ∈ Ioo (-1 : ℝ) 1, (x, t) ∈ c.source := fun x hx t ht => by
    rw [hsrc]
    exact ⟨mem_ball_zero_iff.2 (by rw [hx]; exact one_lt_two), ht⟩
  obtain ⟨ι⟩ : Nonempty (ℂ ≃ₗᵢ[ℝ] Plane) := ⟨Complex.orthonormalBasisOneI.repr⟩
  have hι : ∀ z : Circle, ‖ι z‖ = 1 := fun z => by rw [ι.norm_map, z.norm_coe]
  let γ : Circle → N := fun z => c (ι z, a)
  have hγ : Continuous γ := c.continuousOn.comp_continuous
    ((ι.continuous.comp continuous_subtype_val).prodMk continuous_const) fun z => hmem _ (hι z) a ha
  have hγi : Injective γ := fun z w h => Circle.ext (ι.injective (congrArg Prod.fst
    (c.injOn (hmem _ (hι z) a ha) (hmem _ (hι w) a ha) h)))
  set R : Set N := c '' sphere 0 1 ×ˢ {a} with hR
  have hγr : range γ = R := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(ι z, a), ⟨mem_sphere_zero_iff_norm.2 (hι z), rfl⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      obtain rfl : t = a := ht
      have hx' : ‖ι.symm x‖ = 1 := by rw [ι.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 hx
      exact ⟨⟨ι.symm x, mem_sphere_zero_iff_norm.2 hx'⟩, by simp [γ]⟩
  have hγS : range γ ⊆ S := by
    rintro _ ⟨z, rfl⟩
    exact (hc (ι z, a) (hmem _ (hι z) a ha)).2 (hι z)
  obtain ⟨e⟩ := hS
  obtain ⟨f, g, hf, hg, hfr, hgr, hfg, hfgS⟩ := exists_discs_of_homeomorph_sphere e hγ hγi hγS
  rw [hγr] at hfr hgr hfg
  have hfc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hgc : IsClosed (range g) := (isCompact_range hg.continuous).isClosed
  have hfS : range f ⊆ S := hfgS ▸ subset_union_left
  have hgS : range g ⊆ S := hfgS ▸ subset_union_right
  -- the two parts of the cylinder
  let L : Set ℝ → Set N := fun J => c '' sphere 0 1 ×ˢ J
  have hLmem : ∀ {J : Set ℝ}, J ⊆ Ioo (-1) 1 → ∀ p ∈ sphere (0 : Plane) 1 ×ˢ J, p ∈ c.source :=
    fun hJ p hp => hmem p.1 (mem_sphere_zero_iff_norm.1 hp.1) p.2 (hJ hp.2)
  have hside : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioo (-1) 1 → a ∉ J →
      L J ⊆ (range g)ᶜ ∨ L J ⊆ (range f)ᶜ := by
    intro J hJ hJ1 hJa
    have hL : IsPreconnected (L J) := ((isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank]; simp) 0 1).prod hJ).image c
      (c.continuousOn.mono fun p hp => hLmem hJ1 p hp)
    have hLR : Disjoint (L J) R := by
      rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      have := c.injOn (hLmem (singleton_subset_iff.2 ha) q hq) (hLmem hJ1 p hp) hqp
      exact hJa (hq.2 ▸ this ▸ hp.2)
    have hLS : L J ⊆ S := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hc p (hLmem hJ1 p hp)).2 (mem_sphere_zero_iff_norm.1 hp.1)
    refine isPreconnected_iff_subset_of_disjoint.1 hL _ _ hgc.isOpen_compl hfc.isOpen_compl
      (fun y hy => ?_) ?_
    · by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      exact disjoint_left.1 hLR hy (hfg ⟨h.2, h.1⟩)
    · refine eq_empty_of_forall_notMem fun y hy => ?_
      exact (hfgS.symm ▸ hLS hy.1 : y ∈ range f ∪ range g).elim hy.2.2 hy.2.1
  -- each disc has points near the circle
  have hnot : ∀ {F : planeDisc → N}, IsEmbedding F → range F ⊆ S → F '' {p | ‖p.1‖ = 1} = R →
      L (Ioo (-1) a) ⊆ (range F)ᶜ → ¬ L (Ioo a 1) ⊆ (range F)ᶜ := by
    intro F hF hFS hFR h₁ h₂
    obtain ⟨q₀, hq₀, hq₀c⟩ : γ 1 ∈ F '' {p | ‖p.1‖ = 1} := by
      rw [hFR, ← hγr]
      exact mem_range_self _
    obtain ⟨U, hU, hUF⟩ := isOpen_induced_iff.1 (c.open_target.preimage hF.continuous)
    have hq₀U : q₀.1 ∈ U := by
      change q₀ ∈ Subtype.val ⁻¹' U
      rw [hUF, mem_preimage, hq₀c]
      exact c.map_source (hmem _ (hι 1) a ha)
    obtain ⟨x, hxU, hx⟩ := mem_closure_iff.1 (show q₀.1 ∈ closure (ball (0 : Plane) 1) by
      rw [closure_ball _ one_ne_zero]; exact q₀.2) U hU hq₀U
    set q : planeDisc := ⟨x, ball_subset_closedBall hx⟩
    have hqt : F q ∈ c.target := by
      have : q ∈ Subtype.val ⁻¹' U := hxU
      rwa [hUF] at this
    have hp := c.map_target hqt
    have hp1 : ‖(c.symm (F q)).1‖ = 1 := (hc _ hp).1 (by
      rw [c.right_inv hqt]
      exact hFS (mem_range_self q))
    have hp2 := hp
    rw [hsrc] at hp2
    have hin : ∀ J : Set ℝ, (c.symm (F q)).2 ∈ J → F q ∈ L J := fun J hJ =>
      ⟨c.symm (F q), ⟨mem_sphere_zero_iff_norm.2 hp1, hJ⟩, c.right_inv hqt⟩
    rcases lt_trichotomy (c.symm (F q)).2 a with h | h | h
    · exact h₁ (hin _ ⟨hp2.2.1, h⟩) (mem_range_self q)
    · obtain ⟨q', hq', hqq'⟩ : F q ∈ F '' {p | ‖p.1‖ = 1} := hFR ▸ hin {a} h
      rw [hF.injective hqq'] at hq'
      exact (mem_ball_zero_iff.1 hx).ne hq'
    · exact h₂ (hin _ ⟨h, hp2.2.2⟩) (mem_range_self q)
  have hfin : ∀ {F G : planeDisc → N}, IsEmbedding F → F '' {p | ‖p.1‖ = 1} = R → R ⊆ range G →
      IsClosed (range G) → range F ∩ range G ⊆ R → range F ∪ range G = S →
      L (Ioo (-1) a) ⊆ (range F)ᶜ → L (Ioo a 1) ⊆ (range G)ᶜ →
      ∃ f : planeDisc → N, IsEmbedding f ∧ range f ⊆ S ∧ f '' {p | ‖p.1‖ = 1} = R ∧
        (∀ p ∈ c.source, c p ∈ range f ↔ ‖p.1‖ = 1 ∧ a ≤ p.2) ∧
        ∃ V, IsOpen V ∧ S ∩ V = range f \ R := by
    intro F G hF hFR hRG hG hFG hFGS h₁ h₂
    refine ⟨F, hF, hFGS ▸ subset_union_left, hFR, fun p hp => ?_, (range G)ᶜ, hG.isOpen_compl, ?_⟩
    · have hp' := hp
      rw [hsrc] at hp'
      constructor
      · intro h
        have h1 : ‖p.1‖ = 1 := (hc p hp).1 (hFGS ▸ Or.inl h)
        exact ⟨h1, not_lt.1 fun hlt =>
          h₁ ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, hp'.2.1, hlt⟩, rfl⟩ h⟩
      · rintro ⟨h1, h2⟩
        rcases h2.eq_or_lt with h2 | h2
        · have : c p ∈ R := ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, h2.symm⟩, rfl⟩
          exact image_subset_range _ _ (hFR.symm ▸ this)
        · exact (hFGS.symm ▸ (hc p hp).2 h1 : c p ∈ range F ∪ range G).resolve_right
            (h₂ ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, h2, hp'.2.2⟩, rfl⟩)
    · ext y
      constructor
      · rintro ⟨hy, hyG⟩
        exact ⟨(hFGS.symm ▸ hy : y ∈ range F ∪ range G).resolve_right hyG, fun h => hyG (hRG h)⟩
      · rintro ⟨hy, hyR⟩
        exact ⟨hFGS ▸ Or.inl hy, fun h => hyR (hFG ⟨hy, h⟩)⟩
  have hs₁ := hside _ (isPreconnected_Ioo (a := (-1 : ℝ)) (b := a)) (Ioo_subset_Ioo_right ha.2.le)
    fun h => lt_irrefl _ h.2
  have hs₂ := hside _ (isPreconnected_Ioo (a := a) (b := 1)) (Ioo_subset_Ioo_left ha.1.le)
    fun h => lt_irrefl _ h.1
  rcases hs₁ with h₁ | h₁ <;> rcases hs₂ with h₂ | h₂
  · exact absurd h₂ (hnot hg hgS hgr h₁)
  · exact hfin hg hgr (hfr ▸ image_subset_range _ _) hfc (inter_comm _ _ ▸ hfg)
      (union_comm _ _ ▸ hfgS) h₁ h₂
  · exact hfin hf hfr (hgr ▸ image_subset_range _ _) hgc hfg hfgS h₁ h₂
  · exact absurd h₂ (hnot hf hfS hfr h₁)

/-- When the compressed sphere is a regular level, so is its part above the cut.  It consists of a
disc of the sphere and a closed subset of the product. -/
theorem exists_half [ChartedSpace E3 N] (hS : Nonempty (S ≃ₜ sphere (0 : E3) 1))
    (hsrc : c.source = ball 0 2 ×ˢ Ioo (-1) 1) (hc : ∀ p ∈ c.source, c p ∈ S ↔ ‖p.1‖ = 1)
    {W : Set N} (hW : IsOpen W) {h : N → ℝ} (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h W)
    (hreg : ∀ x ∈ W, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hzero : {x | x ∈ W ∧ h x = 0} = compressed S c) :
    ∃ A Q : Set N, A ⊆ S ∧ IsClosed A ∧ IsPathConnected A ∧
      (∀ p ∈ c.source, c p ∈ A ↔ ‖p.1‖ = 1 ∧ 3 / 4 ≤ p.2) ∧
      (∃ V, IsOpen V ∧ A \ c.target ⊆ V ∧ S ∩ V ⊆ A) ∧ IsClosed Q ∧ Q ⊆ c.target ∧
      IsLevelSphere (A ∪ Q) := by
  obtain ⟨f, hf, hfS, hfr, hfc, V, hV, hSV⟩ := exists_outerDisc hS hsrc hc (a := 3 / 4)
    (by norm_num)
  set R : Set N := c '' sphere 0 1 ×ˢ {3 / 4}
  set A := range f
  have hsq : ∀ q : planeDisc, ‖q.1‖ ^ 2 ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨sq_nonneg _, (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 q.2)⟩
  let γ : planeDisc → Plane × ℝ := fun q => (q.1, compressionHeight (‖q.1‖ ^ 2))
  have hγs : ∀ q, γ q ∈ c.source := fun q => by
    have := (compressionHeight.spec (hsq q)).1
    rw [hsrc]
    exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 q.2).trans_lt one_lt_two),
      by linarith [this.1], by linarith [this.2]⟩
  have hγ : Continuous γ := continuous_subtype_val.prodMk
    (compressionHeight.continuousOn.comp_continuous (by fun_prop) hsq)
  have hg : IsEmbedding (c ∘ γ) := ((c.continuousOn.comp_continuous hγ hγs).isClosedEmbedding
    fun x y hxy => Subtype.ext (congrArg Prod.fst (c.injOn (hγs x) (hγs y) hxy))).isEmbedding
  have hgr : (c ∘ γ) '' {p | ‖p.1‖ = 1} = R := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨γ q, ⟨mem_sphere_zero_iff_norm.2 hq, by
        simp [γ, show ‖q.1‖ = 1 from hq, compressionHeight.apply_one]⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      obtain rfl : t = 3 / 4 := ht
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      exact ⟨⟨x, sphere_subset_closedBall hx⟩, hx1, by
        simp [γ, hx1, compressionHeight.apply_one]⟩
  set Q : Set N := range (c ∘ γ)
  have hQc : IsClosed Q := (isCompact_range hg.continuous).isClosed
  have hQt : Q ⊆ c.target := by
    rintro _ ⟨q, rfl⟩
    exact c.map_source (hγs q)
  have hAQ : A ∩ Q ⊆ R := by
    rintro _ ⟨hA, q, rfl⟩
    obtain ⟨h1, -⟩ := (hfc _ (hγs q)).1 hA
    exact hgr ▸ ⟨q, h1, rfl⟩
  have hRA : R ⊆ A := hfr ▸ image_subset_range _ _
  -- the part is open in the compressed sphere
  set C : Set (Plane × ℝ) := closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)
  have hCs : C ⊆ c.source := fun p hp => by
    rw [hsrc]
    exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).trans_lt one_lt_two),
      by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hCc : IsClosed (c '' C) := (((isCompact_closedBall _ _).prod isCompact_Icc
    ).image_of_continuousOn (c.continuousOn.mono hCs)).isClosed
  set O : Set N := (V \ c '' C) ∪ c '' (c.source ∩ Prod.snd ⁻¹' Ioi 0)
  have hO : IsOpen O := (hV.sdiff hCc).union (c.isOpen_image_of_subset_source
    (c.open_source.inter (isOpen_Ioi.preimage continuous_snd)) inter_subset_left)
  have hTO : A ∪ Q = {x | x ∈ W ∩ O ∧ h x = 0} := by
    have hT : ∀ x, x ∈ compressed S c ↔ x ∈ W ∧ h x = 0 := fun x => by rw [← hzero]; rfl
    suffices H : ∀ x, x ∈ A ∪ Q ↔ x ∈ compressed S c ∧ x ∈ O by
      ext x
      rw [H, hT]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    intro x
    by_cases hx : x ∈ c.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ c.source, c p = x := ⟨c.symm x, c.map_target hx, c.right_inv hx⟩
      have hQ : c p ∈ Q ↔ ‖p.1‖ ≤ 1 ∧ p.2 = compressionHeight (‖p.1‖ ^ 2) := by
        constructor
        · rintro ⟨q, hq⟩
          obtain rfl := c.injOn (hγs q) hp hq
          exact ⟨mem_closedBall_zero_iff.1 q.2, rfl⟩
        · exact fun hq =>
            ⟨⟨p.1, mem_closedBall_zero_iff.2 hq.1⟩, congrArg c (Prod.ext rfl hq.2.symm)⟩
      have hpos : ‖p.1‖ ≤ 1 → compressionHeight (‖p.1‖ ^ 2) ∈ Ioc (0 : ℝ) (3 / 4) := fun h1 =>
        have := hsq ⟨p.1, mem_closedBall_zero_iff.2 h1⟩
        ⟨compressionHeight.pos this, (compressionHeight.spec this).1.2⟩
      rw [IsCompressionChart.mem_compressed_iff hp, sq_norm_eq_compressionProfile_iff, mem_union,
        hfc p hp, hQ]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have h0 : 0 < p.2 := by linarith
          exact ⟨Or.inl ⟨h1, by rwa [abs_of_pos h0]⟩, Or.inr ⟨p, ⟨hp, h0⟩, rfl⟩⟩
        · have h0 : 0 < p.2 := h2.symm ▸ (hpos h1).1
          exact ⟨Or.inr ⟨h1, Or.inl h2⟩, Or.inr ⟨p, ⟨hp, h0⟩, rfl⟩⟩
      · rintro ⟨hpT, ⟨hpV, hpC⟩ | ⟨q, ⟨hq, hq0⟩, hqp⟩⟩
        · rcases hpT with ⟨h1, -⟩ | ⟨h1, h2⟩
          · exact Or.inl ((hfc p hp).1 (hSV.subset ⟨(hc p hp).2 h1, hpV⟩).1)
          · refine absurd ⟨p, ⟨mem_closedBall_zero_iff.2 h1, ?_⟩, rfl⟩ hpC
            have := hpos h1
            rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> linarith [this.1, this.2]
        · obtain rfl := c.injOn hq hp hqp
          have h0 : 0 < q.2 := hq0
          rcases hpT with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
          · exact Or.inl ⟨h1, by rwa [abs_of_pos h0] at h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · linarith [(hpos h1).1]
    · have h1 : x ∈ O ↔ x ∈ V := by
        refine ⟨fun h => ?_, fun h => Or.inl ⟨h, fun ⟨p, hp, hpx⟩ =>
          hx (hpx ▸ c.map_source (hCs hp))⟩⟩
        rcases h with h | ⟨p, hp, rfl⟩
        · exact h.1
        · exact absurd (c.map_source hp.1) hx
      have h2 : x ∉ R := fun ⟨p, hp, hpx⟩ => hx (hpx ▸ c.map_source (by
        rw [hsrc]
        exact ⟨mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hp.1]; exact one_lt_two), by
          rw [show p.2 = 3 / 4 from hp.2]; norm_num⟩))
      rw [IsCompressionChart.mem_compressed_iff_of_notMem hx, h1, mem_union,
        or_iff_left fun h => hx (hQt h)]
      exact ⟨fun h => hSV.superset ⟨h, h2⟩, fun h => (hSV.subset h).1⟩
  have hRt : R ⊆ c.target := hgr ▸ (image_subset_range _ _).trans hQt
  refine ⟨A, Q, hfS, (isCompact_range hf.continuous).isClosed, ?_, hfc,
    ⟨V, hV, fun x hx => (hSV.superset ⟨hx.1, fun h => hx.2 (hRt h)⟩).2,
      fun x hx => (hSV.subset hx).1⟩, hQc, hQt, ?_, W ∩ O, h, hW.inter hO,
    hh.mono inter_subset_left, fun x hx => hreg x hx.1, hTO⟩
  · have : PathConnectedSpace planeDisc := isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : Plane) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    exact isPathConnected_range hf.continuous
  · exact nonempty_homeomorph_sphere_of_discs hf hg (hfr.trans hgr.symm) (hfr.symm ▸ hAQ)

/-- When the compressed sphere is a regular level, it consists of two spheres: each of them is a
disc of the sphere and a closed subset of the product. -/
theorem exists_halves [ChartedSpace E3 N] (hS : Nonempty (S ≃ₜ sphere (0 : E3) 1))
    (hsrc : c.source = ball 0 2 ×ˢ Ioo (-1) 1) (hc : ∀ p ∈ c.source, c p ∈ S ↔ ‖p.1‖ = 1)
    {W : Set N} (hW : IsOpen W) {h : N → ℝ} (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h W)
    (hreg : ∀ x ∈ W, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hzero : {x | x ∈ W ∧ h x = 0} = compressed S c) :
    ∃ A Q : Bool → Set N, (∀ s, A s ⊆ S ∧ IsPathConnected (A s) ∧
        (∀ p ∈ c.source, c p ∈ A s → p.2 ≠ 0) ∧
        (∃ V, IsOpen V ∧ A s \ c.target ⊆ V ∧ S ∩ V ⊆ A s) ∧
        IsClosed (Q s) ∧ Q s ⊆ c.target ∧ IsLevelSphere (A s ∪ Q s)) ∧
      Disjoint (A false) (A true) ∧ S ⊆ A false ∪ A true ∪ c.target := by
  let ρ : Plane × ℝ ≃ₜ Plane × ℝ := (Homeomorph.refl Plane).prodCongr (Homeomorph.neg ℝ)
  set c' := ρ.transOpenPartialHomeomorph c
  have hsrc' : c'.source = ball 0 2 ×ˢ Ioo (-1) 1 := by
    ext p
    change ρ p ∈ c.source ↔ _
    rw [hsrc]
    exact and_congr_right fun _ => ⟨fun h => ⟨neg_lt.1 h.2, neg_lt_neg_iff.1 h.1⟩,
      fun h => ⟨neg_lt_neg h.2, neg_lt.1 h.1⟩⟩
  have hc' : ∀ p ∈ c'.source, c' p ∈ S ↔ ‖p.1‖ = 1 := fun p hp => hc (ρ p) hp
  have hρ : ∀ p, c' (ρ p) = c p := fun p => congrArg c (ρ.left_inv p)
  have hρs : ∀ p ∈ c.source, ρ p ∈ c'.source := fun p hp => by
    change ρ (ρ p) ∈ c.source
    rwa [show ρ (ρ p) = p from ρ.left_inv p]
  have hz' : compressed S c' = compressed S c := by
    ext x
    by_cases hx : x ∈ c.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ c.source, c p = x := ⟨c.symm x, c.map_target hx, c.right_inv hx⟩
      rw [IsCompressionChart.mem_compressed_iff hp, ← hρ,
        IsCompressionChart.mem_compressed_iff (hρs p hp)]
      change _ = compressionProfile (-p.2) ↔ _
      rw [compressionProfile.apply_neg]
      rfl
    · exact (IsCompressionChart.mem_compressed_iff_of_notMem (e := c') hx).trans
        (IsCompressionChart.mem_compressed_iff_of_notMem hx).symm
  obtain ⟨A₀, Q₀, hA₀, hA₀c, hA₀p, hA₀m, ⟨V₀, hV₀, hV₀A, hV₀S⟩, hQ₀, hQ₀t, hZ₀⟩ :=
    exists_half hS hsrc hc hW hh hreg hzero
  obtain ⟨A₁, Q₁, hA₁, hA₁c, hA₁p, hA₁m, ⟨V₁, hV₁, hV₁A, hV₁S⟩, hQ₁, hQ₁t, hZ₁⟩ :=
    exists_half hS hsrc' hc' hW hh hreg (hzero.trans hz'.symm)
  have hA₁m' : ∀ p ∈ c.source, c p ∈ A₁ ↔ ‖p.1‖ = 1 ∧ p.2 ≤ -(3 / 4) := fun p hp => by
    rw [← hρ, hA₁m _ (hρs p hp)]
    exact and_congr_right fun _ => le_neg
  have htgt : ∀ x ∈ c.target, ∃ p ∈ c.source, c p = x := fun x hx =>
    ⟨c.symm x, c.map_target hx, c.right_inv hx⟩
  obtain ⟨v, hv⟩ : ∃ v : Plane, ‖v‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hvs : ∀ t ∈ Ioo (-1 : ℝ) 1, (v, t) ∈ c.source := fun t ht => by
    rw [hsrc]
    exact ⟨mem_ball_zero_iff.2 (by rw [hv]; exact one_lt_two), ht⟩
  have hd : Disjoint A₀ A₁ := by
    have hv₀ : c (v, 3 / 4) ∈ A₀ := (hA₀m _ (hvs _ (by norm_num))).2 ⟨hv, le_rfl⟩
    refine disjoint_left.2 ((isPreconnected_iff_subset_of_disjoint.1
      hA₀p.isConnected.isPreconnected A₁ᶜ V₁ hA₁c.isOpen_compl hV₁ (fun x hx => ?_)
        ?_).resolve_right fun h => ?_)
    · by_contra hx'
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hx'
      by_cases hxt : x ∈ c.target
      · obtain ⟨p, hp, rfl⟩ := htgt x hxt
        linarith [((hA₀m p hp).1 hx).2, ((hA₁m' p hp).1 hx'.1).2]
      · exact hx'.2 (hV₁A ⟨hx'.1, hxt⟩)
    · exact eq_empty_of_forall_notMem fun x hx => hx.2.1 (hV₁S ⟨hA₀ hx.1, hx.2.2⟩)
    · have := ((hA₁m' _ (hvs _ (by norm_num))).1 (hV₁S ⟨hA₀ hv₀, h hv₀⟩)).2
      norm_num at this
  have hcov : S ⊆ A₀ ∪ A₁ ∪ c.target := by
    set B : Set N := c '' sphere 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)
    have hBs : sphere (0 : Plane) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4) ⊆ c.source := fun p hp => by
      rw [hsrc]
      exact ⟨mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hp.1]; exact one_lt_two),
        by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hBc : IsClosed B := (((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
      (c.continuousOn.mono hBs)).isClosed
    have hsub : S ∩ (V₀ ∪ V₁ ∪ c.target) ⊆ A₀ ∪ A₁ ∪ B := by
      rintro x ⟨hx, (h | h) | h⟩
      · exact Or.inl (Or.inl (hV₀S ⟨hx, h⟩))
      · exact Or.inl (Or.inr (hV₁S ⟨hx, h⟩))
      · obtain ⟨p, hp, rfl⟩ := htgt x h
        have h1 := (hc p hp).1 hx
        rcases le_or_gt (3 / 4) p.2 with h2 | h2
        · exact Or.inl (Or.inl ((hA₀m p hp).2 ⟨h1, h2⟩))
        rcases le_or_gt p.2 (-(3 / 4)) with h3 | h3
        · exact Or.inl (Or.inr ((hA₁m' p hp).2 ⟨h1, h3⟩))
        · exact Or.inr ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, h3.le, h2.le⟩, rfl⟩
    have hBt : B ⊆ c.target := by
      rintro _ ⟨p, hp, rfl⟩
      exact c.map_source (hBs hp)
    have hsup : A₀ ∪ A₁ ∪ B ⊆ V₀ ∪ V₁ ∪ c.target := by
      intro x hx
      by_cases hxt : x ∈ c.target
      · exact Or.inr hxt
      · rcases hx with (h | h) | h
        · exact Or.inl (Or.inl (hV₀A ⟨h, hxt⟩))
        · exact Or.inl (Or.inr (hV₁A ⟨h, hxt⟩))
        · exact absurd (hBt h) hxt
    have hconn := (isCompact_and_isConnected_of_homeomorph hS).2.isPreconnected
    have hv₀ : c (v, 0) ∈ B := ⟨(v, 0), ⟨mem_sphere_zero_iff_norm.2 hv, by norm_num⟩, rfl⟩
    have := (isPreconnected_iff_subset_of_disjoint.1 hconn (V₀ ∪ V₁ ∪ c.target) (A₀ ∪ A₁ ∪ B)ᶜ
      ((hV₀.union hV₁).union c.open_target) ((hA₀c.union hA₁c).union hBc).isOpen_compl
      (fun x _ => ?_) ?_).resolve_right fun h => h ((hc _ (hvs 0 (by norm_num))).2 hv) (Or.inr hv₀)
    · exact fun x hx => (hsub ⟨hx, this hx⟩).imp_right fun h => hBt h
    · by_cases hx : x ∈ A₀ ∪ A₁ ∪ B
      · exact Or.inl (hsup hx)
      · exact Or.inr hx
    · exact eq_empty_of_forall_notMem fun x hx => hx.2.2 (hsub ⟨hx.1, hx.2.1⟩)
  refine ⟨fun s => bif s then A₁ else A₀, fun s => bif s then Q₁ else Q₀, fun s => ?_, hd, hcov⟩
  cases s
  · exact ⟨hA₀, hA₀p, fun p hp hpA h0 => by linarith [((hA₀m p hp).1 hpA).2],
      ⟨V₀, hV₀, hV₀A, hV₀S⟩, hQ₀, hQ₀t, hZ₀⟩
  · exact ⟨hA₁, hA₁p, fun p hp hpA h0 => by linarith [((hA₁m' p hp).1 hpA).2],
      ⟨V₁, hV₁, hV₁A, hV₁S⟩, hQ₁, hQ₁t, hZ₁⟩

end FurtherProofs.TightWeb
