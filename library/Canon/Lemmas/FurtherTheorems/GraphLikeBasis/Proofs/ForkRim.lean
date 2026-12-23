/-
The rim of a fork disc.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkCut
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimArc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.StripEnds
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.WideInterval

/-!
# The rim of a fork disc

A fork disc of a planar handlebody meets the rim of the surface in an arc, on which the two banded
points of the fork lie.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsForkDisc.exists_isWideInterval`: the arc is a wide interval for the
  two banded points.
* `FurtherTheorems.GraphLikeBasis.IsForkDisc.exists_shadow_notMem`: near the rim no line of the collar
  meets both the disc and the rest of the graph.
* `FurtherTheorems.GraphLikeBasis.IsForkDisc.exists_isRimPush`: the disc can be pushed off the rim.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Topology Skein FurtherTheory.ColouredRelExists

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {S E : ExtendedSurface}
  {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ}

/-- **The rim of a fork disc is a wide interval** of the boundary surface for the two banded points
of the fork, one way or the other. -/
theorem IsForkDisc.exists_isWideInterval [IsEmpty E.surface.carrier] {h₁ h₂ h₃ : Fin nE × Bool}
    {c : ℝ → F} {B : Set F} (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
    (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) {i₁ i₂ : Fin P.count}
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0)) :
    ∃ (γ : ℝ → S.surface.carrier) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      φ (-(3 / 4)) = -1 ∧ φ (3 / 4) = 1 ∧
      (IsWideInterval P i₁ i₂ γ ∧
          (∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (φ t), 0)) ∨
        IsWideInterval P i₂ i₁ γ ∧
          ∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (-φ t), 0)) := by
  obtain ⟨a, b, ha, hab, hb, he₁, he₂⟩ := hB.ends
  obtain ⟨γ, φ, hγ, hγd, hγi, hφ, hφd, hφI, h⟩ := hκ.exists_wideArc hρ hr h0 hd hlev hB.isRimArc
    le_rfl ha.le hab hb.le le_rfl
    (he₁ ▸ hκ.image_interval (Finset.mem_filter.2 ⟨Finset.mem_univ (h₁.1, !h₁.2), hf.left⟩) hi₁)
    (he₂ ▸ hκ.image_interval (Finset.mem_filter.2 ⟨Finset.mem_univ (h₂.1, !h₂.2), hf.right⟩) hi₂)
  have hoff : ∀ i, i ≠ i₁ → i ≠ i₂ → ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-2 : ℝ) 2,
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) ≠ (c u, 0) := by
    intro i hi₁' hi₂' t ht u hu he
    obtain ⟨h, hh, -, ε, hε, hs⟩ := hκ.ends i
    have hne : ∀ {h' : Fin nE × Bool} {j : Fin P.count}, G.ends h'.1 h'.2 = G.ends h₃.1 h₃.2 →
        κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval j 0)) =
          (G.strip h'.1 (if !h'.2 then 1 else 0, 0), 0) → i ≠ j → h.1 ≠ h'.1 := by
      intro h' j hh' hj hij he
      by_cases hb : h.2 = h'.2
      · have h1 := (Finset.mem_filter.1 hh).2
        rw [he, hb, hh', hf.card] at h1
        norm_num at h1
      · have h1 := hs 0 (by norm_num)
        rw [mul_zero, he, Bool.eq_not.2 hb, ← hj] at h1
        exact hij (P.interval_injective _ _ 0 (by norm_num) 0 (by norm_num) (congrArg Prod.snd
          (H.toBordismB.injective_outCollar (hκ.injective h1)))).1
    have hm : ε * t ∈ Icc (-1 : ℝ) 1 := by
      rcases hε with rfl | rfl
      exacts [by simpa using ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    exact disjoint_left.1 (hB.off h hh (hne hf.ends_left hi₁ hi₁') (hne hf.ends_right hi₂ hi₂'))
      ⟨u, hu, rfl⟩ ⟨ε * t, hm, congrArg Prod.fst ((hs t ht).symm.trans he)⟩
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨γ, φ, hφ, hφd, h1, h2, Or.inl ⟨⟨hγ, hγd, hγi, fun t ht => (h4 t ht).1,
      fun t ht => (h4 t ht).2, ?_⟩, h3⟩⟩
    rintro i hi hi' t ht ⟨u, -, hu⟩
    exact hoff i hi hi' t ht _ (Ioo_subset_Icc_self (hφI u)) (hu ▸ h3 u)
  · refine ⟨γ, φ, hφ, hφd, h1, by rw [h2, neg_neg], Or.inr ⟨⟨hγ, hγd, hγi, fun t ht => (h4 t ht).1,
      fun t ht => (h4 t ht).2, ?_⟩, h3⟩⟩
    rintro i hi hi' t ht ⟨u, -, hu⟩
    exact hoff i hi' hi t ht (-φ u) ⟨by linarith [(hφI u).2], by linarith [(hφI u).1]⟩ (hu ▸ h3 u)

/-- The part of the graph off a fork: the other strips and the discs of the other vertices, up to
univalent ones. -/
abbrev offFork (G : StripGraph F nV nE) (h₁ h₂ h₃ : Fin nE × Bool) : Set F :=
  partSupport G {v | (G.halfEdges v).card ≠ 1 ∧ v ≠ G.ends h₃.1 h₃.2} {e | e ≠ h₁.1 ∧ e ≠ h₂.1}

variable {h₁ h₂ h₃ : Fin nE × Bool} {c : ℝ → F} {B : Set F}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A fork disc meets the rest of the graph in the end of the third strip. -/
theorem IsForkDisc.inter_offFork (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃) :
    B ∩ offFork G h₁ h₂ h₃ = stripEnd G h₃ := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro x ⟨hx, h | h⟩
    · obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
      exact absurd h (disjoint_left.1 (hB.discs v hv.1 hv.2) hx)
    · obtain ⟨e, he, h⟩ := mem_iUnion₂.1 h
      by_cases he' : e = h₃.1
      · exact hB.stick.subset ⟨hx, he' ▸ h⟩
      · exact absurd h (disjoint_left.1 (hB.strips e he.1 he.2 he') hx)
  · have h1 := hB.stick.superset hx
    exact ⟨h1.1, Or.inr (mem_iUnion₂.2 ⟨h₃.1, ⟨hf.fst_ne.2.1.symm, hf.symm.fst_ne.2.1.symm⟩,
      h1.2⟩)⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A fork disc is compact. -/
theorem IsForkDisc.isCompact (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) : IsCompact B := by
  obtain ⟨e⟩ := hB.homeomorph
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  exact isCompact_iff_compactSpace.2 e.symm.compactSpace

/-- **Near the rim no line of the collar meets both a fork disc and the rest of the graph.** -/
theorem IsForkDisc.exists_shadow_notMem (hB : IsForkDisc G h₁ h₂ h₃ ρ c B)
    (hf : IsFork G h₁ h₂ h₃) (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 η, ∀ r' ∈ Ico 0 η, shadow H κ r y ∈ B →
      shadow H κ r' y ∉ offFork G h₁ h₂ h₃ := by
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  refine GraphLikeBasis.exists_shadow_notMem hκ.contMDiff.continuous hB.isCompact
    (isClosed_partSupport G _ _) fun y hy h1 h2 => ?_
  have h3 : ρ (shadow H κ 0 y) = 0 := eq_zero_of_mem_boundary hr hint
    ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl)) hy
  obtain ⟨s, hs, he⟩ := (hB.inter_offFork hf).subset ⟨h1, h2⟩
  have hb : ∀ b : Bool, (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain h4 | ⟨h, hh, t, ht, h4⟩ := (hκ.isGraphRegion hρ hr h0).pos_or _
    (Or.inr (mem_iUnion.2 ⟨h₃.1, _, ⟨hb h₃.2, hs⟩, he⟩))
  · exact h4.ne' h3
  · have h5 := (Finset.mem_filter.1 hh).2
    rw [eq_of_mem_stripEnd (h := h) (h' := h₃) ⟨t, ht, h4⟩ ⟨s, hs, he⟩, hf.card] at h5
    norm_num at h5

/-- **A fork disc can be pushed off the rim.**  It remains a closed disc and meets the rest of the
graph as before, and at the new depth of the rim it is where it was on the rim. -/
theorem IsForkDisc.exists_isRimPush (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
    (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε δ, 0 < δ → δ < ε → ε < ε₀ → ∃ β f, IsRimPush H κ ρ ε δ β f ∧
      Nonempty (f '' B ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      f '' B ∩ offFork G h₁ h₂ h₃ = stripEnd G h₃ ∧
      ∀ y ∈ levelZero H κ, shadow H κ δ y ∈ f '' B ↔ shadow H κ 0 y ∈ c '' Icc (-1) 1 := by
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  obtain ⟨e⟩ := hB.homeomorph
  have hBc : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  obtain ⟨η, hη, hnot⟩ := hB.exists_shadow_notMem hf hκ hρ hr h0
  refine ⟨min d η, lt_min hd hη, fun ε δ hδ hδε hε => ?_⟩
  obtain ⟨β, f, h⟩ := GraphLikeBasis.exists_isRimPush hκ.contMDiff.continuous
    hκ.injective hr hlev hδ hδε (hε.trans_le (min_le_left _ _))
  have hη' : ∀ {r : ℝ}, r ∈ Ico 0 ε → r ∈ Ico 0 η := fun hr =>
    ⟨hr.1, hr.2.trans (hε.trans_le (min_le_right _ _))⟩
  refine ⟨β, f, h, ?_, ?_, fun y hy => ?_⟩
  · have hc := (h.continuousOn.mono hB.nonneg).domRestrict
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f B
      (h.injOn.mono hB.nonneg)) (hc.subtype_mk _)).symm.trans e⟩
  · rw [h.image_inter hB.nonneg fun y hy r hr r' hr' => hnot y hy r (hη' hr) r' (hη' hr'),
      hB.inter_offFork hf]
  · have h1 := h.apply_shadow y hy 0 ⟨le_rfl, hδ.trans hδε⟩
    have h2 : ρ (shadow H κ 0 y) = 0 := eq_zero_of_mem_boundary hr hint
      ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl)) hy
    rw [h.zero] at h1
    rw [← h1, h.injOn.mem_image_iff hB.nonneg h2.ge, ← hB.rim]
    exact ⟨fun h => ⟨h, h2⟩, fun h => h.1⟩

end FurtherTheorems.GraphLikeBasis
