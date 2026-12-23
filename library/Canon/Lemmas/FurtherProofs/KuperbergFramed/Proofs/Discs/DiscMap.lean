/-
A map near a side of a surface and discs in the other side, which exchanges two systems of discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.RimFilling

/-!
# Exchanging two systems of discs

Two systems of disjoint discs on one side of a surface, which have the same rims and the same germs
along them, are exchanged by a map which is the identity near the other side, and a diffeomorphism
near this side and the discs.

## Main definitions

* `meridianDisc e`: the middle disc of a meridian chart `e`.

## Main results

* `isRimGerm_trans_symm`: two meridian charts of discs with the same rim are compared by a germ
  along the unit circle.
* `exists_discMap`: the map.
-/

open Set Metric Filter Function Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A neighbourhood of a compact set in the middle plane is as high as a slab. -/
theorem exists_prod_Icc_subset {s : Set ℂ} (hs : IsCompact s) {W : Set (ℂ × ℝ)} (hW : IsOpen W)
    (hsW : s ×ˢ {0} ⊆ W) : ∃ τ > 0, ∀ τ' ≤ τ, s ×ˢ Icc (-τ') τ' ⊆ W := by
  obtain ⟨u, w, -, hw, hsu, h0w, huw⟩ := generalized_tube_lemma hs isCompact_singleton hW hsW
  obtain ⟨τ, hτ, hτw⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hw.mem_nhds (h0w rfl))
  refine ⟨τ, hτ, fun τ' h p hp => huw ⟨hsu hp.1, hτw ?_⟩⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  exact (abs_le.2 hp.2).trans h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The middle disc of a meridian chart. -/
def meridianDisc (e : OpenPartialHomeomorph (ℂ × ℝ) M) : Set M := e '' (closedBall 0 1 ×ˢ {0})

variable {k : M → ℝ}

/-- **The comparison of two meridian charts** of discs with the same rim. -/
theorem isRimGerm_trans_symm {e e' : OpenPartialHomeomorph (ℂ × ℝ) M} (he : IsMeridianChart k e)
    (he' : IsMeridianChart k e')
    (hrim : e '' (sphere 0 1 ×ˢ {0}) = e' '' (sphere 0 1 ×ˢ {0})) :
    IsRimGerm (e.trans e'.symm) := by
  have hs : sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ closedBall 0 1 ×ˢ {0} :=
    prod_mono_left sphere_subset_closedBall
  have hsource : ∀ p ∈ (e.trans e'.symm).source, p ∈ e.source ∧ e p ∈ e'.target := fun p hp => by
    simpa using hp
  refine ⟨?_, ?_, fun p hp => ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact contMDiffOn_iff_contDiffOn.1 (he'.contMDiffOn_symm.comp
      (he.contMDiffOn.mono fun p hp => (hsource p hp).1) fun p hp => (hsource p hp).2)
  · exact contMDiffOn_iff_contDiffOn.1 (he.contMDiffOn_symm.comp
      (he'.contMDiffOn.mono fun p hp => by simpa using hp.1) fun p hp => hp.2)
  · obtain ⟨q, hq, hqp⟩ := hrim.subset (mem_image_of_mem e hp)
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
      mem_preimage]
    exact ⟨he.disc_subset (hs hp), hqp ▸ e'.map_source (he'.disc_subset (hs hq))⟩
  · rw [OpenPartialHomeomorph.coe_trans, image_comp, hrim]
    exact e'.symm_image_image_of_subset_source (hs.trans he'.disc_subset)
  · have h := he'.pos_iff _ (e'.map_target (hsource p hp).2)
    rw [e'.right_inv (hsource p hp).2, he.pos_iff p (hsource p hp).1] at h
    exact h.symm
  · have h := he'.eq_zero_iff _ (e'.map_target (hsource p hp).2)
    rw [e'.right_inv (hsource p hp).2, he.eq_zero_iff p (hsource p hp).1] at h
    exact h.symm

/-- The middle disc is compact. -/
theorem isCompact_meridianDisc {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : IsMeridianChart k e) :
    IsCompact (meridianDisc e) :=
  ((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
    (e.continuousOn.mono he.disc_subset)

/-- **Exchanging two systems of discs** with the same rims and the same germs along them, by a map
which is the identity near the other side of the surface. -/
theorem exists_discMap [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι]
    {e e' : ι → OpenPartialHomeomorph (ℂ × ℝ) M} (he : ∀ j, IsMeridianChart k (e j))
    (he' : ∀ j, IsMeridianChart k (e' j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = e' j '' (sphere 0 1 ×ˢ {0}))
    (hflat : ∀ j, ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), ((e' j).symm (e j (w, 0))).2 = 0)
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hd' : Pairwise fun i j => Disjoint (meridianDisc (e' i)) (meridianDisc (e' j)))
    {A : Set M} (hA : IsClosed A) (hAd : ∀ j, Disjoint A (meridianDisc (e j)))
    (hAd' : ∀ j, Disjoint A (meridianDisc (e' j))) :
    ∃ f : M → M, (∀ x ∈ ({x | k x ≤ 0} ∪ A) ∪ ⋃ j, meridianDisc (e j),
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) ∧
      InjOn f (({x | k x ≤ 0} ∪ A) ∪ ⋃ j, meridianDisc (e j)) ∧
      (∀ᶠ x in 𝓝ˢ ({x | k x ≤ 0} ∪ A), f x = x) ∧
      ∀ j, f '' meridianDisc (e j) = meridianDisc (e' j) := by
  have hψ : ∀ j, IsRimGerm ((e j).trans (e' j).symm) := fun j =>
    isRimGerm_trans_symm (he j) (he' j) (hrim j)
  choose b hb hbij hbψ using fun j => (hψ j).exists_filling (hflat j)
  -- thin slabs about the discs
  obtain ⟨V, hV, hVd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j =>
    𝓝ˢ (meridianDisc (e j))) fun i j hij => disjoint_nhdsSet_nhdsSet
      (isCompact_meridianDisc (he i)).isClosed (isCompact_meridianDisc (he j)).isClosed (hd hij)
  have hW : ∀ j, IsOpen ((e j).source ∩ e j ⁻¹' (interior (V j) ∩ Aᶜ)) := fun j =>
    (e j).isOpen_inter_preimage (isOpen_interior.inter hA.isOpen_compl)
  have hDW : ∀ j, closedBall 0 1 ×ˢ {0} ⊆ (e j).source ∩ e j ⁻¹' (interior (V j) ∩ Aᶜ) :=
    fun j p hp => ⟨(he j).disc_subset hp,
      subset_interior_iff_mem_nhdsSet.2 (hV j) (mem_image_of_mem _ hp),
      fun h => disjoint_left.1 (hAd j) h (mem_image_of_mem _ hp)⟩
  choose τ₁ hτ₁ hτ₁W using fun j => exists_prod_Icc_subset (isCompact_closedBall (0 : ℂ) 1) (hW j)
    (hDW j)
  choose Q hQ hSQ hQb using fun j => mem_nhdsSet_iff_exists.1 ((hbψ j).and
    (((e j).trans (e' j).symm).open_source.mem_nhdsSet.2 (hψ j).subset_source))
  choose τ₂ hτ₂ hτ₂Q using fun j => exists_prod_Icc_subset (isCompact_sphere (0 : ℂ) 1) (hQ j)
    (hSQ j)
  set τ : ι → ℝ := fun j => min (τ₁ j) (τ₂ j)
  have hτ : ∀ j, 0 < τ j := fun j => lt_min (hτ₁ j) (hτ₂ j)
  have hCW : ∀ j, closedBall 0 1 ×ˢ Icc (-τ j) (τ j) ⊆
      (e j).source ∩ e j ⁻¹' (interior (V j) ∩ Aᶜ) := fun j => hτ₁W j _ (min_le_left _ _)
  set P : ι → Set M := fun j => e j '' (ball 0 1 ×ˢ Ioo (-τ j) (τ j))
  set C : ι → Set M := fun j => e j '' (closedBall 0 1 ×ˢ Icc (-τ j) (τ j))
  have hsub : ∀ j, ball (0 : ℂ) 1 ×ˢ Ioo (-τ j) (τ j) ⊆ closedBall 0 1 ×ˢ Icc (-τ j) (τ j) :=
    fun j => Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hPC : ∀ j, P j ⊆ C j := fun j => image_mono (hsub j)
  have hPo : ∀ j, IsOpen (P j) := fun j => (e j).isOpen_image_of_subset_source
    (isOpen_ball.prod isOpen_Ioo) ((hsub j).trans fun p hp => (hCW j hp).1)
  have hCV : ∀ j, ∀ x ∈ C j, x ∈ V j ∧ x ∉ A := by
    rintro j _ ⟨p, hp, rfl⟩
    exact ⟨interior_subset (hCW j hp).2.1, (hCW j hp).2.2⟩
  have hCclosed : ∀ j, IsClosed (C j) := fun j =>
    (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      ((e j).continuousOn.mono fun p hp => (hCW j hp).1)).isClosed
  have huniq : ∀ {i j x}, x ∈ V i → x ∈ V j → i = j := fun {i j x} hi hj => by
    by_contra hij
    exact disjoint_left.1 (hVd hij) hi hj
  classical
  let f : M → M := fun x => if h : ∃ j, x ∈ P j then e' h.choose (b h.choose ((e h.choose).symm x))
    else x
  have hfP : ∀ j, ∀ x ∈ P j, f x = e' j (b j ((e j).symm x)) := fun j x hx => by
    have h : ∃ j, x ∈ P j := ⟨j, hx⟩
    have h1 : h.choose = j := huniq (hCV _ x (hPC _ h.choose_spec)).1 (hCV _ x (hPC _ hx)).1
    simp only [f, dif_pos h]
    rw [h1]
  have hfn : ∀ x, (∀ j, x ∉ P j) → f x = x := fun x hx => dif_neg fun ⟨j, hj⟩ => hx j hj
  -- near the other side the map is the identity
  have hfid : ∀ x, k x ≤ 0 ∨ x ∈ A → f =ᶠ[𝓝 x] id := fun x hx => by
    by_cases hxC : ∃ j, x ∈ C j
    · obtain ⟨j, hxj⟩ := hxC
      have hkx : k x ≤ 0 := hx.resolve_right (hCV j x hxj).2
      obtain ⟨p, hp, rfl⟩ := hxj
      have hpQ : p ∈ Q j := hτ₂Q j _ (min_le_right _ _) ⟨mem_sphere_zero_iff_norm.2
        ((mem_closedBall_zero_iff.1 hp.1).antisymm (not_lt.1 fun h =>
          (((he j).pos_iff p (hCW j hp).1).2 h).not_ge hkx)), hp.2⟩
      have hN : e j '' (Q j ∩ ((e j).source ∩ e j ⁻¹' (interior (V j) ∩ Aᶜ))) ∈ 𝓝 (e j p) :=
        ((e j).isOpen_image_of_subset_source ((hQ j).inter (hW j)) fun q hq => hq.2.1).mem_nhds
          (mem_image_of_mem _ ⟨hpQ, hCW j hp⟩)
      filter_upwards [hN] with y hy
      obtain ⟨q, ⟨hqQ, hqs, hqV, -⟩, rfl⟩ := hy
      by_cases h : ∃ i, e j q ∈ P i
      · obtain ⟨i, hi⟩ := h
        obtain rfl := huniq (hCV i _ (hPC i hi)).1 (interior_subset hqV)
        have h1 := (hQb i hqQ).2
        rw [OpenPartialHomeomorph.trans_source] at h1
        rw [hfP i _ hi, (e i).left_inv hqs, (hQb i hqQ).1]
        exact (e' i).right_inv h1.2
      · exact hfn _ fun i hi => h ⟨i, hi⟩
    · filter_upwards [(isClosed_iUnion_of_finite hCclosed).isOpen_compl.mem_nhds
        fun h => hxC (mem_iUnion.1 h)] with y hy
      exact hfn y fun i hi => hy (mem_iUnion.2 ⟨i, hPC i hi⟩)
  -- on the discs
  have hbQ : ∀ j, ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), b j p = (e' j).symm (e j p) :=
    fun j p hp => (hQb j (hSQ j hp)).1
  have hmemP : ∀ j, ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), e j p ∈ P j := fun j p hp =>
    mem_image_of_mem _ ⟨hp.1, by
      rw [show p.2 = 0 from hp.2]
      exact ⟨neg_lt_zero.2 (hτ j), hτ j⟩⟩
  have hcases : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ),
      p ∈ ball (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ∨ p ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := fun p hp =>
    (ball_union_sphere.superset hp.1).imp (fun h => ⟨h, hp.2⟩) fun h => ⟨h, hp.2⟩
  have hfd : ∀ j, ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), f (e j p) = e' j (b j p) :=
    fun j p hp => by
      rcases hcases p hp with h | h
      · rw [hfP j _ (hmemP j p h), (e j).left_inv ((he j).disc_subset hp)]
      · have h1 := (hψ j).subset_source h
        rw [OpenPartialHomeomorph.trans_source] at h1
        rw [hbQ j p h, (e' j).right_inv h1.2]
        exact (hfid _ (.inl (((he j).eq_zero_iff p ((he j).disc_subset hp)).2
          (mem_sphere_zero_iff_norm.1 h.1)).le)).self_of_nhds
  have hfD : ∀ j, f '' meridianDisc (e j) = meridianDisc (e' j) := fun j => by
    rw [meridianDisc, meridianDisc, image_image, image_congr (hfd j), ← image_image (e' j) (b j),
      (hbij j).image_eq]
  have hinside : ∀ j, ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), 0 < k (f (e j p)) := fun j p hp => by
    have hpD : p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := ⟨ball_subset_closedBall hp.1, hp.2⟩
    have h1 := (hbij j).mapsTo hpD
    rw [hfd j p hpD, (he' j).pos_iff _ ((he' j).disc_subset h1)]
    refine (mem_closedBall_zero_iff.1 h1.1).lt_of_ne fun h2 => ?_
    obtain ⟨q, hq, hqp⟩ := (hψ j).image_eq.superset
      (show b j p ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) from ⟨mem_sphere_zero_iff_norm.2 h2, h1.2⟩)
    have h3 : q = p := (hbij j).injOn ⟨sphere_subset_closedBall hq.1, hq.2⟩ hpD
      ((hbQ j q hq).trans hqp)
    exact (mem_ball_zero_iff.1 hp.1).ne (h3 ▸ mem_sphere_zero_iff_norm.1 hq.1)
  have hmem : ∀ j, ∀ x ∈ meridianDisc (e j), f x ∈ meridianDisc (e' j) := fun j x hx =>
    (hfD j).subset (mem_image_of_mem f hx)
  -- a point of a disc is in it or on the surface
  have hsplit : ∀ j, ∀ x ∈ meridianDisc (e j), k x ≤ 0 ∨
      ∃ p ∈ ball (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), e j p = x := by
    rintro j _ ⟨p, hp, rfl⟩
    exact (hcases p hp).symm.imp (fun h => (((he j).eq_zero_iff p ((he j).disc_subset hp)).2
      (mem_sphere_zero_iff_norm.1 h.1)).le) fun h => ⟨p, h, rfl⟩
  have hmix : ∀ x y, (k x ≤ 0 ∨ x ∈ A) → y ∈ ⋃ j, meridianDisc (e j) → f x = f y → x = y :=
    fun x y hx hy hxy => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rw [(hfid x hx).self_of_nhds, id] at hxy
      rcases hsplit j y hj with h | ⟨p, hp, rfl⟩
      · exact hxy.trans (hfid y (.inl h)).self_of_nhds
      · rcases hx with hx | hx
        · exact absurd (hinside j p hp) (not_lt.2 (hxy ▸ hx))
        · exact absurd (hxy ▸ hmem j _ hj) (disjoint_left.1 (hAd' j) hx)
  refine ⟨f, fun x hx => ?_, ?_, mem_nhdsSet_iff_forall.2 fun x hx => hfid x hx, hfD⟩
  · have hfidl : k x ≤ 0 ∨ x ∈ A → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun h =>
      Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x) (hfid x h).symm
    rcases hx with hx | hx
    · exact hfidl hx
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      rcases hsplit j x hj with h | ⟨p, hp, rfl⟩
      · exact hfidl (.inl h)
      · have hpD : p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := ⟨ball_subset_closedBall hp.1, hp.2⟩
        have h1 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (e j).symm (e j p) :=
          Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (e j).symm (he j).contMDiffOn_symm
            (he j).contMDiffOn ((e j).map_source ((he j).disc_subset hpD))
        have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (b j) ((e j).symm (e j p)) := by
          rw [(e j).left_inv ((he j).disc_subset hpD)]
          exact hb j p hpD
        have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e' j) (b j ((e j).symm (e j p))) := by
          rw [(e j).left_inv ((he j).disc_subset hpD)]
          exact Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (e' j) (he' j).contMDiffOn
            (he' j).contMDiffOn_symm ((he' j).disc_subset ((hbij j).mapsTo hpD))
        exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((h1.comp _ _ h2).comp _ _ h3)
          (eventually_of_mem ((hPo j).mem_nhds (hmemP j p hp)) fun y hy => (hfP j y hy).symm)
  · rintro x (hx | hx) y (hy | hy) hxy
    · exact (hfid x hx).self_of_nhds.symm.trans (hxy.trans (hfid y hy).self_of_nhds)
    · exact hmix x y hx hy hxy
    · exact (hmix y x hy hx hxy.symm).symm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd' hij) (hmem i x hi) (hxy ▸ hmem j y hj)
      obtain ⟨p, hp, rfl⟩ := hi
      obtain ⟨q, hq, rfl⟩ := hj
      rw [hfd i p hp, hfd i q hq] at hxy
      rw [(hbij i).injOn hp hq ((e' i).injOn ((he' i).disc_subset ((hbij i).mapsTo hp))
        ((he' i).disc_subset ((hbij i).mapsTo hq)) hxy)]

end FurtherProofs.KuperbergFramed
