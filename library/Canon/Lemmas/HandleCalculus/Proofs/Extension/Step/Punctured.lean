/-
A handle step over the three-sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Schoenflies
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Pullback

/-!
# A handle step over the three-sphere

Let a handle step start from a manifold `M'` in which the complement of every point is a copy of
space.  Then every non-separating sphere of `M` is an image of the sphere of the step under a
diffeomorphism which extends.

## Main results

* `HandleCalculus.HandleStep.mem_orbit_of_punctured`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] [T2Space W'] [CompactSpace W']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
  [CompactSpace M'] [PreconnectedSpace M']
  {j : M → W} {j' : M' → W'}

namespace HandleStep

variable (D : HandleStep j j')

omit [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [IsManifold (𝓡∂ 4) ∞ W'] [T2Space W'] [CompactSpace W']
  [IsManifold (𝓡 3) ∞ M] [PreconnectedSpace M'] in
/-- The pull-back of a non-separating sphere is round about one ball, away from the other. -/
private theorem exists_round_sides [T2Space M'] {ι : E3 → M'}
    (hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (hιi : Injective ι)
    (hιr : range ι = {D.e 1 0}ᶜ) {c : S2 × ℝ → M'} (hc : IsSphereChart c)
    (hcU : range c ⊆ stepDomain D.e) (hns : IsPreconnected (D.a '' core c)ᶜ) :
    ∃ h : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', Canon.IsIsotopicToIdIn (𝓡 3) univ h ∧
      h '' (ι '' sphere 0 1) = core c ∧
      D.e 0 '' closedBall 0 (1 / 2) ⊆ h '' (ι '' ball 0 1) ∧
      D.e 1 '' closedBall 0 (1 / 2) ⊆ h '' (ι '' closedBall 0 1)ᶜ := by
  have hcore : core c ⊆ stepDomain D.e := fun x ⟨v, hv⟩ => hv ▸ hcU (mem_range_self _)
  have hoff : ∀ i, D.e i '' closedBall 0 (1 / 2) ⊆ (core c)ᶜ := fun i y hy hyc =>
    D.notMem_ball_of_mem (hcore hyc) i hy
  have h0 : ∀ i, D.e i 0 ∈ D.e i '' closedBall 0 (1 / 2) := fun i =>
    mem_image_of_mem _ (mem_closedBall_self (by norm_num))
  obtain ⟨h, hh, himg⟩ := hc.exists_isIsotopicToIdIn_round hι hιi hιr (hoff 1 (h0 1))
  have hfix : h (D.e 1 0) = D.e 1 0 := hh.apply_of_notMem fun h' => h' rfl
  obtain ⟨H, rfl⟩ := hh.exists_diffeomorph
  have hio : IsOpenEmbedding ι :=
    .of_continuous_injective_isOpenMap hι.contMDiff.continuous hιi hι.isLocalHomeomorph.isOpenMap
  set P := H '' (ι '' ball 0 1)
  set Q := H '' (ι '' closedBall 0 1)ᶜ
  have hP : IsOpen P := H.toHomeomorph.isOpenMap _ (hio.isOpenMap _ isOpen_ball)
  have hQ : IsOpen Q := H.toHomeomorph.isOpenMap _
    ((isCompact_closedBall (0 : E3) 1).image hio.continuous).isClosed.isOpen_compl
  have hd : Disjoint P Q := disjoint_image_of_injective H.injective (disjoint_left.2
    fun y hy hy' => hy' (image_mono ball_subset_closedBall hy))
  have hu : P ∪ Q = (core c)ᶜ := by
    rw [← himg, ← image_union, ← image_compl_eq (f := ⇑H) H.bijective]
    congr 1
    ext y
    constructor
    · rintro (⟨u, hu, rfl⟩ | hy) ⟨w, hw, hwy⟩
      · rw [hιi hwy, mem_sphere_zero_iff_norm] at hw
        rw [mem_ball_zero_iff, hw] at hu
        exact lt_irrefl _ hu
      · exact hy ⟨w, sphere_subset_closedBall hw, hwy⟩
    · intro hy
      by_cases hy' : y ∈ ι '' closedBall 0 1
      · obtain ⟨u, hu, rfl⟩ := hy'
        exact .inl ⟨u, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).lt_of_ne
          fun h' => hy ⟨u, mem_sphere_zero_iff_norm.2 h', rfl⟩), rfl⟩
      · exact .inr hy'
  have hcon : ∀ i, IsPreconnected (D.e i '' closedBall 0 (1 / 2)) := fun i =>
    (convex_closedBall _ _).isPreconnected.image _
      (D.isOpenEmbedding_ball i).continuous.continuousOn
  have hpQ : D.e 1 0 ∈ Q := ⟨D.e 1 0, fun ⟨w, _, hw⟩ => hιr.subset (mem_range_self w) hw, hfix⟩
  have h1 : D.e 1 '' closedBall 0 (1 / 2) ⊆ Q :=
    (hcon 1).subset_right_of_subset_union hP hQ hd (hu.symm ▸ hoff 1) ⟨_, h0 1, hpQ⟩
  refine ⟨H, hh.mono (subset_univ _), himg, ?_, h1⟩
  rcases (hcon 0).subset_or_subset hP hQ hd (hu.symm ▸ hoff 0) with h | h
  · exact h
  · exact (D.false_of_balls_subset hcore hns hQ hP hd.symm (union_comm P Q ▸ hu)
      ⟨H (ι 0), mem_image_of_mem _ (mem_image_of_mem _ (mem_ball_self one_pos))⟩
      fun i => by fin_cases i; exacts [h, h1]).elim

/-- **The spheres of a handle step over the three-sphere.** -/
theorem mem_orbit_of_punctured [CompactSpace W] [CompactSpace M] [PreconnectedSpace M]
    [Nonempty M'] (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j')
    (oM : Canon.ManifoldOrientation (𝓡 3) M) (oM' : Canon.ManifoldOrientation (𝓡 3) M')
    (hpunct : ∀ p : M', ∃ ι : E3 → M', IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ Injective ι ∧
      range ι = {p}ᶜ)
    {cX : S2 × ℝ → M} (hX : IsSphereChart cX) (hXc : IsPreconnected (core cX)ᶜ) :
    core cX ∈ D.orbit := by
  have : T2Space M' := hj'.t2Space
  refine D.mem_orbit hj oM ?_ hX hXc
  clear hX hXc cX
  intro cX hX hd hXc
  obtain ⟨h, cX', hh, hX', hXU, hXimg⟩ := D.exists_pushed_pullback hj hX hd
  refine D.mem_orbit_of_image_mem hh ?_
  rw [← hXimg]
  -- a level of the collar
  obtain ⟨c₅, hc₅, h5, hr5, -⟩ := D.isSphereChart.exists_squeeze 5 one_pos
  obtain ⟨cS', hS', hSU, hSa⟩ := D.exists_pullback hc₅ fun x hx => by
    obtain ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ := hr5 hx
    refine D.mem_image_of_notMem_band ?_
    rintro ⟨⟨w, s⟩, ⟨-, hs⟩, hws⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (D.isSphereChart.injective hws)
    linarith [hs.2, ht.1]
  obtain ⟨hl, hhl, hle⟩ := D.isSphereChart.exists_isIsotopicToIdIn_level 5
  obtain ⟨Φ, rfl⟩ := hhl.exists_diffeomorph
  have hSimg : D.a '' core cS' = Φ '' core D.c := by
    rw [core, core, ← range_comp, ← range_comp]
    exact congrArg range (funext fun v => by simp [hSa, h5, hle])
  have hS𝒪 : D.a '' core cS' ∈ D.orbit :=
    hSimg ▸ D.image_mem_orbit (hj.extends_of_isotopic hhl) D.core_mem_orbit
  obtain ⟨ι, hι, hιi, hιr⟩ := hpunct (D.e 1 0)
  obtain ⟨hS, hhS, hSc, hS0, hS1⟩ := exists_round_sides D hι hιi hιr hS' hSU
    (hSimg ▸ isPreconnected_compl_image Φ D.isPreconnected_compl)
  obtain ⟨hT, hhT, hTc, hT0, hT1⟩ := exists_round_sides D hι hιi hιr hX' hXU
    (hXimg ▸ isPreconnected_compl_image h hXc)
  obtain ⟨g, hg, hgl, -⟩ := hhS.exists_inverse
  have hfg := hhT.comp hg
  obtain ⟨f, hf⟩ := hfg.exists_diffeomorph
  have hfS : ∀ X : Set M', f '' (hS '' X) = hT '' X := fun X => by
    rw [hf, image_image]
    exact image_congr fun y _ => congrArg hT (hgl y)
  have hfc : f '' core cS' = core cX' := by rw [← hSc, hfS, hTc]
  have hfo : Canon.IsOrientationPreserving oM' oM' f :=
    hf.symm ▸ hfg.isCompactlyIsotopicToId.isOrientationPreserving
  have hsub : ∀ {c : S2 × ℝ → M'}, range c ⊆ stepDomain D.e → core c ⊆ stepDomain D.e := by
    rintro c hc _ ⟨v, rfl⟩
    exact hc (mem_range_self _)
  obtain ⟨R, hR, hRd⟩ := D.exists_radius_balls
    (hS'.isCompact_core.union hX'.isCompact_core).isClosed (union_subset (hsub hSU) (hsub hXU))
  obtain ⟨p⟩ : Nonempty (Orientation ℝ E3 (Fin (finrank ℝ E3))) :=
    ⟨(finBasis ℝ E3).orientation⟩
  choose e' R₀ he hei her hecov hfe hfei ho using D.exists_ball_pair oM' p hR f hfo
  have hio : IsOpenEmbedding ι :=
    .of_continuous_injective_isOpenMap hι.contMDiff.continuous hιi hι.isLocalHomeomorph.isOpenMap
  let A : Fin 2 → Set M' := ![ι '' ball 0 1, (ι '' closedBall 0 1)ᶜ]
  have hAo : ∀ i, IsOpen (A i) := fun i => by
    fin_cases i
    exacts [hio.isOpenMap _ isOpen_ball,
      ((isCompact_closedBall (0 : E3) 1).image hio.continuous).isClosed.isOpen_compl]
  have hAc : ∀ i, IsPreconnected (A i) := fun i => by
    fin_cases i
    · exact (convex_ball _ _).isPreconnected.image _ hio.continuous.continuousOn
    · show IsPreconnected (ι '' closedBall 0 1)ᶜ
      rw [compl_eq_univ_sdiff]
      exact KneserMilnor.isPreconnected_diff_image_closedBall hio isPreconnected_univ one_pos
        one_lt_two (subset_univ _)
  have hAd : Disjoint (A 0) (A 1) := disjoint_left.2 fun y hy hy' =>
    hy' (image_mono ball_subset_closedBall hy)
  have hAu : ∀ y, y ∉ A 0 → y ∉ A 1 → y ∈ ι '' sphere 0 1 := fun y h0 h1 => by
    obtain ⟨u, hu, rfl⟩ := not_not.1 h1
    exact ⟨u, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hu).antisymm
      (not_lt.1 fun h' => h0 ⟨u, mem_ball_zero_iff.2 h', rfl⟩)), rfl⟩
  have hside : ∀ (k : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (L : Set M'), k '' (ι '' sphere 0 1) = L →
      D.e 0 '' closedBall 0 (1 / 2) ⊆ k '' A 0 → D.e 1 '' closedBall 0 (1 / 2) ⊆ k '' A 1 →
      (∀ i, Disjoint (D.e i '' closedBall 0 R) L) →
      ∀ i, D.e i '' closedBall 0 R ⊆ k '' A i := by
    intro k L hL h0 h1 hd i
    have hopen := fun i => k.toHomeomorph.isOpenMap _ (hAo i)
    have hcov : D.e i '' closedBall 0 R ⊆ k '' A 0 ∪ k '' A 1 := fun y hy => by
      rw [← image_union]
      refine ⟨k.symm y, not_not.1 fun hn => ?_, k.apply_symm_apply y⟩
      rw [mem_union, not_or] at hn
      exact disjoint_left.1 (hd i) hy (hL ▸ ⟨_, hAu _ hn.1 hn.2, k.apply_symm_apply y⟩)
    have hcon : IsPreconnected (D.e i '' closedBall 0 R) :=
      (convex_closedBall _ _).isPreconnected.image _
        (D.isOpenEmbedding_ball i).continuous.continuousOn
    have hin : D.e i 0 ∈ D.e i '' closedBall 0 R :=
      mem_image_of_mem _ (mem_closedBall_self (by linarith))
    have hc0 : ∀ i, D.e i 0 ∈ D.e i '' closedBall 0 (1 / 2) := fun i =>
      mem_image_of_mem _ (mem_closedBall_self (by norm_num))
    have hdk := disjoint_image_of_injective k.injective hAd
    fin_cases i
    · exact hcon.subset_left_of_subset_union (hopen 0) (hopen 1) hdk hcov ⟨_, hin, h0 (hc0 0)⟩
    · exact hcon.subset_right_of_subset_union (hopen 0) (hopen 1) hdk hcov ⟨_, hin, h1 (hc0 1)⟩
  have heT : ∀ i, range (e' i) ⊆ hT '' A i := fun i => (her i).trans
    (hside hT _ hTc hT0 hT1 (fun i => (hRd i).mono_right subset_union_right) i)
  have hfeT : ∀ i, range (f ∘ e' i) ⊆ hT '' A i := fun i => by
    rw [range_comp, ← hfS]
    exact image_mono ((her i).trans
      (hside hS _ hSc hS0 hS1 (fun i => (hRd i).mono_right subset_union_left) i))
  have hmove : ∀ i, ∃ g, Canon.IsIsotopicToIdIn (𝓡 3) (hT '' A i) g ∧
      ∀ u ∈ closedBall (0 : E3) (R₀ i), g ((f ∘ e' i) u) = e' i u := fun i => by
    obtain ⟨o, ho₁, ho₂⟩ := ho i
    exact exists_isIsotopicToIdIn_ball (hT.toHomeomorph.isOpenMap _ (hAo i))
      ((hAc i).image _ hT.continuous.continuousOn) (hfe i) (hfei i) (hfeT i) (he i) (hei i) (heT i)
      ho₁ ho₂ (R₀ i)
  obtain ⟨g₀, hg₀, hg₀e⟩ := hmove 0
  obtain ⟨g₁, hg₁, hg₁e⟩ := hmove 1
  have hgd : Disjoint (hT '' A 0) (hT '' A 1) := disjoint_image_of_injective hT.injective hAd
  have hall : Canon.IsIsotopicToIdIn (𝓡 3) univ (g₁ ∘ g₀ ∘ f) :=
    (hg₁.mono (subset_univ _)).comp ((hg₀.mono (subset_univ _)).comp (hf.symm ▸ hfg))
  obtain ⟨F, hF⟩ := hall.exists_diffeomorph
  have hfix : ∀ i, ∀ y ∈ D.e i '' closedBall 0 ((R + 1 / 2) / 2), F y = y := fun i y hy => by
    obtain ⟨u, hu, rfl⟩ := hecov i hy
    rw [hF]
    fin_cases i
    · show g₁ (g₀ (f (e' 0 u))) = e' 0 u
      rw [show g₀ (f (e' 0 u)) = e' 0 u from hg₀e u hu]
      exact hg₁.apply_of_notMem (disjoint_left.1 hgd (heT 0 (mem_range_self u)))
    · show g₁ (g₀ (f (e' 1 u))) = e' 1 u
      rw [show g₀ (f (e' 1 u)) = f (e' 1 u) from
        hg₀.apply_of_notMem (disjoint_right.1 hgd (hfeT 1 (mem_range_self u)))]
      exact hg₁e u hu
  obtain ⟨K, hK, hKU, hFK⟩ := D.exists_support (R := (R + 1 / 2) / 2) (by linarith) hfix
  obtain ⟨φ, hφ, hφa, -⟩ := D.exists_extends_of_support hj hj' hK hKU hFK
    (hj'.extends_of_isotopic (hF.symm ▸ hall))
  have himg : D.a '' core cX' = φ '' (D.a '' core cS') := by
    rw [← hfc, image_image, image_image]
    refine image_congr fun y hy => ?_
    rw [hφa y (hsub hSU hy)]
    have hfy : f y ∈ hT '' (ι '' sphere 0 1) := by
      rw [hTc, ← hfc]
      exact mem_image_of_mem f hy
    have hout : ∀ i, f y ∉ hT '' A i := fun i ⟨z, hz, hze⟩ => by
      obtain ⟨w, ⟨u, hu, rfl⟩, hwe⟩ := hfy
      obtain rfl := hT.injective (hze.trans hwe.symm)
      fin_cases i
      · obtain ⟨u', hu', he'⟩ := hz
        rw [hιi he', mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hu'
        exact lt_irrefl _ hu'
      · exact hz ⟨u, sphere_subset_closedBall hu, rfl⟩
    show D.a (f y) = D.a (F y)
    rw [hF, comp_apply, comp_apply, hg₀.apply_of_notMem (hout 0), hg₁.apply_of_notMem (hout 1)]
  rw [himg]
  exact D.image_mem_orbit hφ hS𝒪

end HandleStep

end HandleCalculus
