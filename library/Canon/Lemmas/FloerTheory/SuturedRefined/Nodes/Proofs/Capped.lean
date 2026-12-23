/-
Isotopies and handleslides of balanced diagrams as inner pairs on one capping.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DiagramPushforward
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Pairs
import Canon.Lemmas.FloerAnalysis.Contact.LocalDegree
import Canon.Lemmas.FloerAnalysis.ISO.FourMoves
import Canon.Lemmas.Surface.CapOff.Isotopy
import Canon.Lemmas.Sutured.CappedDiagram.Pullback
import Canon.Lemmas.Sutured.Handleslide.Proofs.CappedSlide
import Canon.Lemmas.Sutured.Isotopy.Proofs.SmoothIsotopy

/-!
# Moves of balanced diagrams inside one capped surface

Let two balanced diagrams be related by an isotopy or a handleslide.  On every capping of the
second around a suitable compact set, the circles of the first carried along the identification
of the surfaces and those of the second are inner pairs for the whole cap, and the move keeps
off the cap.

## Main results

* `FarFloer.Sutured.Nodes.isSmoothHandleslide_of_isPreconnected`: slides miss connected sets.
* `FarFloer.Sutured.Nodes.isInnerPair_carried`: the carried pair.
* `FarFloer.Sutured.Nodes.exists_inner_isotopy`: an isotopy.
* `FarFloer.Sutured.Nodes.exists_inner_handleslide`: a handleslide.
-/

noncomputable section

open Set Function Topology HeegaardFloer FloerAnalysis
open Manifold3 (circleSet discWithHoles)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (BasedDiagram cappedDiagram isAdmissible_cappedDiagram)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.Nodes

/-- A handleslide that avoids one point of a connected set missed by the circles avoids the whole
set: the pants are bounded by the circles. -/
theorem isSmoothHandleslide_of_isPreconnected {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {n m : ℕ} {c : Fin n → Circle → S} {c' : Fin m → Circle → S} {X : Set S}
    {b : S} (hXp : IsPreconnected X) (hb : b ∈ X) (hd : Disjoint X (circleSet c ∪ circleSet c'))
    (h : IsSmoothHandleslide {b} c c') : IsSmoothHandleslide X c c' := by
  obtain ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hdf, hPb, hPl, hABC⟩ := h
  refine ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hdf, ?_, hPl, hABC⟩
  set Δ := discWithHoles 2
  have hbd : ∀ z ∈ Δ \ interior Δ, P z ∈ circleSet c ∪ circleSet c' := by
    intro z hz
    rw [← (Manifold3.isClosed_discWithHoles 2).frontier_eq, Manifold3.frontier_discWithHoles] at hz
    have hmem : ∀ A ∈ ({range (c i), range (c j), range (c' (σ j))} : Set (Set S)),
        A ⊆ circleSet c ∪ circleSet c' := by
      rintro A (rfl | rfl | rfl)
      exacts [(subset_iUnion (fun l => range (c l)) i).trans subset_union_left,
        (subset_iUnion (fun l => range (c l)) j).trans subset_union_left,
        (subset_iUnion (fun l => range (c' l)) (σ j)).trans subset_union_right]
    rw [← hABC] at hmem
    obtain ⟨-, h | ⟨k, hk, h⟩⟩ := hz
    · exact hmem _ (mem_insert _ _) ⟨z, by
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero, h]
        norm_num, rfl⟩
    · interval_cases k
      · refine hmem _ (mem_insert_of_mem _ (mem_insert _ _)) ⟨z, ?_, rfl⟩
        rw [Metric.mem_sphere, dist_eq_norm]
        simpa using h
      · refine hmem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))) ⟨z, ?_, rfl⟩
        rw [Metric.mem_sphere, dist_eq_norm]
        simpa using h
  have hiU : interior Δ ⊆ U := interior_subset.trans hsub
  have hA : IsOpen (P '' interior Δ) := Contact.isOpen_image_plane isOpen_interior
    (hP.continuousOn.mono hiU) (hinj.mono hiU)
  have hB : IsOpen (P '' Δ)ᶜ :=
    ((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
      (hP.continuousOn.mono hsub)).isClosed.isOpen_compl
  have hcov : X ⊆ P '' interior Δ ∪ (P '' Δ)ᶜ := fun x hx => by
    by_contra hno
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hno
    obtain ⟨h1, z, hz, rfl⟩ := hno
    exact disjoint_left.1 hd hx (hbd z ⟨hz, fun hzi => h1 (mem_image_of_mem P hzi)⟩)
  rcases hXp.subset_or_subset hA hB
    (disjoint_compl_right.mono_left (image_mono interior_subset)) hcov with h1 | h2
  · exact absurd (image_mono interior_subset (h1 hb))
      (disjoint_right.1 hPb (mem_singleton b))
  · exact disjoint_left.2 fun x hx hxX => h2 hxX hx

/-- An isotopy of circles lives on every capped surface that holds its tracks, and there it
avoids the whole cap. -/
theorem exists_isCompact_isSmoothCircleIsotopy_cap {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (h : IsSmoothCircleIsotopy (∅ : Set S) γ γ') :
    ∃ K : Set S, IsCompact K ∧ (∀ i, range (γ i) ⊆ K) ∧
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {L : Set S}
        {ι : OpenPartialHomeomorph S Y}, Surface.CapOff.IsCapOff L ι → K ⊆ ι.source →
        IsSmoothCircleIsotopy ι.targetᶜ (fun i => ι ∘ γ i) fun i => ι ∘ γ' i := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  set K := ⋃ i, F i '' (Icc (0 : ℝ) 1 ×ˢ univ)
  have htrack : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (range fun u => F i (t, u)) ⊆ K := by
    rintro i t htI _ ⟨u, rfl⟩
    exact mem_iUnion.2 ⟨i, (t, u), ⟨htI, mem_univ _⟩, rfl⟩
  refine ⟨K, isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_univ).image (hF i).continuous,
    fun i => ?_, fun {Y} _ _ _ {L ι} hι hK => ?_⟩
  · obtain ⟨j, hj⟩ := h0.symm.subset (mem_range_self (f := range ∘ γ) i)
    exact hj.symm.subset.trans (htrack j 0 (by simp))
  set σ := Real.smoothTransition with hσdef
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsrc : ∀ i t, (range fun u => F i (σ t, u)) ⊆ ι.source := fun i t =>
    (htrack i _ (hσ t)).trans hK
  refine ⟨fun i q => ι (F i (σ q.1, q.2)), fun i => ?_, ?_, ?_, fun t _ => ⟨fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · exact hι.contMDiffOn.1.comp_contMDiff
      ((hF i).comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) fun q => hsrc i q.1 (mem_range_self q.2)
  · simp only [hσdef, Real.smoothTransition.zero]
    have h' := congrArg (fun A => (fun s => ι '' s) '' A) h0
    simpa only [← range_comp, Function.comp_def] using h'
  · simp only [hσdef, Real.smoothTransition.one]
    have h' := congrArg (fun A => (fun s => ι '' s) '' A) h1
    simpa only [← range_comp, Function.comp_def] using h'
  · exact hι.isSmoothEmbedding_comp ((ht _ (hσ t)).1 i).1 (hsrc i t)
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hx
    exact hx (ι.map_source (hsrc i t (mem_range_self u)))
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 ((ht _ (hσ t)).2 hij) (mem_range_self u)
      ⟨v, ι.injOn (hsrc j t (mem_range_self v)) (hsrc i t (mem_range_self u)) hv⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ} {K : Set D'.Surface}

/-- The cap of a capping is a connected closed set that holds the basepoint. -/
theorem cap_spec (C : D'.Capping K) (hs : 0 < D'.size) :
    IsClosed C.map.targetᶜ ∧ IsPreconnected C.map.targetᶜ ∧
      range (cappedDiagram C hs).w ⊆ C.map.targetᶜ ∧ (range (cappedDiagram C hs).w).Nonempty :=
  ⟨C.map.open_target.isClosed_compl, C.isCapOff.isConnected_compl.isPreconnected, by
    rintro _ ⟨k, rfl⟩
    simpa [cappedDiagram] using C.base_notMem, range_nonempty _⟩

/-- Circles of the open part miss the cap. -/
theorem disjoint_cap_circleSet (C : D'.Capping K) {n : ℕ} {c : Fin n → Circle → D'.Surface}
    (h : ∀ i, range (c i) ⊆ C.map.source) :
    Disjoint C.map.targetᶜ (circleSet fun i => C.map ∘ c i) := by
  refine disjoint_left.2 fun y hy hyc => ?_
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hyc
  exact hy (C.map.map_source (h i (mem_range_self u)))

/-- The pair of a capped diagram is inner for the cap. -/
theorem isInnerPair_own [Nonempty D'.Surface] (C : D'.Capping K) (hs : 0 < D'.size)
    (hD' : D'.IsAdmissible) :
    IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (C.lower, C.upper) :=
  ⟨Based.Isotopy.isDiagramFamily_lower (cappedDiagram C hs),
    Based.Isotopy.isDiagramFamily_upper (cappedDiagram C hs), C.transverse,
    disjoint_union_right.2 ⟨disjoint_cap_circleSet C C.lower_mem_source,
      disjoint_cap_circleSet C C.upper_mem_source⟩,
    isAdmissible_cappedDiagram C hs hD'⟩

/-- The circles of another diagram with the same surface, read on the capping. -/
abbrev carriedPair (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hsz : D'.size = D.size)
    (C : D'.Capping K) (hs : 0 < D'.size) : CirclePair (cappedDiagram C hs) :=
  (fun i => C.map ∘ e ∘ D.lower (Fin.cast hsz i), fun i => C.map ∘ e ∘ D.upper (Fin.cast hsz i))

/-- **The carried circles of an admissible diagram form an inner pair.** -/
theorem isInnerPair_carried [Nonempty D.Surface]
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : ∀ x, D'.inclusion (e x) = D.inclusion x)
    (hrange : range D'.inclusion = range D.inclusion) (hsz : D'.size = D.size)
    (hD : D.IsAdmissible) (hK : IsCompact K)
    (hcirc : ∀ i, range (e ∘ D.lower i) ∪ range (e ∘ D.upper i) ⊆ K) (C : D'.Capping K)
    (hs : 0 < D'.size) :
    IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (carriedPair e hsz C hs) := by
  have : T2Space D'.Surface := D'.t2Space_surface
  have hsl : ∀ i, range (e ∘ D.lower (Fin.cast hsz i)) ⊆ C.map.source := fun i =>
    (subset_union_left.trans (hcirc _)).trans C.subset_source
  have hsu : ∀ i, range (e ∘ D.upper (Fin.cast hsz i)) ⊆ C.map.source := fun i =>
    (subset_union_right.trans (hcirc _)).trans C.subset_source
  have hdisj : Disjoint C.map.targetᶜ
      (circleSet (carriedPair e hsz C hs).1 ∪ circleSet (carriedPair e hsz C hs).2) :=
    disjoint_union_right.2 ⟨disjoint_cap_circleSet C hsl, disjoint_cap_circleSet C hsu⟩
  -- one family
  have hfam : ∀ (c₀ : Fin D.size → Circle → D.Surface),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₀ i)) →
      (Pairwise fun i j => Disjoint (range (c₀ i)) (range (c₀ j))) →
      (∀ p ∉ circleSet c₀, (closure (D.inclusion '' connectedComponentIn (circleSet c₀)ᶜ p) ∩
        (𝓡∂ 3).boundary M).Nonempty) →
      (∀ i, range (e ∘ c₀ (Fin.cast hsz i)) ⊆ C.map.source) →
      Based.Isotopy.IsDiagramFamily (cappedDiagram C hs)
        fun i => C.map ∘ e ∘ c₀ (Fin.cast hsz i) := by
    intro c₀ hemb hdis hreach hsrc
    set T : Set D'.Surface := e '' circleSet c₀
    have hTi : T = ⋃ i, range (e ∘ c₀ (Fin.cast hsz i)) := by
      have h : T = ⋃ i, range (e ∘ c₀ i) := by simp [T, circleSet, image_iUnion, range_comp]
      rw [h]
      exact ((finCongr hsz).surjective.iUnion_comp fun i => range (e ∘ c₀ i)).symm
    have hT : IsCompact T := hTi ▸ isCompact_iUnion fun i =>
      isCompact_range (e.continuous.comp (hemb _).contMDiff.continuous)
    have hTs : T ⊆ C.map.source := hTi ▸ iUnion_subset hsrc
    have hset : circleSet (fun i => C.map ∘ e ∘ c₀ (Fin.cast hsz i)) = C.map '' T := by
      simp [hTi, circleSet, image_iUnion, range_comp]
    have hreach' : ∀ p ∉ T, (closure (D'.inclusion '' connectedComponentIn Tᶜ p) ∩
        (𝓡∂ 3).boundary M).Nonempty := by
      intro p hp
      obtain ⟨q, rfl⟩ := e.surjective p
      have hq : q ∈ (circleSet c₀)ᶜ := fun h => hp (mem_image_of_mem e h)
      have himg : e '' connectedComponentIn (circleSet c₀)ᶜ q =
          connectedComponentIn Tᶜ (e q) := by
        refine (e.toHomeomorph.image_connectedComponentIn hq).trans ?_
        show connectedComponentIn (e '' (circleSet c₀)ᶜ) (e q) = _
        rw [(image_compl_eq (f := (e : D.Surface → D'.Surface)) e.bijective)]
      show (closure (D'.inclusion '' connectedComponentIn Tᶜ (e q)) ∩
        (𝓡∂ 3).boundary M).Nonempty
      rw [← himg, image_image, image_congr fun x _ => he x]
      exact hreach q (fun h => hq h)
    refine ⟨fun i => C.isCapOff.isSmoothEmbedding_comp ((hemb _).diffeomorph_comp e) (hsrc i),
      fun i j hij => ?_, fun k => ?_, fun y hy => ?_⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have h := e.injective (C.map.injOn (hsrc j (mem_range_self v)) (hsrc i (mem_range_self u)) hv)
      exact disjoint_left.1 (hdis fun h' => hij (Fin.cast_injective _ h')) (mem_range_self u) ⟨v, h⟩
    · exact fun h => disjoint_left.1 (disjoint_cap_circleSet C hsrc)
        ((cap_spec C hs).2.2.1 (mem_range_self k)) h
    · rw [hset] at hy ⊢
      exact ⟨0, by simpa [cappedDiagram] using C.base_mem_connectedComponentIn hT hTs hreach' hy,
        fun m _ => Subsingleton.elim _ _⟩
  have hfa := hfam D.lower D.lower_isSmoothEmbedding D.lower_pairwise_disjoint D.lower_reaches hsl
  have hfc := hfam D.upper D.upper_isSmoothEmbedding D.upper_pairwise_disjoint D.upper_reaches hsu
  have hx : CurveFamily.Crosses (carriedPair e hsz C hs).1 (carriedPair e hsz C hs).2 :=
    fun i j s t hst => by
      have he' := C.map.injOn (hsl i (mem_range_self s)) (hsu j (mem_range_self t)) hst
      exact C.isCapOff.transverse_comp
        ((D.lower_isSmoothEmbedding (Fin.cast hsz i)).diffeomorph_comp e).contMDiff
        ((D.upper_isSmoothEmbedding (Fin.cast hsz j)).diffeomorph_comp e).contMDiff
        (hsl i (mem_range_self s)) he'
        (MOV.crosses_comp e (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
          (fun i => (D.upper_isSmoothEmbedding i).contMDiff) D.transverse _ _ s t he')
  refine ⟨hfa, hfc, hx, hdisj, ?_⟩
  -- admissibility, from a capping of the first diagram
  obtain ⟨C₀, f, hdet, hbase, hlow, hupp, -⟩ :=
    BalancedDiagram.exists_capping_of_range_eq e he hrange hK hcirc C
  set g : C₀.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Closed := f.symm
  have hg : IsOrientationPreservingOn g univ := fun x _ => BP.det_mfderiv_symm_pos f hdet x
  have hB : (cappedDiagram C₀ (hsz ▸ hs)).IsAdmissible := isAdmissible_cappedDiagram C₀ _ hD
  have hp := (cappedDiagram C₀ (hsz ▸ hs)).isAdmissible_pushforward g hg hB
  have hback : ∀ A : Set C.Closed, g '' (f '' A) = A := fun A => by
    show f.symm '' (f '' A) = A
    rw [image_image]
    simp
  have hset : ∀ (c₀ : Fin D.size → Circle → D.Surface) (c₁ : Fin D.size → Circle → C₀.Closed),
      (∀ i, range (c₁ i) = f '' range (C.map ∘ e ∘ c₀ i)) →
      circleSet (fun i => C.map ∘ e ∘ c₀ (Fin.cast hsz i)) = circleSet fun i => g ∘ c₁ i :=
    fun c₀ c₁ h => ((finCongr hsz).surjective.iUnion_comp fun i => range (C.map ∘ e ∘ c₀ i)).trans
      (iUnion_congr fun i => (by rw [range_comp g, h, hback]))
  have hgb : g C₀.base = C.base := by
    show f.symm C₀.base = C.base
    rw [← hbase, f.symm_apply_apply]
  have hwg : range (g ∘ (cappedDiagram C₀ (hsz ▸ hs)).w) = range (cappedDiagram C hs).w := by
    rw [range_comp]
    simp [cappedDiagram, hgb]
  intro φ hφ hpos y hy
  change Manifold3.IsPeriodicDomain univ (circleSet (carriedPair e hsz C hs).1)
    (circleSet (carriedPair e hsz C hs).2) (range (cappedDiagram C hs).w) φ at hφ
  change ∀ z ∈ univ \ (circleSet (carriedPair e hsz C hs).1 ∪
    circleSet (carriedPair e hsz C hs).2), 0 ≤ φ z at hpos
  change y ∈ univ \ (circleSet (carriedPair e hsz C hs).1 ∪
    circleSet (carriedPair e hsz C hs).2) at hy
  have ha : circleSet (carriedPair e hsz C hs).1 = circleSet fun i => g ∘ C₀.lower i :=
    hset _ _ hlow
  have hc : circleSet (carriedPair e hsz C hs).2 = circleSet fun i => g ∘ C₀.upper i :=
    hset _ _ hupp
  rw [ha, hc, ← hwg] at hφ
  rw [ha, hc] at hpos hy
  exact hp φ hφ hpos y hy

/-- **An isotopy on one capping.**  The carried pair and the pair of the new diagram are inner
and isotopic off the cap. -/
theorem exists_inner_isotopy (h : BalancedDiagram.IsIsotopy D D') (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) :
    ∃ (hsz : D'.size = D.size) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
      IsOrientationPreservingOn e univ ∧ (∀ x, D'.inclusion (e x) = D.inclusion x) ∧
      ∃ L : Set D'.Surface, IsCompact L ∧ ∀ {K : Set D'.Surface} (C : D'.Capping K),
        IsCompact K → L ⊆ K → ∀ hs : 0 < D'.size,
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (carriedPair e hsz C hs) ∧
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (C.lower, C.upper) ∧
        IsSmoothCircleIsotopy C.map.targetᶜ (carriedPair e hsz C hs).1 C.lower ∧
        IsSmoothCircleIsotopy C.map.targetᶜ (carriedPair e hsz C hs).2 C.upper := by
  obtain ⟨e, hor, he, hl, hu⟩ := h.exists_smoothCircleIsotopy
  obtain ⟨L₁, hL₁, hlL, hL₁i⟩ := exists_isCompact_isSmoothCircleIsotopy_cap hl
  obtain ⟨L₂, hL₂, huL, hL₂i⟩ := exists_isCompact_isSmoothCircleIsotopy_cap hu
  refine ⟨h.1, e, hor, he, L₁ ∪ L₂, hL₁.union hL₂, fun {K} C hK hLK hs => ?_⟩
  have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hs⟩ 1⟩
  have : Nonempty D.Surface := ⟨D.lower ⟨0, h.1 ▸ hs⟩ 1⟩
  refine ⟨isInnerPair_carried e he h.2.1 h.1 hD hK
      (fun i => (union_subset_union (hlL i) (huL i)).trans hLK) C hs,
    isInnerPair_own C hs hD', ?_, ?_⟩
  · exact MOV.isSmoothCircleIsotopy_symm (FloerAnalysis.Isotopy.isSmoothCircleIsotopy_symm_cast
      (hL₁i C.isCapOff ((subset_union_left.trans hLK).trans C.subset_source)) h.1.symm)
  · exact MOV.isSmoothCircleIsotopy_symm (FloerAnalysis.Isotopy.isSmoothCircleIsotopy_symm_cast
      (hL₂i C.isCapOff ((subset_union_right.trans hLK).trans C.subset_source)) h.1.symm)

/-- **A handleslide on one capping.**  The carried pair and the pair of the new diagram are inner,
one family slides off the cap and the other keeps its circles. -/
theorem exists_inner_handleslide (h : BalancedDiagram.IsHandleslide D D') (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) :
    ∃ (hsz : D'.size = D.size) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
      IsOrientationPreservingOn e univ ∧ (∀ x, D'.inclusion (e x) = D.inclusion x) ∧
      ∃ L : Set D'.Surface, IsCompact L ∧ ∀ {K : Set D'.Surface} (C : D'.Capping K),
        IsCompact K → L ⊆ K → ∀ hs : 0 < D'.size,
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (carriedPair e hsz C hs) ∧
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (C.lower, C.upper) ∧
        ((range (range ∘ (carriedPair e hsz C hs).2) = range (range ∘ C.upper) ∧
            IsSmoothHandleslide C.map.targetᶜ (carriedPair e hsz C hs).1 C.lower) ∨
          (range (range ∘ (carriedPair e hsz C hs).1) = range (range ∘ C.lower) ∧
            IsSmoothHandleslide C.map.targetᶜ (carriedPair e hsz C hs).2 C.upper)) := by
  obtain ⟨hsz, e, hor, he, K₀, hK₀, hcirc, hslide⟩ := h.exists_capped
  refine ⟨hsz, e, hor, he, K₀, hK₀, fun {K} C hK hLK hs => ?_⟩
  have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hs⟩ 1⟩
  have : Nonempty D.Surface := ⟨D.lower ⟨0, hsz ▸ hs⟩ 1⟩
  have hp := isInnerPair_carried e he h.2.1 hsz hD hK (fun i => (hcirc i).trans hLK) C hs
  have hq := isInnerPair_own C hs hD'
  refine ⟨hp, hq, ?_⟩
  have hcast : ∀ {n m k : ℕ} (hn : m = n) {A : Set C.Closed}
      {c₀ : Fin n → Circle → C.Closed} {c' : Fin k → Circle → C.Closed},
      IsSmoothHandleslide A c₀ c' → IsSmoothHandleslide A (fun i => c₀ (Fin.cast hn i)) c' := by
    rintro _ _ _ rfl _ _ _ hs
    exact hs
  have hcap := cap_spec C hs
  have hb : C.base ∈ C.map.targetᶜ := C.base_notMem
  rcases hslide K hLK C with ⟨hl, hu⟩ | ⟨hu, hl⟩
  · refine Or.inl ⟨congrArg range (funext fun i => ?_), ?_⟩
    · simpa using (hu (Fin.cast hsz i)).symm
    · exact isSmoothHandleslide_of_isPreconnected hcap.2.1 hb
        (disjoint_union_right.2 ⟨(disjoint_union_right.1 hp.disjoint).1,
          (disjoint_union_right.1 hq.disjoint).1⟩) (hcast hsz hl)
  · refine Or.inr ⟨congrArg range (funext fun i => ?_), ?_⟩
    · simpa using (hl (Fin.cast hsz i)).symm
    · exact isSmoothHandleslide_of_isPreconnected hcap.2.1 hb
        (disjoint_union_right.2 ⟨(disjoint_union_right.1 hp.disjoint).2,
          (disjoint_union_right.1 hq.disjoint).2⟩) (hcast hsz hu)

end FarFloer.Sutured.Nodes
