/-
A free circle of a based stage slid over another one.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Handleslide
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.PantsNull
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Based

/-!
# Slides of free circles

At a site in the working set one free circle of a based stage is slid over another.  The circle
goes to a parallel by an isotopy, and the parallel, the circle slid over and the new circle bound
pants in the working set, so the new circle is null homotopic in the handlebody and the base
points still tell the two sides apart: the result is a based stage.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.IsBased.exists_slid`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Slide

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

attribute [local implicit_reducible] cappedFrame

variable {H : AnalyticBorderedDiagram torusCircle} {T : Type*} [TopologicalSpace T]
  {b : Fin H.genus → Circle → Capped H} {Θ : C(outer H, T)} {ρ : ℝ}

/-- The two sides of the collar are open and disjoint. -/
theorem subset_outer_or_capSide {K : Set (Capped H)} (hK : IsPreconnected K)
    (h : Disjoint K (range (collar H))) : K ⊆ outer H ∨ K ⊆ capSide H := by
  refine hK.subset_or_subset (isOpen_outer H) isOpen_capSide
    (Set.disjoint_left.2 fun z ho hc => hc (.inl ho)) fun z hz => ?_
  exact or_iff_not_imp_left.2 fun hno hzc =>
    hzc.elim hno (Set.disjoint_left.1 h hz)

namespace IsBased

variable (h : IsBased b Θ ρ)
include h

/-- The end of the segment is on the side of the diagram. -/
theorem segPoint_mem_outer : segPoint H ρ ∈ outer H :=
  baseSegment_subset H h.radius_mem.2 ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩

/-- Each part off the upper circles has one base point. -/
theorem existsUnique_base : ∀ z ∈ ((stageSystem b (stageBase H ρ)).betaUnion)ᶜ, ∃! l,
    stageBase H ρ l ∈ connectedComponentIn ((stageSystem b (stageBase H ρ)).betaUnion)ᶜ z := by
  intro z hz
  set B := (stageSystem b (stageBase H ρ)).betaUnion with hBdef
  have hB : B = range (collar H) ∪ ⋃ j, range (b j) := betaUnion_stageSystem _
  have hbase : ∀ l, stageBase H ρ l ∉ B := fun l => ((mem_complement_iff false).1
    (h.stageBase_mem l)).1
  have hcol : Disjoint (connectedComponentIn Bᶜ z) (range (collar H)) :=
    Set.disjoint_left.2 fun y hy hc => connectedComponentIn_subset _ _ hy (hB ▸ .inl hc)
  have hzK := mem_connectedComponentIn hz
  rcases subset_outer_or_capSide isPreconnected_connectedComponentIn hcol with ho | hc
  · have h0 : segPoint H ρ ∈ connectedComponentIn Bᶜ z := by
      have hmem : ∀ y ∈ outer H, y ∉ B → y ∈ outer H \ ⋃ j, range (b j) := fun y hy hyB =>
        ⟨hy, fun hu => hyB (hB ▸ .inr hu)⟩
      have hsub : outer H \ (⋃ j, range (b j)) ⊆ Bᶜ := fun y hy hyB => ?_
      · exact h.isFreeSystem.isPreconnected.subset_connectedComponentIn (hmem z (ho hzK) hz) hsub
          (hmem _ h.segPoint_mem_outer (hbase 0))
      rcases hB ▸ hyB with ⟨u, hu⟩ | hu
      exacts [collar_notMem_outer H u (hu ▸ hy.1), hy.2 hu]
    refine ⟨0, h0, fun l hl => ?_⟩
    fin_cases l
    · rfl
    · exact absurd (ho hl) fun ho' => (gluedBasepoint_mem H).1 (.inl ho')
  · refine ⟨1, ?_, fun l hl => ?_⟩
    · have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Capped H)
      obtain ⟨G⟩ := h.isFreeSystem.exists_frame (stageBase H ρ)
      have hdense : closure (stageSystem b (stageBase H ρ)).complement = univ :=
        closure_complement
          (fun i => ⟨_, (lowerFamily_isSmoothEmbedding i).isEmbedding, rfl⟩)
          fun i => ⟨_, (h.isFreeSystem.upperFamily_isSmoothEmbedding i).isEmbedding, rfl⟩
      have hBo : IsOpen Bᶜ :=
        (isClosed_iUnion_of_finite fun i => (G.isCompact_circle false i).isClosed).isOpen_compl
      obtain ⟨y, hy, hyc⟩ := mem_closure_iff.1 (hdense.symm ▸ mem_univ z) _
        hBo.connectedComponentIn hzK
      rw [connectedComponentIn_eq hy]
      refine (isPreconnected_capSide_diff H).subset_connectedComponentIn
        ((h.isFreeSystem.capSide_inter_complement _).subset ⟨hc hy, hyc⟩) ?_
        (gluedBasepoint_mem H)
      exact fun w hw => ((mem_complement_iff false).1
        ((h.isFreeSystem.capSide_inter_complement _).symm.subset hw).2).1
    · fin_cases l
      · exact absurd (hc hl) fun hc' => hc' (.inl h.segPoint_mem_outer)
      · rfl

/-- **A slide of a free circle.**  At a site in the working set the slid system is the system of
a based stage. -/
theorem exists_slid (G : (stageSystem b (stageBase H ρ)).CurveFrame (cappedFrame H).orientation)
    (site : (stageSystem b (stageBase H ρ)).SlideSite (cappedFrame H).orientation)
    (hsub : site.map '' bridgeDomain site.width ⊆ workSet H ρ) :
    ∃ b', IsBased b' Θ ρ ∧
      ∀ a i, site.slidSystem.circle a i = (stageSystem b' (stageBase H ρ)).circle a i := by
  classical
  have hfree := h.isFreeSystem
  have hd : Pairwise (Disjoint on (stageSystem b (stageBase H ρ)).beta) :=
    hfree.upperFamily_disjoint
  have hwork : workSet H ρ ⊆ outer H := sdiff_subset
  -- the circle slid and the one slid over are free
  have hfreeIdx : ∀ {i : Fin (curveCount H)} {z : Capped H},
      z ∈ range (upperFamily b i) → z ∈ outer H → ∃ j, upperIndex cap H i = .inr j := by
    intro i z hzi hzo
    rcases hx : upperIndex cap H i with x | j
    · rw [upperFamily, hx] at hzi
      obtain ⟨u, rfl⟩ := hzi
      exact absurd hzo (collar_notMem_outer H u)
    · exact ⟨j, rfl⟩
  have hlow : ((0 : ℝ), (0 : ℝ)) ∈ bridgeDomain site.width :=
    Or.inl (show (0 : ℝ) < 1 by norm_num)
  have hhigh : ((0 : ℝ), (3 : ℝ)) ∈ bridgeDomain site.width :=
    Or.inr (Or.inl (show (2 : ℝ) < 3 by norm_num))
  obtain ⟨j₀, hj₀⟩ := hfreeIdx (site.range_src.subset (mem_range_self 0))
    (hwork (hsub (mem_image_of_mem _ hlow)))
  obtain ⟨j₁, hj₁⟩ := hfreeIdx (site.range_over.subset (mem_range_self 0))
    (hwork (hsub (mem_image_of_mem _ hhigh)))
  -- the new circle
  obtain ⟨(f : Circle → Capped H), hf, hfγ⟩ :=
    site.slidCurve.exists_isSmoothEmbedding_circle (cappedFrame H).orientation
  have hfr : range f = site.slidCircle := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun u => ⟨_, hfγ u⟩)
    rintro _ ⟨z, rfl⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    refine ⟨u / (2 * π), (hfγ _).symm.trans ?_⟩
    rw [mul_div_cancel₀ u Real.two_pi_pos.ne']
  set b' : Fin H.genus → Circle → Capped H := update b j₀ f with hb'
  have hupd : ∀ i, range (upperFamily b' i) = site.slidSystem.beta i := fun i => by
    show range (upperFamily b' i) = update (fun i => range (upperFamily b i)) site.src _ i
    rcases eq_or_ne i site.src with rfl | hi
    · simp [upperFamily, hj₀, hb', hfr]
    · rw [update_of_ne hi]
      simp only [upperFamily]
      rcases hx : upperIndex cap H i with x | j
      · rfl
      · have hj : j ≠ j₀ := fun e => hi ((upperIndex cap H).injective (hx.trans (e ▸ hj₀.symm)))
        simp [hb', update_of_ne hj]
  have e : site.slidSystem = stageSystem b' (stageBase H ρ) := by
    show (⟨_, site.slidSystem.beta, _⟩ : CurveSystem (Capped H) (curveCount H) 2) = _
    rw [show site.slidSystem.beta = fun i => range (upperFamily b' i) from
      funext fun i => (hupd i).symm]
    rfl
  have hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' j) := fun j => by
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [hb', update_self]
      exact Sutured.Nice.isSmoothEmbedding_complex (F := cappedFrame H) hf
    · rw [hb', update_of_ne hj]
      exact hfree.isSmoothEmbedding j
  have hmem : ∀ j t, b' j t ∈ outer H := fun j t => by
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [hb', update_self]
      exact hwork (hsub (site.slidCircle_subset (hfr.subset (mem_range_self t))))
    · rw [hb', update_of_ne hj]
      exact hfree.mem_outer j t
  have hidx : ∀ {j : Fin H.genus} (x : Fin H.genus → Circle → Capped H),
      upperFamily x ((upperIndex cap H).symm (.inr j)) = x j := fun x => by
    simp [upperFamily]
  have hdslid := site.pairwise_disjoint_slidSystem hd
  have hdisj : Pairwise fun j j' => Disjoint (range (b' j)) (range (b' j')) := by
    intro j j' hjj
    have := hdslid (i := (upperIndex cap H).symm (.inr j))
      (j := (upperIndex cap H).symm (.inr j'))
      ((upperIndex cap H).symm.injective.ne fun e => hjj (Sum.inr.inj e))
    rwa [onFun, ← hupd, ← hupd, hidx, hidx] at this
  have hcr : ∀ i j s t, lowerCircle cap H i s = b' j t →
      ((starRingEnd ℂ) (velocity (lowerCircle cap H i) s) * velocity (b' j) t).im ≠ 0 := by
    have hT := site.isTransverse_slidSystem G.isTransverse (G.isCompact_circle true)
      (G.isCompact_circle false) hd
    have hupper : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upperFamily b' i) := fun i => by
      unfold upperFamily
      rcases upperIndex cap H i with x | j
      exacts [isSmoothEmbedding_collar H, hemb j]
    have := Sutured.Nice.crosses_of_isTransverse (F := cappedFrame H) hT
      (a := upperFamily b') (b := lowerFamily H)
      (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hupper fun i i' hii => by
        show Disjoint (range (upperFamily b' i)) (range (upperFamily b' i'))
        rw [hupd, hupd]
        exact hdslid hii)
      (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding lowerFamily_isSmoothEmbedding
        fun i i' hii => (lowerCircle_spec cap H).2 ((lowerIndex cap H).injective.ne hii))
      (fun i => (hupd i).subset.trans (subset_iUnion _ i))
      fun i => subset_iUnion (fun i => range (lowerFamily H i)) i
    intro i j s t hst
    have hne := this ((upperIndex cap H).symm (.inr j)) ((lowerIndex cap H).symm i) t s (by
      simpa [hidx, lowerFamily] using hst.symm)
    simp only [hidx, lowerFamily, Equiv.apply_symm_apply] at hne
    intro him
    refine hne ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
    linarith
  -- the circle slid goes to a parallel
  obtain ⟨δ, hδ, hδ', L, Φ, -, hLsite, -, himg, -⟩ :=
    Sutured.Nice.exists_parallelPush (F := cappedFrame H) site G.isTransverse hd
  have hLo : L ⊆ outer H := hLsite.trans (hsub.trans hwork)
  have hΦo : ∀ t : ℝ, ∀ z ∈ outer H, Φ.map t z ∈ outer H := fun t z hz => by
    by_contra hn
    have he : Φ.map t z = z := (Φ.map t).injective (Φ.map_eq_self t _ fun hl => hn (hLo hl))
    exact hn (he.symm ▸ hz)
  have hγe : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Φ.map 1 ∘ b j) := fun j => by
    have := SmoothEmbedding.isManifold_real (GluedSurface cap H)
    exact (hfree.isSmoothEmbedding j).diffeomorph_comp (Φ.map 1)
  have hγr : ∀ i, range (Φ.map 1 ∘ upperFamily b i) = (site.parallelSystem δ).beta i := fun i =>
    (range_comp _ _).trans (himg i)
  -- its null homotopy
  let c₁ : Fin H.genus → C(Circle, outer H) := fun j =>
    ⟨fun t => ⟨Φ.map 1 (b j t), hΦo 1 _ (hfree.mem_outer j t)⟩,
      (hγe j).isEmbedding.continuous.subtype_mk _⟩
  let c₂ : Fin H.genus → C(Circle, outer H) := fun j =>
    ⟨fun t => ⟨b' j t, hmem j t⟩, (hemb j).isEmbedding.continuous.subtype_mk _⟩
  have hc₁ : ∀ j, (Θ.comp (c₁ j)).Nullhomotopic := fun j => by
    obtain ⟨y, hy⟩ := hfree.nullhomotopic j
    let F : ContinuousMap.Homotopy
        (Θ.comp ⟨fun s => ⟨b j s, hfree.mem_outer j s⟩,
          (hfree.isSmoothEmbedding j).isEmbedding.continuous.subtype_mk _⟩) (Θ.comp (c₁ j)) :=
      { toContinuousMap := Θ.comp ⟨fun q : unitInterval × Circle =>
            ⟨Φ.map (q.1 : ℝ) (b j q.2), hΦo _ _ (hfree.mem_outer j q.2)⟩,
          (Φ.contMDiff_map.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            ((hfree.isSmoothEmbedding j).isEmbedding.continuous.comp
              continuous_snd))).subtype_mk _⟩
        map_zero_left := fun s => congrArg Θ (Subtype.ext (Φ.map_zero _))
        map_one_left := fun s => rfl }
    exact ⟨y, (ContinuousMap.Homotopic.symm ⟨F⟩).trans hy⟩
  have hpants : Disjoint (site.pantsImage δ) (outer H)ᶜ := disjoint_compl_right.mono_left
    ((image_mono site.pants_subset_bridgeDomain).trans (hsub.trans hwork))
  obtain ⟨σ, i, j, -, heq, U, P, hU, hKU, hPinj, hPs, hPd, hPA, -, hPbd⟩ :=
    Sutured.Nice.isSmoothHandleslide_of_site (F := cappedFrame H) site hd hδ hγe hemb
      (ρ := fun j => (upperIndex cap H).symm (.inr j))
      ((upperIndex cap H).symm.injective.comp Sum.inr_injective)
      (i := j₁) (j := j₀) (by rw [← hj₁, Equiv.symm_apply_apply])
      (by rw [← hj₀, Equiv.symm_apply_apply])
      (fun l => (congrArg (fun g => range (Φ.map 1 ∘ g)) (hidx b)).symm.trans (hγr _))
      (fun l => (congrArg range (hidx b')).symm.trans (hupd _)) (A := (outer H)ᶜ) hpants
  have hemb' : ∀ {γ : Circle → Capped H} (c : C(Circle, outer H)),
      IsEmbedding γ → Subtype.val ∘ c = γ → IsEmbedding c := fun c hγ hc =>
    IsEmbedding.of_comp c.continuous continuous_subtype_val (hc ▸ hγ)
  have hnull : ∀ l, (Θ.comp (c₂ (σ l))).Nullhomotopic := fun l => by
    rcases eq_or_ne l j with rfl | hl
    · rw [Set.disjoint_compl_right_iff_subset] at hPA
      refine nullhomotopic_of_pants (γ₀ := c₁ i) (γ₁ := c₁ l) (γ₂ := c₂ (σ l)) hU hKU hPinj hPs
        hPd hPA Θ (hemb' _ (hγe i).isEmbedding rfl) (hemb' _ (hγe l).isEmbedding rfl) ?_
        (hc₁ i) (hc₁ l)
      simp only [← range_comp]
      exact hPbd
    · obtain ⟨φ, hφ⟩ := exists_eq_comp_of_range_subset (δ := c₂ (σ l))
        (hemb' (c₁ l) (hγe l).isEmbedding rfl) (by
          rintro x ⟨u, rfl⟩
          obtain ⟨v, hv⟩ := (heq l hl).subset (mem_range_self u)
          exact ⟨v, Subtype.ext hv⟩)
      rw [hφ]
      exact (hc₁ l).comp_left φ
  -- the complement on the side of the diagram stays connected
  have hbase : ∀ l, stageBase H ρ l ∉ L := fun l hl => by
    have hw := hsub (hLsite hl)
    fin_cases l
    · exact hw.2 ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩
    · exact (gluedBasepoint_mem H).1 (.inl hw.1)
  set B := (stageSystem b (stageBase H ρ)).betaUnion with hBdef
  have hpar : (site.parallelSystem δ).betaUnion = Φ.map 1 '' B := by
    simp only [hBdef, betaUnion, image_iUnion]
    exact iUnion_congr fun i => (himg i).symm
  have hfix : ∀ l, Φ.map 1 (stageBase H ρ l) = stageBase H ρ l := fun l =>
    Φ.map_eq_self 1 _ (hbase l)
  have hw' : ∀ l, stageBase H ρ l ∉ (site.parallelSystem δ).betaUnion := fun l hl => by
    obtain ⟨y, hy, he⟩ := hpar.subset hl
    exact ((mem_complement_iff false).1 (h.stageBase_mem l)).1
      ((Φ.map 1).injective (he.trans (hfix l).symm) ▸ hy)
  have huniq := site.existsUnique_base_slidSystem hd (G.isCompact_circle false) hδ hδ' hw'
    fun z hz => by
      obtain ⟨z, rfl⟩ := (Φ.map 1).surjective z
      have hz' : z ∈ Bᶜ := fun hzB => hz (hpar ▸ mem_image_of_mem _ hzB)
      have hcc : connectedComponentIn ((site.parallelSystem δ).betaUnion)ᶜ (Φ.map 1 z) =
          Φ.map 1 '' connectedComponentIn Bᶜ z := by
        rw [hpar, ← Diffeomorph.coe_toHomeomorph, (Φ.map 1).toHomeomorph.image_connectedComponentIn
          hz', Set.image_compl_eq (Φ.map 1).toHomeomorph.bijective]
      refine (existsUnique_congr fun l => ?_).2 (h.existsUnique_base z hz')
      refine ⟨fun hl => ?_, fun hl => hcc.symm.subset ⟨_, hl, hfix l⟩⟩
      obtain ⟨y, hy, he⟩ := hcc.subset hl
      exact (Φ.map 1).injective (he.trans (hfix l).symm) ▸ hy
  rw [e] at huniq
  have hcompl : ∀ y ∈ outer H \ ⋃ j, range (b' j),
      y ∈ ((stageSystem b' (stageBase H ρ)).betaUnion)ᶜ := fun y hy hyB => by
    rw [betaUnion_stageSystem] at hyB
    rcases hyB with ⟨u, hu⟩ | hu
    exacts [collar_notMem_outer H u (hu ▸ hy.1), hy.2 hu]
  have hconn : IsPreconnected (outer H \ ⋃ j, range (b' j)) := by
    have hcomp : ∀ y ∈ outer H \ ⋃ j, range (b' j), segPoint H ρ ∈
        connectedComponentIn ((stageSystem b' (stageBase H ρ)).betaUnion)ᶜ y ∧
          connectedComponentIn ((stageSystem b' (stageBase H ρ)).betaUnion)ᶜ y ⊆
            outer H \ ⋃ j, range (b' j) := by
      intro y hy
      set C := ((stageSystem b' (stageBase H ρ)).betaUnion)ᶜ with hC
      have hcol : Disjoint (connectedComponentIn C y) (range (collar H)) :=
        Set.disjoint_left.2 fun x hx hc => connectedComponentIn_subset _ _ hx
          ((betaUnion_stageSystem (b := b') (stageBase H ρ)).symm ▸ .inl hc)
      have hsubo : connectedComponentIn C y ⊆ outer H :=
        (subset_outer_or_capSide isPreconnected_connectedComponentIn hcol).resolve_right fun hc =>
          hc (mem_connectedComponentIn (hcompl y hy)) (.inl hy.1)
      obtain ⟨l, hl, -⟩ := huniq y (hcompl y hy)
      refine ⟨?_, fun x hx => ⟨hsubo hx, fun hu => connectedComponentIn_subset _ _ hx
        ((betaUnion_stageSystem (b := b') (stageBase H ρ)).symm ▸ .inr hu)⟩⟩
      fin_cases l
      · exact hl
      · exact absurd (hsubo hl) fun ho => (gluedBasepoint_mem H).1 (.inl ho)
    refine isPreconnected_of_forall (segPoint H ρ) fun y hy => ?_
    obtain ⟨h1, h2⟩ := hcomp y hy
    exact ⟨_, h2, h1, mem_connectedComponentIn (hcompl y hy), isPreconnected_connectedComponentIn⟩
  have hfree' : IsFreeSystem b' Θ := ⟨hemb, hdisj, hmem, hcr, hconn, fun j => by
    obtain ⟨l, rfl⟩ := σ.surjective j
    exact hnull l⟩
  -- the old crossings stay
  have hkeep : ∀ {p : Capped H} {j : Fin H.genus}, p ∈ circleSet (lowerCircle cap H) →
      p ∈ range (b j) → p ∈ range (b' j) := by
    intro p j hl hp
    obtain ⟨i, -, hi⟩ := exists_beta_eq (b := b) (stageBase H ρ) j
    have hc : p ∈ (stageSystem b (stageBase H ρ)).crossings :=
      ⟨(alphaUnion_stageSystem _).symm ▸ hl, mem_iUnion.2 ⟨i, hi.symm ▸ hp⟩⟩
    rcases eq_or_ne j j₀ with rfl | hj
    · obtain ⟨l, hl'⟩ := mem_iUnion.1 ((site.crossings_slidSystem p).2 (.inl hc)).2
      have hsrc : p ∈ range (upperFamily b site.src) := by rwa [upperFamily, hj₀]
      rcases eq_or_ne l site.src with rfl | hne
      · rw [← hupd, upperFamily, hj₀] at hl'
        exact hl'
      · have hl'' : p ∈ update (fun i => range (upperFamily b i)) site.src site.slidCircle l := hl'
        rw [update_of_ne hne] at hl''
        exact absurd hsrc (Set.disjoint_left.1 (hd hne) hl'')
    · rwa [hb', update_of_ne hj]
  refine ⟨b', ⟨hfree', ⟨fun i => ?_, fun j => ?_⟩, h.radius_mem, fun j => ?_⟩, fun a i => ?_⟩
  · obtain ⟨p, hp, j, hj⟩ := h.isCrossed.lower i
    exact ⟨p, hp, j, hkeep (mem_iUnion.2 ⟨lowerIndex cap H i, hp⟩) hj⟩
  · obtain ⟨p, hp, hl⟩ := h.isCrossed.free j
    exact ⟨p, hkeep hl hp, hl⟩
  · rcases eq_or_ne j j₀ with rfl | hj
    · rw [hb', update_self, hfr]
      exact Set.disjoint_left.2 fun z hz hz' => (hsub (site.slidCircle_subset hz')).2 hz
    · rw [hb', update_of_ne hj]
      exact h.disjoint_segment j
  · rw [e]

end IsBased

end FloerTheory.BorderedUniqueness.Nice
