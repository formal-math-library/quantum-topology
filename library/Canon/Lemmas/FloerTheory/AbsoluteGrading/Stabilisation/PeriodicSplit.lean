/-
The periodic domains of a triple with a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Jumps

/-!
# The periodic domains of a triple with a handle

A triply periodic domain of the sums of a pointed triple and the three circles of a handle
vanishes next to the puncture, which lies in the region of the basepoint.  So it is glued from its
restrictions to the two sides, which are triply periodic domains of the old triple and of the
three circles on the torus with the coefficients of their circles.

## Main results

* `FloerTheory.AbsoluteGrading.IsHandleSetting.notMem_otherCircles_old`,
  `FloerTheory.AbsoluteGrading.IsHandleSetting.notMem_otherCircles_new`: free points of the circles
  of the sums.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.exists_split`: the two restrictions.
-/

open Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}

/-- A point of the old piece on the image of a set of it is in the set. -/
theorem mem_of_oldMap_mem_image {p : D.Surface} (hp : p ∈ (oldMap C).source) {A : Set D.Surface}
    (hA : A ⊆ (oldMap C).source) (h : oldMap C p ∈ oldMap C '' A) : p ∈ A := by
  obtain ⟨p', hp', he⟩ := h
  exact (oldMap C).injOn (hA hp') hp he ▸ hp'

/-- A point of the torus piece on the image of a set of it is in the set. -/
theorem mem_of_newMap_mem_image {y : AngleTorus} (hy : y ∈ (newMap C).source) {T : Set AngleTorus}
    (hT : T ⊆ (newMap C).source) (h : newMap C y ∈ newMap C '' T) : y ∈ T := by
  obtain ⟨y', hy', he⟩ := h
  exact (newMap C).injOn (hT hy') hy he ▸ hy'

/-- A jump across the image of a circle under a map of side points is one of the composite. -/
theorem hasCircleJump_of_sidePoint {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace T] [ChartedSpace ℂ T] {F : S → T} {γ : Circle → S}
    (hF : ∀ θ ε, sidePoint (F ∘ γ) θ ε = F (sidePoint γ θ ε)) {P' : T → ℤ} {P : S → ℤ}
    {o' : Set T} {o : Set S} {k : ℤ}
    (ho : ∀ s, γ s ∉ o → F (γ s) ∉ o' ∧ P =ᶠ[𝓝 (γ s)] P' ∘ F)
    (h : HasCircleJump P' o' (F ∘ γ) k) : HasCircleJump P o γ k := by
  intro s hs
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨hs', heq⟩ := ho _ hs
  have hneg : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ neg_zero
  have e₁ := (tendsto_sidePoint γ θ).eventually heq
  filter_upwards [h _ hs', nhdsWithin_le_nhds e₁, nhdsWithin_le_nhds (hneg.eventually e₁)]
    with r hr h₁ h₂
  have hside : ∀ e : ℝ, (chartAt ℂ (F (γ (Circle.exp θ)))).symm
      (chartAt ℂ (F (γ (Circle.exp θ))) (F (γ (Circle.exp θ))) +
        (e : ℂ) * (Complex.I * velocity (F ∘ γ) (Circle.exp θ))) = F (sidePoint γ θ e) :=
    fun e => hF θ e
  simp only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, comp_apply] at h₁ h₂
  rw [h₁, h₂]
  have a₂ := hside (-r)
  simp only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at a₂
  simp only [comp_apply] at hr
  rw [a₂, hside r] at hr
  simpa only [sidePoint] using hr

/-- A point of the torus piece in the coordinate at the puncture is a point of the old piece. -/
theorem newMap_mem_oldMap_target (hC : (C.coord 0).target = ball 0 4) {y : AngleTorus}
    (hy : y ∈ (newMap C).source) (hyc : y ∈ (torusCoordinates.coord 0).source) :
    newMap C y ∈ (oldMap C).target := by
  set w := torusCoordinates.coord 0 y with hw
  have hw4 : ‖w‖ < 4 := by
    simpa [torusCoordinates_target] using (torusCoordinates.coord 0).map_source hyc
  have hw' : (4 : ℝ)⁻¹ < ‖w‖ := by
    rw [newMap_source C hC] at hy
    refine lt_of_not_ge fun hle => hy ⟨w, mem_closedBall_zero_iff.2 ?_,
      (torusCoordinates.coord 0).left_inv hyc⟩
    linarith
  have ht : w⁻¹ ∈ (C.coord 0).target := by
    rw [hC, mem_ball_zero_iff, norm_inv, inv_lt_comm₀
        ((inv_nonneg_of_nonneg (by norm_num)).trans_lt hw') (by norm_num)]
    exact hw'
  set p := (C.coord 0).symm w⁻¹
  have hpc : p ∈ (C.coord 0).source := (C.coord 0).map_target ht
  have hps : p ∈ (oldMap C).source := by
    rw [oldMap_source]
    rintro ⟨v, hv, he⟩
    have hvt : v ∈ (C.coord 0).target :=
      hC ▸ closedBall_subset_ball (by norm_num) hv
    rw [mem_closedBall_zero_iff, (C.coord 0).symm.injOn hvt ht he, norm_inv] at hv
    have := (inv_le_comm₀ ((inv_nonneg_of_nonneg (by norm_num)).trans_lt hw') (by norm_num)).1 hv
    norm_num at this
    exact hw4.not_ge this
  have he := oldMap_eq_newMap C hps hpc
  rw [(C.coord 0).right_inv ht, inv_inv, hw, (torusCoordinates.coord 0).left_inv hyc] at he
  exact he ▸ (oldMap C).map_source hps

/-- The circles of a handle lie in the torus piece. -/
theorem IsHandleSetting.newMap_source_subset (h : IsHandleSetting C z a b c δ) (j : Fin 3) :
    range (δ j) ⊆ (newMap C).source := by
  rintro _ ⟨t, rfl⟩
  rw [newMap_source C h.target]
  exact notMem_small_disc torusCoordinates (h.handle.notMem j t)

/-- The old circles lie in the old piece, outside the coordinate. -/
theorem IsHandleSetting.circleSet_subset (h : IsHandleSetting C z a b c δ) :
    circleSet a ∪ circleSet b ∪ circleSet c ⊆ (oldPiece C).source \ (C.coord 0).source := by
  rintro p ((hp | hp) | hp) <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
  exacts [⟨mem_oldPiece_source C h.target (h.notMem_source i t).1, (h.notMem_source i t).1⟩,
    ⟨mem_oldPiece_source C h.target (h.notMem_source i t).2.1, (h.notMem_source i t).2.1⟩,
    ⟨mem_oldPiece_source C h.target (h.notMem_source i t).2.2, (h.notMem_source i t).2.2⟩]

/-- A point of the old piece off the old circles is off the circles of the sums. -/
theorem IsHandleSetting.oldMap_mem_offTriple (h : IsHandleSetting C z a b c δ) {p : D.Surface}
    (hp : p ∈ (oldMap C).source) (hoff : p ∈ offTriple a b c) :
    oldMap C p ∈ offTriple (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) := by
  have hsub := h.circleSet_subset.trans (sdiff_subset.trans (oldPiece_source_subset C))
  have hnew : ∀ j, oldMap C p ∉ newMap C '' range (δ j) := fun j =>
    oldMap_notMem_newMap_image C hp
      (disjoint_right.2 (forall_mem_range.2 (h.handle.notMem j))) h.target
  simp only [offTriple, circleSet_modelCircles, mem_compl_iff, mem_union, not_or] at hoff ⊢
  exact ⟨⟨⟨fun h' => hoff.1.1 (mem_of_oldMap_mem_image hp
      (fun q hq => hsub (Or.inl (Or.inl hq))) h'), hnew 0⟩,
    fun h' => hoff.1.2 (mem_of_oldMap_mem_image hp (fun q hq => hsub (Or.inl (Or.inr hq))) h'),
      hnew 1⟩,
    fun h' => hoff.2 (mem_of_oldMap_mem_image hp (fun q hq => hsub (Or.inr hq)) h'), hnew 2⟩

/-- A point of the torus piece off the coordinate circles of the handle is off the circles of the
sums. -/
theorem IsHandleSetting.newMap_mem_offTriple (h : IsHandleSetting C z a b c δ) {y : AngleTorus}
    (hy : y ∈ (newMap C).source) (hoff : ∀ j, y ∉ range (δ j)) :
    newMap C y ∈ offTriple (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) := by
  have hold : newMap C y ∉ oldMap C '' (circleSet a ∪ circleSet b ∪ circleSet c) := by
    rintro ⟨p, hp, he⟩
    exact (h.circleSet_subset hp).2 (coord_of_oldMap_eq_newMap C
      (oldPiece_source_subset C (h.circleSet_subset hp).1) hy he).1
  simp only [image_union, mem_union, not_or] at hold
  have hnew : ∀ j, newMap C y ∉ newMap C '' range (δ j) := fun j h' =>
    hoff j (mem_of_newMap_mem_image hy (h.newMap_source_subset j) h')
  simp only [offTriple, circleSet_modelCircles, mem_compl_iff, mem_union, not_or]
  exact ⟨⟨⟨hold.1.1, hnew 0⟩, hold.1.2, hnew 1⟩, hold.2, hnew 2⟩

/-- A free point of an old circle is one of it in the sum. -/
theorem IsHandleSetting.notMem_otherCircles_old (h : IsHandleSetting C z a b c δ)
    {g g₁ g₂ : Fin D.d → Circle → D.Surface} {j j₁ j₂ : Fin 3} {p : D.Surface}
    (hg : circleSet g ∪ circleSet g₁ ∪ circleSet g₂ ⊆ (oldPiece C).source)
    (hp : p ∈ (oldPiece C).source) {i : Fin D.d}
    (hoff : p ∉ otherCircles g (circleSet g₁ ∪ circleSet g₂) i) :
    oldMap C p ∉ otherCircles (modelCircles D C g (δ j))
      (circleSet (modelCircles D C g₁ (δ j₁)) ∪ circleSet (modelCircles D C g₂ (δ j₂)))
      i.castSucc := by
  have hps := oldPiece_source_subset C hp
  have hsub := hg.trans (oldPiece_source_subset C)
  have hnew : ∀ k, oldMap C p ∉ newMap C '' range (δ k) := fun k =>
    oldMap_notMem_newMap_image C hps
      (disjoint_right.2 (forall_mem_range.2 (h.handle.notMem k))) h.target
  rintro ((h' | h') | h')
  · rw [circleSet_modelCircles] at h'
    rcases h' with h' | h'
    exacts [hoff (Or.inl (Or.inl (mem_of_oldMap_mem_image hps
      (fun q hq => hsub (Or.inl (Or.inr hq))) h'))), hnew j₁ h']
  · rw [circleSet_modelCircles] at h'
    rcases h' with h' | h'
    exacts [hoff (Or.inl (Or.inr (mem_of_oldMap_mem_image hps
      (fun q hq => hsub (Or.inr hq)) h'))), hnew j₂ h']
  · obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 h'
    induction k using Fin.lastCases with
    | last =>
      rw [modelCircles, Fin.snoc_last, range_comp] at hm
      exact hnew j hm
    | cast k =>
      rw [modelCircles, Fin.snoc_castSucc, range_comp] at hm
      refine hoff (Or.inr (mem_iUnion₂.2 ⟨k, fun e => hk (congrArg Fin.castSucc e),
        mem_of_oldMap_mem_image hps (fun q hq => hsub (Or.inl (Or.inl ?_))) hm⟩))
      exact mem_iUnion.2 ⟨k, hq⟩

/-- A free point of a circle of the handle is one of it in the sum. -/
theorem IsHandleSetting.notMem_otherCircles_new (h : IsHandleSetting C z a b c δ)
    {g g₁ g₂ : Fin D.d → Circle → D.Surface} {j j₁ j₂ : Fin 3} {y : AngleTorus}
    (hg : circleSet g ∪ circleSet g₁ ∪ circleSet g₂ ⊆ (oldPiece C).source \ (C.coord 0).source)
    (hy : y ∈ (newMap C).source) (h₁ : y ∉ range (δ j₁)) (h₂ : y ∉ range (δ j₂)) :
    newMap C y ∉ otherCircles (modelCircles D C g (δ j))
      (circleSet (modelCircles D C g₁ (δ j₁)) ∪ circleSet (modelCircles D C g₂ (δ j₂)))
      (Fin.last D.d) := by
  have hold : newMap C y ∉ oldMap C '' (circleSet g ∪ circleSet g₁ ∪ circleSet g₂) := by
    rintro ⟨p, hp, he⟩
    exact (hg hp).2 (coord_of_oldMap_eq_newMap C (oldPiece_source_subset C (hg hp).1) hy he).1
  rintro ((h' | h') | h')
  · rw [circleSet_modelCircles] at h'
    rcases h' with h' | h'
    exacts [hold (image_mono (fun q hq => Or.inl (Or.inr hq)) h'),
      h₁ (mem_of_newMap_mem_image hy (h.newMap_source_subset j₁) h')]
  · rw [circleSet_modelCircles] at h'
    rcases h' with h' | h'
    exacts [hold (image_mono (fun q hq => Or.inr hq) h'),
      h₂ (mem_of_newMap_mem_image hy (h.newMap_source_subset j₂) h')]
  · obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 h'
    induction k using Fin.lastCases with
    | last => exact hk rfl
    | cast k =>
      rw [modelCircles, Fin.snoc_castSucc, range_comp] at hm
      exact hold (image_mono (fun q hq => Or.inl (Or.inl (mem_iUnion.2 ⟨k, hq⟩))) hm)

/-- **The restrictions of a periodic domain of the sums.** -/
theorem IsHandleSetting.exists_split (h : IsHandleSetting C z a b c δ)
    {P' : ModelSurface C → ℤ} {ja jb jc : Fin (D.d + 1) → ℤ}
    (hP : HasPeriodicBoundary (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) P' ja jb jc) :
    ∃ (P : D.Surface → ℤ) (R : AngleTorus → ℤ),
      HasPeriodicBoundary a b c z P (fun i => ja i.castSucc) (fun i => jb i.castSucc)
        (fun i => jc i.castSucc) ∧
      HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R
        (fun _ => ja (Fin.last D.d)) (fun _ => jb (Fin.last D.d))
        (fun _ => jc (Fin.last D.d)) ∧
      EqOn P' (handleDomain C P R) (offTriple (modelCircles D C a (δ 0))
        (modelCircles D C b (δ 1)) (modelCircles D C c (δ 2))) := by
  classical
  set a' := modelCircles D C a (δ 0)
  set b' := modelCircles D C b (δ 1)
  set c' := modelCircles D C c (δ 2)
  have hcompact : CompactSpace D.Surface := h.triple.1.compactSpace
  have hloc : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨-, ha, hb, hc, -, -, -, -⟩ := id h.triple
  have hclosed : IsClosed (circleSet a' ∪ circleSet b' ∪ circleSet c') := by
    simp only [a', b', c', circleSet_modelCircles]
    have hold : ∀ {g : Fin D.d → Circle → D.Surface}, IsAttachingFamily g z →
        circleSet g ⊆ (oldMap C).source → IsClosed (oldMap C '' circleSet g) := fun hg hs =>
      ((isCompact_iUnion fun i =>
        isCompact_range (hg.1 i).isEmbedding.continuous).image_of_continuousOn
        ((oldMap C).continuousOn.mono hs)).isClosed
    have hnew : ∀ j, IsClosed (newMap C '' range (δ j)) := fun j => by
      refine ((isCompact_range ?_).image_of_continuousOn
        ((newMap C).continuousOn.mono (h.newMap_source_subset j))).isClosed
      have hq : IsOpenQuotientMap Circle.exp :=
        ⟨Circle.exp_surjective, Circle.exp.continuous,
          Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
      exact hq.isQuotientMap.continuous_iff.2 (h.handle.contMDiff j).continuous
    have hs := h.circleSet_subset.trans (sdiff_subset.trans (oldPiece_source_subset C))
    exact (((hold ha fun q hq => hs (Or.inl (Or.inl hq))).union (hnew 0)).union
      ((hold hb fun q hq => hs (Or.inl (Or.inr hq))).union (hnew 1))).union
      ((hold hc fun q hq => hs (Or.inr hq)).union (hnew 2))
  have hev : ∀ {q}, q ∈ offTriple a' b' c' → ∀ᶠ r in 𝓝 q, P' r = P' q := fun hq =>
    HS.eventually_eq_of_components hclosed hP.1 hq
  -- next to the puncture the domain vanishes
  have hzsrc : z ∈ (oldMap C).source := by
    rw [oldMap_source]
    exact notMem_small_disc C h.basepoint_notMem
  have hzoff : z ∈ offTriple a b c := by
    rintro ((hz | hz) | hz)
    exacts [ha.2.2.2 hz, hb.2.2.2 hz, hc.2.2.2 hz]
  have hcollar : ∀ p ∈ (C.coord 0).source, p ∈ (oldMap C).source → P' (oldMap C p) = 0 := by
    intro p hp hps
    have hopen : IsOpen (offTriple a b c) := by
      have hg : ∀ {g : Fin D.d → Circle → D.Surface}, IsAttachingFamily g z →
          IsClosed (circleSet g) := fun hg =>
        (isCompact_iUnion fun i => isCompact_range (hg.1 i).isEmbedding.continuous).isClosed
      exact (((hg ha).union (hg hb)).union (hg hc)).isOpen_compl
    set U := connectedComponentIn (offTriple a b c) z \ (C.coord 0).symm '' closedBall 0 (1 / 4)
    have hU : IsPreconnected U := isPreconnected_sdiff_disc (C.coord 0) h.target (by norm_num)
      (by norm_num) hopen.connectedComponentIn isPreconnected_connectedComponentIn h.subset
    have hUs : U ⊆ (oldMap C).source := fun q hq => by rw [oldMap_source]; exact hq.2
    have hz : z ∈ U :=
      ⟨mem_connectedComponentIn hzoff, notMem_small_disc C h.basepoint_notMem⟩
    have hpU : p ∈ U := ⟨h.subset hp, by rw [oldMap_source] at hps; exact hps⟩
    have hsub : oldMap C '' U ⊆ offTriple a' b' c' := by
      rintro _ ⟨q, hq, rfl⟩
      exact h.oldMap_mem_offTriple (hUs hq) (connectedComponentIn_subset _ _ hq.1)
    refine (hP.1 _ (hsub (mem_image_of_mem _ hz)) _ ?_).trans hP.2.1
    exact (hU.image _ ((oldMap C).continuousOn.mono hUs)).subset_connectedComponentIn
      (mem_image_of_mem _ hz) hsub (mem_image_of_mem _ hpU)
  -- the old side
  set P : D.Surface → ℤ :=
    fun p => if p ∈ (oldPiece C).source then P' (oldMap C p) else 0 with hPdef
  have hP0 : ∀ p ∈ (C.coord 0).source, P p = 0 := fun p hp => by
    simp only [hPdef]
    split_ifs with hps
    exacts [hcollar p hp (oldPiece_source_subset C hps), rfl]
  have hPev : ∀ p ∈ (oldPiece C).source, P =ᶠ[𝓝 p] P' ∘ oldMap C := fun p hp => by
    filter_upwards [(oldPiece C).open_source.mem_nhds hp] with q hq
    simp [hPdef, hq]
  -- the side of the torus
  set R : AngleTorus → ℤ :=
    fun y => if y ∈ (newMap C).source then P' (newMap C y) else 0 with hRdef
  have hR0 : ∀ y ∈ (torusCoordinates.coord 0).source, R y = 0 := fun y hy => by
    simp only [hRdef]
    split_ifs with hys
    · by_cases ht : newMap C y ∈ (oldMap C).target
      · have hx := (oldMap C).map_target ht
        have he := (oldMap C).right_inv ht
        rw [← he]
        exact hcollar _ (coord_of_oldMap_eq_newMap C hx hys he).1 hx
      · exact absurd (newMap_mem_oldMap_target h.target hys hy) ht
    · rfl
  have hRev : ∀ y ∈ (newMap C).source, R =ᶠ[𝓝 y] P' ∘ newMap C := fun y hy => by
    filter_upwards [(newMap C).open_source.mem_nhds hy] with q hq
    simp [hRdef, hq]
  have hsrc : ∀ {g : Fin D.d → Circle → D.Surface},
      circleSet g ⊆ circleSet a ∪ circleSet b ∪ circleSet c →
      ∀ i t, g i t ∈ (oldPiece C).source := fun hg i t =>
    (h.circleSet_subset (hg (mem_iUnion.2 ⟨i, t, rfl⟩))).1
  have hjold : ∀ {g g₁ g₂ : Fin D.d → Circle → D.Surface} {j j₁ j₂ : Fin 3}
      {n : Fin (D.d + 1) → ℤ} (_ : circleSet g ∪ circleSet g₁ ∪ circleSet g₂ ⊆
        circleSet a ∪ circleSet b ∪ circleSet c),
      (∀ k, HasCircleJump P' (otherCircles (modelCircles D C g (δ j))
        (circleSet (modelCircles D C g₁ (δ j₁)) ∪ circleSet (modelCircles D C g₂ (δ j₂))) k)
        (modelCircles D C g (δ j) k) (n k)) →
      ∀ i, HasCircleJump P (otherCircles g (circleSet g₁ ∪ circleSet g₂) i) (g i)
        (n i.castSucc) := by
    intro g g₁ g₂ j j₁ j₂ n hsub hn i
    have hgs := hsrc (g := g) fun q hq => hsub (Or.inl (Or.inl hq))
    have hi := hn i.castSucc
    rw [show modelCircles D C g (δ j) i.castSucc = oldMap C ∘ g i by
      simp [modelCircles]] at hi
    refine hasCircleJump_of_sidePoint
      (sidePoint_oldMap fun t => oldPiece_source_subset C (hgs i t)) (fun s hs => ?_) hi
    exact ⟨h.notMem_otherCircles_old (hsub.trans (h.circleSet_subset.trans sdiff_subset))
      (hgs i s) hs, hPev _ (hgs i s)⟩
  have hjnew : ∀ {g g₁ g₂ : Fin D.d → Circle → D.Surface} {j j₁ j₂ : Fin 3}
      {n : Fin (D.d + 1) → ℤ} (_ : circleSet g ∪ circleSet g₁ ∪ circleSet g₂ ⊆
        circleSet a ∪ circleSet b ∪ circleSet c),
      (∀ k, HasCircleJump P' (otherCircles (modelCircles D C g (δ j))
        (circleSet (modelCircles D C g₁ (δ j₁)) ∪ circleSet (modelCircles D C g₂ (δ j₂))) k)
        (modelCircles D C g (δ j) k) (n k)) →
      ∀ i : Fin 1, HasCircleJump R (otherCircles (fun _ : Fin 1 => δ j)
        (circleSet (fun _ : Fin 1 => δ j₁) ∪ circleSet fun _ : Fin 1 => δ j₂) i) (δ j)
        (n (Fin.last D.d)) := by
    intro g g₁ g₂ j j₁ j₂ n hsub hn i
    have hi := hn (Fin.last D.d)
    rw [show modelCircles D C g (δ j) (Fin.last D.d) = newMap C ∘ δ j by
      simp [modelCircles]] at hi
    refine hasCircleJump_of_sidePoint (sidePoint_newMap h.target (h.handle.notMem j))
      (fun s hs => ?_) hi
    have hys := h.newMap_source_subset j (mem_range_self s)
    exact ⟨h.notMem_otherCircles_new (hsub.trans h.circleSet_subset) hys
      (fun hm => hs (Or.inl (Or.inl (mem_iUnion.2 ⟨0, hm⟩))))
      (fun hm => hs (Or.inl (Or.inr (mem_iUnion.2 ⟨0, hm⟩)))), hRev _ hys⟩
  refine ⟨P, R, ⟨?_, ?_, hjold (Subset.refl _) hP.2.2.1, hjold ?_ hP.2.2.2.1,
    hjold ?_ hP.2.2.2.2⟩, ⟨?_, ?_, hjnew (Subset.refl _) hP.2.2.1, hjnew ?_ hP.2.2.2.1,
    hjnew ?_ hP.2.2.2.2⟩, ?_⟩
  · -- constant on the regions
    refine fun x _ w hw => eq_of_forall_eventually_eq (fun r hr => ?_) hw
    by_cases hrc : r ∈ (C.coord 0).source
    · filter_upwards [(C.coord 0).open_source.mem_nhds hrc] with q hq
      rw [hP0 q hq, hP0 r hrc]
    · have hrs := mem_oldPiece_source C h.target hrc
      filter_upwards [hPev r hrs, ((oldPiece C).continuousAt hrs).eventually
        (hev (h.oldMap_mem_offTriple (oldPiece_source_subset C hrs) hr))] with q hq hq'
      rw [hq, (hPev r hrs).self_of_nhds]
      exact hq'
  · simp only [hPdef, if_pos (mem_oldPiece_source C h.target h.basepoint_notMem)]
    exact hP.2.1
  · rintro q ((hq | hq) | hq)
    exacts [Or.inl (Or.inr hq), Or.inl (Or.inl hq), Or.inr hq]
  · rintro q ((hq | hq) | hq)
    exacts [Or.inr hq, Or.inl (Or.inl hq), Or.inl (Or.inr hq)]
  · refine fun x _ w hw => eq_of_forall_eventually_eq (fun r hr => ?_) hw
    by_cases hrc : r ∈ (torusCoordinates.coord 0).source
    · filter_upwards [(torusCoordinates.coord 0).open_source.mem_nhds hrc] with q hq
      rw [hR0 q hq, hR0 r hrc]
    · have hrs : r ∈ (newMap C).source := by
        rw [newMap_source C h.target]
        exact notMem_small_disc torusCoordinates hrc
      have hoff : ∀ j, r ∉ range (δ j) := by
        simp only [offTriple, circleSet, iUnion_const, mem_compl_iff, mem_union, not_or] at hr
        intro j
        match j with
        | 0 => exact hr.1.1
        | 1 => exact hr.1.2
        | 2 => exact hr.2
      filter_upwards [hRev r hrs, ((newMap C).continuousAt hrs).eventually
        (hev (h.newMap_mem_offTriple hrs hoff))] with q hq hq'
      rw [hq, (hRev r hrs).self_of_nhds]
      exact hq'
  · exact hR0 _ (torusCoordinates.point_mem 0)
  · rintro q ((hq | hq) | hq)
    exacts [Or.inl (Or.inr hq), Or.inl (Or.inl hq), Or.inr hq]
  · rintro q ((hq | hq) | hq)
    exacts [Or.inr hq, Or.inl (Or.inl hq), Or.inl (Or.inr hq)]
  · intro q _
    simp only [handleDomain]
    split_ifs with hq
    · have hps := (oldPiece C).map_target hq
      simp only [hPdef, if_pos hps]
      exact congrArg P' ((oldPiece C).right_inv hq).symm
    · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (newMap C).source, newMap C y = q := by
        by_cases hb' : q ∈ torusBand C
        · obtain ⟨y, hy, rfl⟩ := hb'
          exact ⟨y, hy.1, rfl⟩
        · obtain ⟨y, hy, -, e⟩ := exists_newMap_eq C h.target (fun hm => hm.elim hq hb')
          exact ⟨y, hy, e⟩
      rw [hP0 _ (C.point_mem 0), zero_add, (newMap C).left_inv hy]
      simp [hRdef, hy]

end FloerTheory.AbsoluteGrading

end
