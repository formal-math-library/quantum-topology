/-
The stabilised diagram of a bend, with its field.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BendStabilisation
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.BentField

/-!
# The stabilisation of a bend with its field

`Sutured.Moves.IsBendReady.exists_isStabilisation` gives the stabilised diagram without its field.
Built on the field that is the model in the middle of the room, it has besides the trajectory
along the axis through the crossing of the two new circles, and the field of the first diagram
outside a ball.  This is what the class of the generators with the new crossing needs.

## Main results

* `FarFloer.Sutured.exists_bentStabilisation`: the diagram.
-/

open Set Metric Filter Function Real Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves Sutured.EndFlow

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞} {a : ℝ}

/-- **The stabilisation of a bend with its field.**  The field is that of the diagram outside the
ball of radius `50`; through the centre, on a new lower and a new upper circle and off the old
ones, runs a trajectory that stays in the ball of radius one. -/
theorem exists_bentStabilisation (h : IsBendReady D Φ a) :
    ∃ D₂ : BalancedDiagram γ, D.IsStabilisation D₂ ∧
      (∀ z ∈ bendRoom, D₂.height (Φ.symm z) = a * height 1 (-1) 0 z) ∧
      (∀ q ∉ Φ.symm '' closedBall 0 46, D₂.height q = D.height q) ∧
      (∀ q ∉ Φ.symm '' closedBall 0 50, D₂.field q = D.field q) ∧
      (∃ u : ℝ → M, IsMIntegralCurve u D₂.field ∧ u 0 = Φ.symm 0 ∧
        closure (range u) ⊆ Φ.symm '' closedBall 0 1) ∧
      Φ.symm 0 ∈ D₂.inclusion '' (Manifold3.circleSet D₂.lower ∩ Manifold3.circleSet D₂.upper) ∧
      ∀ i, Φ.symm 0 ∉ range (D.lowerInM i) ∧ Φ.symm 0 ∉ range (D.upperInM i) := by
  classical
  obtain ⟨w, f, hgl, hfroom, hfout, hwout, hread, htA, htB, htp, htm⟩ :=
    exists_bentField_reading h
  obtain ⟨ha, -, hroom, heq, hld, hud⟩ := h
  have hzero := hgl.2.2.2.1
  have hmem3 : ∀ {z : Space}, ‖z‖ ≤ 3 → z ∈ bendRoom := fun {z} hz =>
    interior_subset (mem_interior_bendRoom (hz.trans (by norm_num)))
  -- the level and the circles
  have hpos : ∀ q ∈ (𝓡∂ 3).interior M, f q = 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := fun q _ hq =>
    hgl.mfderiv_pos (fun h0 => by
      rcases (hzero q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact (hgl.2.2.2.2.1 i).2.ne hq
      · exact (hgl.2.2.2.2.2.1 j).2.ne' hq) (by rw [hq]; norm_num)
  obtain ⟨cs, hR, hι, hdι, hfr, hπ⟩ := exists_levelSurface (o := o) hgl.2.1 hgl.1 (c := 0) hpos
  let ι : {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} → M := Subtype.val
  have hιe : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have hιr : range ι = {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} := Subtype.range_coe
  have hold : ∀ {L : Circle → D.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ L →
      D.inclusion '' range L ⊆ {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} →
      ∃ c : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
        ι ∘ c = D.inclusion ∘ L := fun {L} hL hsub => by
    have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
    refine exists_circle_of_immersion hιe hι hπ (D.contMDiff.comp hL.contMDiff)
      (D.isEmbedding.injective.comp hL.isEmbedding.injective) (fun z => ?_)
      (by rw [range_comp, hιr]; exact hsub)
    rw [mfderiv_comp z ((D.contMDiff _).mdifferentiableAt (by simp))
      ((hL.contMDiff z).mdifferentiableAt (by simp))]
    exact (D.injective_mfderiv _).comp (hL.isImmersion.injective_mfderiv (by simp) z)
  obtain ⟨L₀, hL₀, hL₀i, hL₀d, hL₀r⟩ := exists_oval_parametrisation
  have hnew : ∀ {L : Circle → Space}, ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ L → Injective L →
      (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, Space) L z)) → (∀ z, ‖L z‖ ≤ 3) →
      Φ.symm '' range L ⊆ {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} →
      ∃ c : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
        range (ι ∘ c) = Φ.symm '' range L := fun {L} hL hLi hLd hL3 hsub => by
    have ht : ∀ z, L z ∈ Φ.target := fun z => hroom (hmem3 (hL3 z))
    obtain ⟨c, hc, hcL⟩ := exists_circle_of_immersion hιe hι hπ (L := Φ.symm ∘ L)
      (fun z => (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (ht z))).comp z (hL z))
      (fun x y hxy => hLi (by
        have h1 := congrArg Φ hxy
        rwa [comp_apply, comp_apply, show Φ (Φ.symm (L x)) = L x from Φ.right_inv' (ht x),
          show Φ (Φ.symm (L y)) = L y from Φ.right_inv' (ht y)] at h1))
      (fun z => by
        rw [mfderiv_comp z (Φ.symm.mdifferentiableAt (by simp) (ht z))
          ((hL z).mdifferentiableAt (by simp))]
        have hi : Injective (mfderiv (𝓡 3) (𝓡∂ 3) Φ.symm (L z)) :=
          LeftInverse.injective (g := mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm (L z)))
            (mfderiv_flat_comp_symm (ht z))
        exact hi.comp (hLd z))
      (by rw [range_comp, hιr]; exact hsub)
    exact ⟨c, hc, by rw [hcL, range_comp]⟩
  choose A₀ hA₀ hA₀e using fun i => hold (D.lower_isSmoothEmbedding i)
    (htA i ▸ fun q hq => ⟨hq.1, hq.2.1⟩)
  choose B₀ hB₀ hB₀e using fun j => hold (D.upper_isSmoothEmbedding j)
    (htB j ▸ fun q hq => ⟨hq.1, neg_eq_zero.1 hq.2.1⟩)
  obtain ⟨An, hAn, hAnr⟩ := hnew hL₀ hL₀i hL₀d
    (fun z => norm_le_of_mem_lowerOval (hL₀r ▸ mem_range_self z))
    (by rw [hL₀r, ← htp]; exact fun q hq => ⟨hq.1, hq.2.1⟩)
  rw [hL₀r] at hAnr
  have hswap : range (birthSwap ∘ L₀) = birthSwap '' lowerOval := by rw [range_comp, hL₀r]
  have hSwap : ContMDiff 𝓘(ℝ, Space) 𝓘(ℝ, Space) ∞ (birthSwap : Space → Space) :=
    birthSwap.toContinuousLinearEquiv.contDiff.contMDiff
  obtain ⟨Bn, hBn, hBnr⟩ := hnew (L := birthSwap ∘ L₀)
    (hSwap.comp hL₀) (birthSwap.injective.comp hL₀i) (fun z => by
      rw [mfderiv_comp (g := birthSwap) z (hSwap.mdifferentiableAt (by simp))
        ((hL₀ z).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      have hi : Injective (fderiv ℝ birthSwap (L₀ z)) := by
        rw [show (birthSwap : Space → Space) = birthSwap.toContinuousLinearEquiv from rfl,
          ContinuousLinearEquiv.fderiv]
        exact birthSwap.injective
      exact hi.comp (hL₀d z))
    (fun z => norm_le_of_mem_swapOval (hswap ▸ mem_range_self z))
    (by rw [hswap, ← htm]; exact fun q hq => ⟨hq.1, neg_eq_zero.1 hq.2.1⟩)
  rw [hswap] at hBnr
  set A : Fin (D.size + 1) → Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} := Fin.snoc A₀ An
  set B : Fin (D.size + 1) → Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} := Fin.snoc B₀ Bn
  have hAr : ∀ i, range (ι ∘ A i) =
      ascendingTrace w f (Fin.snoc (α := fun _ => M) D.lowerZero (Φ.symm (axisPoint 1)) i) := by
    refine Fin.lastCases ?_ fun i => ?_
    · simp only [A, Fin.snoc_last, hAnr, htp]
    · simp only [A, Fin.snoc_castSucc, hA₀e, range_comp, htA]
  have hBr : ∀ j, range (ι ∘ B j) = ascendingTrace (fun q => -w q) (fun q => -f q)
      (Fin.snoc (α := fun _ => M) D.upperZero (Φ.symm (axisPoint (-1))) j) := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [B, Fin.snoc_last, hBnr, htm]
    · simp only [B, Fin.snoc_castSucc, hB₀e, range_comp, htB]
  -- the old circles miss the room
  have hCS : ∀ i, Disjoint (D.inclusion '' range (D.lower i)) (Φ.symm '' bendRoom) := fun i =>
    disjoint_left.2 fun q hq => by
      obtain ⟨hqr, c, hc, rfl, hct⟩ := (D.range_lower i).subset hq
      exact hld i c hc hct (D.range_inclusion.subset hqr).2.le
  have hCS' : ∀ j, Disjoint (D.inclusion '' range (D.upper j)) (Φ.symm '' bendRoom) := fun j =>
    disjoint_left.2 fun q hq => by
      obtain ⟨hqr, c, hc, rfl, hct⟩ := (D.range_upper j).subset hq
      exact hud j c hc hct (D.range_inclusion.subset hqr).2.ge
  have hN : Φ.symm '' lowerOval ⊆ Φ.symm '' {z | ‖z‖ ≤ 3 ∧ (z 1 = 0 ∨ z 2 = 0)} :=
    image_mono fun z hz => ⟨norm_le_of_mem_lowerOval hz, .inr hz.1⟩
  have hN' : Φ.symm '' (birthSwap '' lowerOval) ⊆
      Φ.symm '' {z | ‖z‖ ≤ 3 ∧ (z 1 = 0 ∨ z 2 = 0)} :=
    image_mono fun z hz => ⟨norm_le_of_mem_swapOval hz, .inl (apply_one_eq_zero_of_mem_swapOval hz)⟩
  have hreach : ∀ (C₁ : Fin D.size → Circle → D.Surface)
      (C₂ : Fin (D.size + 1) → Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})
      (N : Set M), (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C₂ i)) →
      (∀ i, range (ι ∘ C₂ i.castSucc) = D.inclusion '' range (C₁ i)) →
      range (ι ∘ C₂ (Fin.last _)) = N →
      (∀ i, Disjoint (D.inclusion '' range (C₁ i)) (Φ.symm '' bendRoom)) →
      N ⊆ Φ.symm '' {z | ‖z‖ ≤ 3 ∧ (z 1 = 0 ∨ z 2 = 0)} →
      (∀ p ∉ Manifold3.circleSet C₁, (closure (D.inclusion ''
        connectedComponentIn (Manifold3.circleSet C₁)ᶜ p) ∩ (𝓡∂ 3).boundary M).Nonempty) →
      ∀ p ∉ Manifold3.circleSet C₂, (closure (ι ''
        connectedComponentIn (Manifold3.circleSet C₂)ᶜ p) ∩ (𝓡∂ 3).boundary M).Nonempty := by
    intro C₁ C₂ N hC₂ hcs hlast hdis hN hr p hp
    set S := ⋃ i, D.inclusion '' range (C₁ i)
    have e₁ : D.inclusion '' (Manifold3.circleSet C₁)ᶜ =
        {q | q ∈ (𝓡∂ 3).interior M ∧ D.height q = 0} \ S := by
      rw [image_compl_eq_range_sdiff_image D.isEmbedding.injective, D.range_inclusion]
      simp only [Manifold3.circleSet, image_iUnion, S]
    have e₂ : ι '' (Manifold3.circleSet C₂)ᶜ =
        {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} \ (S ∪ N) := by
      rw [image_compl_eq_range_sdiff_image hιe.injective, hιr]
      congr 1
      ext q
      simp only [Manifold3.circleSet, image_iUnion, mem_iUnion, Fin.exists_fin_succ', mem_union, S]
      simp only [← range_comp, hcs, hlast]
    have hcl : IsOpen (Manifold3.circleSet C₂)ᶜ := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hC₂ i).contMDiff.continuous).isClosed).isOpen_compl
    have : LocallyConnectedSpace {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} :=
      ChartedSpace.locallyConnectedSpace ℂ _
    rw [hιe.image_connectedComponentIn_eq, e₂]
    refine room_reaches Φ hroom ha heq hfroom hfout (disjoint_iUnion_left.2 hdis) hN
      (fun x hx => ?_) (fun x hx => ?_) (e₂ ▸ mem_image_of_mem ι hp)
    · obtain hx' : x ∈ ι '' (Manifold3.circleSet C₂)ᶜ := e₂.symm ▸ hx
      have h1 := exists_open_components hιe hcl hx'
      rwa [e₂] at h1
    · obtain ⟨x', hx', rfl⟩ := e₁.symm ▸ hx
      have h1 := hr x' hx'
      rwa [D.isEmbedding.image_connectedComponentIn_eq, e₁] at h1
  have hAe : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i) :=
    Fin.lastCases (by simpa [A] using hAn) fun i => by simpa [A] using hA₀ i
  have hBe : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j) :=
    Fin.lastCases (by simpa [B] using hBn) fun j => by simpa [B] using hB₀ j
  -- no old circle meets a new one
  have hmixed : ∀ {C : Circle → D.Surface}
      {E E' : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0}}
      {T : Set Space} {s t : Circle},
      Disjoint (D.inclusion '' range C) (Φ.symm '' bendRoom) → ι ∘ E = D.inclusion ∘ C →
      range (ι ∘ E') = Φ.symm '' T → (∀ z ∈ T, ‖z‖ ≤ 3) → E s ≠ E' t :=
    fun {C E E' T s t} hdis hE hE' hT hst => by
      obtain ⟨z, hz, hzq⟩ := hE'.subset (mem_range_self t)
      refine disjoint_left.1 hdis ⟨C s, mem_range_self s, ?_⟩
        (mem_image_of_mem Φ.symm (hmem3 (hT z hz)))
      exact ((congrFun hE s).symm.trans (congrArg ι hst)).trans hzq.symm
  let D₂ : BalancedDiagram γ :=
    { size := D.size + 1
      Surface := {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0}
      inclusion := ι
      lower := A
      upper := B
      field := w
      height := f
      lowerZero := Fin.snoc D.lowerZero (Φ.symm (axisPoint 1))
      upperZero := Fin.snoc D.upperZero (Φ.symm (axisPoint (-1)))
      tori_eq_empty := D.tori_eq_empty
      isGradientLike := hgl
      isEmbedding := hιe
      contMDiff := hι
      injective_mfderiv := hdι
      range_inclusion := hιr
      positive := hfr
      lower_isSmoothEmbedding := hAe
      upper_isSmoothEmbedding := hBe
      range_lower := fun i => by
        rw [← range_comp, hAr i, hιr]
        exact Set.ext fun q =>
          ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
      range_upper := fun j => by
        rw [← range_comp, hBr j, hιr]
        exact Set.ext fun q => mem_ascendingTrace_neg.trans
          ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
      transverse := by
        refine Fin.lastCases ?_ fun i => ?_
        · refine Fin.lastCases (fun s t hst => ?_) fun j s t hst => ?_
          · simp only [A, B, Fin.snoc_last] at hst ⊢
            refine im_conj_velocity_mul_ne_zero hι hdι hAn hBn (fun c c' hc hc' =>
              velocity_eq_zero_of_ovals Φ
                (fun z hz => hroom (hmem3 (mem_closedBall_zero_iff.1 hz)))
                (hAnr ▸ hc) (hBnr ▸ hc')) hst
          · simp only [A, B, Fin.snoc_last, Fin.snoc_castSucc] at hst ⊢
            exact absurd hst.symm (hmixed (hCS' j) (hB₀e j) hAnr
              fun z hz => norm_le_of_mem_lowerOval hz)
        · refine Fin.lastCases (fun s t hst => ?_) fun j s t hst => ?_
          · simp only [A, B, Fin.snoc_last, Fin.snoc_castSucc] at hst ⊢
            exact absurd hst (hmixed (hCS i) (hA₀e i) hBnr fun z hz => norm_le_of_mem_swapOval hz)
          · simp only [A, B, Fin.snoc_castSucc] at hst ⊢
            exact im_conj_velocity_mul_ne_zero_of_comp_eq D.contMDiff hι D.isEmbedding.injective
              D.injective_mfderiv (D.lower_isSmoothEmbedding i).contMDiff
              (D.upper_isSmoothEmbedding j).contMDiff (hA₀ i).contMDiff (hB₀ j).contMDiff
              (hA₀e i) (hB₀e j) hst (D.transverse i j s t)
      lower_reaches := hreach D.lower A _ hAe
        (fun i => by simp only [A, Fin.snoc_castSucc, hA₀e, range_comp])
        (by simp only [A, Fin.snoc_last, hAnr]) hCS hN D.lower_reaches
      upper_reaches := hreach D.upper B _ hBe
        (fun j => by simp only [B, Fin.snoc_castSucc, hB₀e, range_comp])
        (by simp only [B, Fin.snoc_last, hBnr]) hCS' hN' D.upper_reaches }
  -- the ball
  have hballR : ∀ x ∈ closedBall (0 : Space) 69, (flatCoord 1 (-1)).symm x ∈ bendRoom := by
    intro x hx
    have h1 := norm_sq_eq_sum x
    have h2 : ‖x‖ ^ 2 ≤ 69 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx) 2
    refine ⟨?_, ?_⟩
    · rw [← flatCoord_apply_zero, Homeomorph.apply_symm_apply]
      obtain ⟨hl, hu⟩ := abs_le.1 (abs_le_of_sq_le_sq
        (show x 0 ^ 2 ≤ (69 : ℝ) ^ 2 by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]) (by norm_num))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp only [flatCoord_symm_apply_one, flatCoord_symm_apply_two]
      nlinarith [sq_nonneg (x 0)]
  set Ψ := Φ.trans flatDiffeo.toPartialDiffeomorph
  have hΨsub : closedBall (0 : Space) 69 ⊆ Ψ.target := fun x hx =>
    ⟨mem_univ _, hroom (hballR x hx)⟩
  have hΨsymm : ∀ x, Ψ.symm x = Φ.symm ((flatCoord 1 (-1)).symm x) := fun x => rfl
  set Bl := Ψ.symm '' closedBall (0 : Space) 69
  have hBlR : Bl ⊆ Φ.symm '' bendRoom := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hballR x hx, (hΨsymm x).symm⟩
  have hinside : ∀ z ∈ bendRoom, ‖flatCoord 1 (-1) z‖ < 69 → Φ.symm z ∈ interior Bl := by
    intro z hz hzn
    refine interior_maximal (s := Bl) (t := Ψ.source ∩ Ψ ⁻¹' ball 0 69)
      (fun x hx => ⟨Ψ x, ball_subset_closedBall hx.2, Ψ.left_inv' hx.1⟩)
      (Ψ.contMDiffOn.continuousOn.isOpen_inter_preimage Ψ.open_source isOpen_ball)
      ⟨⟨Φ.map_target' (hroom hz), mem_univ _⟩, ?_⟩
    show flatCoord 1 (-1) (Φ (Φ.symm z)) ∈ ball 0 69
    rw [show Φ (Φ.symm z) = z from Φ.right_inv' (hroom hz)]
    exact mem_ball_zero_iff.2 hzn
  have hsmallB : ∀ z : Space, |flat 1 (-1) z| ≤ 50 → z 1 ^ 2 + z 2 ^ 2 ≤ 2116 →
      ‖flatCoord 1 (-1) z‖ < 69 := fun z hf hρ => by
    have h1 := norm_sq_eq_sum (flatCoord 1 (-1) z)
    simp only [flatCoord_apply_zero, flatCoord_apply_one, flatCoord_apply_two] at h1
    nlinarith [norm_nonneg (flatCoord 1 (-1) z), sq_abs (flat 1 (-1) z),
      abs_nonneg (flat 1 (-1) z)]
  have hovalB : ∀ z : Space, ‖z‖ ≤ 3 → height 1 (-1) 0 z = 0 → Φ.symm z ∈ interior Bl :=
    fun z hz h0 => by
      have hρ : z 1 ^ 2 + z 2 ^ 2 ≤ 9 := by
        nlinarith [norm_sq_eq_sum z, norm_nonneg z, sq_nonneg (z 0)]
      exact hinside z (hmem3 hz) (hsmallB z
        (abs_flat_le_of_height_eq_zero h0 (hρ.trans (by norm_num))).2 (hρ.trans (by norm_num)))
  have hz3 : ‖(0 : Space)‖ ≤ 3 := by simp
  refine ⟨D₂, ⟨rfl, Bl, BalancedDiagram.isInteriorBall_of_flat Ψ (by norm_num) hΨsub, ⟨?_, ?_⟩,
    Equiv.refl _, Equiv.refl _, fun i => ?_, ?_, ?_, Φ.symm 0, ?_⟩, hfroom, hfout, hwout,
    exists_axisTrajectory ((closedBall_subset_closedBall (show (32 : ℝ) ≤ 50 by norm_num)).trans
      (fun z hz => hroom (interior_subset (mem_interior_bendRoom
        (mem_closedBall_zero_iff.1 hz))))) hread, ?_, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have hdisc : range D.inclusion ∩ Bl = (fun x => Φ.symm ((flatCoord 1 (-1)).symm x)) ''
        {x : Space | ‖x‖ ≤ 69 ∧ x 0 = 0} := by
      rw [D.range_inclusion]
      have hval : ∀ x ∈ closedBall (0 : Space) 69,
          D.height (Φ.symm ((flatCoord 1 (-1)).symm x)) = a * x 0 := fun x hx => by
        rw [heq _ (hballR x hx), ← flatCoord_apply_zero, Homeomorph.apply_symm_apply]
      ext q
      constructor
      · rintro ⟨⟨-, hq0⟩, x, hx, rfl⟩
        rw [hΨsymm, hval x hx, mul_eq_zero, or_iff_right ha.ne'] at hq0
        exact ⟨x, ⟨mem_closedBall_zero_iff.1 hx, hq0⟩, (hΨsymm x).symm⟩
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        have hx' : x ∈ closedBall (0 : Space) 69 := mem_closedBall_zero_iff.2 hx
        exact ⟨⟨isInteriorPoint_of_mem_flat_source (Φ.map_target' (hroom (hballR x hx'))),
          by rw [hval x hx', hx0, mul_zero]⟩, x, hx', hΨsymm x⟩
    rw [hdisc]
    exact nonempty_disc_homeomorph Φ fun x hx => hroom (hballR x hx)
  · rw [D₂.range_inclusion, D.range_inclusion]
    ext q
    refine and_congr_left fun hq => and_congr_right fun _ => ?_
    show f q = 0 ↔ D.height q = 0
    by_cases h46 : q ∈ Φ.symm '' closedBall (0 : Space) 46
    · obtain ⟨z, hz, rfl⟩ := h46
      have hzn := mem_closedBall_zero_iff.1 hz
      have hzR : z ∈ bendRoom := interior_subset (mem_interior_bendRoom (by linarith))
      have hρ : z 1 ^ 2 + z 2 ^ 2 ≤ 2116 := by
        nlinarith [norm_sq_eq_sum z, norm_nonneg z, sq_nonneg (z 0)]
      rw [hfroom z hzR, heq z hzR, mul_eq_zero, mul_eq_zero, or_iff_right ha.ne',
        or_iff_right ha.ne']
      exact ⟨fun h0 => absurd (hinside z hzR (hsmallB z (abs_flat_le_of_height_eq_zero h0
          (hρ.trans (by norm_num))).2 hρ)) hq,
        fun h0 => absurd (hinside z hzR (hsmallB z (by simp [h0]) hρ)) hq⟩
    · rw [hfout q h46]
  · simp only [Equiv.refl_apply, BalancedDiagram.lowerInM, BalancedDiagram.upperInM]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [range_comp]; exact (hCS i).mono_right hBlR
    · rw [range_comp]; exact (hCS' i).mono_right hBlR
    · show range (ι ∘ A i.castSucc) = _
      simp only [A, Fin.snoc_castSucc, hA₀e]
    · show range (ι ∘ B i.castSucc) = _
      simp only [B, Fin.snoc_castSucc, hB₀e]
  · show range (ι ∘ A (Fin.last _)) ⊆ interior Bl
    simp only [A, Fin.snoc_last, hAnr]
    rintro _ ⟨z, hz, rfl⟩
    exact hovalB z (norm_le_of_mem_lowerOval hz) (height_of_mem_lowerOval hz)
  · show range (ι ∘ B (Fin.last _)) ⊆ interior Bl
    simp only [B, Fin.snoc_last, hBnr]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, rfl⟩ := id hz
    exact hovalB _ (norm_le_of_mem_swapOval hz)
      (by rw [height_birthSwap, height_of_mem_lowerOval hp, neg_zero])
  · show range (ι ∘ A (Fin.last _)) ∩ range (ι ∘ B (Fin.last _)) = _
    simp only [A, B, Fin.snoc_last, hAnr, hBnr]
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, z', hz', e⟩
      have h1 := congrArg Φ e
      rw [show Φ (Φ.symm z') = z' from Φ.right_inv' (hroom (hmem3 (norm_le_of_mem_swapOval hz'))),
        show Φ (Φ.symm z) = z from Φ.right_inv' (hroom (hmem3 (norm_le_of_mem_lowerOval hz)))] at h1
      rw [eq_zero_of_mem_ovals hz (h1 ▸ hz')]
      exact rfl
    · rintro rfl
      exact ⟨⟨0, zero_mem_ovals.1, rfl⟩, 0, zero_mem_ovals.2, rfl⟩
  · obtain ⟨s, hs⟩ := hAnr.symm.subset (mem_image_of_mem Φ.symm zero_mem_ovals.1)
    obtain ⟨t, ht⟩ := hBnr.symm.subset (mem_image_of_mem Φ.symm zero_mem_ovals.2)
    have hst : An s = Bn t := hιe.injective (hs.trans ht.symm)
    exact ⟨An s, ⟨mem_iUnion.2 ⟨Fin.last _, s, by simp [D₂, A]⟩,
      mem_iUnion.2 ⟨Fin.last _, t, by simp [D₂, B, hst]⟩⟩, hs⟩
  · exact disjoint_left.1 (hCS i) ((range_comp D.inclusion (D.lower i)).subset hi)
      (mem_image_of_mem _ (hmem3 hz3))
  · exact disjoint_left.1 (hCS' i) ((range_comp D.inclusion (D.upper i)).subset hi)
      (mem_image_of_mem _ (hmem3 hz3))

end FarFloer.Sutured

end
