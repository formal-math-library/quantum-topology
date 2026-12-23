/-
Pairs of points pushed off a sheet.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.DiscCharts
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Pushed pairs

A family of unordered pairs lifts, near a point of a part of a sheet, to two continuous pushes of
the sheet off the polyhedron that never agree.  Such germs are glued along closed sets, and patches in which the
polyhedron is a plane turn them into coordinates.

## Main definitions

* `HandleCalculus.LineField.HasPairs`: the lifts at a point.
* `HandleCalculus.LineField.IsPatch`: a chart in which the polyhedron is a plane, with an open
  set well inside its image.

## Main results

* `HandleCalculus.LineField.exists_isPatch`: patches at the disc points.
* `HandleCalculus.LineField.hasPairs_union`: lifts on two closed sets are glued.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex

namespace HandleCalculus.LineField

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
  {W X : Set E} {f : V → E} {K T : Set V} {P P' : V → ℝ → Sym2 E} {y : V}

/-- Near `y`, within `K`, the pairs `P` are the two values of continuous pushes of `f` off `X`,
which differ. -/
def HasPairs (W X : Set E) (f : V → E) (K : Set V) (P : V → ℝ → Sym2 E) (y : V) : Prop :=
  ∃ N ∈ 𝓝[K] y, ∃ ε > (0 : ℝ), ∃ A : V × ℝ → E × E, ContinuousOn A (N ×ˢ Icc 0 ε) ∧
    (∀ z ∈ N, A (z, 0) = (f z, f z)) ∧ ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε,
      (A (z, s)).1 ∈ W \ X ∧ (A (z, s)).2 ∈ W \ X ∧ P z s = s((A (z, s)).1, (A (z, s)).2) ∧
        (A (z, s)).1 ≠ (A (z, s)).2

/-- The pairs matter only near the point. -/
theorem HasPairs.congr (h : HasPairs W X f K P y) (hP : ∀ᶠ z in 𝓝[K] y, P' z = P z) :
    HasPairs W X f K P' y := by
  obtain ⟨N, hN, ε, hε, A, hA, hA0, hAP⟩ := h
  refine ⟨N ∩ {z | P' z = P z}, inter_mem hN hP, ε, hε, A,
    hA.mono (prod_mono inter_subset_left Subset.rfl), fun z hz ↦ hA0 z hz.1, fun z hz s hs ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hAP z hz.1 s hs
  exact ⟨h1, h2, by rw [hz.2, h3], h4⟩

/-- Lifts pass to a set that is a neighbourhood of the point within the larger one. -/
theorem HasPairs.of_mem_nhdsWithin (h : HasPairs W X f K P y) (hK : K ∈ 𝓝[T] y) :
    HasPairs W X f T P y := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, nhdsWithin_le_of_mem hK hN, h⟩

/-- Away from the closed set `T` nothing changes when it is added. -/
theorem HasPairs.union_of_notMem (h : HasPairs W X f K P y) (hT : IsClosed T) (hy : y ∉ T) :
    HasPairs W X f (K ∪ T) P y := by
  refine h.of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Tᶜ, hT.isOpen_compl, hy, ?_⟩)
  rintro z ⟨hz, hzK | hzT⟩
  · exact hzK
  · exact absurd hzT hz

/-- A lift keeps its values in any open set round the point of the sheet, after shrinking. -/
theorem HasPairs.exists_mapsTo (h : HasPairs W X f K P y) (hy : y ∈ K) {O : Set E}
    (hO : IsOpen O) (hfy : f y ∈ O) :
    ∃ N ∈ 𝓝[K] y, ∃ ε > (0 : ℝ), ∃ A : V × ℝ → E × E, ContinuousOn A (N ×ˢ Icc 0 ε) ∧
      (∀ z ∈ N, A (z, 0) = (f z, f z)) ∧ MapsTo A (N ×ˢ Icc 0 ε) (O ×ˢ O) ∧
        ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε,
          (A (z, s)).1 ∈ W \ X ∧ (A (z, s)).2 ∈ W \ X ∧ P z s = s((A (z, s)).1, (A (z, s)).2) ∧
            (A (z, s)).1 ≠ (A (z, s)).2 := by
  obtain ⟨N, hN, ε, hε, A, hA, hA0, hAP⟩ := h
  have hyN : y ∈ N := mem_of_mem_nhdsWithin hy hN
  have hmem : (y, (0 : ℝ)) ∈ N ×ˢ Icc 0 ε := ⟨hyN, le_rfl, hε.le⟩
  have hpre : A ⁻¹' (O ×ˢ O) ∈ 𝓝[N ×ˢ Icc 0 ε] (y, (0 : ℝ)) :=
    hA _ hmem ((hO.prod hO).mem_nhds (by rw [hA0 y hyN]; exact ⟨hfy, hfy⟩))
  rw [nhdsWithin_prod_eq, mem_prod_iff] at hpre
  obtain ⟨N₁, hN₁, J, hJ, hsub⟩ := hpre
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhdsWithin_iff.1 hJ
  have hle : min ε (δ / 2) ≤ ε := min_le_left _ _
  have hN' : N ∩ N₁ ∈ 𝓝[K] y := inter_mem hN (nhdsWithin_le_of_mem hN hN₁)
  refine ⟨N ∩ N₁, hN', min ε (δ / 2), lt_min hε (by linarith), A,
    hA.mono (prod_mono inter_subset_left (Icc_subset_Icc le_rfl hle)), fun z hz ↦ hA0 z hz.1,
    fun p hp ↦ hsub (mk_mem_prod hp.1.2 (hδJ ⟨?_, hp.2.1, hp.2.2.trans hle⟩)),
    fun z hz s hs ↦ hAP z hz.1 s ⟨hs.1, hs.2.trans hle⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp.2.1]
  linarith [hp.2.2.trans (min_le_right ε (δ / 2))]

/-- Lifts on two closed sets that agree on the common part are glued. -/
theorem hasPairs_union (hK : IsClosed K) (hT : IsClosed T) {M N : Set V} (hM : M ∈ 𝓝[K] y)
    (hN : N ∈ 𝓝[T] y) {ε : ℝ} (hε : 0 < ε) {A B : V × ℝ → E × E}
    (hA : ContinuousOn A (M ×ˢ Icc 0 ε)) (hA0 : ∀ z ∈ M, A (z, 0) = (f z, f z))
    (hAP : ∀ z ∈ M, ∀ s ∈ Ioc (0 : ℝ) ε,
      (A (z, s)).1 ∈ W \ X ∧ (A (z, s)).2 ∈ W \ X ∧ P z s = s((A (z, s)).1, (A (z, s)).2) ∧
        (A (z, s)).1 ≠ (A (z, s)).2)
    (hB : ContinuousOn B (N ×ˢ Icc 0 ε)) (hB0 : ∀ z ∈ N, B (z, 0) = (f z, f z))
    (hBP : ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε,
      (B (z, s)).1 ∈ W \ X ∧ (B (z, s)).2 ∈ W \ X ∧ P z s = s((B (z, s)).1, (B (z, s)).2) ∧
        (B (z, s)).1 ≠ (B (z, s)).2)
    (hAB : ∀ z ∈ M ∩ N, z ∈ K ∩ T → ∀ s ∈ Icc (0 : ℝ) ε, A (z, s) = B (z, s)) :
    HasPairs W X f (K ∪ T) P y := by
  classical
  obtain ⟨r₁, hr₁, hM'⟩ := Metric.mem_nhdsWithin_iff.1 hM
  obtain ⟨r₂, hr₂, hN'⟩ := Metric.mem_nhdsWithin_iff.1 hN
  obtain ⟨r, hr, hrlt⟩ := exists_between (lt_min hr₁ hr₂)
  have hb₁ : Metric.closedBall y r ∩ K ⊆ M := fun z hz ↦
    hM' ⟨Metric.closedBall_subset_ball (hrlt.trans_le (min_le_left _ _)) hz.1, hz.2⟩
  have hb₂ : Metric.closedBall y r ∩ T ⊆ N := fun z hz ↦
    hN' ⟨Metric.closedBall_subset_ball (hrlt.trans_le (min_le_right _ _)) hz.1, hz.2⟩
  let C : V × ℝ → E × E := fun p ↦ if p.1 ∈ K then A p else B p
  have hCA : ∀ p : V × ℝ, p.1 ∈ K → C p = A p := fun p hp ↦ if_pos hp
  have hCB : ∀ z ∈ Metric.closedBall y r ∩ T, ∀ s ∈ Icc (0 : ℝ) ε, C (z, s) = B (z, s) := by
    intro z hz s hs
    by_cases hzK : z ∈ K
    · rw [hCA _ hzK, hAB z ⟨hb₁ ⟨hz.1, hzK⟩, hb₂ hz⟩ ⟨hzK, hz.2⟩ s hs]
    · exact if_neg hzK
  refine ⟨Metric.closedBall y r ∩ (K ∪ T),
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds y hr)) self_mem_nhdsWithin,
    ε, hε, C, ?_, ?_, ?_⟩
  · rw [inter_union_distrib_left, union_prod]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((Metric.isClosed_closedBall.inter hK).prod
      isClosed_Icc) ((Metric.isClosed_closedBall.inter hT).prod isClosed_Icc)
    · exact (hA.mono (prod_mono hb₁ Subset.rfl)).congr fun p hp ↦ hCA p hp.1.2
    · exact (hB.mono (prod_mono hb₂ Subset.rfl)).congr fun p hp ↦ hCB p.1 hp.1 p.2 hp.2
  · rintro z ⟨hz, hzK | hzT⟩
    · rw [hCA _ hzK, hA0 z (hb₁ ⟨hz, hzK⟩)]
    · rw [hCB z ⟨hz, hzT⟩ 0 (left_mem_Icc.2 hε.le), hB0 z (hb₂ ⟨hz, hzT⟩)]
  · rintro z ⟨hz, hzK | hzT⟩ s hs
    · rw [hCA _ hzK]
      exact hAP z (hb₁ ⟨hz, hzK⟩) s hs
    · rw [hCB z ⟨hz, hzT⟩ s (Ioc_subset_Icc_self hs)]
      exact hBP z (hb₂ ⟨hz, hzT⟩) s hs

variable [NormedSpace ℝ E]

/-- The cube `g` shows `X` as the plane of the first two coordinates, and the open set `O` meets
`W` well inside its image. -/
structure IsPatch (W X : Set E) (g : (Fin 4 → ℝ) → E) (O : Set E) : Prop where
  isPL : IsPLEmbeddingOn (Icc (-1) 1) g
  image_subset : g '' Icc (-1) 1 ⊆ W
  isOpen : IsOpen O
  inter_subset : O ∩ W ⊆ g '' Metric.closedBall 0 (1 / 4)
  mem_iff : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ q 2 = 0 ∧ q 3 = 0

/-- The closed cube is the unit ball of the supremum norm. -/
theorem mem_cube_of_norm_le {q : Fin 4 → ℝ} (h : ‖q‖ ≤ 1) : q ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one] at h
  exact ⟨fun i ↦ (abs_le.1 (h i)).1, fun i ↦ (abs_le.1 (h i)).2⟩

variable {g : (Fin 4 → ℝ) → E} {O : Set E}

/-- The coordinates of a point of a patch. -/
theorem IsPatch.inverse_spec (h : IsPatch W X g O) {e : E} (he : e ∈ O ∩ W) :
    Function.invFunOn g (Icc (-1) 1) e ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
      g (Function.invFunOn g (Icc (-1) 1) e) = e ∧
        ‖Function.invFunOn g (Icc (-1) 1) e‖ ≤ 1 / 4 := by
  obtain ⟨q, hq, rfl⟩ := h.inter_subset he
  rw [mem_closedBall_zero_iff] at hq
  have hqc := mem_cube_of_norm_le (hq.trans (by norm_num))
  rw [h.isPL.1.leftInvOn_invFunOn hqc]
  exact ⟨hqc, rfl, hq⟩

/-- The coordinates are continuous. -/
theorem IsPatch.continuousOn_inverse (h : IsPatch W X g O) :
    ContinuousOn (Function.invFunOn g (Icc (-1) 1)) (O ∩ W) :=
  (h.isPL.continuousOn_invFunOn isCompact_Icc).mono
    (h.inter_subset.trans (image_mono fun _ hq ↦
      mem_cube_of_norm_le ((mem_closedBall_zero_iff.1 hq).trans (by norm_num))))

/-- A point of the patch lies in `X` exactly when its coordinates lie in the plane. -/
theorem IsPatch.mem_iff_inverse (h : IsPatch W X g O) {e : E} (he : e ∈ O ∩ W) :
    e ∈ X ↔ Function.invFunOn g (Icc (-1) 1) e 2 = 0 ∧ Function.invFunOn g (Icc (-1) 1) e 3 = 0 := by
  obtain ⟨h1, h2, -⟩ := h.inverse_spec he
  conv_lhs => rw [← h2]
  exact h.mem_iff _ h1

/-- At every disc point there is a patch. -/
theorem exists_isPatch (hX : IsFlatSimpleSubpolyhedron X W) {x : E} (hx : x ∈ discPoints X) :
    ∃ g O, IsPatch W X g O ∧ x ∈ O := by
  obtain ⟨g, hg, hg0, hgW, hgn, hgX⟩ := exists_discChart hX hx
  have hk := hg.continuousOn_invFunOn isCompact_Icc
  have h0 : Function.invFunOn g (Icc (-1) 1) x = 0 := by
    rw [← hg0]
    exact hg.1.leftInvOn_invFunOn (mem_cube_of_norm_le (by simp))
  have hball : Function.invFunOn g (Icc (-1) 1) ⁻¹' Metric.closedBall 0 (1 / 4) ∈
      𝓝[g '' Icc (-1) 1] x :=
    hk x ⟨0, mem_cube_of_norm_le (by simp), hg0⟩
      (h0.symm ▸ Metric.closedBall_mem_nhds (0 : Fin 4 → ℝ) (by norm_num))
  obtain ⟨O, hO, hxO, hOsub⟩ :=
    mem_nhdsWithin.1 (inter_mem hgn (nhdsWithin_le_of_mem hgn hball))
  refine ⟨g, O, ⟨hg, hgW, hO, fun e he ↦ ?_, hgX⟩, hxO⟩
  obtain ⟨hec, heb⟩ := hOsub he
  exact ⟨_, heb, Function.invFunOn_eq hec⟩

end HandleCalculus.LineField

end
