/-
Joining straight pairs of charts at a junction on the boundary.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.EdgeGerm

/-!
# Junctions

Let closed sets of the boundary, each inside a sheet chart, meet near a boundary point `q` other
than a vertex only in `q`.  On each side of `q` the boundary lies in one of them, and so a window
between their charts gives pairs near `q` that are straight pairs of the charts at the ends.

## Main results

* `HandleCalculus.LineField.exists_junction`: the pairs near such a point.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E} {k : ℕ}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {ι : Type*}
  {g : ι → (Fin 4 → ℝ) → E} {κ : ι → Fin 3} {O : ι → Set E} {N K : ι → Set (Fin k → ℝ)}

/-- Near a junction of closed pieces of the boundary there are pairs that are pushes off the sheet
and straight at the ends, in the chart of the piece there. -/
theorem exists_junction [Finite ι] (h : IsCutSurface X (regionAt X x₀) C f)
    (hB : IsClosed (C.boundary 2).space)
    (hc : ∀ i, IsSheetChart ω X C f (g i) (κ i) (O i) (N i))
    (hK : ∀ i, IsClosed (K i) ∧ K i ⊆ (C.boundary 2).space ∩ N i)
    (hcov : (C.boundary 2).space ⊆ ⋃ i, K i) {q : Fin k → ℝ} (hq : q ∈ (C.boundary 2).space)
    (hv : ∀ i, q ∈ K i → κ i = 2 → sheetParam (g i) f q ≠ 0) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpair : ∀ i j, i ≠ j → K i ∩ K j ∩ closedBall q δ₀ ⊆ {q}) :
    ∃ (Ω : Set (Fin k → ℝ)) (Φ : (Fin k → ℝ) → ℝ → Sym2 E) (σ : ℝ),
      IsOpen Ω ∧ q ∈ Ω ∧ Ω ⊆ ball q δ₀ ∧ 0 < σ ∧
      (∀ y ∈ (C.boundary 2).space ∩ Ω, ∀ (P : (Fin k → ℝ) → ℝ → Sym2 E), ∀ ε > (0 : ℝ),
        (∀ᶠ z in 𝓝[C.space] y, ∀ s ∈ Ioc 0 ε, P z s = Φ z s) →
          IsPushOffAt W.space X C.space (C.boundary 2).space f P y ∧
            ∀ᶠ z in 𝓝[C.space] y,
              z ∉ (C.boundary 2).space → HasPairs W.space X f C.space P z) ∧
      ∀ y ∈ (C.boundary 2).space ∩ closure (Ω ∩ C.space), y ∉ Ω → ∀ i, y ∈ K i →
        ∀ᶠ z in 𝓝[C.space] y, ∀ s ∈ Ioc 0 σ, Φ z s = straightPair (g i) f z s := by
  classical
  have hfc := h.continuousOn
  have hfX : MapsTo f C.space X := fun z hz => map_mem_of_mem_space h hz
  have hqC : q ∈ C.space := IsCutSurface.boundary_subset hq
  -- edge charts of the pieces at the point
  have hedge : ∀ i, q ∈ K i → ∃ (g' : (Fin 4 → ℝ) → E) (ρ : ℝ) (N' : Set (Fin k → ℝ)),
      IsEdgeChart W.space X C.space (C.boundary 2).space f g' ρ N' ∧ q ∈ N' ∧
        ∀ w ∈ N', ∀ s, straightPair g' f w s = straightPair (g i) f w s := fun i hi =>
    (hc i).exists_edgeChart h ((hK i).2 hi).2 hq (hv i hi)
  choose g' ρ N' he hqN' hst using hedge
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov hq)
  set G := g' i₀ hi₀
  set M := N' i₀ hi₀
  have hG : IsEdgeChart W.space X C.space (C.boundary 2).space f G (ρ i₀ hi₀) M := he i₀ hi₀
  set τ := cubeCoord G (f q) 1
  -- a small ball
  obtain ⟨δ, hδ, hδδ₀, hball, havoid⟩ : ∃ δ > (0 : ℝ), δ ≤ δ₀ ∧
      (closedBall q δ ∩ C.space ⊆ M ∧ ∀ i hi, closedBall q δ ∩ C.space ⊆ N' i hi) ∧
        ∀ i, q ∉ K i → Disjoint (closedBall q δ) (K i) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (i : ι) (hi : q ∈ K i),
        closedBall q δ ∩ C.space ⊆ N' i hi := eventually_all.2 fun i => by
      by_cases hi : q ∈ K i
      · obtain ⟨r, hr, hsub⟩ := mem_nhdsWithin_iff.1 ((he i hi).mem_nhds q (hqN' i hi))
        filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ _
        exact (inter_subset_inter_left _ (closedBall_subset_ball hδ.2)).trans hsub
      · exact Eventually.of_forall fun δ hi' => absurd hi' hi
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, q ∉ K i → Disjoint (closedBall q δ) (K i) :=
      eventually_all.2 fun i => by
        by_cases hi : q ∈ K i
        · exact Eventually.of_forall fun δ hi' => absurd hi hi'
        · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
            ((hK i).1.isOpen_compl.mem_nhds hi)
          filter_upwards [Ioc_mem_nhdsGT hr] with δ hδ _
          exact subset_compl_iff_disjoint_right.1 ((closedBall_subset_closedBall hδ.2).trans hsub)
    obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := ((h1.and h2).and (Ioc_mem_nhdsGT hδ₀)).exists
    exact ⟨δ, hδ.1, hδ.2, ⟨h1 i₀ hi₀, h1⟩, h2⟩
  have hqM : q ∈ M := hball.1 ⟨mem_closedBall_self hδ.le, hqC⟩
  obtain ⟨hGq, hq2, hq3, -, hqB⟩ := hG.sheet q hqM
  -- the points of the line near the point
  obtain ⟨T₁, hT₁, hline⟩ : ∃ T₁ > (0 : ℝ), ∀ t, |t - τ| ≤ T₁ →
      ![0, t, 0, 0] ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ ∃ w ∈ M ∩ (ball q δ ∩ C.space),
        w ∈ (C.boundary 2).space ∧ cubeCoord G (f w) = ![0, t, 0, 0] := by
    obtain ⟨r, hr, hcovG⟩ := Metric.eventually_nhds_iff.1 (hG.cover q hqM _
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hδ)) self_mem_nhdsWithin))
    refine ⟨min (r / 2) (ρ i₀ hi₀), lt_min (by linarith) hG.pos, fun t ht => ?_⟩
    have hd : ‖![0, t, 0, 0] - cubeCoord G (f q)‖ ≤ |t - τ| := by
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
      fin_cases i <;> simp [τ, hqB.1 hq, hq2, hq3]
    have hcube := (hG.mem_model q hqM _ (hd.trans (ht.trans (min_le_right _ _)))).1
    obtain ⟨w, hw, hwe⟩ := hcovG (y := ![0, t, 0, 0])
      (by rw [dist_eq_norm]; linarith [ht.trans (min_le_left (r / 2) (ρ i₀ hi₀))])
      (by simp) (by simp) (by simp)
    have hwc : cubeCoord G (f w) = ![0, t, 0, 0] := hwe ▸ hG.isPL.1.leftInvOn_invFunOn hcube
    exact ⟨hcube, w, hw, (hG.sheet w hw.1).2.2.2.2.2 (by simp [hwc]), hwc⟩
  have huniq : ∀ t, |t - τ| ≤ T₁ → ∀ z ∈ C.space ∩ closedBall q δ, z ∈ (C.boundary 2).space →
      cubeCoord G (f z) 1 = t → z ∈ ball q δ ∧ cubeCoord G (f z) = ![0, t, 0, 0] := by
    intro t ht z hz hzB hzt
    obtain ⟨-, w, hw, -, hwc⟩ := hline t ht
    have hzM := hball.1 ⟨hz.2, hz.1⟩
    obtain ⟨hgz, -, -, -, hzB0⟩ := hG.sheet z hzM
    have e : cubeCoord G (f z) = ![0, t, 0, 0] := by
      rw [hG.coord_eq hzM, hzB0.1 hzB, hzt]
    rw [hG.injOn hzM hw.1 (by rw [← hgz, e, ← hwc, (hG.sheet w hw.1).1])]
    exact ⟨hw.2.1, hwc⟩
  -- on each side the boundary lies in one piece
  have hcolour : ∀ J ⊆ Icc (τ - T₁) (τ + T₁), IsPreconnected J → J.Nonempty → τ ∉ J →
      ∃ a, q ∈ K a ∧ ∀ z ∈ C.space ∩ closedBall q δ, cubeCoord G (f z) 1 ∈ J →
        ∀ i, z ∈ K i → i = a := by
    intro J hJ hJc ⟨t₁, ht₁⟩ hτJ
    have habs : ∀ {t}, t ∈ J → |t - τ| ≤ T₁ := fun ht =>
      abs_le.2 ⟨by linarith [(hJ ht).1], by linarith [(hJ ht).2]⟩
    let A : ι → Set ℝ := fun i =>
      Icc (τ - T₁) (τ + T₁) ∩ (fun t => G ![0, t, 0, 0]) ⁻¹' (f '' (K i ∩ closedBall q δ))
    have hAc : ∀ i, IsClosed (A i) := fun i => by
      refine (hG.isPL.continuousOn.comp (f := fun t : ℝ => ![0, t, 0, 0]) ?_ fun t ht => ?_)
        |>.preimage_isClosed_of_isClosed isClosed_Icc ?_
      · exact (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn
      · exact (hline t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
      · exact (((isCompact_closedBall q δ).inter_left (hK i).1).image_of_continuousOn
          (hfc.mono fun z hz => IsCutSurface.boundary_subset ((hK i).2 hz.1).1)).isClosed
    have hmem : ∀ z ∈ C.space ∩ closedBall q δ, ∀ i, z ∈ K i → cubeCoord G (f z) 1 ∈ J →
        cubeCoord G (f z) 1 ∈ A i := fun z hz i hi ht => by
      refine ⟨hJ ht, z, ⟨hi, hz.2⟩, ?_⟩
      obtain ⟨-, hze⟩ := huniq _ (habs ht) z hz ((hK i).2 hi).1 rfl
      show f z = G ![0, cubeCoord G (f z) 1, 0, 0]
      rw [← hze, (hG.sheet z (hball.1 ⟨hz.2, hz.1⟩)).1]
    obtain ⟨-, w₁, hw₁, hw₁B, hw₁c⟩ := hline t₁ (habs ht₁)
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hw₁B)
    have hw₁z : w₁ ∈ C.space ∩ closedBall q δ := ⟨hw₁.2.2, ball_subset_closedBall hw₁.2.1⟩
    refine ⟨a, by_contra fun hn => disjoint_left.1 (havoid a hn) hw₁z.2 ha,
      fun z hz ht i hi => by_contra fun hia => ?_⟩
    obtain ⟨t, htJ, hta, j, hja, htj⟩ : ∃ t ∈ J, t ∈ A a ∧ ∃ j, j ≠ a ∧ t ∈ A j := by
      have := isPreconnected_closed_iff.1 hJc (A a) (⋃ j ∈ {j | j ≠ a}, A j) (hAc a)
        ((toFinite _).isClosed_biUnion fun j _ => hAc j) (fun t ht => ?_)
        ⟨t₁, ht₁, ?_⟩ ⟨_, ht, mem_biUnion (show i ∈ {j | j ≠ a} from hia) (hmem z hz i hi ht)⟩
      · obtain ⟨t, htJ, hta, htj⟩ := this
        obtain ⟨j, hj, htj⟩ := mem_iUnion₂.1 htj
        exact ⟨t, htJ, hta, j, hj, htj⟩
      · obtain ⟨-, w, hw, hwB, hwc⟩ := hline t (habs ht)
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hwB)
        have hwt : cubeCoord G (f w) 1 = t := by simp [hwc]
        have hA := hmem w ⟨hw.2.2, ball_subset_closedBall hw.2.1⟩ j hj (hwt.symm ▸ ht)
        rw [hwt] at hA
        rcases eq_or_ne j a with rfl | hne
        exacts [.inl hA, .inr (mem_biUnion (show j ∈ {j | _} from hne) hA)]
      · have hwt : cubeCoord G (f w₁) 1 = t₁ := by simp [hw₁c]
        simpa [hwt] using hmem w₁ hw₁z a ha (hwt.symm ▸ ht₁)
    obtain ⟨-, u, hu, hue⟩ := hta
    obtain ⟨-, v, hv', hve⟩ := htj
    have hC : ∀ {i z}, z ∈ K i → z ∈ C.space := fun hz =>
      IsCutSurface.boundary_subset ((hK _).2 hz).1
    obtain rfl : u = v := hG.injOn (hball.1 ⟨hu.2, hC hu.1⟩) (hball.1 ⟨hv'.2, hC hv'.1⟩)
      (hue.trans hve.symm)
    obtain rfl : u = q :=
      hpair j a hja ⟨⟨hv'.1, hu.1⟩, closedBall_subset_closedBall hδδ₀ hu.2⟩
    have e := hGq.trans hue
    have h1 : τ = t := by
      simpa [τ] using congrFun (hG.isPL.1 (hG.coord_mem hqM) (hline t (habs htJ)).1 e) 1
    exact hτJ (h1 ▸ htJ)
  obtain ⟨a, hqa, hleft⟩ := hcolour (Ioo (τ - T₁) τ)
    (fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩) isPreconnected_Ioo
    ⟨τ - T₁ / 2, by linarith, by linarith⟩ right_notMem_Ioo
  obtain ⟨b, hqb, hright⟩ := hcolour (Ioo τ (τ + T₁))
    (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩) isPreconnected_Ioo
    ⟨τ + T₁ / 2, by linarith, by linarith⟩ left_notMem_Ioo
  obtain ⟨T₀, hT₀, hwin⟩ :=
    hG.exists_window (he a hqa) (he b hqb) hqM (hqN' a hqa) (hqN' b hqb) hq
  obtain ⟨τ₁, τ₂, σ, c, c', α, α', hα, hα', hd, hσ, hτl, hτ₁, hτ₂, hτr, hwin⟩ :=
    hwin (min T₁ T₀ / 2) ⟨by linarith [lt_min hT₁ hT₀], by linarith [min_le_right T₁ T₀]⟩
  have hT₁2 : min T₁ T₀ / 2 < T₁ := by linarith [min_le_left T₁ T₀]
  -- the window
  set D := C.space ∩ closedBall q δ
  have hDc : ContinuousOn (fun z => cubeCoord G (f z)) D :=
    (hG.continuousOn_coord hfc).mono fun z hz => hball.1 ⟨hz.2, hz.1⟩
  set R : Set (Fin 4 → ℝ) := {p | p 0 < σ ∧ τ₁ - σ / 2 < p 1 ∧ p 1 < τ₂ + σ / 2}
  have hR : IsOpen R := (isOpen_lt (continuous_apply 0) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) continuous_const))
  obtain ⟨Ω', hΩ', hΩe⟩ := continuousOn_iff'.1 hDc R hR
  have hΩmem : ∀ z ∈ D, z ∈ Ω' ↔ cubeCoord G (f z) ∈ R := fun z hz => by
    have := Set.ext_iff.1 hΩe z
    simpa [hz] using this.symm
  refine ⟨ball q δ ∩ Ω', arcPair G f c α c' α', σ, isOpen_ball.inter hΩ', ⟨mem_ball_self hδ, ?_⟩,
    inter_subset_left.trans (ball_subset_ball hδδ₀), hσ, fun y hy P ε hε hP => ?_,
    fun y hy hyΩ i hi => ?_⟩
  · exact (hΩmem q ⟨hqC, mem_closedBall_self hδ.le⟩).2
      ⟨by rw [hqB.1 hq]; exact hσ, by linarith, by linarith⟩
  · have hyC := IsCutSurface.boundary_subset hy.1
    exact hG.pushOff_arcs (hc i₀).patch.subset hB hfc hfX
      (hball.1 ⟨ball_subset_closedBall hy.2.1, hyC⟩) hy.1 hα hα' hd hP hε fun z hz => hz
  · obtain ⟨hyB, hycl⟩ := hy
    have hyC := IsCutSurface.boundary_subset hyB
    have hyD : y ∈ D := ⟨hyC, closure_minimal
      (inter_subset_left.trans (inter_subset_left.trans ball_subset_closedBall))
      isClosed_closedBall hycl⟩
    have hyM := hball.1 ⟨hyD.2, hyC⟩
    obtain ⟨-, -, -, -, hyB0⟩ := hG.sheet y hyM
    have hclR : cubeCoord G (f y) ∈
        {p : Fin 4 → ℝ | τ₁ - σ / 2 ≤ p 1 ∧ p 1 ≤ τ₂ + σ / 2} := by
      refine ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le (continuous_apply 1) continuous_const)).closure_subset
        (((hDc y hyD).mono fun z hz => ⟨hz.2, ball_subset_closedBall hz.1.1⟩).mem_closure hycl
          fun z hz => ?_)
      have := (hΩmem z ⟨hz.2, ball_subset_closedBall hz.1.1⟩).1 hz.1.2
      exact ⟨this.2.1.le, this.2.2.le⟩
    have habs : |cubeCoord G (f y) 1 - τ| ≤ T₁ :=
      abs_le.2 ⟨by linarith [hclR.1], by linarith [hclR.2]⟩
    have hend : cubeCoord G (f y) 1 = τ₁ - σ / 2 ∨ cubeCoord G (f y) 1 = τ₂ + σ / 2 := by
      by_contra hne
      rw [not_or] at hne
      refine hyΩ ⟨(huniq _ habs y hyD hyB rfl).1, (hΩmem y hyD).2
        ⟨by rw [hyB0.1 hyB]; exact hσ, hclR.1.lt_of_ne' hne.1, hclR.2.lt_of_ne hne.2⟩⟩
    have hev : ∀ (j : ι) (hj : q ∈ K j) (J : Set ℝ), J ∈ 𝓝 (cubeCoord G (f y) 1) →
        y ∈ ball q δ →
        (∀ z ∈ M, cubeCoord G (f z) 0 < σ → ∀ s ∈ Ioc 0 σ, cubeCoord G (f z) 1 ∈ J →
          arcPair G f c α c' α' z s = straightPair (g' j hj) f z s) →
        ∀ᶠ z in 𝓝[C.space] y, ∀ s ∈ Ioc 0 σ,
          arcPair G f c α c' α' z s = straightPair (g j) f z s := by
      intro j hj J hJ hyball hjw
      have hD' : D ∈ 𝓝[C.space] y := inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hyball)
          ball_subset_closedBall))
      have hct : Tendsto (fun z => cubeCoord G (f z)) (𝓝[C.space] y) (𝓝 (cubeCoord G (f y))) :=
        (hDc y hyD).tendsto.mono_left (nhdsWithin_le_of_mem hD')
      filter_upwards [hD', (((continuous_apply 0).tendsto _).comp hct).eventually_lt_const
          (show cubeCoord G (f y) 0 < σ by rw [hyB0.1 hyB]; exact hσ),
        (((continuous_apply 1).tendsto _).comp hct).eventually_mem hJ] with z hz hz0 hz1 s hs
      rw [hjw z (hball.1 ⟨hz.2, hz.1⟩) hz0 s hs hz1, hst j hj z (hball.2 j hj ⟨hz.2, hz.1⟩)]
    have hyball := (huniq _ habs y hyD hyB rfl).1
    rcases hend with he' | he'
    · obtain rfl := hleft y hyD ⟨by linarith, by linarith⟩ i hi
      exact hev i hqa (Ioo (τ₁ - σ) τ₁) (Ioo_mem_nhds (by linarith) (by linarith)) hyball
        fun z hz hz0 s hs hz1 => (hwin z hz hz0 s hs).1 ⟨hz1.1, hz1.2.le⟩
    · obtain rfl := hright y hyD ⟨by linarith, by linarith⟩ i hi
      exact hev i hqb (Ioo τ₂ (τ₂ + σ)) (Ioo_mem_nhds (by linarith) (by linarith)) hyball
        fun z hz hz0 s hs hz1 => (hwin z hz hz0 s hs).2 ⟨hz1.1.le, hz1.2⟩

end HandleCalculus.LineField

end
