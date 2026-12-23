/-
The discs of loops.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Core
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Loops.Configurations
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Circles
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Recut

/-!
# The discs of loops

The top section is a finite family of circles, and a loop is one of them. A circle of the section
in the open disc of the loop avoids both boxes, so it misses the component of the nodes; as this
component and the boxes form a connected set with a point outside the disc, the disc of such a
circle misses them all. An innermost one has a disc free of the rest of the section.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.IsLoop.exists_inner_circle`
* `HandleCalculus.Gamma4.SaddlePair.IsLoop.exists_loop_slice`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (subset_disc_or_compl closedDisc_subset_disc)

/-- A circle inside a circle of the plane is all of it. -/
theorem image_sphere_eq_of_subset {φ ψ : ℂ ≃ₘ[ℝ] ℂ}
    (h : φ '' sphere 0 1 ⊆ ψ '' sphere 0 1) : φ '' sphere 0 1 = ψ '' sphere 0 1 := by
  set f : ℂ ≃ₘ[ℝ] ℂ := φ.trans ψ.symm
  have hf : f '' sphere (0 : ℂ) 1 ⊆ sphere 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := h (mem_image_of_mem φ hx)
    show ψ.symm (φ x) ∈ _
    rwa [← e, ψ.symm_apply_apply]
  have hd : ∀ {Y : Set ℂ}, Disjoint Y (sphere (0 : ℂ) 1) → Disjoint Y (f '' sphere 0 1) :=
    fun hY => hY.mono_right hf
  have hop : IsOpen (f '' ball (0 : ℂ) 1) := f.toHomeomorph.isOpenMap _ isOpen_ball
  have hne : (f '' ball (0 : ℂ) 1).Nonempty := ⟨f 0, 0, by simp, rfl⟩
  -- the disc goes into the disc
  have hin : f '' ball (0 : ℂ) 1 ⊆ ball 0 1 := by
    rcases subset_disc_or_compl f Cut.isConnected_outside.isPreconnected
      (hd (disjoint_compl_left.mono_right sphere_subset_closedBall)) with h' | h'
    · exfalso
      refine Canon.Alexander.isConnected_compl_disc.2 ?_
      refine ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).union
        ((isCompact_closedBall (0 : ℂ) 1).image f.continuous).isBounded).subset fun x _ => ?_
      exact (em (x ∈ closedBall (0 : ℂ) 1)).imp id fun hx =>
        image_mono ball_subset_closedBall (h' hx)
    · refine (hop.subset_interior_iff.2 ?_).trans (interior_closedBall (0 : ℂ) one_ne_zero).subset
      rintro _ ⟨x, hx, rfl⟩
      by_contra hn
      obtain ⟨y, hy, e⟩ := h' hn
      exact hy (f.injective e ▸ ball_subset_closedBall hx)
  have hball : f '' ball (0 : ℂ) 1 = ball 0 1 := by
    refine hin.antisymm ?_
    refine (subset_disc_or_compl f (convex_ball (0 : ℂ) 1).isPreconnected
      (hd (sphere_disjoint_ball (x := (0 : ℂ))).symm)).resolve_right fun h' => ?_
    obtain ⟨_, x, hx, rfl⟩ := hne
    obtain ⟨y, hy, e⟩ := h' (hin (mem_image_of_mem f hx))
    exact hy (f.injective e ▸ ball_subset_closedBall hx)
  have hsph : f '' sphere (0 : ℂ) 1 = sphere 0 1 := by
    rw [← closedBall_sdiff_ball, image_sdiff (EquivLike.injective f), hball,
      ← closure_ball (0 : ℂ) one_ne_zero,
      show f '' closure (ball (0 : ℂ) 1) = closure (f '' ball (0 : ℂ) 1) from
        f.toHomeomorph.image_closure _, hball]
  refine h.antisymm ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, e⟩ := hsph.symm.subset hy
  exact ⟨x, hx, by rw [← e]; exact (ψ.apply_symm_apply _).symm⟩

namespace SaddlePair

variable (X : SaddlePair) {ψ : ℂ ≃ₘ[ℝ] ℂ}

/-- The circles of the top section. -/
theorem exists_topCircles :
    ∃ (n : ℕ) (γ : Fin n → ℂ ≃ₘ[ℝ] ℂ), Pairwise (Disjoint on fun i => γ i '' sphere 0 1) ∧
      ⋃ i, γ i '' sphere 0 1 = X.sectionZeros topWeight :=
  Canon.Alexander.exists_circles isOpen_univ (X.isCompact_sectionZeros _) (subset_univ _)
    (X.contDiff_sectionFun _ _).contDiffOn (fun _ _ => Iff.rfl) fun _ h =>
      X.fderiv_sectionFun_ne_zero isWeight_topWeight.abs_le
        (fun i _ => isWeight_topWeight.ne_zero i) h

/-- One circle of the top section is apart from the others. -/
theorem exists_rest {n : ℕ} {γ : Fin n → ℂ ≃ₘ[ℝ] ℂ}
    (hd : Pairwise (Disjoint on fun i => γ i '' sphere 0 1)) (i : Fin n) :
    ∃ K', IsClosed K' ∧ Disjoint (γ i '' sphere 0 1) K' ∧
      (∀ p ∈ K', ∃ j ≠ i, p ∈ γ j '' sphere 0 1) ∧
      ⋃ j, γ j '' sphere 0 1 = γ i '' sphere 0 1 ∪ K' := by
  refine ⟨⋃ (j) (_ : j ≠ i), γ j '' sphere 0 1, isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ =>
      ((isCompact_sphere _ _).image (γ j).continuous).isClosed, ?_, fun p hp => ?_, ?_⟩
  · exact disjoint_iUnion₂_right.2 fun j hj => hd hj.symm
  · obtain ⟨j, hj, hp⟩ := mem_iUnion₂.1 hp
    exact ⟨j, hj, hp⟩
  · exact iSup_split_single _ i

/-- A connected part of the section meeting a circle lies in it. -/
theorem subset_topCircle {n : ℕ} {γ : Fin n → ℂ ≃ₘ[ℝ] ℂ}
    (hd : Pairwise (Disjoint on fun i => γ i '' sphere 0 1))
    (hU : ⋃ i, γ i '' sphere 0 1 = X.sectionZeros topWeight) (i : Fin n) {T : Set ℂ}
    (hT : IsPreconnected T) (hTZ : T ⊆ X.sectionZeros topWeight)
    (hne : (T ∩ γ i '' sphere 0 1).Nonempty) : T ⊆ γ i '' sphere 0 1 := by
  obtain ⟨K', hK', hdK, -, he⟩ := exists_rest hd i
  intro p hp
  refine ((he ▸ hU.symm ▸ hTZ hp : p ∈ γ i '' sphere 0 1 ∪ K')).resolve_right fun hpK => ?_
  obtain ⟨q, -, hq, hqK⟩ := isPreconnected_closed_iff.1 hT _ K'
    ((isCompact_sphere _ _).image (γ i).continuous).isClosed hK'
    (fun x hx => he ▸ hU.symm ▸ hTZ hx) hne ⟨p, hp, hpK⟩
  exact disjoint_left.1 hdK hq hqK

/-- A loop is a circle of the top section. -/
theorem IsLoop.exists_index (hL : X.IsLoop ψ) {n : ℕ} {γ : Fin n → ℂ ≃ₘ[ℝ] ℂ}
    (hd : Pairwise (Disjoint on fun i => γ i '' sphere 0 1))
    (hU : ⋃ i, γ i '' sphere 0 1 = X.sectionZeros topWeight) :
    ∃ i, γ i '' sphere 0 1 = ψ '' sphere 0 1 := by
  have hsub : ψ '' sphere 0 1 ⊆ X.sectionZeros topWeight := fun v hv =>
    hL.sectionFun_eq_zero v hv
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.symm ▸ hsub hL.left_mem)
  exact ⟨i, (image_sphere_eq_of_subset (X.subset_topCircle hd hU i
    ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).image _
      ψ.continuous.continuousOn).isPreconnected hsub ⟨_, hL.left_mem, hi⟩)).symm⟩

/-- A zero of the top section over a larger box is joined inside it to one in the box. -/
theorem exists_mem_box {i : Fin 2} {w : ℂ} (hw : ‖w‖ ≤ 2)
    (h : X.chart i w ∈ X.sectionZeros topWeight) :
    ∃ T : Set ℂ, IsPreconnected T ∧ T ⊆ X.sectionZeros topWeight ∧ X.chart i w ∈ T ∧
      (T ∩ X.box i).Nonempty := by
  rcases le_total ‖w‖ 1 with h1 | h1
  · exact ⟨{X.chart i w}, isPreconnected_singleton, singleton_subset_iff.2 h, rfl,
      X.chart i w, rfl, X.chart_mem_box i h1⟩
  have h0 : saddleForm w = 0 := by
    have e : X.factor i * bumpedForm (topWeight i) w = 0 := by
      rw [← X.sectionFun_bumped topWeight i hw]; exact h
    have e' := (mul_eq_zero.1 e).resolve_left (X.factor_pos i).ne'
    rwa [bumpedForm, saddleBump_eq_zero h1, mul_zero, add_zero] at e'
  have hn : 0 < ‖w‖ := by linarith
  refine ⟨(fun t : ℝ => X.chart i (t • w)) '' Icc ‖w‖⁻¹ 1,
    isPreconnected_Icc.image _ ((X.chart i).continuous.comp
      (continuous_id.smul continuous_const)).continuousOn, ?_,
    ⟨1, ⟨inv_le_one_of_one_le₀ h1, le_rfl⟩, by simp⟩,
    X.chart i (‖w‖⁻¹ • w), ⟨_, ⟨le_rfl, inv_le_one_of_one_le₀ h1⟩, rfl⟩,
    X.chart_mem_box i (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
  rintro _ ⟨t, ⟨ht, ht1⟩, rfl⟩
  have ht0 : 0 < t := (inv_pos.2 hn).trans_le ht
  have hnt : ‖t • w‖ = t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
  show X.sectionFun (topWeight 0) (topWeight 1) (X.chart i (t • w)) = 0
  have ht' : 1 ≤ t * ‖w‖ := by
    rwa [inv_eq_one_div, div_le_iff₀ hn] at ht
  rw [X.sectionFun_bumped _ i (by rw [hnt]; nlinarith), bumpedForm,
    saddleBump_eq_zero (by rw [hnt]; exact ht'),
    show saddleForm (t • w) = t ^ 2 * saddleForm w by simp [saddleForm]; ring, h0]
  simp

/-- The base of the core is connected. -/
theorem isPreconnected_coreBase (hconn : X.chart 1 0 ∈ X.nodeComponent) :
    IsPreconnected X.coreBase := by
  rw [coreBase, union_iUnion]
  refine isPreconnected_iUnion ⟨X.chart 0 0, mem_iInter.2 fun i =>
    .inl (mem_connectedComponentIn (X.planeFun_centre 0))⟩ fun i => ?_
  refine IsPreconnected.union (X.chart i 0)
    (X.mem_nodeComponent_of_box hconn (by simp) (by simp [saddleForm]))
    ⟨0, by simp, rfl⟩ isPreconnected_connectedComponentIn
    ((convex_closedBall (0 : ℂ) 2).isPreconnected.image _ (X.chart i).continuous.continuousOn)

/-- A circle of the top section in the open disc of a loop misses the base of the core. -/
theorem IsLoop.disjoint_coreBase (hL : X.IsLoop ψ) {n : ℕ} {γ : Fin n → ℂ ≃ₘ[ℝ] ℂ}
    (hd : Pairwise (Disjoint on fun i => γ i '' sphere 0 1))
    (hU : ⋃ i, γ i '' sphere 0 1 = X.sectionZeros topWeight) {j : Fin n}
    (hj : γ j '' sphere 0 1 ⊆ ψ '' ball 0 1) : Disjoint (γ j '' sphere 0 1) X.coreBase := by
  have hjψ : γ j '' sphere 0 1 ⊆ ψ '' closedBall 0 1 :=
    hj.trans (image_mono ball_subset_closedBall)
  -- no box
  have hbox : ∀ i, Disjoint (γ j '' sphere 0 1) (X.box i) := fun i => by
    fin_cases i
    · refine disjoint_left.2 fun p hp hb => ?_
      have hpZ : p ∈ X.sectionZeros topWeight := hU ▸ mem_iUnion.2 ⟨j, hp⟩
      have hsub := X.subset_topCircle hd hU j isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) ⟨p, mem_connectedComponentIn hpZ, hp⟩
      rcases X.mem_circleAt_of_box (c := topWeight) (u := 1) (i := 0) (v := p) (by simp)
        (by simp [topWeight]) (Or.inl rfl) (mem_connectedComponentIn hpZ) hb with hv | hv
      · refine hL.right_notMem (hjψ ?_)
        convert hsub hv using 1
        simp [vertex, div_eq_inv_mul]
      · obtain ⟨x, hx, e⟩ := hj (hsub hv)
        obtain ⟨y, hy, e'⟩ := hL.left_mem
        have exy : x = y := by
          refine ψ.injective (e.trans (Eq.trans ?_ e'.symm))
          rw [vertex]
          congr 1
          push_cast
          ring
        subst exy
        linarith [mem_ball_zero_iff.1 hx, mem_sphere_zero_iff_norm.1 hy]
    · exact hL.disjoint_box.mono_left hjψ
  refine disjoint_left.2 fun p hp hb => ?_
  have hpZ : p ∈ X.sectionZeros topWeight := hU ▸ mem_iUnion.2 ⟨j, hp⟩
  rcases hb with hN | hB
  · -- the component of the nodes stays off
    obtain ⟨K', hK', hdK, -, he⟩ := exists_rest hd j
    have hfun : ∀ q, q ∉ X.box 0 → q ∉ X.box 1 →
        (q ∈ X.sectionZeros topWeight ↔ X.planeFun q = 0) := fun q h0 h1 => by
      show X.sectionFun _ _ q = 0 ↔ _
      rw [X.sectionFun_of_notMem h0 h1]
    have h00 : X.chart 0 0 ∉ γ j '' sphere 0 1 := fun h =>
      disjoint_left.1 (hbox 0) h (X.chart_mem_box 0 (by simp))
    obtain ⟨q, hq, ⟨⟨hqK, hq0⟩, hq1⟩, hqc⟩ := isPreconnected_connectedComponentIn
      ((K'ᶜ \ X.box 0) \ X.box 1) (γ j '' sphere 0 1)ᶜ
      ((hK'.isOpen_compl.sdiff (X.isCompact_box 0).isClosed).sdiff (X.isCompact_box 1).isClosed)
      ((isCompact_sphere _ _).image (γ j).continuous).isClosed.isOpen_compl
      (fun x _ => (em (x ∈ γ j '' sphere 0 1)).imp (fun hx => ⟨⟨disjoint_left.1 hdK hx,
        disjoint_left.1 (hbox 0) hx⟩, disjoint_left.1 (hbox 1) hx⟩) id)
      ⟨p, hN, ⟨disjoint_left.1 hdK hp, disjoint_left.1 (hbox 0) hp⟩,
        disjoint_left.1 (hbox 1) hp⟩
      ⟨X.chart 0 0, mem_connectedComponentIn (X.planeFun_centre 0), h00⟩
    have hqZ : q ∈ X.sectionZeros topWeight :=
      (hfun q hq0 hq1).2 (connectedComponentIn_subset {v | X.planeFun v = 0} _ hq)
    rw [← hU, he] at hqZ
    exact hqZ.elim hqc hqK
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hB
    obtain ⟨T, hT, hTZ, hwT, q, hqT, hqb⟩ :=
      X.exists_mem_box (mem_closedBall_zero_iff.1 hw) hpZ
    exact disjoint_left.1 (hbox i) (X.subset_topCircle hd hU j hT hTZ ⟨_, hwT, hp⟩ hqT) hqb

/-- The loop meets the base of the core. -/
theorem IsLoop.nonempty_inter_coreBase (hL : X.IsLoop ψ) :
    (ψ '' sphere 0 1 ∩ X.coreBase).Nonempty :=
  ⟨_, hL.left_mem, .inr (mem_iUnion.2 ⟨0, _, by
    rw [mem_closedBall_zero_iff, Complex.norm_real]; norm_num, rfl⟩)⟩

/-- **An innermost circle in the disc of a loop.** -/
theorem IsLoop.exists_inner_circle (hL : X.IsLoop ψ)
    (hconn : X.chart 1 0 ∈ X.nodeComponent)
    (hne : ∃ v ∈ ψ '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v = 0) :
    ∃ (γ : ℂ ≃ₘ[ℝ] ℂ) (K' : Set ℂ), γ '' closedBall 0 1 ⊆ ψ '' ball 0 1 ∧
      Disjoint (γ '' closedBall 0 1) X.coreBase ∧ IsClosed K' ∧
      Disjoint K' (γ '' closedBall 0 1) ∧
      {v | X.sectionFun (1 / 100) (-(1 / 100)) v = 0} = γ '' sphere 0 1 ∪ K' := by
  classical
  obtain ⟨n, γ, hd, hU⟩ := X.exists_topCircles
  obtain ⟨i₀, hi₀⟩ := hL.exists_index X hd hU
  have hsph : ∀ j, IsPreconnected (γ j '' sphere 0 1) := fun j =>
    ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).image _
      (γ j).continuous.continuousOn).isPreconnected
  have hside : ∀ j ≠ i₀,
      γ j '' sphere 0 1 ⊆ ψ '' ball 0 1 ∨ γ j '' sphere 0 1 ⊆ ψ '' (closedBall 0 1)ᶜ :=
    fun j hj => subset_disc_or_compl ψ (hsph j) (hi₀ ▸ hd hj)
  set S := Finset.univ.filter fun j => γ j '' sphere 0 1 ⊆ ψ '' ball 0 1
  have hS : ∀ j, j ∈ S ↔ γ j '' sphere 0 1 ⊆ ψ '' ball 0 1 := fun j => by simp [S]
  obtain ⟨v, hv, hv0⟩ := hne
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hU.symm.subset hv0)
  have hvs : v ∉ ψ '' sphere 0 1 := fun h => by
    obtain ⟨x, hx, e⟩ := hv
    obtain ⟨y, hy, e'⟩ := h
    rw [ψ.injective (e'.trans e.symm)] at hy
    linarith [mem_ball_zero_iff.1 hx, mem_sphere_zero_iff_norm.1 hy]
  have hj₀S : j₀ ∈ S := (hS _).2 <| (hside j₀ fun e => hvs (hi₀ ▸ e ▸ hj₀)).resolve_right
    fun h => by
    obtain ⟨x, hx, e⟩ := hv
    obtain ⟨y, hy, e'⟩ := h hj₀
    exact hy (ψ.injective (e'.trans e.symm) ▸ ball_subset_closedBall hx)
  obtain ⟨i, hi⟩ := exists_innermost (fun k => γ ((S.equivFin.symm k).1))
    (fun a b hab => hd fun e => hab (S.equivFin.symm.injective (Subtype.ext e)))
    (S.equivFin ⟨j₀, hj₀S⟩)
  set j := (S.equivFin.symm i).1
  have hjball : γ j '' sphere 0 1 ⊆ ψ '' ball 0 1 := (hS _).1 (S.equivFin.symm i).2
  have hdisc := closedDisc_subset_disc hjball
  obtain ⟨K', hK', hdK, hKj, he⟩ := exists_rest hd j
  refine ⟨γ j, K', hdisc, ?_, hK', ?_, ?_⟩
  · have hfr := hL.disjoint_coreBase X hd hU hjball
    have hr : X.chart 0 ((1 / 10 : ℝ) : ℂ) ∈ X.coreBase := .inr (mem_iUnion.2 ⟨0, _, by
      rw [mem_closedBall_zero_iff, Complex.norm_real]; norm_num, rfl⟩)
    rcases subset_disc_or_compl (γ j) (X.isPreconnected_coreBase hconn) hfr.symm with h | h
    · exact absurd (image_mono ball_subset_closedBall (hdisc (image_mono ball_subset_closedBall
        (h hr)))) hL.right_notMem
    · exact ((disjoint_image_iff (γ j).injective).2 disjoint_compl_right).mono_right h
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨k, hk, hpk⟩ := hKj p hp
    by_cases hkS : k ∈ S
    · have hne : S.equivFin ⟨k, hkS⟩ ≠ i := fun e => hk (by simp [j, ← e])
      exact disjoint_left.1 (hi _ hne) (by simpa using hpk) hp'
    · have hout : γ k '' sphere 0 1 ⊆ ψ '' (ball 0 1)ᶜ := by
        by_cases hk0 : k = i₀
        · subst hk0
          rw [hi₀]
          exact image_mono fun x hx => fun hb => by
            linarith [mem_ball_zero_iff.1 hb, mem_sphere_zero_iff_norm.1 hx]
        · exact ((hside k hk0).resolve_left fun h => hkS ((hS k).2 h)).trans
            (image_mono (compl_subset_compl.2 ball_subset_closedBall))
      obtain ⟨x, hx, e⟩ := hout hpk
      obtain ⟨y, hy, e'⟩ := hdisc hp'
      exact hx (ψ.injective (e.trans e'.symm) ▸ hy)
  · show X.sectionZeros topWeight = _
    rw [← hU, he]

/-- **An empty disc of a loop.** -/
theorem IsLoop.exists_loop_slice (hL : X.IsLoop ψ)
    (hempty : ∀ v ∈ ψ '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0) :
    ∃ K', IsClosed K' ∧ Disjoint K' (ψ '' closedBall 0 1) ∧
      {v | X.sectionFun (1 / 100) (-(1 / 100)) v = 0} = ψ '' sphere 0 1 ∪ K' := by
  obtain ⟨n, γ, hd, hU⟩ := X.exists_topCircles
  obtain ⟨i, hi⟩ := hL.exists_index X hd hU
  obtain ⟨K', hK', hdK, -, he⟩ := exists_rest hd i
  rw [hi] at hdK he
  refine ⟨K', hK', disjoint_left.2 ?_, ?_⟩
  · rintro p hp ⟨x, hx, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact hempty _ ⟨x, mem_ball_zero_iff.2 h, rfl⟩
        (show ψ x ∈ X.sectionZeros topWeight from hU ▸ he.symm ▸ Or.inr hp)
    · exact disjoint_left.1 hdK ⟨x, mem_sphere_zero_iff_norm.2 h, rfl⟩ hp
  · show X.sectionZeros topWeight = _
    rw [← hU, he]

end SaddlePair

end HandleCalculus.Gamma4

end
