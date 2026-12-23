/-
Sets covered by curves moved apart by a small motion.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.Proofs.ChartTranslation
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.FlowsOff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Curves moved apart

In a closed manifold of dimension at least three a closed set covered by countably many curves is
moved off another one by an arbitrarily small motion at rest near a given closed set: in a chart
almost every translation takes the curves off each other.

## Main definitions and results

* `FurtherTheory.FloerNaturality.IsMotionOff`: composites of flows at rest near a set.
* `FurtherTheory.FloerNaturality.exists_motionOff_inter_subset`
-/

noncomputable section

open Set Filter Metric Module
open scoped Manifold ContDiff Topology Uniformity

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The map is a composite of times-one maps of flows of fields vanishing near `K`. -/
inductive IsMotionOff (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (K : Set M) :
    (M → M) → Prop
  | refl : IsMotionOff n K id
  | step {h : M → M} (hh : IsMotionOff n K h) {ψ : ℝ → M → M} {Y : M → EuclideanSpace ℝ (Fin n)}
      (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
      (hψ : IsFlowOf ψ Y) (hK : ∀ x ∈ K, Y =ᶠ[𝓝 x] fun _ => 0) : IsMotionOff n K (ψ 1 ∘ h)

namespace IsMotionOff

variable {K K' U : Set M} {h h' : M → M}

/-- A motion moves every set. -/
theorem isFlowMovableOff (hh : IsMotionOff n K h) (U : Set M) :
    IsFlowMovableOff n K U (h '' U) := by
  induction hh with
  | refl => rw [image_id]; exact .refl
  | step _ hY hψ hK ih => rw [image_comp]; exact ih.tail ⟨_, _, hY, hψ, hK, rfl⟩

/-- Composites of motions are motions. -/
theorem comp (hh' : IsMotionOff n K h') (hh : IsMotionOff n K h) : IsMotionOff n K (h' ∘ h) := by
  induction hh' with
  | refl => exact hh
  | step _ hY hψ hK ih => exact ih.step hY hψ hK

/-- A motion off a set is one off a smaller set. -/
theorem mono (hh : IsMotionOff n K h) (hK : K' ⊆ K) : IsMotionOff n K' h := by
  induction hh with
  | refl => exact .refl
  | step _ hY hψ hK' ih => exact ih.step hY hψ fun x hx => hK' x (hK hx)

/-- A motion is smooth. -/
theorem contMDiff (hh : IsMotionOff n K h) : ContMDiff (𝓡 n) (𝓡 n) ∞ h := by
  induction hh with
  | refl => exact contMDiff_id
  | step _ hY hψ hK ih => exact (hψ.contMDiff_time 1).comp ih

/-- A motion fixes the points of the set. -/
theorem eq_self [T2Space M] (hh : IsMotionOff n K h) {x : M} (hx : x ∈ K) : h x = x := by
  induction hh with
  | refl => rfl
  | step _ hY hψ hK ih =>
    show _ = x
    rw [Function.comp_apply, ih, hψ.eq_self_of_field_eq_zero hY (hK x hx).self_of_nhds]

end IsMotionOff

/-- A small translation takes countably many curves off countably many others. -/
theorem exists_translation_ne (hn : 2 < n) {ι κ : Type*} [Countable ι] [Countable κ]
    {γ : ι → ℝ → EuclideanSpace ℝ (Fin n)} {s : ι → Set ℝ}
    (hγ : ∀ i, ∀ t ∈ s i, ContDiffAt ℝ 1 (γ i) t)
    {δ : κ → ℝ → EuclideanSpace ℝ (Fin n)} {s' : κ → Set ℝ}
    (hδ : ∀ j, ∀ t ∈ s' j, ContDiffAt ℝ 1 (δ j) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, ‖v‖ < ε ∧ ∀ i, ∀ t ∈ s i, ∀ j, ∀ u ∈ s' j, γ i t + v ≠ δ j u := by
  set D : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ i, ⋃ j, (fun z : ℝ × ℝ => δ j z.2 - γ i z.1) '' (s i ×ˢ s' j)
  have hD : dimH D ≤ 2 := by
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    rw [dimH_iUnion]
    have hpair : ∀ t : Set (ℝ × ℝ), dimH t ≤ 2 := fun t =>
      (dimH_mono (subset_univ t)).trans_eq ((Real.dimH_univ_eq_finrank (ℝ × ℝ)).trans (by simp))
    refine iSup_le fun j => (dimH_image_le_of_locally_lipschitzOn fun z hz => ?_).trans (hpair _)
    have hz' := ((hδ j z.2 hz.2).comp z contDiffAt_snd).sub ((hγ i z.1 hz.1).comp z contDiffAt_fst)
    exact hz'.exists_lipschitzOnWith.imp fun C ⟨V, hV, h⟩ => ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩
  have hd : Dense Dᶜ := dense_compl_of_dimH_lt_finrank <| hD.trans_lt (by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hn)
  obtain ⟨v, hv, hvD⟩ := hd.inter_open_nonempty (ball 0 ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  refine ⟨v, mem_ball_zero_iff.1 hv, fun i t ht j u hu h => hvD ?_⟩
  exact mem_iUnion₂.2 ⟨i, j, (t, u), ⟨ht, hu⟩, by simp [← h]⟩

variable [T2Space M] [CompactSpace M]

/-- In a ball of a chart one closed set covered by curves is moved off another by an arbitrarily
short translation. -/
theorem exists_step_disjoint (hn : 2 < n) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hc : closedBall c (3 * r) ⊆ e.target) {K : Set M}
    (hcK : Disjoint (e.symm '' closedBall c (3 * r)) K) {ι κ : Type*} [Countable ι] [Countable κ]
    {A B : Set M} {γ : ι → ℝ → M} {s : ι → Set ℝ}
    (hγ : ∀ i, ∀ t ∈ s i, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 (γ i) t) (hA : A ⊆ ⋃ i, γ i '' s i)
    {δ : κ → ℝ → M} {s' : κ → Set ℝ}
    (hδ : ∀ j, ∀ t ∈ s' j, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 (δ j) t) (hB : B ⊆ ⋃ j, δ j '' s' j)
    {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) :
    ∃ h : M → M, IsMotionOff n K h ∧ (∀ x, (x, h x) ∈ W) ∧
      Disjoint (h '' (A ∩ e.symm '' closedBall c r)) B := by
  set T := closedBall c (3 * r)
  have hT : IsCompact T := isCompact_closedBall c _
  -- points of the ball that are close in the chart are close
  obtain ⟨ε, hε, hεW⟩ : ∃ ε > 0, ∀ y ∈ T, ∀ z ∈ T, ‖z - y‖ < ε → (e.symm y, e.symm z) ∈ W := by
    have hF : ContinuousOn (fun p : _ × _ => (e.symm p.1, e.symm p.2)) (T ×ˢ T) :=
      ((e.continuousOn_symm.mono hc).comp continuousOn_fst fun p hp => hp.1).prodMk
        ((e.continuousOn_symm.mono hc).comp continuousOn_snd fun p hp => hp.2)
    have hbad := (hT.prod hT).of_isClosed_subset (hF.preimage_isClosed_of_isClosed
      (hT.prod hT).isClosed (isOpen_interior (s := W)).isClosed_compl) inter_subset_left
    obtain ⟨ε, hε, hle⟩ := hbad.exists_forall_le' (f := fun p => ‖p.2 - p.1‖) (a := 0)
      (by fun_prop) fun p hp => norm_pos_iff.2 fun h => hp.2 <| by
        show (e.symm p.1, e.symm p.2) ∈ interior W
        rw [sub_eq_zero.1 h]
        exact subset_interior_iff_mem_nhdsSet.2 hW rfl
    exact ⟨ε, hε, fun y hy z hz hyz => by_contra fun h =>
      (hle (y, z) ⟨⟨hy, hz⟩, fun h' => h (interior_subset h')⟩).not_gt hyz⟩
  have hread : ∀ {γ : ℝ → M} {t : ℝ}, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 γ t → γ t ∈ e.source →
      ContDiffAt ℝ 1 (e ∘ γ) t := fun h ht =>
    contMDiffAt_iff_contDiffAt.1
      (((contMDiffAt_of_mem_maximalAtlas he ht).of_le (by simp)).comp _ h)
  obtain ⟨v, hv, hvne⟩ := exists_translation_ne hn (s := fun i => s i ∩ γ i ⁻¹' e.source)
    (s' := fun j => s' j ∩ δ j ⁻¹' e.source) (fun i t ht => hread (hγ i t ht.1) ht.2)
    (fun j t ht => hread (hδ j t ht.1) ht.2) (lt_min hε hr)
  obtain ⟨Y, ψ, hY, hψ, hY0, hmove, htr⟩ := exists_chartTranslation he hr hc v
  refine ⟨ψ 1, ?_, fun x => ?_, disjoint_left.2 ?_⟩
  · exact IsMotionOff.refl.step hY hψ fun x hx => by
      filter_upwards [(hT.image_of_continuousOn (e.continuousOn_symm.mono hc)).isClosed
        |>.isOpen_compl.mem_nhds (disjoint_right.1 hcK hx)] with y hy using hY0 y hy
  · by_cases hx : x ∈ e.symm '' T
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, hzy, hzv⟩ := hmove y hy
      exact hzy ▸ hεW y hy z hz (hzv.trans_lt (hv.trans_le (min_le_left _ _)))
    · rw [hψ.eq_self_of_field_eq_zero hY (hY0 x hx)]
      exact subset_of_mem_nhdsSet hW rfl
  · rintro _ ⟨a, ⟨haA, y, hy, rfl⟩, rfl⟩ hb
    have hy3 : y ∈ T := closedBall_subset_closedBall (by linarith) hy
    obtain ⟨i, t, ht, hta⟩ := mem_iUnion.1 (hA haA)
    obtain ⟨j, u, hu, hub⟩ := mem_iUnion.1 (hB hb)
    have hsa : e.symm y ∈ e.source := e.map_target (hc hy3)
    rw [htr (hv.trans_le (min_le_right _ _)).le y hy] at hub
    have hyv : y + v ∈ T := by
      have h1 := mem_closedBall.1 hy
      rw [dist_eq_norm] at h1
      rw [mem_closedBall, dist_eq_norm]
      have h2 := hv.trans_le (min_le_right ε r)
      calc ‖y + v - c‖ = ‖(y - c) + v‖ := by abel_nf
        _ ≤ r + r := (norm_add_le _ _).trans (add_le_add h1 h2.le)
        _ ≤ 3 * r := by linarith
    have hsb : e.symm (y + v) ∈ e.source := e.map_target (hc hyv)
    refine hvne i t ⟨ht, ?_⟩ j u ⟨hu, ?_⟩ ?_
    · rwa [mem_preimage, hta]
    · rwa [mem_preimage, hub]
    · rw [Function.comp_apply, Function.comp_apply, hta, hub, e.right_inv (hc hy3),
        e.right_inv (hc hyv)]

/-- **Curves moved apart.** A closed set covered by countably many curves is moved off another one
by an arbitrarily small motion at rest near a closed set `K`, except for common points inside
`K`. -/
theorem exists_motionOff_inter_subset (hn : 2 < n) {ι κ : Type*} [Countable ι] [Countable κ]
    {A B K : Set M} (hA : IsClosed A) (hB : IsClosed B) (hK : IsClosed K)
    (hABK : A ∩ B ∩ K ⊆ interior K) {γ : ι → ℝ → M} {s : ι → Set ℝ}
    (hγ : ∀ i, ∀ t ∈ s i, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 (γ i) t) (hAγ : A ⊆ ⋃ i, γ i '' s i)
    {δ : κ → ℝ → M} {s' : κ → Set ℝ}
    (hδ : ∀ j, ∀ t ∈ s' j, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 (δ j) t) (hBδ : B ⊆ ⋃ j, δ j '' s' j)
    {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) :
    ∃ h : M → M, IsMotionOff n K h ∧ (∀ x, (x, h x) ∈ W) ∧ h '' A ∩ B ⊆ K := by
  classical
  let _ : UniformSpace M := uniformSpaceOfCompactR1
  rw [nhdsSet_diagonal_eq_uniformity] at hW
  -- balls of charts off `K`
  have hball : ∀ p : M, ∃ r : ℝ, 0 < r ∧ (p ∉ K →
      closedBall (chartAt (EuclideanSpace ℝ (Fin n)) p p) (3 * r) ⊆ (chartAt _ p).target ∩
        (chartAt _ p).symm ⁻¹' Kᶜ) := fun p => by
    by_cases hp : p ∈ K
    · exact ⟨1, one_pos, fun h => (h hp).elim⟩
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1
      (((chartAt (EuclideanSpace ℝ (Fin n)) p).symm.isOpen_inter_preimage hK.isOpen_compl).mem_nhds
        ⟨mem_chart_target _ p, by
          rw [mem_preimage, (chartAt _ p).left_inv (mem_chart_source _ p)]; exact hp⟩)
    exact ⟨r / 3, by linarith, fun _ => by
      rwa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]⟩
  choose r hr hrK using hball
  set e := fun p : M => chartAt (EuclideanSpace ℝ (Fin n)) p
  set L : M → Set M := fun p => (e p).symm '' closedBall (e p p) (r p / 2)
  have hLc : ∀ p ∉ K, IsCompact (L p) := fun p hp =>
    (isCompact_closedBall _ _).image_of_continuousOn ((e p).continuousOn_symm.mono fun y hy =>
      (hrK p hp (closedBall_subset_closedBall (by linarith [hr p]) hy)).1)
  -- the balls of a finite set are made free one after the other
  have key : ∀ t : Finset M, (∀ p ∈ t, p ∉ K) → ∀ W ∈ 𝓤 M, ∃ h : M → M, IsMotionOff n K h ∧
      (∀ x, (x, h x) ∈ W) ∧ Disjoint (h '' (A ∩ ⋃ p ∈ t, L p)) B := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ W hW => ⟨id, .refl, fun x => refl_mem_uniformity hW, by simp⟩
    | insert p t _ ih =>
      intro hp W hW
      obtain ⟨W', hW', hWW⟩ := comp_mem_uniformity_sets hW
      have hpK := hp p (Finset.mem_insert_self p t)
      obtain ⟨V, hV, -, hVL⟩ := lebesgue_number_of_compact_open (hLc p hpK)
        ((e p).isOpen_inter_preimage (isOpen_ball (x := e p p) (ε := r p))) (by
          rintro _ ⟨y, hy, rfl⟩
          have hy' := (hrK p hpK (closedBall_subset_closedBall (by linarith [hr p]) hy)).1
          refine ⟨(e p).map_target hy', ?_⟩
          rw [mem_preimage, (e p).right_inv hy']
          exact closedBall_subset_ball (by linarith [hr p]) hy)
      obtain ⟨h₁, hh₁, hc₁, hd₁⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq)) (W' ∩ V)
        (inter_mem hW' hV)
      have hc : IsCompact (h₁ '' (A ∩ ⋃ q ∈ t, L q)) := ((t.isCompact_biUnion fun q hq =>
        hLc q (hp q (Finset.mem_insert_of_mem hq))).inter_left hA).image hh₁.contMDiff.continuous
      obtain ⟨V₂, hV₂, -, hVB⟩ := lebesgue_number_of_compact_open hc hB.isOpen_compl
        (disjoint_left.1 hd₁)
      obtain ⟨h₂, hh₂, hc₂, hd₂⟩ := exists_step_disjoint hn
        (IsManifold.chart_mem_maximalAtlas p) (hr p) (fun y hy => (hrK p hpK hy).1) (K := K)
        (disjoint_left.2 <| by rintro _ ⟨y, hy, rfl⟩; exact (hrK p hpK hy).2) (A := h₁ '' A)
        (γ := fun i => h₁ ∘ γ i) (s := s) (fun i t ht =>
          (hh₁.contMDiff.contMDiffAt.of_le (by simp)).comp t (hγ i t ht))
        (by
          rintro _ ⟨a, ha, rfl⟩
          obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hAγ ha)
          exact mem_iUnion.2 ⟨i, t, ht, rfl⟩) hδ hBδ
        (W := W' ∩ V₂) (nhdsSet_diagonal_eq_uniformity (α := M) ▸ inter_mem hW' hV₂)
      refine ⟨h₂ ∘ h₁, hh₂.comp hh₁, fun x => hWW ⟨h₁ x, (hc₁ x).1, (hc₂ _).1⟩,
        disjoint_left.2 ?_⟩
      rintro _ ⟨a, ⟨haA, haL⟩, rfl⟩ hb
      rw [Finset.set_biUnion_insert] at haL
      rcases haL with haL | haL
      · have h1 := hVL a haL (hc₁ a).2
        refine disjoint_left.1 hd₂ ⟨h₁ a, ⟨⟨a, haA, rfl⟩, e p (h₁ a), ball_subset_closedBall h1.2,
          (e p).left_inv h1.1⟩, rfl⟩ hb
      · exact hVB (h₁ a) ⟨a, ⟨haA, haL⟩, rfl⟩ (hc₂ _).2 hb
  -- the common points outside `K` lie in finitely many balls
  have hcov : ∀ p ∈ A ∩ B ∩ (interior K)ᶜ, p ∉ K := fun p hp hpK => hp.2 (hABK ⟨hp.1, hpK⟩)
  obtain ⟨t, ht, htc⟩ := ((hA.inter hB).inter isOpen_interior.isClosed_compl).isCompact
    |>.elim_nhds_subcover (fun p => (e p).source ∩ e p ⁻¹' ball (e p p) (r p / 2)) fun p hp =>
      ((e p).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source _ p, mem_ball_self (half_pos (hr p))⟩
  set U := interior K ∪ ⋃ p ∈ t, (e p).source ∩ e p ⁻¹' ball (e p p) (r p / 2)
  have hU : IsOpen U := isOpen_interior.union
    (isOpen_biUnion fun p _ => (e p).isOpen_inter_preimage isOpen_ball)
  obtain ⟨V, hV, -, hVB⟩ := lebesgue_number_of_compact_open
    (hA.inter hU.isClosed_compl).isCompact hB.isOpen_compl fun a ha hb => ha.2 <| by
      by_cases hK' : a ∈ interior K
      · exact Or.inl hK'
      · exact Or.inr (htc ⟨⟨ha.1, hb⟩, hK'⟩)
  obtain ⟨h, hh, hc, hd⟩ := key t (fun p hp => hcov p (ht p hp)) (W ∩ V) (inter_mem hW hV)
  refine ⟨h, hh, fun x => (hc x).1, ?_⟩
  rintro _ ⟨⟨a, ha, rfl⟩, hb⟩
  by_cases haU : a ∈ U
  · rcases haU with haK | haV
    · rw [hh.eq_self (interior_subset haK)]
      exact interior_subset haK
    · obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 haV
      exact (disjoint_left.1 hd ⟨a, ⟨ha, mem_iUnion₂.2 ⟨p, hp, e p a, ball_subset_closedBall hap.2,
        (e p).left_inv hap.1⟩⟩, rfl⟩ hb).elim
  · exact (hVB a ⟨ha, haU⟩ (hc a).2 hb).elim

end FurtherTheory.FloerNaturality

end
