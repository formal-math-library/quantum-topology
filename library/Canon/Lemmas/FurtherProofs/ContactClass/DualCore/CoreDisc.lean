/-
A disc that meets a knot once, in the complement of the knot.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Tube
import Canon.Lemmas.Knot.TubeTopology

/-!
# Discs that meet a knot at their centres

Near its centre such a disc is read in the coordinates of a tube.

## Main results

* `FurtherProofs.ContactClass.DualCore.exists_isCoreDisc`
-/

open scoped Manifold Real
open Set Metric Topology Filter

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {U : Set M}

/-- Over less than one turn the parametrisation of a tube is injective. -/
theorem injOn_tube (t₀ : ℝ) : InjOn (T 0) (Ioo (t₀ - π) (t₀ + π) ×ˢ univ) := by
  rintro ⟨t, w⟩ ⟨ht, -⟩ ⟨t', w'⟩ ⟨ht', -⟩ h
  obtain ⟨-, h1, k, hk⟩ := T.apply_eq_iff.1 h
  have h3 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right (a := 2 * π)
    (by linarith [ht.1, ht'.2]) (by positivity)
  have h4 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (a := 2 * π)
    (by linarith [ht.2, ht'.1]) (by positivity)
  have h5 : k = 0 := by
    have h5 : -1 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    omega
  rw [h5, Int.cast_zero, zero_mul] at hk
  exact Prod.ext (sub_eq_zero.1 hk) h1

/-- The parametrisation of a tube over less than one turn. -/
def tubeChart (t₀ : ℝ) : OpenPartialHomeomorph (ℝ × ℂ) M :=
  .ofContinuousOpen (BijOn.toPartialEquiv (T 0) _ _ (injOn_tube T t₀).bijOn_image)
    (T.continuous 0).continuousOn (T.isOpenMap 0) (isOpen_Ioo.prod isOpen_univ)

/-- The central points of the chart. -/
theorem mem_tubeChart_source (t₀ : ℝ) (w : ℂ) : (t₀, w) ∈ (tubeChart T t₀).source :=
  ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩

open Classical in
/-- A point of the plane as one of the punctured disc. -/
def toPuncturedDisc (w : ℂ) : PuncturedDisc :=
  if h : ‖w‖ ≤ 1 ∧ w ≠ 0 then ⟨w, h⟩ else .ofCircle 1

/-- A point of the punctured disc stays. -/
theorem coe_toPuncturedDisc {w : ℂ} (h1 : ‖w‖ ≤ 1) (h0 : w ≠ 0) :
    (toPuncturedDisc w : ℂ) = w := by
  rw [toPuncturedDisc, dif_pos ⟨h1, h0⟩]

/-- A closed set that misses the knot misses a thin tube about the knot. -/
theorem exists_pos_forall_notMem {A : Set M} (hA : IsClosed A) (hAK : ∀ t, K 0 t ∉ A) :
    ∃ δ > 0, ∀ (t : ℝ) (w : ℂ), ‖w‖ < δ → T 0 (t, w) ∉ A := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := 0) (b := 2 * π))
    (isCompact_singleton (x := (0 : ℂ))) (hA.isOpen_compl.preimage (T.continuous 0)) (by
      rintro ⟨t, w⟩ ⟨-, rfl⟩
      rw [mem_preimage, T.core]
      exact hAK t)
  obtain ⟨δ, hδ, hv'⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  refine ⟨δ, hδ, fun t w hw => ?_⟩
  have hp : Function.Periodic (fun s => T 0 (s, w)) (2 * π) := fun s => T.periodic 0 s w
  obtain ⟨t', ht', h⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
  rw [show T 0 (t, w) = T 0 (t', w) from h]
  exact huv ⟨hu (Ico_subset_Icc_self ht'), hv' (mem_ball_zero_iff.2 hw)⟩

/-- A disc that meets the knot at its centre is a core disc of the complement. -/
theorem exists_isCoreDisc [T2Space M] (hT : T.closedTube ⊆ U) {F : closedBall (0 : ℂ) 1 → M}
    (hF : IsEmbedding F) {f : PuncturedDisc → ↥(U \ range (K 0))}
    (hf : ∀ (z : PuncturedDisc) (z' : closedBall (0 : ℂ) 1), (z' : ℂ) = z → (f z : M) = F z')
    (hFK : ∀ z, F z ∈ range (K 0) ↔ (z : ℂ) = 0) :
    ∃ r q, IsCoreDisc (puncturedTube T hT) f r q := by
  let i : PuncturedDisc → closedBall (0 : ℂ) 1 := fun z => ⟨z, mem_closedBall_zero_iff.2 z.2.1⟩
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val
  have hfi : Subtype.val ∘ f = F ∘ i := funext fun z => hf z (i z) rfl
  let o : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  obtain ⟨t₀, ht₀⟩ := (hFK o).2 rfl
  set e := tubeChart T t₀ with he
  have hFo : F o = e (t₀, 0) := ht₀.symm.trans (T.core 0 t₀).symm
  have hs := mem_tubeChart_source T t₀ 0
  have ho : F o ∈ e.target := hFo ▸ e.map_source hs
  have heo : e.symm (F o) = (t₀, 0) := by rw [hFo, e.left_inv hs]
  have hc : ContinuousAt (fun z => e.symm (F z)) o :=
    ContinuousAt.comp (e.continuousAt_symm ho) hF.continuous.continuousAt
  -- the coordinates of the points near the centre
  have hsmall : ∀ δ > 0, ∃ s > 0, ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < s →
      F z ∈ e.target ∧ ‖(e.symm (F z)).2‖ < δ := by
    intro δ hδ
    have h1 : ∀ᶠ z in 𝓝 o, F z ∈ e.target ∧ ‖(e.symm (F z)).2‖ < δ := by
      refine Eventually.and (hF.continuous.continuousAt (e.open_target.mem_nhds ho)) ?_
      have h2 := (continuous_norm.comp continuous_snd).continuousAt.comp hc
      refine h2 (Iio_mem_nhds ?_)
      simpa [heo] using hδ
    obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨s, hs, fun z hz => h2 (by simpa [Subtype.dist_eq, o] using hz)⟩
  obtain ⟨r, hr, hr1⟩ := hsmall 1 one_pos
  have hne : ∀ z : PuncturedDisc, ‖(z : ℂ)‖ < r → (e.symm (F (i z))).2 ≠ 0 := by
    intro z hz h
    refine z.2.2 ((hFK (i z)).1 ⟨(e.symm (F (i z))).1, ?_⟩)
    rw [← T.core, ← h]
    exact e.right_inv (hr1 (i z) hz).1
  have hcoe : ∀ z : PuncturedDisc, ‖(z : ℂ)‖ < r →
      (toPuncturedDisc (e.symm (F (i z))).2 : ℂ) = (e.symm (F (i z))).2 := fun z hz =>
    coe_toPuncturedDisc (hr1 (i z) hz).2.le (hne z hz)
  have hcont : ContinuousOn (fun z : PuncturedDisc => e.symm (F (i z))) {z | ‖(z : ℂ)‖ < r} :=
    e.continuousOn_symm.comp (hF.continuous.comp hi.continuous).continuousOn
      fun z hz => (hr1 (i z) hz).1
  refine ⟨r, fun z => ((e.symm (F (i z))).1, toPuncturedDisc (e.symm (F (i z))).2), ?_, hr, ?_, ?_,
    ?_, ?_⟩
  · have h1 : Continuous f := continuous_induced_rng.2 (hfi ▸ (hF.comp hi).continuous)
    have h2 : IsEmbedding (Subtype.val ∘ f) := hfi ▸ hF.comp hi
    refine ⟨h2.of_comp h1 continuous_subtype_val, ?_⟩
    convert (isCompact_range hF.continuous).isClosed.preimage
      (continuous_subtype_val (p := (· ∈ U \ range (K 0)))) using 1
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨i z, (hf z (i z) rfl).symm⟩
    · rintro ⟨z, hz⟩
      have h2 : (z : ℂ) ≠ 0 := fun h2 => x.2.2 (hz ▸ (hFK z).2 h2)
      exact ⟨⟨z, mem_closedBall_zero_iff.1 z.2, h2⟩, Subtype.ext ((hf _ z rfl).trans hz)⟩
  · refine (continuous_fst.comp_continuousOn hcont).prodMk ?_
    exact IsInducing.subtypeVal.continuousOn_iff.2
      ((continuous_snd.comp_continuousOn hcont).congr hcoe)
  · intro z hz
    refine Subtype.ext ((hf z (i z) rfl).trans ?_)
    refine (e.right_inv (hr1 (i z) hz).1).symm.trans ?_
    exact congrArg (T 0) (Prod.ext rfl (hcoe z hz).symm)
  · intro δ hδ
    obtain ⟨s, hs, h1⟩ := hsmall δ hδ
    refine ⟨min s r, lt_min hs hr, fun z hz => ?_⟩
    rw [hcoe z (hz.trans_le (min_le_right _ _))]
    exact (h1 (i z) (hz.trans_le (min_le_left _ _))).2
  · have h1 : IsClosed (F '' {z | r ≤ ‖(z : ℂ)‖}) :=
      ((isClosed_le continuous_const (by fun_prop)).isCompact.image hF.continuous).isClosed
    obtain ⟨δ, hδ, h2⟩ := exists_pos_forall_notMem T h1 (by
      rintro t ⟨z, hz, h2⟩
      have h3 : r ≤ ‖(z : ℂ)‖ := hz
      rw [(hFK z).1 ⟨t, h2.symm⟩, norm_zero] at h3
      exact h3.not_gt hr)
    refine ⟨δ, hδ, fun t w z hw hz => ?_⟩
    by_contra h3
    exact h2 t w hw ⟨i z, not_lt.1 h3, (hf z (i z) rfl).symm.trans (congrArg Subtype.val hz)⟩

end FurtherProofs.ContactClass.DualCore

end
