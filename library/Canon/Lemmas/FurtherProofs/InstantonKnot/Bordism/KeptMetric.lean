/-
Connections which are products on the ends of a manifold whose metric is one already.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Interpolate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeOnEnds

/-!
# Product ends over a given metric

The ends of a four-manifold may be half cylinders for its metric, while the connection of a bundle
over it is only a product up to other connections.  Then the connection may be changed so that it is
a product, too, and the metric stays as it is.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_connection_of_agreesAlong`: connections
  which are prescribed along disjoint pieces.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_ends_of_isIdentification`: product ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {κ : Type*} [Finite κ]

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I M n}

/-- Identifications for connections which agree on the image. -/
private theorem isIdentification_of_eq {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F' : MetricBundle T' V} {F G : MetricBundle T V}
    {j : OpenPartialHomeomorph N M} (h : F'.IsIdentification F j) (ht : G.turn = F.turn)
    (hf : ∀ k i, ∀ x ∈ j.source, G.form k i (j x) = F.form k i (j x)) :
    F'.IsIdentification G j := by
  have h1 : F'.transition G j = F'.transition F j := by
    unfold MetricBundle.transition
    rw [ht]
  refine ⟨h.toIsIdentification, fun hx hk hl => ?_, fun i p hx hk hl => ?_⟩
  · rw [h1]
    exact h.contMDiffAt_transition hx hk hl
  · rw [h1, hf _ _ _ hx]
    exact h.transition_form i p hx hk hl

/-- **Connections which are prescribed along disjoint pieces**, on which the metric is the given one
already. -/
theorem QuaternionBundle.exists_connection_of_agreesAlong [CompleteSpace E'] {N : κ → Type*}
    [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold I' ∞ (N k)]
    {F : QuaternionBundle T} {T' : ∀ k, MetricFrame I' (N k) n} {F' : ∀ k, QuaternionBundle (T' k)}
    {e : ∀ k, OpenPartialHomeomorph (N k) M} (hT : ∀ k, (T' k).IsIdentification T (e k))
    (he : ∀ k, (F' k).AgreesAlong F.toMetricBundle (e k))
    (hd : Pairwise (onFun Disjoint fun k => (e k).target)) {φ : κ → M → ℝ}
    (hφ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k)) (h0 : ∀ k, tsupport (φ k) ⊆ (e k).target)
    {s : ∀ k, Set (N k)} (hs : ∀ k, IsOpen (s k)) (h1 : ∀ k, ∀ x ∈ s k, φ k (e k x) = 1) :
    ∃ G : QuaternionBundle T, G.turn = F.turn ∧
      ∀ k, (F' k).IsIdentification G.toMetricBundle ((e k).restrOpen (s k) (hs k)) := by
  classical
  have := Fintype.ofFinite κ
  suffices h : ∀ A : Finset κ, ∃ G : QuaternionBundle T, G.turn = F.turn ∧
      ∀ k ∈ A, (F' k).IsIdentification G.toMetricBundle ((e k).restrOpen (s k) (hs k)) by
    obtain ⟨G, h2, h3⟩ := h Finset.univ
    exact ⟨G, h2, fun k => h3 k (Finset.mem_univ k)⟩
  intro A
  induction A using Finset.cons_induction with
  | empty => exact ⟨F, rfl, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | cons l A hl ih =>
    obtain ⟨G, hG, hA⟩ := ih
    have h2 : (F' l).IsIsomorphism G.toMetricBundle (e l) := ⟨hT l, fun {k m x} hx hk hm => by
      unfold MetricBundle.transition
      rw [hG]
      exact (he l).isCovered k m x hx hk hm⟩
    obtain ⟨G', ht, hf, h3⟩ := exists_interpolation h2 (hφ l) (h0 l)
    refine ⟨G', ht.trans hG, fun k hk => ?_⟩
    rcases Finset.mem_cons.1 hk with rfl | hk
    · exact h3 (hs k) (h1 k)
    · have hkl : k ≠ l := fun h => hl (h ▸ hk)
      exact isIdentification_of_eq (hA k hk) ht fun m i x hx => hf m i _
        (image_eq_zero_of_notMem_tsupport fun h =>
          disjoint_left.1 (hd hkl) ((e k).map_source hx.1) (h0 l h))

end

variable [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {ε : κ → ℝ}
  {N : κ → SliceDatum J}

/-- **Connections which are products on the ends**, over a metric which is one already. -/
theorem QuaternionBundle.exists_ends_of_isIdentification (hε : ∀ k, ε k * ε k = 1)
    {e : ∀ k, OpenPartialHomeomorph (ℝ × (N k).Slice) M}
    (hs : ∀ k p, p ∈ (e k).source ↔ 0 < ε k * p.1)
    (hT : ∀ k, (N k).frame.cylinder.IsIdentification T (e k))
    (he : ∀ k, (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (e k))
    (hC : ∀ k, IsClosed (e k '' {p | 1 ≤ ε k * p.1}))
    (hd : Pairwise (onFun Disjoint fun k => (e k).target))
    (hK : ∀ r, 0 < r → IsCompact (⋃ k, e k '' {p | r < ε k * p.1})ᶜ) :
    ∃ (G : QuaternionBundle T) (W : G.Ends N ε), G.turn = F.turn ∧
      F.AgreesAlong G.toMetricBundle (.refl M) ∧
        ∀ k p, (W.endAt k).map p = e k (p.1 + ε k, p.2) := by
  have hcl (k : κ) : IsClosed (e k '' {p | 1 / 2 ≤ ε k * p.1}) := by
    have h1 : IsCompact ((fun p : ℝ × (N k).Slice => e k (ε k * p.1, p.2)) ''
        Icc (1 / 2) 1 ×ˢ univ) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn ((e k).continuousOn.comp
        (by fun_prop) fun p hp => (hs k _).2 (by
          rw [← mul_assoc, hε, one_mul]
          linarith [hp.1.1]))
    refine (congrArg IsClosed (Subset.antisymm ?_ ?_)).mp (h1.isClosed.union (hC k))
    · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨_, by simpa [← mul_assoc, hε] using hp.1.1, rfl⟩
      · exact ⟨p, (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases le_total (ε k * p.1) 1 with h | h
      · exact .inl ⟨(ε k * p.1, p.2), ⟨⟨hp, h⟩, mem_univ _⟩, by simp [← mul_assoc, hε]⟩
      · exact .inr ⟨p, h, rfl⟩
  -- functions which cut off the ends
  have hcut (k : κ) : ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ tsupport φ ⊆ (e k).target ∧
      ∀ p, 1 < ε k * p.1 → φ (e k p) = 1 := by
    let φ : M → ℝ := pushFun (e k) 0 fun p => Real.smoothTransition (2 * (ε k * p.1) - 1)
    have h0 {x : M} (hx : x ∉ e k '' {p | 1 / 2 ≤ ε k * p.1}) : φ x = 0 := by
      by_cases hk : x ∈ (e k).target
      · refine (pushFun_of_mem _ _ hk).trans (Real.smoothTransition.zero_of_nonpos ?_)
        by_contra! h
        exact hx ⟨(e k).symm x, show 1 / 2 ≤ ε k * ((e k).symm x).1 by linarith,
          (e k).right_inv hk⟩
      · exact if_neg hk
    have h1 : e k '' {p | 1 / 2 ≤ ε k * p.1} ⊆ (e k).target := by
      rintro _ ⟨p, hp, rfl⟩
      exact (e k).map_source ((hs k p).2 (one_half_pos.trans_le hp))
    refine ⟨φ, fun x => ?_, (closure_minimal (fun x (hx : φ x ≠ 0) => by_contra fun h => hx (h0 h))
      (hcl k)).trans h1, fun p hp => (pushFun_apply _ _ ((hs k p).2 (one_pos.trans hp))).trans
        (Real.smoothTransition.one_of_one_le (by linarith))⟩
    by_cases hk : x ∈ (e k).target
    · have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => Real.smoothTransition
          (2 * (ε k * ((e k).symm y).1) - 1)) x :=
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.mul
          contDiff_id)).sub contDiff_const)).contMDiff.contMDiffAt.comp x (contMDiffAt_fst.comp x
            ((hT k).contMDiffOn_symm.contMDiffAt ((e k).open_target.mem_nhds hk)))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(e k).open_target.mem_nhds hk] with y hy using pushFun_of_mem _ _ hy
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hcl k).isOpen_compl.mem_nhds (mt (@h1 x) hk)] with y hy using h0 hy
  choose φ hφ hφ0 hφ1 using hcut
  obtain ⟨G, hG, hid⟩ := exists_connection_of_agreesAlong hT he hd hφ hφ0
    (fun k => isOpen_lt continuous_const (continuous_const.mul continuous_fst)) hφ1
  -- the ends begin one later
  let m (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
    (translate (N k).Slice (ε k)).trans (e k)
  have hm (k : κ) (p : ℝ × (N k).Slice) : ε k * (p.1 + ε k) = ε k * p.1 + 1 := by
    rw [mul_add, hε]
  have hmC (k : κ) : e k '' {p | 1 / 2 ≤ ε k * p.1} = m k '' {p | -(1 / 2) ≤ ε k * p.1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.1 - ε k, p.2), ?_, by simp [m, translate]⟩
      have h := hm k (p.1 - ε k, p.2)
      simp only [sub_add_cancel, mem_ofPred_eq] at h hp ⊢
      linarith
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.1 + ε k, p.2), ?_, rfl⟩
      simp only [hm, mem_ofPred_eq] at hp ⊢
      linarith
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_timeOnEnds (j := m) one_half_pos
    (fun k => ((N k).frame.isIdentification_translate (ε k)).contMDiffOn_symm.comp'
      (hT k).contMDiffOn_symm) (fun k l hkl => (hd hkl).mono inter_subset_left inter_subset_left)
    (fun k p hp => ⟨mem_univ _, (hs k _).2 (by
      show 0 < ε k * (p.1 + ε k)
      linarith [hm k p])⟩) fun k => hmC k ▸ hcl k
  let w (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
    (translate (N k).Slice (ε k)).trans ((e k).restrOpen {p | 1 < ε k * p.1}
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst)))
  have hw (k : κ) (p : ℝ × (N k).Slice) : p ∈ (w k).source ↔ 0 < ε k * p.1 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : 1 < ε k * (p.1 + ε k) := h.2.2
      linarith [hm k p]
    · have h1 : 1 < ε k * (p.1 + ε k) := by linarith [hm k p]
      exact ⟨mem_univ _, (hs k _).2 (one_pos.trans h1), h1⟩
  refine ⟨G, ⟨fun k => ⟨w k, hw k, ((N k).bundle.isIdentification_translate (ε k)).trans (hid k)⟩,
    hε, τ, hτ, fun R => ?_, fun k p hp => hτ1 k p ((hw k p).1 hp).le, ?_, fun k l hkl =>
      (hd hkl).mono (fun _ hx => hx.1.1) fun _ hx => hx.1.1⟩, hG,
        ⟨(MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive, fun k l x _ hk hl => ?_⟩,
          fun k p => rfl⟩
  · refine (hK (max R 0 + 1) (by positivity)).of_isClosed_subset
      (isClosed_le hτ.continuous continuous_const) fun x (hx : τ x ≤ R) => ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro k ⟨p, hp, rfl⟩
    have h1 := hm k (p.1 - ε k, p.2)
    have h2 : m k (p.1 - ε k, p.2) = e k p := by simp [m, translate]
    simp only [sub_add_cancel, mem_ofPred_eq] at h1 hp
    have h3 := hτ1 k (p.1 - ε k, p.2) (by linarith [le_max_right R 0])
    rw [h2] at h3
    linarith [le_max_left R 0]
  · ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨k, hx⟩ => ?_, fun (hx : 0 < τ x) => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := (w k).image_source_eq_target.symm ▸ hx
      have h1 := (hw k p).1 hp
      exact h1.trans_eq (hτ1 k p h1.le).symm
    · obtain ⟨k, p, hp, rfl⟩ := hτ2 x hx.le
      exact ⟨k, (w k).map_source ((hw k p).2 (hτ1 k p hp ▸ hx))⟩
  · unfold MetricBundle.readMap
    rw [hG]
    exact F.contMDiffAt_change hk hl

end FurtherProofs.InstantonKnot
