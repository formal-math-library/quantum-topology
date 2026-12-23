/-
The halves of a trace and the part of the cylinder outside two tubes are bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ZeroCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimedJoin
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Embedded
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.Exists

/-!
# Parts of traces

## Main results

* `FurtherProofs.MonopoleKnot.Trace.exists_isPast`,
  `FurtherProofs.MonopoleKnot.Trace.exists_isFuture`: the halves of a trace are bordisms.
* `FurtherProofs.MonopoleKnot.TubeCut.exists_isOuter`: the part outside two tubes is a bordism.
-/

open scoped Manifold ContDiff
open Set Manifold Function Real

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

section

variable {Y M : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M]
  {o : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
  {i : OpenPartialHomeomorph (ℝ × Y) M} {t : M → ℝ} {b : ℝ} {m : ℕ} {N : Fin m → FramedSlice}
  {a : ∀ i, (N i).Slice → Y} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

/-- The ends at early times. -/
private theorem IsDivision.exists_early (ha : IsDivision o a)
    (h : IsTimed o oM i t (far + 3 / 2)) (hT : T.IsOriented oM) :
    ∃ e : ∀ j, OpenPartialHomeomorph (ℝ × (N j).Slice) M,
      (∀ j p, e j p = i (p.1 - far - 2, a j p.2)) ∧
        (∀ j, (e j).source = {p | p.1 < 2⁻¹} ∧ (N j).metric.cylinder.IsPositive T (e j) ∧
          IsClosed (e j '' {p | p.1 ≤ 0})) ∧
        Pairwise (onFun Disjoint fun j => (e j).target) ∧
        ⋃ j, (e j).target = {z | t z < -(far + 3 / 2)} ∧
        ∀ r, 0 ≤ r → ⋃ j, e j '' {p | p.1 < -r} = {z | t z < -(far + 2 + r)} := by
  have hlt (r x : ℝ) : r < -1 * x ↔ x < -r := by rw [neg_one_mul, lt_neg]
  have hle (r x : ℝ) : r ≤ -1 * x ↔ x ≤ -r := by rw [neg_one_mul, le_neg]
  choose oN hN hp using ha.exists_isOriented
  obtain ⟨e, he, hs, hd, hU⟩ := h.exists_ends (ε := -1) (by norm_num) 2⁻¹ hN ha.isLocalDiffeomorph
    hp ha.bijective hT
  simp only [hlt, hle, neg_neg] at hs hU
  refine ⟨e, fun j p => ?_, fun j => ⟨(hs j).1, (hs j).2.1, ?_⟩, hd, ?_, fun r hr => ?_⟩
  · rw [he, show p.1 + -1 * (far + 3 / 2 + 2⁻¹) = p.1 - far - 2 by ring]
  · simpa using (hs j).2.2 0 (by norm_num)
  · simp only [← (e _).image_source_eq_target, (hs _).1]
    simpa using hU (-2⁻¹) le_rfl
  · rw [hU r (by linarith), show far + 3 / 2 + 2⁻¹ + r = far + 2 + r by ring]

/-- The ends at late times. -/
private theorem IsDivision.exists_late (ha : IsDivision o a)
    (h : IsTimed o oM i t (far + 3 / 2)) (hT : T.IsOriented oM) :
    ∃ e : ∀ j, OpenPartialHomeomorph (ℝ × (N j).Slice) M,
      (∀ j p, e j p = i (p.1 + far + 2, a j p.2)) ∧
        (∀ j, (e j).source = {p | -2⁻¹ < p.1} ∧ (N j).metric.cylinder.IsPositive T (e j) ∧
          IsClosed (e j '' {p | 0 ≤ p.1})) ∧
        Pairwise (onFun Disjoint fun j => (e j).target) ∧
        ⋃ j, (e j).target = {z | far + 3 / 2 < t z} ∧
        ∀ r, 0 ≤ r → ⋃ j, e j '' {p | r < p.1} = {z | far + 2 + r < t z} := by
  choose oN hN hp using ha.exists_isOriented
  obtain ⟨e, he, hs, hd, hU⟩ := h.exists_ends (ε := 1) (by norm_num) 2⁻¹ hN ha.isLocalDiffeomorph
    hp ha.bijective hT
  simp only [one_mul] at he hs hU
  refine ⟨e, fun j p => ?_, fun j => ⟨(hs j).1, (hs j).2.1, (hs j).2.2 0 (by norm_num)⟩, hd, ?_,
    fun r hr => ?_⟩
  · rw [he, show p.1 + (far + 3 / 2 + 2⁻¹) = p.1 + far + 2 by ring]
  · simp only [← (e _).image_source_eq_target, (hs _).1]
    simpa using hU (-2⁻¹) le_rfl
  · rw [hU r (by linarith), show far + 3 / 2 + 2⁻¹ + r = far + 2 + r by ring]

variable {η η' : Type} {Z : η → Type} {Z' : η' → Type} [∀ k, TopologicalSpace (Z k)]
  [∀ k, TopologicalSpace (Z' k)] {c : ∀ k, OpenPartialHomeomorph (ℝ × Z k) M}
  {c' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) M} {U V : Set M}

omit [TopologicalSpace M] in
private theorem pairwise_succ {A : Fin (m + 1) → Set M} (h : ∀ j : Fin m, Disjoint (A 0) (A j.succ))
    (h' : Pairwise (onFun Disjoint fun j : Fin m => A j.succ)) : Pairwise (onFun Disjoint A) := by
  intro j k hjk
  induction j using Fin.cases with
  | zero => induction k using Fin.cases with
    | zero => exact absurd rfl hjk
    | succ k => exact h k
  | succ j => induction k using Fin.cases with
    | zero => exact (h j).symm
    | succ k => exact h' (ne_of_apply_ne _ hjk)

/-- The rest of a part is compact. -/
private theorem isCompact_part (h : IsTimed o oM i t b) (hc : IsCut c c' U V) {r : ℝ} (hr : 0 ≤ r)
    (R : ℝ) : IsCompact (U \ ({z | R < |t z|} ∪ ((⋃ k, halfEarly (c' k) '' {p | p.1 < -r}) ∪
      ⋃ k, halfLate (c k) '' {p | r < p.1}))) := by
  refine (congrArg IsCompact (Set.ext fun z => ?_)).mp
    (isCompact_of_isCut hc (h.isCompact_time (-R) R) hr)
  rw [mem_sdiff, mem_sdiff, mem_inter_iff, mem_preimage, mem_Icc, ← abs_le,
    mem_union z {z | R < |t z|}, mem_ofPred_eq, not_or, not_lt]
  tauto

/-- Each component of a part has an end. -/
private theorem exists_mem_part (h : IsTimed o oM i t b) (hc : IsCut c c' U V) {x : M} (hx : x ∈ U)
    (R : ℝ) : ∃ y ∈ connectedComponentIn U x, R < |t y| ∨
      (∃ k, y ∈ (halfEarly (c' k)).target) ∨ ∃ k, y ∈ (halfLate (c k)).target := by
  have : LocallyConnectedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) :=
    inferInstanceAs (LocallyConnectedSpace (ℝ × EuclideanSpace ℝ (Fin 3)))
  have := ChartedSpace.locallyConnectedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M
  rcases hc.exists_mem hx with h1 | ⟨y, hy, h1⟩
  · obtain ⟨z, hz, h2⟩ := h.exists_mem_connectedComponent x R
    exact ⟨z, h1 hz, .inl h2⟩
  · refine ⟨y, hy, .inr ?_⟩
    simpa only [mem_target_halfEarly (hc.source_eq' _), mem_target_halfLate (hc.source_eq _),
      mem_target_earlyEnd (hc.source_eq' _), mem_target_lateEnd (hc.source_eq _)] using h1

end

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {m n : ℕ} {N : Fin m → FramedSlice} {N' : Fin n → FramedSlice}
  {a : ∀ i, (N i).Slice → Y} {a' : ∀ i, (N' i).Slice → Y'}

omit [IsManifold (𝓡 2) ∞ S] in
/-- A trace is cut at time zero along the new slices. -/
private theorem Trace.exists_isCut (ha' : IsDivision o' a') (J : Trace o o' u Ψ) :
    ∃ c : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Slice) J.Space,
      IsCut c (fun k => k.elim : ∀ _ : Empty, OpenPartialHomeomorph (ℝ × Empty) J.Space)
        {z | J.time z < 0} {z | 0 < J.time z} ∧
      (∀ k p, c k p = J.neck (p.1, a' k p.2)) ∧
      (∀ k, (N' k).metric.cylinder.IsPositive J.frame (c k)) ∧
      (∀ k, ∀ z ∈ (c k).target, |J.time z| < 1) ∧
      Pairwise (onFun Disjoint fun k => (c k).target) := by
  choose oN hN hp using ha'.exists_isOriented
  exact exists_isCut_zero J.isCylinderJoin.continuous_time J.source_neck J.target_neck
    J.contMDiffOn_neck J.contMDiffOn_symm_neck (fun q hq => ⟨J.preservesAt_neck q hq,
      J.time_neck q hq⟩) hN ha'.isLocalDiffeomorph hp ha'.bijective J.isOriented _

/-- The halves of a neck. -/
private theorem target_halfLate_subset {M K : Type*} [TopologicalSpace M] [TopologicalSpace K]
    (c : OpenPartialHomeomorph (ℝ × K) M) : (halfLate c).target ⊆ c.target := inter_subset_left

private theorem target_halfEarly_subset {M K : Type*} [TopologicalSpace M] [TopologicalSpace K]
    (c : OpenPartialHomeomorph (ℝ × K) M) : (halfEarly c).target ⊆ c.target := inter_subset_left

/-- **The first half of a trace is a bordism.** -/
theorem Trace.exists_isPast [Nonempty S] (hΨ : IsCrossing oS o o' u v Ψ) (ha : IsDivision o a)
    (ha' : IsDivision o' a') (J : Trace o o' u Ψ) : ∃ W : Bordism N N', J.IsPast a a' W := by
  have h0 : 1 ≤ far := one_le_exp_iff.2 (by positivity)
  have hJ := J.isCylinderJoin.isTimed hΨ (b := far + 3 / 2) (by linarith)
  obtain ⟨e, he, hs, hd, hA, hU⟩ := ha.exists_early hJ J.isOriented
  obtain ⟨c, hcut, hc, hcp, hct, hcd⟩ := J.exists_isCut ha'
  have hends : HasEnds J.frame {z | J.time z < 0} e fun k => halfLate (c k) :=
    { isOpen := hcut.isOpen_left
      source_incoming := fun j => (hs j).1
      source_outgoing := fun k => source_halfLate (hcut.source_eq k)
      isPositive_incoming := fun j => (hs j).2.1
      isPositive_outgoing := fun k => isPositive_halfLate (hcp k)
      target_incoming := fun j => (subset_iUnion _ j).trans (hA.le.trans fun z hz => by
        have hz : J.time z < -(far + 3 / 2) := hz
        show J.time z < 0
        linarith)
      target_outgoing := fun k z hz => by
        obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_halfLate (hcut.source_eq k)).1 hz
        exact hcut.mem_left k t y h1 h2
      isClosed_incoming := fun j => (hs j).2.2.preimage continuous_subtype_val
      isClosed_outgoing := fun k => isClosed_halfLate (hcut.source_eq k) (hcut.notMem k)
      disjoint := by
        have h1 (j k) : Disjoint (e j).target (halfLate (c k)).target := disjoint_left.2
          fun z hz hz' => by
            have h2 : J.time z < -(far + 3 / 2) := hA.le (mem_iUnion.2 ⟨j, hz⟩)
            linarith [(abs_lt.1 (hct k z (target_halfLate_subset _ hz'))).1]
        rintro (j | k) (j' | k') hne
        · exact hd (ne_of_apply_ne _ hne)
        · exact h1 j k'
        · exact (h1 j' k).symm
        · exact (hcd (ne_of_apply_ne _ hne)).mono (target_halfLate_subset _)
            (target_halfLate_subset _)
      isCompact := fun r hr => by
        refine (congrArg IsCompact (Set.ext fun z => and_congr_right fun hz => not_congr ?_)).mp
          (isCompact_part hJ hcut hr (far + 2 + r))
        rw [hU r hr]
        have hz : J.time z < 0 := hz
        simp only [mem_union, mem_ofPred_eq, abs_of_neg hz, iUnion_of_empty, mem_empty_iff_false,
          false_or, lt_neg]
      exists_mem_target := fun x hx => by
        obtain ⟨y, hy, h1⟩ := exists_mem_part hJ hcut hx (far + 3 / 2)
        have h2 := connectedComponentIn_subset _ _ hy
        have h2 : J.time y < 0 := h2
        rw [abs_of_neg h2, lt_neg, IsEmpty.exists_iff, false_or] at h1
        exact ⟨y, hy, h1.imp_left fun h => mem_iUnion.1 (hA.ge h)⟩ }
  obtain ⟨s⟩ := ‹Nonempty S›
  have h1 := hJ.time_apply (-(far + 2), u (.inl s, 0)) (hJ.mem_source _ (by
    rw [abs_neg, abs_of_pos (by linarith)]
    linarith))
  obtain ⟨W, f, hW⟩ := hends.exists_isEmbedded ⟨_, h1.trans_lt (by linarith)⟩
  have h2 : (fun j => (e j : ℝ × (N j).Slice → J.Space)) =
      fun j p => J.left (p.1 - far - 2, a j p.2) := funext fun j => funext (he j)
  have h3 : (fun k => (halfLate (c k) : ℝ × (N' k).Slice → J.Space)) =
      fun k p => J.neck (-(1 + p.1)⁻¹ / 2, a' k p.2) := funext fun k => funext fun p => hc k _
  rw [h2, h3] at hW
  exact ⟨W, f, hW⟩

/-- **The second half of a trace is a bordism.** -/
theorem Trace.exists_isFuture [Nonempty S] (hΨ : IsCrossing oS o o' u v Ψ) (ha : IsDivision o a)
    (ha' : IsDivision o' a') (J : Trace o o' u Ψ) : ∃ W : Bordism N' N, J.IsFuture a a' W := by
  have h0 : 1 ≤ far := one_le_exp_iff.2 (by positivity)
  have hJ := J.isCylinderJoin.isTimed hΨ (b := far + 3 / 2) (by linarith)
  obtain ⟨e, he, hs, hd, hA, hU⟩ := ha.exists_late hJ J.isOriented
  obtain ⟨c, hcut, hc, hcp, hct, hcd⟩ := J.exists_isCut ha'
  have hends : HasEnds J.frame {z | 0 < J.time z} (fun k => halfEarly (c k)) e :=
    { isOpen := hcut.isOpen_right
      source_incoming := fun k => source_halfEarly (hcut.source_eq k)
      source_outgoing := fun j => (hs j).1
      isPositive_incoming := fun k => isPositive_halfEarly (hcp k)
      isPositive_outgoing := fun j => (hs j).2.1
      target_incoming := fun k z hz => by
        obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_halfEarly (hcut.source_eq k)).1 hz
        exact hcut.mem_right k t y h1 h2
      target_outgoing := fun j => (subset_iUnion _ j).trans (hA.le.trans fun z hz => by
        have hz : far + 3 / 2 < J.time z := hz
        show 0 < J.time z
        linarith)
      isClosed_incoming := fun k => isClosed_halfEarly (hcut.source_eq k) (hcut.symm.notMem' k)
      isClosed_outgoing := fun j => (hs j).2.2.preimage continuous_subtype_val
      disjoint := by
        have h1 (j k) : Disjoint (e j).target (halfEarly (c k)).target := disjoint_left.2
          fun z hz hz' => by
            have h2 : far + 3 / 2 < J.time z := hA.le (mem_iUnion.2 ⟨j, hz⟩)
            linarith [(abs_lt.1 (hct k z (target_halfEarly_subset _ hz'))).2]
        rintro (k | j) (k' | j') hne
        · exact (hcd (ne_of_apply_ne _ hne)).mono (target_halfEarly_subset _)
            (target_halfEarly_subset _)
        · exact (h1 j' k).symm
        · exact h1 j k'
        · exact hd (ne_of_apply_ne _ hne)
      isCompact := fun r hr => by
        refine (congrArg IsCompact (Set.ext fun z => and_congr_right fun hz => not_congr ?_)).mp
          (isCompact_part hJ hcut.symm hr (far + 2 + r))
        rw [hU r hr]
        have hz : 0 < J.time z := hz
        simp only [mem_union, mem_ofPred_eq, abs_of_pos hz, iUnion_of_empty, mem_empty_iff_false,
          or_false]
        exact or_comm
      exists_mem_target := fun x hx => by
        obtain ⟨y, hy, h1⟩ := exists_mem_part hJ hcut.symm hx (far + 3 / 2)
        have h2 := connectedComponentIn_subset _ _ hy
        have h2 : 0 < J.time y := h2
        simp only [abs_of_pos h2, IsEmpty.exists_iff, or_false] at h1
        exact ⟨y, hy, h1.symm.imp_right fun h => mem_iUnion.1 (hA.ge h)⟩ }
  obtain ⟨s⟩ := ‹Nonempty S›
  have h1 := hJ.time_apply (far + 2, u (.inl s, 0)) (hJ.mem_source _ (by
    rw [abs_of_pos (by linarith)]
    linarith))
  obtain ⟨W, f, hW⟩ := hends.exists_isEmbedded ⟨_, (by linarith : 0 < far + 2).trans_eq h1.symm⟩
  have h2 : (fun j => (e j : ℝ × (N j).Slice → J.Space)) =
      fun j p => J.left (p.1 + far + 2, a j p.2) := funext fun j => funext (he j)
  have h3 : (fun k => (halfEarly (c k) : ℝ × (N' k).Slice → J.Space)) =
      fun k p => J.neck ((1 - p.1)⁻¹ / 2, a' k p.2) := funext fun k => funext fun p => hc k _
  rw [h2, h3] at hW
  exact ⟨W, f, hW⟩

private theorem norm_fold_lt {w : ℂ} (h : 1 < ‖w‖) : ‖fold w‖ < ‖w‖ := by
  have h1 : ‖fold w‖ = ‖w - w⁻¹‖ / 2 := by rw [fold, norm_div, Complex.norm_ofNat]
  have h2 := norm_sub_le w w⁻¹
  rw [norm_inv] at h2
  linarith [inv_lt_one_of_one_lt₀ h]

section

omit [IsManifold (𝓡 2) ∞ S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

variable {K : FramedSlice} {e : K.Slice ≃ₜ S × Circle} (t : TubeCut o u K e)
include t

/-- The necks about the tubes have bounded times. -/
private theorem TubeCut.abs_time_lt {z : ℝ × Y} (hz : z ∈ t.exit.target ∪ t.entry.target) :
    |z.1| < far := by
  have h1 (s : S ⊕ S) (x : ℝ) (y : Circle) (hx : x ∈ Ioo (-1) 1) :
      |(collarTube u (s, fold ((exp (2 * π * (x + 2)) : ℝ) * y))).1| < far := by
    have h2 : ‖((exp (2 * π * (x + 2)) : ℝ) * y : ℂ)‖ = exp (2 * π * (x + 2)) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
    refine (Complex.abs_im_le_norm _).trans_lt ((norm_fold_lt ?_).trans ?_)
    · rw [h2, one_lt_exp_iff]
      nlinarith [hx.1, pi_pos]
    · rw [h2, far, exp_lt_exp]
      nlinarith [hx.2, pi_pos]
  rcases hz with hz | hz
  · obtain ⟨p, hp, rfl⟩ := t.exit.image_source_eq_target.ge hz
    rw [t.exit_apply p hp]
    exact h1 _ _ _ ((t.isCut.source_eq ()).le hp).1
  · obtain ⟨p, hp, rfl⟩ := t.entry.image_source_eq_target.ge hz
    have h2 := ((t.isCut.source_eq' ()).le hp).1
    have h3 := h1 (.inr (e p.2).1) (-p.1) (-(e p.2).2⁻¹) ⟨neg_lt_neg h2.2, neg_lt.1 h2.1⟩
    rwa [fold_exp_neg, ← t.entry_apply p hp] at h3

/-- The necks about the tubes are disjoint. -/
private theorem TubeCut.disjoint (hu : Injective u) : Disjoint t.exit.target t.entry.target := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨p, hp, rfl⟩ := t.exit.image_source_eq_target.ge hz
  obtain ⟨q, hq, h⟩ := t.entry.image_source_eq_target.ge hz'
  rw [t.exit_apply p hp, t.entry_apply q hq] at h
  exact Sum.inr_ne_inl (congrArg Prod.fst (hu (congrArg Prod.snd h)))

/-- The points outside the tubes. -/
private theorem TubeCut.mem_outer {z : ℝ × Y} (hz : far < |z.1|) : z ∈ t.outer := by
  have h0 {c : OpenPartialHomeomorph (ℝ × K.Slice) (ℝ × Y)} (hc : c.source = Ioo (-1) 1 ×ˢ univ)
      (y : K.Slice) : c (0, y) ∈ c.target := c.map_source (hc.ge ⟨by norm_num, trivial⟩)
  rcases t.isCut.mem_or z with h | h | ⟨-, y, rfl⟩ | ⟨-, y, rfl⟩
  · exfalso
    rcases (t.mem_inner_iff z).1 h with ⟨p, hp, rfl⟩ | ⟨b, s, w, h1, h2, rfl⟩
    · exact (hz.trans_le hp.2).not_gt (one_lt_exp_iff.2 (by positivity))
    · refine (hz.trans_le (Complex.abs_im_le_norm _)).not_gt (((norm_fold_lt h1).trans h2).trans ?_)
      exact exp_lt_exp.2 (by linarith [pi_pos])
  · exact h
  · exact absurd (t.abs_time_lt (.inl (h0 (t.isCut.source_eq ()) y))) hz.not_gt
  · exact absurd (t.abs_time_lt (.inr (h0 (t.isCut.source_eq' ()) y))) hz.not_gt

end

/-- **The part outside the tubes is a bordism.** -/
theorem TubeCut.exists_isOuter [Nonempty S] [CompactSpace Y] [T2Space Y]
    (hΨ : IsCrossing oS o o' u v Ψ) (ha : IsDivision o a) {K : FramedSlice}
    {e : K.Slice ≃ₜ S × Circle} (t : TubeCut o u K e) :
    ∃ L : Bordism (Fin.cons K N) (Fin.cons K N), t.IsOuter a L := by
  have h0 : 0 < far := exp_pos _
  have hM := isTimed_refl o (far + 3 / 2)
  obtain ⟨f, hf, hs, hd, hA, hU⟩ := ha.exists_early hM t.isOriented
  obtain ⟨f', hf', hs', hd', hA', hU'⟩ := ha.exists_late hM t.isOriented
  let g : ∀ j, OpenPartialHomeomorph (ℝ × (Fin.cons (α := fun _ => FramedSlice) K N j).Slice)
      (ℝ × Y) := Fin.cons (α := fun j => OpenPartialHomeomorph
        (ℝ × (Fin.cons (α := fun _ => FramedSlice) K N j).Slice) (ℝ × Y)) (halfEarly t.exit) f
  let g' : ∀ j, OpenPartialHomeomorph (ℝ × (Fin.cons (α := fun _ => FramedSlice) K N j).Slice)
      (ℝ × Y) := Fin.cons (α := fun j => OpenPartialHomeomorph
        (ℝ × (Fin.cons (α := fun _ => FramedSlice) K N j).Slice) (ℝ × Y)) (halfLate t.entry) f'
  have hf1 {j} {z : ℝ × Y} (hz : z ∈ (f j).target) : z.1 < -(far + 3 / 2) :=
    hA.le (mem_iUnion.2 ⟨j, hz⟩)
  have hf1' {j} {z : ℝ × Y} (hz : z ∈ (f' j).target) : far + 3 / 2 < z.1 :=
    hA'.le (mem_iUnion.2 ⟨j, hz⟩)
  have hg {z : ℝ × Y} (hz : z ∈ (halfEarly t.exit).target) :=
    abs_lt.1 (t.abs_time_lt (.inl (target_halfEarly_subset _ hz)))
  have hg' {z : ℝ × Y} (hz : z ∈ (halfLate t.entry).target) :=
    abs_lt.1 (t.abs_time_lt (.inr (target_halfLate_subset _ hz)))
  have hends : HasEnds t.frame t.outer g g' :=
    { isOpen := t.isCut.isOpen_right
      source_incoming := Fin.cases (source_halfEarly (t.isCut.source_eq ())) fun j => (hs j).1
      source_outgoing := Fin.cases (source_halfLate (t.isCut.source_eq' ())) fun j => (hs' j).1
      isPositive_incoming := Fin.cases (isPositive_halfEarly t.isPositive_exit) fun j => (hs j).2.1
      isPositive_outgoing := Fin.cases (isPositive_halfLate t.isPositive_entry)
        fun j => (hs' j).2.1
      target_incoming := by
        refine Fin.cases (fun z hz => ?_) fun j z hz => t.mem_outer (lt_abs.2 (.inr ?_))
        · obtain ⟨r, y, h1, h2, rfl⟩ := (mem_target_halfEarly (t.isCut.source_eq ())).1 hz
          exact t.isCut.mem_right () r y h1 h2
        · linarith [hf1 hz]
      target_outgoing := by
        refine Fin.cases (fun z hz => ?_) fun j z hz => t.mem_outer (lt_abs.2 (.inl ?_))
        · obtain ⟨r, y, h1, h2, rfl⟩ := (mem_target_halfLate (t.isCut.source_eq' ())).1 hz
          exact t.isCut.mem_right' () r y h1 h2
        · linarith [hf1' hz]
      isClosed_incoming := Fin.cases (isClosed_halfEarly (t.isCut.source_eq ())
        (t.isCut.symm.notMem' ())) fun j => (hs j).2.2.preimage continuous_subtype_val
      isClosed_outgoing := Fin.cases (isClosed_halfLate (t.isCut.source_eq' ())
        (t.isCut.symm.notMem ())) fun j => (hs' j).2.2.preimage continuous_subtype_val
      disjoint := by
        have h1 : ∀ j k, Disjoint (g j).target (g' k).target := by
          refine Fin.cases (Fin.cases ?_ fun k => ?_) fun j => Fin.cases ?_ fun k => ?_
          · exact (t.disjoint hΨ.isReglued.isOpenEmbedding_source.injective).mono
              (target_halfEarly_subset _) (target_halfLate_subset _)
          · exact disjoint_left.2 fun z hz hz' => by linarith [(hg hz).2, hf1' hz']
          · exact disjoint_left.2 fun z hz hz' => by linarith [(hg' hz').1, hf1 hz]
          · exact disjoint_left.2 fun z hz hz' => by
              linarith [hf1' hz', hf1 hz]
        rintro (j | j) (k | k) hne
        · exact pairwise_succ (A := fun j => (g j).target) (fun k => disjoint_left.2
            fun z hz hz' => by linarith [(hg hz).1, hf1 hz']) hd (ne_of_apply_ne _ hne)
        · exact h1 j k
        · exact (h1 k j).symm
        · exact pairwise_succ (A := fun j => (g' j).target) (fun k => disjoint_left.2
            fun z hz hz' => by linarith [(hg' hz).2, hf1' hz']) hd' (ne_of_apply_ne _ hne)
      isCompact := fun r hr => by
        refine (congrArg IsCompact (Set.ext fun z => and_congr_right fun _ => not_congr ?_)).mp
          (isCompact_part hM t.isCut.symm hr (far + 2 + r))
        have h1 : z ∈ ⋃ j, g j '' {p | p.1 < -r} ↔
            z ∈ halfEarly t.exit '' {p | p.1 < -r} ∨ z.1 < -(far + 2 + r) := by
          rw [mem_iUnion, Fin.exists_fin_succ]
          exact or_congr .rfl (mem_iUnion.symm.trans (Set.ext_iff.1 (hU r hr) z))
        have h2 : z ∈ ⋃ j, g' j '' {p | r < p.1} ↔
            z ∈ halfLate t.entry '' {p | r < p.1} ∨ far + 2 + r < z.1 := by
          rw [mem_iUnion, Fin.exists_fin_succ]
          exact or_congr .rfl (mem_iUnion.symm.trans (Set.ext_iff.1 (hU' r hr) z))
        rw [mem_union z (⋃ j, g j '' {p | p.1 < -r}), h1, h2]
        simp only [mem_union, mem_ofPred_eq, lt_abs, iUnion_const, lt_neg (a := far + 2 + r)]
        tauto
      exists_mem_target := fun x hx => by
        obtain ⟨y, hy, h1⟩ := exists_mem_part hM t.isCut.symm hx (far + 3 / 2)
        refine ⟨y, hy, ?_⟩
        rw [Fin.exists_fin_succ, Fin.exists_fin_succ]
        rcases h1 with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
        · rcases lt_abs.1 h1 with h1 | h1
          · exact .inr (.inr (mem_iUnion.1 (hA'.ge h1)))
          · exact .inl (.inr (mem_iUnion.1 (hA.ge (lt_neg_of_lt_neg h1))))
        · exact .inl (.inl h1)
        · exact .inr (.inl h1) }
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨L, c, hL⟩ := hends.exists_isEmbedded ⟨(far + 1, u (.inl s, 0)), t.mem_outer
    ((lt_add_one _).trans_le (le_abs_self _))⟩
  have h1 : (fun j => (g j : _ → ℝ × Y)) = consEnd (fun p => t.exit ((1 - p.1)⁻¹ / 2, p.2))
      fun i p => (p.1 - far - 2, a i p.2) :=
    funext (Fin.cases rfl fun j => funext (hf j))
  have h2 : (fun j => (g' j : _ → ℝ × Y)) = consEnd (fun p => t.entry (-(1 + p.1)⁻¹ / 2, p.2))
      fun i p => (p.1 + far + 2, a i p.2) :=
    funext (Fin.cases rfl fun j => funext (hf' j))
  rw [h1, h2] at hL
  exact ⟨L, c, hL⟩

end FurtherProofs.MonopoleKnot
