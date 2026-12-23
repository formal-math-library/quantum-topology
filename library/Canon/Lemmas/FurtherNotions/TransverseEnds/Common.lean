/-
Several relative framed links pushed away from the boundary together.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Chain

/-!
# Several relative framed links, pushed away from the boundary together

Finitely many relative framed links with the same framed points which agree outside a closed set `B`
without framed points, such as the links of a skein triple, are pushed away from the boundary by one
map of the manifold, which moves no point of `B`.

## Main results

* `FurtherNotions.TransverseEnds.IsInwardPush.exists_common_push`: the common push.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {N K B : Set W} {P : ℝ × W → W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

variable [T2Space W]

/-- For small `w` the push moves no point of a compact set into a closed set `B` off the support of
the function `r`. -/
theorem exists_pos_forall_pushBy_notMem (hP : ContinuousOn P (Icc 0 1 ×ˢ univ))
    (hP0 : ∀ x, P (0, x) = x) {r : W → ℝ} (hr : Continuous r) {L : Set W} (hL : IsCompact L)
    (hrL : ∀ x ∈ L, r x ∈ Icc (0 : ℝ) 1) (hB : IsClosed B) (hrB : Disjoint (tsupport r) B) :
    ∃ ε > 0, ∀ w ∈ Ico 0 ε, ∀ x ∈ L \ B, w ≤ 1 → pushBy P w r x ∉ B := by
  have hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ (L ∩ tsupport r)) :=
    isCompact_Icc.prod (hL.inter_right (isClosed_tsupport r))
  have hF : ContinuousOn (fun q : ℝ × W => pushBy P q.1 r q.2)
      (Icc (0 : ℝ) 1 ×ˢ (L ∩ tsupport r)) :=
    hP.comp (((continuous_fst.mul (hr.comp continuous_snd)).prodMk continuous_snd).continuousOn)
      fun q hq => ⟨⟨mul_nonneg hq.1.1 (hrL _ hq.2.1).1,
        mul_le_one₀ hq.1.2 (hrL _ hq.2.1).1 (hrL _ hq.2.1).2⟩, mem_univ _⟩
  obtain ⟨ε, hε, hle⟩ := KRel.exists_pos_forall_le_of_isCompact
    (hC.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hC.isClosed hB) inter_subset_left)
    continuous_fst.continuousOn fun q hq => by
      refine lt_of_le_of_ne hq.1.1.1 fun h0 => ?_
      have h1 := hq.2
      rw [mem_preimage, ← h0, pushBy, zero_mul, hP0] at h1
      exact disjoint_left.1 hrB hq.1.2.2 h1
  refine ⟨ε, hε, fun w hw x hx hw1 hxB => ?_⟩
  by_cases hxr : x ∈ tsupport r
  · exact hw.2.not_ge (hle (w, x) ⟨⟨⟨hw.1, hw1⟩, hx.1, hxr⟩, hxB⟩)
  · rw [pushBy, image_eq_zero_of_notMem_tsupport hxr, mul_zero, hP0] at hxB
    exact hx.2 hxB

variable [IsManifold I ∞ W]

/-- **The common push.**  Let finitely many relative framed links with the same framed points agree
outside a closed set `B` that misses the framed points.  Then there is a map `Q` of the manifold
which fixes the points of `B` and of all annuli, sends no point of the links outside `B` into `B`,
and maps the links to relative framed links whose rectangles leave the boundary strictly inwards and
which are joined to the given links by smooth families. -/
theorem IsInwardPush.exists_common_push [FiniteDimensional ℝ E] (hP : IsInwardPush I N K P)
    (hξ : IsFramedPoints I N ξ) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {b : ∀ x, Fin (n x) → ℝ × ℝ → W} {a : ∀ x, Fin (m x) → ℝ × ℝ → W}
    (h : ∀ x, IsRelLinkParam I N ξ (b x) (a x)) (hB : IsClosed B)
    (hBξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ B)
    (hL : ∀ x y, (bandSet (b x) ∪ arcSet (a x)) \ B = (bandSet (b y) ∪ arcSet (a y)) \ B) :
    ∃ Q : W → W, (∀ p ∈ B, Q p = p) ∧ ∀ x,
      IsRelLinkParam I N ξ (b x) (fun j p => Q (a x j p)) ∧
      LeavesInwards I N (fun j p => Q (a x j p)) ∧
      Q '' (bandSet (b x) ∪ arcSet (a x)) = bandSet (b x) ∪ arcSet (fun j p => Q (a x j p)) ∧
      (∀ p ∈ (bandSet (b x) ∪ arcSet (a x)) \ B, Q p ∉ B) ∧
      JoinedThrough I N ξ (fun _ _ => True) (bandSet (b x) ∪ arcSet (a x))
        (Q '' (bandSet (b x) ∪ arcSet (a x))) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨x₀⟩⟩
  · exact ⟨id, fun _ _ => rfl, fun x => hι.elim x⟩
  set C : Set W := B ∪ ⋃ x, bandSet (b x) with hCdef
  have hC : IsClosed C :=
    hB.union (isClosed_iUnion_of_finite fun x => (isClosed_bandSet_and_notMem hξ (h x)).1)
  have hCξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ C := by
    rintro i t ht (hx | hx)
    · exact hBξ i t ht hx
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hx
      exact (isClosed_bandSet_and_notMem hξ (h x)).2 i t ht hx
  have hbC : ∀ x, Disjoint Cᶜ (bandSet (b x)) := fun x =>
    disjoint_compl_left.mono_right ((subset_iUnion (fun x => bandSet (b x)) x).trans
      subset_union_right)
  obtain ⟨r, hr₀⟩ := exists_growsAt_compl (h x₀) hC hCξ
  have hr : ∀ x, GrowsAt I Cᶜ (b x) (a x) univ r := fun x =>
    hr₀.of_inter_eq hξ (h x₀) hC.isOpen_compl hCξ (h x) (by
      have h1 : ∀ y, (bandSet (b y) ∪ arcSet (a y)) ∩ Cᶜ =
          ((bandSet (b y) ∪ arcSet (a y)) \ B) ∩ Cᶜ := fun y => by
        ext p
        exact ⟨fun hp => ⟨⟨hp.1, fun hpB => hp.2 (Or.inl hpB)⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
      rw [h1, h1, hL x₀ x])
  have hrC : ∀ p ∈ C, r p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport fun h => hr₀.tsupport_subset h hp
  have hrb : ∀ x, GrowsAt I (bandSet (b x))ᶜ (b x) (a x) univ r := fun x =>
    { hr x with tsupport_subset := (hr x).tsupport_subset.trans (hbC x).subset_compl_right }
  choose ε hε hin hpush using fun x => hP.exists_joinedThrough_pushBy (T := fun _ _ => True) hK
    (fun _ _ _ _ _ _ => trivial) (h x) (hrb x)
  choose ε' hε' hoff using fun x =>
    exists_pos_forall_pushBy_notMem hP.contMDiffOn.continuousOn hP.zero hr₀.contMDiff.continuous
      (L := bandSet (b x) ∪ arcSet (a x)) (by
        rw [bandSet_eq_iUnion, ← arcBandSet_eq_arcSet]
        exact (isCompact_iUnion fun i => (h x).1.isCompact_band i).union
          (isCompact_iUnion fun j => isCompact_bandRect.image_of_continuousOn
            ((h x).2.2.1 j).continuousOn)) (hr x).mem_Icc hB
      (disjoint_left.2 fun p hp hpB => hr₀.tsupport_subset hp (Or.inl hpB))
  obtain ⟨δ, hδ, hδε⟩ := NormalBand.exists_pos_forall_le (fun x => min (ε x) (ε' x / 2))
    fun x => lt_min (hε x).1 (half_pos (hε' x))
  have hδ1 : ∀ x, δ ∈ Ioc 0 (ε x) := fun x => ⟨hδ, (hδε x).trans (min_le_left _ _)⟩
  have hδ2 : ∀ x, δ ∈ Ico 0 (ε' x) := fun x =>
    ⟨hδ.le, ((hδε x).trans (min_le_right _ _)).trans_lt (half_lt_self (hε' x))⟩
  have hγI : ∀ x u, δ * Real.smoothTransition u ∈ Icc 0 (ε x) := fun x u =>
    ⟨mul_nonneg hδ.le (Real.smoothTransition.nonneg u),
      (mul_le_of_le_one_right hδ.le (Real.smoothTransition.le_one u)).trans (hδ1 x).2⟩
  refine ⟨pushBy P δ r, fun p hp => ?_, fun x => ⟨(hin x δ (hδ1 x)).1, (hin x δ (hδ1 x)).2,
    image_pushBy hP.zero fun p hp => (hrb x).apply_band_eq_zero hp, fun p hp => ?_, ?_⟩⟩
  · rw [pushBy, hrC p (Or.inl hp), mul_zero, hP.zero]
  · exact hoff x δ (hδ2 x) p hp ((hδ1 x).2.trans (hε x).2)
  · have h1 := hpush x (fun u => δ * Real.smoothTransition u)
      (contDiff_const.mul Real.smoothTransition.contDiff) (hγI x) fun _ _ _ => trivial
    beta_reduce at h1
    rwa [Real.smoothTransition.zero, Real.smoothTransition.one, mul_zero, mul_one,
      pushBy_zero hP.zero, image_id] at h1

end FurtherNotions.TransverseEnds
