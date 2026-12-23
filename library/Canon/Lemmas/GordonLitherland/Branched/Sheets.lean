/-
The two sheets of a branched double cover over the cut ball.
-/
import Canon.Lemmas.GordonLitherland.Branched.Cover
import Canon.Lemmas.GordonLitherland.Branched.CutBall

/-!
# The sheets over the cut ball

The cut ball is star-shaped, so a double cover of the ball branched along a pushed-in surface is
trivial over it: lifting the radii from the two points over the centre gives two sheets, which
stay continuous when the pushed surface, over which the cover has one point, is added.

## Main definitions

* `Knot.GordonLitherland.IsSheets F f π s`: `s 0` and `s 1` are the sheets.

## Main results

* `Knot.GordonLitherland.exists_isSheets`.
* `Knot.GordonLitherland.IsSheets.isOpen_sheet`: the sheets are open.
-/

open scoped Topology unitInterval
open Set Metric Filter

noncomputable section

namespace Knot.GordonLitherland

variable {M : Type*} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}

/-- The maps `s 0` and `s 1` are the two sheets of `π` over the cut ball, continued to the pushed
surface, where they agree. -/
structure IsSheets (F : Set E3) (f : E3 → ℝ) (π : M → E4) (s : Fin 2 → E4 → M) : Prop where
  /-- The sheets are continuous. -/
  continuousOn : ∀ i, ContinuousOn (s i) (cutBall F f ∪ branchSet F f)
  /-- They are sections. -/
  proj : ∀ i, ∀ y ∈ cutBall F f ∪ branchSet F f, π (s i y) = y
  /-- They agree on the pushed surface. -/
  eq_of_mem : ∀ y ∈ branchSet F f, ∀ i j, s i y = s j y
  /-- Over the cut ball they differ. -/
  ne_of_mem : ∀ y ∈ cutBall F f, s 0 y ≠ s 1 y
  /-- Over the cut ball they give every point. -/
  exists_eq : ∀ q, π q ∈ cutBall F f → ∃ i, q = s i (π q)

/-- The pushed surface is in the ball. -/
theorem IsDepth.branchSet_subset_closedBall (h : IsDepth F C f) :
    branchSet F f ⊆ closedBall 0 1 :=
  (branchSet_subset_cutSet fun _ hx => (h.mem_Ico hx).1).trans h.cutSet_subset_closedBall

/-- The cut ball misses the pushed surface. -/
theorem IsDepth.notMem_branchSet (h : IsDepth F C f) {y : E4} (hy : y ∈ cutBall F f) :
    y ∉ branchSet F f :=
  fun hb => hy.2 (branchSet_subset_cutSet (fun _ hx => (h.mem_Ico hx).1) hb)

/-- **The sheets.** -/
theorem exists_isSheets [CompactSpace M] (h : IsDepth F C f) (hF : IsCompact F)
    (hπ : IsBranchedCover (branchSet F f) π) : ∃ s, IsSheets F f π s := by
  classical
  have hUY : cutBall F f ⊆ closedBall (0 : E4) 1 \ branchSet F f :=
    fun y hy => ⟨hy.1, h.notMem_branchSet hy⟩
  have htwo := hπ.natCard_fiber 0 (hUY h.zero_mem_cutBall)
  obtain ⟨a, b, hab, -⟩ := Nat.card_eq_two_iff.1 htwo
  set p : Fin 2 → M := ![a.1, b.1] with hp
  have hp0 : ∀ i, π (p i) = 0 := fun i => by
    fin_cases i
    exacts [a.2, b.2]
  set Y : Set E4 := closedBall (0 : E4) 1 \ branchSet F f
  let H : C(I × ↥(cutBall F f), ↥Y) := ⟨fun q => ⟨(q.1 : ℝ) • (q.2 : E4),
    hUY ((starConvex_zero_iff.1 h.starConvex_cutBall) q.2.2 q.1.2.1 q.1.2.2)⟩, by fun_prop⟩
  let c : Fin 2 → C(↥(cutBall F f), ↥(π ⁻¹' Y)) := fun i => ContinuousMap.const _
    ⟨p i, by rw [mem_preimage, hp0]; exact hUY h.zero_mem_cutBall⟩
  have hH0 : ∀ i a, H (0, a) = Y.restrictPreimage π (c i a) := fun i a => Subtype.ext (by
    show ((0 : I) : ℝ) • (a : E4) = π (p i)
    rw [hp0]; simp)
  set ℓ := fun i => hπ.isCoveringMap.liftHomotopy H (c i) (hH0 i) with hℓ
  have hℓπ : ∀ i t y, π (ℓ i (t, y)).1 = (t : ℝ) • (y : E4) := fun i t y =>
    congrArg Subtype.val (congrFun (hπ.isCoveringMap.liftHomotopy_lifts H (c i) (hH0 i)) (t, y))
  have hsel : ∀ y : E4, y ∈ closedBall (0 : E4) 1 → ∃ q, π q = y := fun y hy => hπ.exists_eq hy
  choose sel hsel using hsel
  set s : Fin 2 → E4 → M := fun i y =>
    if hy : y ∈ cutBall F f then (ℓ i (1, ⟨y, hy⟩)).1
      else if hb : y ∈ closedBall (0 : E4) 1 then sel y hb else p i with hs
  have hsU : ∀ i y (hy : y ∈ cutBall F f), s i y = (ℓ i (1, ⟨y, hy⟩)).1 := fun i y hy => dif_pos hy
  have hsB : ∀ i y (hy : y ∈ branchSet F f),
      s i y = sel y (h.branchSet_subset_closedBall hy) := fun i y hy => by
    rw [hs]
    simp only
    rw [dif_neg fun hU => h.notMem_branchSet hU hy, dif_pos (h.branchSet_subset_closedBall hy)]
  have hproj : ∀ i, ∀ y ∈ cutBall F f ∪ branchSet F f, π (s i y) = y := fun i y hy => by
    rcases hy with hy | hy
    · rw [hsU i y hy, hℓπ]
      exact one_smul ℝ y
    · rw [hsB i y hy]
      exact hsel _ _
  have hne : ∀ y ∈ cutBall F f, s 0 y ≠ s 1 y := fun y hy he => by
    rw [hsU 0 y hy, hsU 1 y hy] at he
    have e := hπ.isCoveringMap.eq_of_comp_eq (g₁ := fun t : I => ℓ 0 (t, ⟨y, hy⟩))
      (g₂ := fun t => ℓ 1 (t, ⟨y, hy⟩)) (by fun_prop) (by fun_prop)
      (funext fun t => Subtype.ext ((hℓπ 0 t _).trans (hℓπ 1 t _).symm)) 1 (Subtype.ext he)
    have h0 := congrArg Subtype.val (congrFun e 0)
    simp only [hℓ, IsCoveringMap.liftHomotopy_zero] at h0
    exact hab (Subtype.ext h0)
  refine ⟨s, fun i => ?_, hproj, fun y hy i j => by rw [hsB i y hy, hsB j y hy], hne,
    fun q hq => ?_⟩
  · intro y hy
    rcases hy with hy | hy
    · refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := cutBall F f) ?_
        (mem_nhdsWithin.2 ⟨(cutSet F f)ᶜ, (h.isCompact_cutSet hF).isClosed.isOpen_compl, hy.2,
          fun z hz => hz.2.resolve_right fun hb =>
            hz.1 (branchSet_subset_cutSet (fun _ hx => (h.mem_Ico hx).1) hb)⟩)
      refine continuousOn_iff_continuous_domRestrict.2 ?_ y hy
      exact (continuous_subtype_val.comp ((ℓ i).continuous.comp
        (continuous_const.prodMk continuous_id))).congr fun z => (hsU i z.1 z.2).symm
    · refine hπ.tendsto_lift_of_mem (by rw [hproj i y (Or.inr hy)]; exact hy) ?_
      rw [hproj i y (Or.inr hy)]
      exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
        (eventually_nhdsWithin_of_forall fun z hz => (hproj i z hz).symm)
  · have hc := hπ.natCard_fiber _ (hUY hq)
    obtain ⟨a', b', hab', hall⟩ := Nat.card_eq_two_iff.1 hc
    have hmem : ∀ z : π ⁻¹' {π q}, z = a' ∨ z = b' := fun z => by
      have := hall ▸ mem_univ z
      simpa using this
    have h0 := hmem ⟨s 0 (π q), hproj 0 _ (Or.inl hq)⟩
    have h1 := hmem ⟨s 1 (π q), hproj 1 _ (Or.inl hq)⟩
    have h2 := hmem ⟨q, rfl⟩
    by_contra hno
    push Not at hno
    have hd := hne _ hq
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      first
        | exact hd (congrArg Subtype.val (h0.trans h1.symm))
        | exact hno 0 (congrArg Subtype.val (h2.trans h0.symm))
        | exact hno 1 (congrArg Subtype.val (h2.trans h1.symm))

namespace IsSheets

variable {s : Fin 2 → E4 → M}

/-- A sheet over a point of the cut ball determines its index. -/
theorem index_eq (hs : IsSheets F f π s) {y : E4} (hy : y ∈ cutBall F f) {i j : Fin 2}
    (h : s i y = s j y) : i = j := by
  have := hs.ne_of_mem y hy
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h this | exact absurd h.symm this

/-- **The sheets are open.** -/
theorem isOpen_sheet [T2Space M] (hs : IsSheets F f π s) (h : IsDepth F C f) (hF : IsCompact F)
    (hπ : IsBranchedCover (branchSet F f) π) (i : Fin 2) :
    IsOpen {q | π q ∈ cutBall F f ∧ q = s i (π q)} := by
  have e : {q | π q ∈ cutBall F f ∧ q = s i (π q)} =
      π ⁻¹' (cutSet F f)ᶜ ∩ (fun q => (q, s (i + 1) (π q))) ⁻¹' (diagonal M)ᶜ := by
    ext q
    constructor
    · rintro ⟨hq, he⟩
      refine ⟨hq.2, fun hd : q = s (i + 1) (π q) => ?_⟩
      have := hs.index_eq hq (he.symm.trans hd)
      fin_cases i <;> simp at this
    · rintro ⟨hq, hne⟩
      have hqU : π q ∈ cutBall F f := ⟨hπ.mem_closedBall q, hq⟩
      obtain ⟨j, hj⟩ := hs.exists_eq q hqU
      refine ⟨hqU, ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · exact hj
      · exact absurd (show q = s (i + 1) (π q) by
          rw [(by decide : ∀ a b : Fin 2, b ≠ a → a + 1 = b) i j hji]
          exact hj) hne
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage ?_
    ((h.isCompact_cutSet hF).isClosed.isOpen_compl.preimage hπ.continuous)
    isClosed_diagonal.isOpen_compl
  exact continuousOn_id.prodMk ((hs.continuousOn _).comp hπ.continuous.continuousOn
    fun q hq => Or.inl ⟨hπ.mem_closedBall q, hq⟩)

end IsSheets

end Knot.GordonLitherland
