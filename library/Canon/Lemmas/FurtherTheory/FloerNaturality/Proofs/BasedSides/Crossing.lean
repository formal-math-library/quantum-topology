/-
Sides in a frame through a given point.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.FrameUnique

/-!
# Sides in a frame through a given point

The field of a splitting is changed, away from a closed set without critical points, so that its
crossed points are dense. Through every crossed point outside a frame passes a side in the frame
which near that point is a level of the function.

## Main results

* `FurtherTheory.FloerNaturality.exists_dense_crossed_off`: dense crossed points;
* `FurtherTheory.FloerNaturality.IsFrame.exists_side_through`: the side through the point.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] {g f h : M → ℝ} {X Z : M → E3} {k : M → ℝ} {S A B : Set M} {w : M}

/-- A splitting has a field which is the given one on a closed set without critical points, has the
same cut and a dense set of crossed points. -/
theorem exists_dense_crossed_off (hs : IsSplitting f X h) (hf : IsMorseFunction (𝓡 3) f) {L : Set M}
    (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ L) (hhL : ∀ x, h x = 0 → x ∈ L) :
    ∃ Z ψ, IsSplitting f Z h ∧ EqOn Z X L ∧ IsFlowOf ψ Z ∧ Dense (IsFlowCut.crossed ψ h) := by
  set C := {q // IsCriticalPoint (𝓡 3) f q}
  have : Finite C := hf.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨i, e, he, hdis, heL⟩ := hf.exists_normalCharts hLc hL
  choose K hK hKc hKs using fun q : C =>
    exists_mem_nhds_isClosed_subset ((e q).open_source.mem_nhds (he q).2.1.mem_source)
  obtain ⟨Z, hZ, hZL, hlin⟩ := hs.pseudoGradient.exists_isLinearChart hf (fun q => (he q).2.1)
    hdis hKc hKs (fun q => mem_interior_iff_mem_nhds.2 (hK q)) heL
  have hcut : IsFlowCut Z h := ⟨hs.cut.contMDiff, fun x hx => by
    rw [hZL (hhL x hx)]; exact hs.cut.pos x hx⟩
  have hsZ : IsSplitting f Z h := ⟨hZ, hcut, hs.neg_iff⟩
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hZ.contMDiff_field
  refine ⟨Z, ψ, hsZ, hZL, hψ, ?_⟩
  choose r hr0 hr using fun q : C => exists_coordBox_subset
    (((e q).restr (interior (K q))).open_target.mem_nhds
      ((hlin q).map_center ▸ ((e q).restr (interior (K q))).map_source (hlin q).mem_source))
  let pt : C × Bool → M := fun j => ((e j.1).restr (interior (K j.1))).symm
    (((bif j.2 then 1 else -1) * r j.1) • EuclideanSpace.single
      (if i j.1 ≤ 1 then 0 else 2) 1)
  let γ : C × Bool ⊕ C → ℝ → M :=
    Sum.elim (fun j t => ψ t (pt j)) fun q _ => q.1
  have hγ : ∀ j, ∀ t ∈ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ j) t := by
    rintro (j | q) t -
    · exact ((hψ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)).contMDiffAt
    · exact contMDiffAt_const
  rw [← compl_compl (IsFlowCut.crossed ψ h), ← interior_eq_empty_iff_dense_compl]
  refine interior_eq_empty_of_subset_curves (I := 𝓡 3) (s := fun _ => univ) (γ := γ) (by simp) hγ
    fun x hx => ?_
  have hLy := hZ.isLyapunovFlow hf hψ
  obtain ⟨a, ha0, hal'⟩ := hLy.reverse.exists_tendsto x
  obtain ⟨b, hb0, hbl⟩ := hLy.exists_tendsto x
  have ha := hZ.eq_zero_iff.1 ha0
  have hb := hZ.eq_zero_iff.1 hb0
  have hal : Tendsto (fun t => ψ t x) atBot (𝓝 a) := by
    simpa [comp_def] using hal'.comp tendsto_neg_atBot_atTop
  by_cases hxc : IsCriticalPoint (𝓡 3) f x
  · exact mem_iUnion.2 ⟨.inr ⟨x, hxc⟩, 0, trivial, rfl⟩
  have key : ∀ (q : C) (d : ℝ), (d = 1 ∨ d = -1) →
      (∀ l : Fin 3, l ≠ (if i q ≤ 1 then 0 else 2) → morseSign (i q) l = d) →
      Tendsto (fun t => ψ (d * t) x) atTop (𝓝 q.1) → x ∈ ⋃ j, γ j '' univ := by
    intro q d hd hl hlim
    obtain ⟨t, σ, hσ, ht⟩ := (hlin q).exists_flow_eq_axis hψ hZ.contMDiff_field hd (hr0 q) (hr q)
      hl (fun h' : x = q.1 => hxc (h' ▸ q.2)) hlim
    refine mem_iUnion.2 ⟨.inl (q, decide (σ = 1)), -t, trivial, ?_⟩
    show ψ (-t) (pt _) = x
    rw [← hψ.neg_apply t x, ht]
    rcases hσ with rfl | rfl
    · simp [pt]
    · norm_num [pt]
  by_cases hlb : IsLowCritical f b
  · have hi : i ⟨b, hb⟩ ≤ 1 := by
      obtain ⟨hi3, -, A, hA⟩ := he ⟨b, hb⟩
      exact (isLowCritical_iff_le_one hb hi3 hA).1 hlb
    refine key ⟨b, hb⟩ 1 (.inl rfl) (fun l hl => ?_) (by simpa using hbl)
    rw [if_pos hi] at hl
    exact if_neg (by have := Fin.val_ne_of_ne hl; simp at this; omega)
  by_cases hla : IsLowCritical f a
  · refine absurd ((hcut.mem_crossed_iff hψ (hZ.eq_zero a ha) (hZ.eq_zero b hb) hal hbl).2
      ⟨(hs.neg_iff a ha).2 hla, ?_⟩) hx
    exact (hcut.ne_zero_of_field_eq_zero (hZ.eq_zero b hb)).lt_or_gt.resolve_left
      fun hn => hlb ((hs.neg_iff b hb).1 hn)
  · have hi : ¬i ⟨a, ha⟩ ≤ 1 := fun hi => by
      obtain ⟨hi3, -, A, hA⟩ := he ⟨a, ha⟩
      exact hla ((isLowCritical_iff_le_one ha hi3 hA).2 hi)
    refine key ⟨a, ha⟩ (-1) (.inr rfl) (fun l hl => ?_) ?_
    · rw [if_neg hi] at hl
      exact if_pos (by have := Fin.val_ne_of_ne hl; simp at this; omega)
    · exact (hal.comp tendsto_neg_atTop_atBot).congr fun t => by simp

/-- Through a crossed point outside a frame passes a side in it which near the point is cut out by
the function less its value there. -/
theorem IsFrame.exists_side_through (h : IsFrame g Z S A B w) (hfm : IsMorseFunction (𝓡 3) f)
    (hs : IsSplitting f X k) (hX : ∀ x ∈ S, X =ᶠ[𝓝 x] Z) {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    (hA : ∀ x ∈ A, x ≠ w → k x < 0) (hB : ∀ x ∈ B, x ≠ w → 0 < k x)
    (hw : k =ᶠ[𝓝 w] fun x => f x - f w) {p : M} (hp : p ∈ IsFlowCut.crossed φ k)
    (hpC : p ∉ A ∪ B) :
    ∃ k', IsSplitting f X k' ∧ IsFrameSide A B w f {x | k' x < 0} ∧
      k' =ᶠ[𝓝 p] fun x => f x - f p := by
  have hpX := hs.pseudoGradient
  have hpc : ¬IsCriticalPoint (𝓡 3) f p := fun hc =>
    hs.cut.field_ne_zero hpX.contMDiff_field hφ hp (hpX.eq_zero p hc)
  obtain ⟨l, hl, hlf⟩ := hpX.exists_isFlowCut_eq_sub hfm hpc
  have hlp : l p = 0 := hlf.eq_of_nhds.trans (sub_self _)
  have hkw : k w = 0 := hw.eq_of_nhds.trans (sub_self _)
  have hAinv := h.flow_mem_low hφ hpX.contMDiff_field hX
  have hBinv := h.flow_mem_high hφ hpX.contMDiff_field hX
  set D := IsFlowCut.crossed φ k
  set T₀ := IsFlowCut.crossTime φ k
  set T₁ := IsFlowCut.crossTime φ l
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hs.cut.contMDiffAt_crossTime hφ hx).1
  have hpE : p ∈ IsFlowCut.crossed φ l := ⟨0, by rwa [hφ.map_zero]⟩
  have hwD : w ∈ D := ⟨0, by rwa [hφ.map_zero]⟩
  have hT₁ : T₁ p = 0 := (hl.eq_zero_iff hφ hpE).1 hlp
  have hfootc : ∀ x ∈ D, ContinuousAt (fun x => φ (-T₀ x) x) x := fun x hx =>
    hφ.continuous.continuousAt.comp
      ((hs.cut.contMDiffAt_crossTime hφ hx).2.continuousAt.neg.prodMk continuousAt_id)
  set y₀ : M := φ (-T₀ p) p
  have hy₀E := hl.crossTime_flow hφ hpE (-T₀ p)
  have hy₀p : φ (-T₁ y₀) y₀ = p := by
    rw [show T₁ y₀ = T₁ p + -T₀ p from hy₀E.2, hT₁, zero_add, neg_neg, ← hφ.map_add,
      add_neg_cancel, hφ.map_zero]
  have hy₀w : y₀ ≠ w := fun e => hpC <| by
    have hpw : φ (T₀ p) w = p := by rw [← e]; exact hφ.apply_neg _ _
    rcases le_total 0 (T₀ p) with h0 | h0
    · exact .inr (hpw ▸ hBinv w h.mem_low.2 _ h0)
    · exact .inl (hpw ▸ hAinv w h.mem_low.1 _ h0)
  obtain ⟨G, hGy, hG, hGw⟩ := exists_mem_nhds_isClosed_subset (isOpen_compl_singleton.mem_nhds hy₀w)
  have hgood : ∀ᶠ y in 𝓝 y₀, y ∈ IsFlowCut.crossed φ l ∧ φ (-T₁ y) y ∉ A ∪ B ∧ y ∈ G := by
    have hc : ContinuousAt (fun y => φ (-T₁ y) y) y₀ := hφ.continuous.continuousAt.comp
      ((hl.contMDiffAt_crossTime hφ hy₀E.1).2.continuousAt.neg.prodMk continuousAt_id)
    filter_upwards [(hl.contMDiffAt_crossTime hφ hy₀E.1).1,
      hc.eventually ((h.isClosed_low.union h.isClosed_high).isOpen_compl.mem_nhds
        (x := φ (-T₁ y₀) y₀) (by rwa [hy₀p])), hGy] with y a b c using ⟨a, b, c⟩
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 hgood
  obtain ⟨η, hη0, hη1, hηI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) hWo.isClosed_compl (isClosed_singleton (x := y₀))
    (disjoint_singleton_right.2 fun h' => h' hyW)
  have hηW : ∀ y ∉ W, η =ᶠ[𝓝 y] fun _ => (0 : ℝ) := eventually_nhdsSet_iff_forall.1 hη0
  set v : M → ℝ := fun y => η y * -T₁ y
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v := fun y => by
    by_cases hy : y ∈ W
    · exact η.contMDiff.contMDiffAt.mul (hl.contMDiffAt_crossTime hφ (hW y hy).1).2.neg
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hηW y hy] with z hz
      simp [v, hz]
  obtain ⟨k₁, hk₁, hk₁D, hk₁v⟩ := exists_retimed_by hs.cut hφ hv
  have hzero : ∀ q, X q = 0 → k₁ q = k q := fun q hq => hk₁D q fun hqD =>
    hs.cut.field_ne_zero hpX.contMDiff_field hφ hqD hq
  have hk₁A : ∀ x ∈ A, x ≠ w → k₁ x < 0 := fun x hx hxw => by
    by_cases hxD : x ∈ D
    swap
    · rw [hk₁D x hxD]
      exact hA x hx hxw
    by_contra! h0
    have hT : T₀ x < 0 := by
      have := hA x hx hxw
      by_contra! hT
      rcases hT.eq_or_lt with hT | hT
      · exact this.ne ((hs.cut.eq_zero_iff hφ hxD).2 hT.symm)
      · exact this.asymm ((hs.cut.pos_iff hφ hxD).2 hT)
    have ht : v (φ (-T₀ x) x) ≤ T₀ x := h0.eq_or_lt.elim
      (fun he => ((hk₁v x hxD).2.1 he.symm).le) fun hlt => ((hk₁v x hxD).1.1 hlt).le
    set y := φ (-T₀ x) x
    have hyW' : y ∈ W := by_contra fun hy => by
      have : v y = 0 := by simp [v, (hηW y hy).self_of_nhds]
      linarith
    have hle : -T₁ y ≤ T₀ x := by
      refine le_trans ?_ ht
      have h1 : η y * -T₁ y < 0 := ht.trans_lt hT
      have h2 : -T₁ y < 0 := by
        by_contra! h3
        exact h1.not_ge (mul_nonneg (hηI y).1 h3)
      exact le_mul_of_le_one_left h2.le (hηI y).2
    refine (hW y hyW').2.1 (.inl ?_)
    have := hAinv x hx (-T₁ y - T₀ x) (sub_nonpos.2 hle)
    rwa [show x = φ (T₀ x) y from (hφ.apply_neg _ _).symm, ← hφ.map_add,
      show φ (T₀ x) y = x from hφ.apply_neg _ _, sub_add_cancel] at this
  have hk₁B : ∀ x ∈ B, x ≠ w → 0 < k₁ x := fun x hx hxw => by
    by_cases hxD : x ∈ D
    swap
    · rw [hk₁D x hxD]
      exact hB x hx hxw
    by_contra! h0
    have hT : 0 < T₀ x := (hs.cut.pos_iff hφ hxD).1 (hB x hx hxw)
    have ht : T₀ x ≤ v (φ (-T₀ x) x) := not_lt.1 fun hlt => h0.not_gt ((hk₁v x hxD).1.2 hlt)
    set y := φ (-T₀ x) x
    have hyW' : y ∈ W := by_contra fun hy => by
      have : v y = 0 := by simp [v, (hηW y hy).self_of_nhds]
      linarith
    have hle : T₀ x ≤ -T₁ y := by
      refine ht.trans ?_
      have h1 : 0 < η y * -T₁ y := hT.trans_le ht
      have h2 : 0 < -T₁ y := by
        by_contra! h3
        exact h1.not_ge (mul_nonpos_of_nonneg_of_nonpos (hηI y).1 h3)
      exact mul_le_of_le_one_left h2.le (hηI y).2
    refine (hW y hyW').2.1 (.inr ?_)
    have := hBinv x hx (-T₁ y - T₀ x) (sub_nonneg.2 hle)
    rwa [show x = φ (T₀ x) y from (hφ.apply_neg _ _).symm, ← hφ.map_add,
      show φ (T₀ x) y = x from hφ.apply_neg _ _, sub_add_cancel] at this
  have hfootw : φ (-T₀ w) w = w := by
    rw [show T₀ w = 0 from (hs.cut.eq_zero_iff hφ hwD).1 hkw, neg_zero, hφ.map_zero]
  have hnearw : ∀ᶠ x in 𝓝 w, (k₁ x < 0 ↔ f x < f w) := by
    filter_upwards [hDo.mem_nhds hwD, hw, (hfootc w hwD).eventually (hG.isOpen_compl.mem_nhds
      (x := φ (-T₀ w) w) (by rw [hfootw]; exact fun hm => hGw hm rfl))] with x hxD hxw hxG
    have h0 : v (φ (-T₀ x) x) = 0 := by
      have : φ (-T₀ x) x ∉ W := fun hm => hxG (hW _ hm).2.2
      simp [v, (hηW _ this).self_of_nhds]
    have h1 := hk₁v x hxD
    simp only [show v (φ (-IsFlowCut.crossTime φ k x) x) = 0 from h0] at h1
    rw [← hs.cut.pos_iff hφ hxD, eq_comm (a := (0 : ℝ)), ← hs.cut.eq_zero_iff hφ hxD, hxw] at h1
    rw [← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, h1.1, eq_comm (a := (0 : ℝ)), h1.2,
      sub_pos, sub_eq_zero, le_iff_lt_or_eq, eq_comm (a := f w)]
  have hnearp : ∀ᶠ x in 𝓝 p, (0 < k₁ x ↔ 0 < l x) ∧ (k₁ x = 0 ↔ l x = 0) := by
    filter_upwards [(hfootc p hp).eventually (eventually_nhdsSet_iff_forall.1 hη1 y₀ rfl),
      hDo.mem_nhds hp, (hl.contMDiffAt_crossTime hφ hpE).1] with x hx1 hxD hxE
    have e : v (φ (-T₀ x) x) = -(T₁ x + -T₀ x) := by
      simp only [v, hx1, one_mul]
      exact congrArg Neg.neg (hl.crossTime_flow hφ hxE _).2
    rw [(hk₁v x hxD).1, (hk₁v x hxD).2, hl.pos_iff hφ hxE, hl.eq_zero_iff hφ hxE]
    show (v (φ (-T₀ x) x) < T₀ x ↔ 0 < T₁ x) ∧ (v (φ (-T₀ x) x) = T₀ x ↔ T₁ x = 0)
    rw [e]
    constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  obtain ⟨k', hk', hsgn, he⟩ := exists_blend_sign hk₁ hl hφ hnearp
  have hs' : IsSplitting f X k' := ⟨hpX, hk', fun q hc => by
    rw [(hsgn q).1, hzero q (hpX.eq_zero q hc), hs.neg_iff q hc]⟩
  refine ⟨k', hs', .of_isSplitting hs' (fun x hx hxw => (hsgn x).1.2 (hk₁A x hx hxw))
    (fun x hx hxw => ?_) (hnearw.mono fun x hx => (hsgn x).1.trans hx), he.trans hlf⟩
  have := hk₁B x hx hxw
  exact lt_of_le_of_ne (not_lt.1 fun hlt => ((hsgn x).1.1 hlt).asymm this)
    fun h0 => this.ne' ((hsgn x).2.1 h0.symm)

end FurtherTheory.FloerNaturality

end
