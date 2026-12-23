/-
Existence and uniqueness of the sides in a frame.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Frame

/-!
# The sides in a frame are unique up to flows off it

Every Morse function with the germ of a frame has a side in it. The sides of one such function, or
of the members of a path of such functions, are moved into each other by flows which fix a
neighbourhood of the two sets of the frame.

## Main results

* `FurtherTheory.FloerNaturality.IsFrame.exists_isFrameSide`: existence;
* `FurtherTheory.FloerNaturality.IsFrame.isFlowMovableOff`: one function;
* `FurtherTheory.FloerNaturality.IsFrame.isFlowMovableOff_of_path`: a path.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] {g f : M → ℝ} {X Z : M → E3} {k k' : M → ℝ} {S A B U V : Set M}
  {w : M}

omit [T2Space M] [CompactSpace M] in
/-- A splitting with the two sets of a frame on its sides which has near the common point the signs
of a level of the function cuts out a side in the frame. -/
theorem IsFrameSide.of_isSplitting (hs : IsSplitting f X k) (hA : ∀ x ∈ A, x ≠ w → k x < 0)
    (hB : ∀ x ∈ B, x ≠ w → 0 < k x) (hw : ∀ᶠ x in 𝓝 w, (k x < 0 ↔ f x < f w)) :
    IsFrameSide A B w f {x | k x < 0} := by
  refine ⟨⟨X, k, hs, rfl⟩, hA, fun x hx hxw hcl => ?_, hw⟩
  have : closure {x | k x < 0} ⊆ {x | k x ≤ 0} := closure_minimal (fun y (hy : k y < 0) => hy.le)
    (isClosed_le hs.cut.contMDiff.continuous continuous_const)
  exact (hB x hx hxw).not_ge (this hcl)

namespace IsFrame

/-- The seam has a compact neighbourhood on which two fields are the given one and the function has
no critical point. -/
theorem exists_compact_seam (h : IsFrame g Z S A B w) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) {Y : M → E3} (hX : ∀ x ∈ S, X =ᶠ[𝓝 x] Z)
    (hY : ∀ x ∈ S, Y =ᶠ[𝓝 x] Z) :
    ∃ K, IsCompact K ∧ S ⊆ interior K ∧ (∀ x ∈ K, X x = Z x ∧ Y x = Z x) ∧
      ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ K := by
  set O : Set M := {x | ∀ᶠ y in 𝓝 x, X y = Z y ∧ Y y = Z y} ∩
    {x | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x)}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds.inter
    (isOpen_lt continuous_const (continuous_differential_apply h.contMDiff_field hfm.1))
  obtain ⟨K, hK, hSK, hKO⟩ := exists_compact_between h.isClosed_seam.isCompact hO fun x hx =>
    ⟨(hX x hx).and (hY x hx), h.pos_of_eq hf hx⟩
  refine ⟨K, hK, hSK, fun x hx => (hKO hx).1.self_of_nhds, fun p hp hpK => ?_⟩
  have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) f p (Z p) = 0 := DFunLike.congr_fun hp.2 (Z p)
  exact (show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f p (Z p) from (hKO hpK).2).ne' h0

/-- Every Morse function with the germ of a frame has a side in it. -/
theorem exists_isFrameSide (h : IsFrame g Z S A B w) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) : ∃ U, IsFrameSide A B w f U := by
  obtain ⟨X, hX⟩ := hfm.exists_isPseudoGradient
  obtain ⟨Y, hY, hYS, -⟩ := h.exists_seamField hfm hf hX isClosed_empty (empty_disjoint _)
  obtain ⟨K, hK, hSK, hKY, hKc⟩ := h.exists_compact_seam hfm hf hYS hYS
  obtain ⟨Y', Y'', hY', -, hYK, -, hno⟩ := hY.exists_segment_hasNoConnection hY hfm hK.isClosed hKc
  have hno₀ := hno 0 (left_mem_Icc.2 zero_le_one)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hno₀
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hY'.contMDiff_field
  obtain ⟨k, hk⟩ := hY'.exists_isSplitting hfm hφ (hno₀ φ hφ)
  obtain ⟨k', hk', hA, hB, hw⟩ := h.exists_cut hfm hf hk fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds (hSK hx)] with y hy
    rw [hYK (interior_subset hy), (hKY y (interior_subset hy)).1]
  exact ⟨_, .of_isSplitting hk' hA hB (hw.mono fun x hx => by rw [hx, sub_neg])⟩

/-- Two splittings with one field which cut out sides in a frame are moved into each other off
it. -/
theorem isFlowMovableOff_of_isSplitting (h : IsFrame g Z S A B w) (hfm : IsMorseFunction (𝓡 3) f)
    (hs : IsSplitting f X k) (hs' : IsSplitting f X k')
    (hA : ∀ x ∈ A, x ≠ w → k x < 0) (hB : ∀ x ∈ B, x ≠ w → 0 < k x)
    (hw : k =ᶠ[𝓝 w] fun x => f x - f w)
    (hA' : ∀ x ∈ A, x ≠ w → k' x < 0) (hB' : ∀ x ∈ B, x ≠ w → 0 < k' x)
    (hw' : k' =ᶠ[𝓝 w] fun x => f x - f w) :
    IsFlowMovableOff 3 (A ∪ B) {x | k x < 0} {x | k' x < 0} := by
  have hp := hs.pseudoGradient
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hp.contMDiff_field
  have hψ := hp.isLyapunovFlow hfm hφ
  refine isFlowMovableOff_of_forall hp.contMDiff_field hφ (fun x => ?_)
    (fun x => hψ.exists_tendsto x) hs.cut hs'.cut (fun p hp0 => ?_)
    (h.isClosed_low.union h.isClosed_high) fun x hx => ?_
  · obtain ⟨a, ha, hal⟩ := hψ.reverse.exists_tendsto x
    exact ⟨a, ha, by simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop⟩
  · have hc := hp.eq_zero_iff.1 hp0
    rw [hs.neg_iff p hc, hs'.neg_iff p hc]
  · by_cases hxw : x = w
    · subst hxw
      exact .inr (.inr ⟨hw.eq_of_nhds.trans (sub_self _), hw'.trans hw.symm⟩)
    · exact hx.elim (fun hx => .inl ⟨hA x hx hxw, hA' x hx hxw⟩)
        fun hx => .inr (.inl ⟨hB x hx hxw, hB' x hx hxw⟩)

/-- The sides in a frame of one Morse function are moved into each other off it. -/
theorem isFlowMovableOff (h : IsFrame g Z S A B w) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) (hU : IsFrameSide A B w f U) (hV : IsFrameSide A B w f V) :
    IsFlowMovableOff 3 (A ∪ B) U V := by
  obtain ⟨X, k₀, hs₀, hXS, rfl, hA₀, hB₀, hw₀⟩ := hU.exists_isSplitting h hfm hf
  obtain ⟨Y, k₁, hs₁, hYS, rfl, hA₁, hB₁, hw₁⟩ := hV.exists_isSplitting h hfm hf
  obtain ⟨K, hK, hSK, hKZ, hKc⟩ := h.exists_compact_seam hfm hf hXS hYS
  set L : Set M := {x | k₀ x = 0} ∪ {x | k₁ x = 0} ∪ K
  have hLc : IsClosed L := ((isClosed_eq hs₀.cut.contMDiff.continuous continuous_const).union
    (isClosed_eq hs₁.cut.contMDiff.continuous continuous_const)).union hK.isClosed
  have hL : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ L := by
    rintro p hp ((h | h) | h)
    · exact hs₀.cut.ne_zero_of_field_eq_zero (hs₀.pseudoGradient.eq_zero p hp) h
    · exact hs₁.cut.ne_zero_of_field_eq_zero (hs₁.pseudoGradient.eq_zero p hp) h
    · exact hKc p hp h
  obtain ⟨X', Y', hX', hY', hXL, hYL, hno⟩ :=
    hs₀.pseudoGradient.exists_segment_hasNoConnection hs₁.pseudoGradient hfm hLc hL
  set V : ℝ → M → E3 := fun u x => (1 - u) • X' x + u • Y' x with hVdef
  have hV : ∀ u ∈ Icc (0 : ℝ) 1, IsPseudoGradient f (V u) := fun u hu =>
    hX'.convexComb hY' hu.1 hu.2
  have hVS : ∀ u, ∀ x ∈ S, V u =ᶠ[𝓝 x] Z := fun u x hx => by
    filter_upwards [isOpen_interior.mem_nhds (hSK hx)] with y hy
    have hyK := interior_subset hy
    simp only [V]
    rw [hXL (.inr hyK), hYL (.inr hyK), (hKZ y hyK).1, (hKZ y hyK).2]
    module
  have hcont := continuous_segment_field hX'.contMDiff_field hY'.contMDiff_field
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : M → ℝ, (∀ x ∈ A, x ≠ w → k x < 0) ∧
      (∀ x ∈ B, x ≠ w → 0 < k x) ∧ (k =ᶠ[𝓝 w] fun x => f x - f w) ∧
      ∀ᶠ v in 𝓝[Icc 0 1] u, IsSplitting f (V v) k := by
    intro u hu
    obtain ⟨φ, hφ⟩ := exists_isFlowOf (hV u hu).contMDiff_field
    obtain ⟨k, hk⟩ := (hV u hu).exists_isSplitting hfm hφ (hno u hu φ hφ)
    obtain ⟨k', hk', hA, hB, hw⟩ := h.exists_cut hfm hf hk (hVS u)
    refine ⟨k', hA, hB, hw, ?_⟩
    have hc : Continuous fun q : ℝ × M => differential (𝓡 3) 𝓘(ℝ, ℝ) k' q.2 (V q.1 q.2) :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
        ((hk'.cut.contMDiff.continuous_tangentMap (by simp)).comp hcont)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hk'.cut.eventually_of_continuous (V := V) hc),
      self_mem_nhdsWithin] with v hcut hv using ⟨hV v hv, hcut, hk'.neg_iff⟩
  set P : ℝ → Prop := fun u => ∀ k, IsSplitting f (V u) k → (∀ x ∈ A, x ≠ w → k x < 0) →
    (∀ x ∈ B, x ≠ w → 0 < k x) → (k =ᶠ[𝓝 w] fun x => f x - f w) →
    IsFlowMovableOff 3 (A ∪ B) {x | k₀ x < 0} {x | k x < 0}
  choose! k hkA hkB hkw hk using hnear
  have hP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝[Icc 0 1] u, (P u → P v) ∧ (P v → P u) := by
    intro u hu
    have hku := (hk u hu).self_of_nhdsWithin hu
    filter_upwards [hk u hu] with v hv
    exact ⟨fun hPu l hl hlA hlB hlw => (hPu _ hku (hkA u hu) (hkB u hu) (hkw u hu)).trans
        (h.isFlowMovableOff_of_isSplitting hfm hv hl (hkA u hu) (hkB u hu) (hkw u hu) hlA hlB hlw),
      fun hPv l hl hlA hlB hlw => (hPv _ hv (hkA u hu) (hkB u hu) (hkw u hu)).trans
        (h.isFlowMovableOff_of_isSplitting hfm hku hl (hkA u hu) (hkB u hu) (hkw u hu)
          hlA hlB hlw)⟩
  have hs₀' : IsSplitting f (V 0) k₀ := by
    simp only [V, sub_zero, one_smul, zero_smul, add_zero]
    exact ⟨hX', ⟨hs₀.cut.contMDiff, fun x hx => by
      rw [hXL (.inl (.inl hx))]
      exact hs₀.cut.pos x hx⟩, hs₀.neg_iff⟩
  have hs₁' : IsSplitting f (V 1) k₁ := by
    simp only [V, sub_self, zero_smul, one_smul, zero_add]
    exact ⟨hY', ⟨hs₁.cut.contMDiff, fun x hx => by
      rw [hYL (.inl (.inr hx))]
      exact hs₁.cut.pos x hx⟩, hs₁.neg_iff⟩
  have h0 : P 0 := fun l hl hlA hlB hlw =>
    h.isFlowMovableOff_of_isSplitting hfm hs₀' hl hA₀ hB₀ hw₀ hlA hlB hlw
  exact (isPreconnected_Icc.induction₂' (fun u v => P u → P v)
    (fun u hu => hP u hu) (fun u v w _ _ _ a b => b ∘ a) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)) h0 k₁ hs₁' hA₁ hB₁ hw₁

/-- Along a path of Morse functions with the germ of a frame the sides in it are moved into each
other off it. -/
theorem isFlowMovableOff_of_path (h : IsFrame g Z S A B w) {F : ℝ → M → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hm : ∀ t ∈ s, IsMorseFunction (𝓡 3) (F t)) (hg : ∀ t ∈ s, ∀ x ∈ A ∪ B, F t =ᶠ[𝓝 x] g)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hU : IsFrameSide A B w (F a) U)
    (hV : IsFrameSide A B w (F b) V) : IsFlowMovableOff 3 (A ∪ B) U V := by
  let P : ℝ → ℝ → Prop := fun a b => ∀ U V, IsFrameSide A B w (F a) U → IsFrameSide A B w (F b) V →
    IsFlowMovableOff 3 (A ∪ B) U V
  suffices hP : P a b from hP U V hU hV
  refine hs.induction₂' P (fun x hx => ?_) (fun x y z _ hy _ hxy hyz => ?_) ha hb
  · obtain ⟨W, hW⟩ := h.exists_isFrameSide (hm x hx) (hg x hx)
    filter_upwards [(hW.isSplittingSet.eventually_of_contMDiff hF (hm x hx)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hys
    have hwy : F x =ᶠ[𝓝 w] F y := (hg x hx w (.inl h.mem_low.1)).trans
      (hg y hys w (.inl h.mem_low.1)).symm
    have hWy : IsFrameSide A B w (F y) W := ⟨hy, hW.mem_of_low, hW.notMem_of_high, by
      filter_upwards [hW.mem_iff, hwy] with z h1 h2
      rw [h1, h2, hwy.eq_of_nhds]⟩
    have hx' := fun U (hU : IsFrameSide A B w (F x) U) => h.isFlowMovableOff (hm x hx) (hg x hx) hU hW
    have hy' := fun V (hV : IsFrameSide A B w (F y) V) =>
      h.isFlowMovableOff (hm y hys) (hg y hys) hWy hV
    exact ⟨fun U V hU hV => (hx' U hU).trans (hy' V hV),
      fun U V hU hV => ((hx' V hV).trans (hy' U hU)).symm⟩
  · obtain ⟨W, hW⟩ := h.exists_isFrameSide (hm y hy) (hg y hy)
    exact fun U V hU hV => (hxy U W hU hW).trans (hyz W V hW hV)

end IsFrame

end FurtherTheory.FloerNaturality

end
