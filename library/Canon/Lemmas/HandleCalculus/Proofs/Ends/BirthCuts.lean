/-
Cuts for a birth on a manifold with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Family
import Canon.Lemmas.HandleCalculus.Proofs.Ends.FieldNodes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.GenericPoint

/-!
# Cuts for births

On a manifold with standard ends a standard cut stays standard under the flow, under changes
keeping its signs off a compact set, and after it is bounded away from zero near the ends.  So
the generic points of a node are dense and lie below, above or on such cuts, which near the point
are the function less its value there.

## Main results

* `HandleCalculus.Ends.IsStdCut.comp_flow`: a moved standard cut is standard;
* `HandleCalculus.Ends.IsStdCut.exists_bounded`: a cut with the same signs, bounded away from
  zero near the ends;
* `HandleCalculus.Ends.IsGradient.dense_setOf_crossed`: the generic points are dense;
* `HandleCalculus.Ends.IsGradient.exists_cuts_through`: the cuts at a generic point.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

section Cuts

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {E : Ends n M} {h k : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}
  {φ : ℝ → M → M}

/-- A cut with the signs of a standard one off a compact set is standard. -/
theorem IsStdCut.of_signs (hh : E.IsStdCut h) {K : Set M} (hK : IsCompact K)
    (heq : ∀ x ∉ K, (k x < 0 ↔ h x < 0) ∧ (k x = 0 ↔ h x = 0)) : E.IsStdCut k where
  pos := by
    filter_upwards [hh.pos, mem_inf_of_left hK.compl_mem_cocompact] with x hx hxK
    exact lt_of_le_of_ne (not_lt.1 fun h0 => hx.not_gt ((heq x hxK).1.1 h0))
      fun h0 => hx.ne' ((heq x hxK).2.1 h0.symm)
  neg := by
    filter_upwards [hh.neg, mem_inf_of_left hK.compl_mem_cocompact] with x hx hxK
    exact (heq x hxK).1.2 hx

/-- A standard cut moved by a flow is standard: the orbit segments from its level fill a compact
set. -/
theorem IsStdCut.comp_flow (hh : E.IsStdCut h) (hc : Continuous h) (hφ : IsFlowOf φ X) (t : ℝ) :
    E.IsStdCut fun x => h (φ t x) := by
  set S : Set M := (fun q : ℝ × M => φ q.1 q.2) '' (Icc (-|t|) |t| ×ˢ {x | h x = 0})
  have hS : IsCompact S := (isCompact_Icc.prod (hh.isCompact_level hc)).image hφ.continuous
  refine hh.of_signs hS fun x hx => ?_
  have hne : ∀ s ∈ uIcc 0 t, h (φ s x) ≠ 0 := fun s hs h0 =>
    hx ⟨(-s, φ s x), ⟨abs_le.1 (by
      rw [abs_neg]; simpa using abs_sub_left_of_mem_uIcc hs), h0⟩, hφ.neg_apply s x⟩
  have h00 : h x ≠ 0 := by simpa [hφ.map_zero] using hne 0 left_mem_uIcc
  have ht0 : h (φ t x) ≠ 0 := hne t right_mem_uIcc
  have hcon : Continuous fun s => h (φ s x) :=
    hc.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hno : (0 : ℝ) ∉ uIcc (h x) (h (φ t x)) := fun h0 => by
    have h0' : (0 : ℝ) ∈ uIcc (h (φ 0 x)) (h (φ t x)) := by rwa [hφ.map_zero]
    obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hcon.continuousOn h0'
    exact hne s hs hs0
  refine ⟨⟨fun hlt => ?_, fun hlt => ?_⟩, iff_of_false ht0 h00⟩
  · exact h00.lt_or_gt.resolve_right fun hgt => hno (mem_uIcc.2 (.inr ⟨hlt.le, hgt.le⟩))
  · exact ht0.lt_or_gt.resolve_right fun hgt => hno (mem_uIcc.2 (.inl ⟨hlt.le, hgt.le⟩))

/-- A standard cut is changed off a given compact set so as to be bounded away from zero near the
ends, keeping its signs; small shifts of the new cut are standard. -/
theorem IsStdCut.exists_bounded [T2Space M] [SigmaCompactSpace M] (hs : E.IsStdCut h)
    (hh : IsFlowCut X h) (p : M) :
    ∃ h', IsFlowCut X h' ∧ E.IsStdCut h' ∧
      (∀ x, (h' x < 0 ↔ h x < 0) ∧ (h' x = 0 ↔ h x = 0)) ∧ h' =ᶠ[𝓝 p] h ∧
      (∀ᶠ x in cocompact M, 1 ≤ |h' x|) ∧
      ∀ c : ℝ, |c| < 1 → E.IsStdCut fun x => h' x + c := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  have hc := hh.contMDiff.continuous
  obtain ⟨D, hD, hLD⟩ := exists_compact_superset
    ((hs.isCompact_level hc).union (isCompact_singleton (x := p)))
  obtain ⟨G, hG, hDG⟩ := exists_compact_superset hD
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl hD.isClosed
    (disjoint_left.2 fun y hy hy' => hy (hDG hy'))
  set h' : M → ℝ := fun x => h x + (1 - χ x) / h x
  have hloc : ∀ x ∈ interior D, h' =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    simp [h', hχ1 (interior_subset hy)]
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h' := fun x => by
    by_cases hx : h x = 0
    · exact hh.contMDiff.contMDiffAt.congr_of_eventuallyEq (hloc x (hLD (.inl hx)))
    · exact hh.contMDiff.contMDiffAt.add
        ((contMDiffAt_const.sub χ.contMDiff.contMDiffAt).div₀ hh.contMDiff.contMDiffAt hx)
  have hsign : ∀ x, (h' x < 0 ↔ h x < 0) ∧ (h' x = 0 ↔ h x = 0) := fun x => by
    have hw : 0 ≤ 1 - χ x := sub_nonneg.2 (hχI x).2
    rcases lt_trichotomy (h x) 0 with hl | he | hg
    · have : h' x < 0 := by
        have := div_nonpos_of_nonneg_of_nonpos hw hl.le
        show h x + _ < 0
        linarith
      simp [this, this.ne, hl, hl.ne]
    · simp [h', he]
    · have : 0 < h' x := by
        have := div_nonneg hw hg.le
        show 0 < h x + _
        linarith
      simp [this.ne', this.not_gt, hg.ne', hg.not_gt]
  have hbd : ∀ᶠ x in cocompact M, 1 ≤ |h' x| := by
    filter_upwards [hG.compl_mem_cocompact] with x hx
    have hχx : χ x = 0 := hχ0 fun hi => hx (interior_subset hi)
    have hx0 : h x ≠ 0 := fun h0 => hx (interior_subset (hDG (interior_subset (hLD (.inl h0)))))
    have e : h' x * h x = h x ^ 2 + 1 := by
      simp only [h', hχx]
      field_simp
      ring
    have he : |h' x| * |h x| = |h x| ^ 2 + 1 := by rw [← abs_mul, e, abs_of_pos (by positivity), sq_abs]
    nlinarith [sq_nonneg (|h x| - 1), abs_pos.2 hx0]
  have hstd : E.IsStdCut h' := hs.of_signs isCompact_empty fun x _ => hsign x
  refine ⟨h', ⟨hsm, fun x hx => ?_⟩, hstd, hsign, hloc p (hLD (.inr rfl)), hbd,
    fun c hc' => ⟨?_, ?_⟩⟩
  · have hx0 := (hsign x).2.1 hx
    rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) h' x = differential (𝓡 n) 𝓘(ℝ, ℝ) h x from
      (hloc x (hLD (.inl hx0))).mfderiv_eq]
    exact hh.pos x hx0
  · filter_upwards [hstd.pos, hbd.filter_mono inf_le_left] with x hx hb
    rw [abs_of_pos hx] at hb
    linarith [neg_abs_le c]
  · filter_upwards [hstd.neg, hbd.filter_mono inf_le_left] with x hx hb
    rw [abs_of_neg hx] at hb
    linarith [le_abs_self c]

end Cuts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {E : Ends 4 M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}

namespace IsGradient

/-- The crossed points whose orbit does not end at a zero of index two are dense. -/
theorem dense_setOf_crossed (hX : E.IsGradient f X) (hf : E.IsMorse f) (hN : IsFieldNode X φ N)
    (hs : E.IsStdCut N.cut) :
    Dense {x | x ∈ IsFlowCut.crossed φ N.cut ∧
      ∀ p, IsLinearZero X p 2 → ¬Tendsto (fun t => φ t x) atTop (𝓝 p)} := by
  refine dense_setOf_crossed_of_limits hN (hX.finite_setOf_eq_zero hf) fun x hlo hhi =>
    (hX.mem_crossed_iff hf hN.isFlow hN.isFlowCut hs x).2 ⟨fun a ha hta => ?_, fun b hb htb => ?_⟩
  · obtain ⟨i, hi⟩ := hN.isLinearZero a ha
    exact (hN.neg_iff a i hi).2 (by_contra fun h => hlo a i hi (by omega) hta)
  · obtain ⟨i, hi⟩ := hN.isLinearZero b hb
    exact (hN.isFlowCut.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun h =>
      hhi b i hi (by have := (hN.neg_iff b i hi).1 h; omega) htb

/-- A crossed point is below, above, or on standard cuts dividing the zeros as that of the node
does, bounded away from zero near the ends; the one through it is near it the function less its
value there. -/
theorem exists_cuts_through [SigmaCompactSpace M] (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) {p : M}
    (hp : p ∈ IsFlowCut.crossed φ N.cut) {P : (M → ℝ) → Prop}
    (hP : (∀ h : M → ℝ, h p < 0 → P h) ∨ (∀ h : M → ℝ, 0 < h p → P h) ∨
      ∀ h : M → ℝ, (h =ᶠ[𝓝 p] fun x => f x - f p) → P h) :
    ∃ h, IsFlowCut X h ∧ E.IsStdCut h ∧ (∀ q, X q = 0 → (h q < 0 ↔ N.cut q < 0)) ∧
      (∀ᶠ x in cocompact M, 1 ≤ |h x|) ∧ (∀ c : ℝ, |c| < 1 → E.IsStdCut fun x => h x + c) ∧
      P h := by
  have hφ := hN.isFlow
  have hcut := hN.isFlowCut
  have h0 := IsFlowCut.apply_crossTime hp
  set t₀ := -IsFlowCut.crossTime φ N.cut p
  suffices ∃ h, IsFlowCut X h ∧ E.IsStdCut h ∧ (∀ q, X q = 0 → (h q < 0 ↔ N.cut q < 0)) ∧
      ∀ h', (h' =ᶠ[𝓝 p] h) → P h' by
    obtain ⟨h, hh, hhs, hz, hPh⟩ := this
    obtain ⟨h', hh', hhs', hsgn, he, hb, hc⟩ := hhs.exists_bounded hh p
    exact ⟨h', hh', hhs', fun q hq => (hsgn q).1.trans (hz q hq), hb, hc, hPh h' he⟩
  have hz : ∀ t q, X q = 0 → (N.cut (φ t q) < 0 ↔ N.cut q < 0) := fun t q hq => by
    rw [hφ.eq_self_of_field_eq_zero hN.contMDiff_field hq]
  have hmoved : ∀ t, IsFlowCut X (fun x => N.cut (φ t x)) ∧ E.IsStdCut fun x => N.cut (φ t x) :=
    fun t => ⟨hcut.comp_flow hφ t, hs.comp_flow hcut.contMDiff.continuous hφ t⟩
  rcases hP with hP | hP | hP
  · refine ⟨_, (hmoved (t₀ - 1)).1, (hmoved _).2, hz _, fun h' he => hP _ ?_⟩
    rw [he.eq_of_nhds]
    by_contra! hge
    exact (hcut.pos_of_lt hφ hge (show t₀ - 1 < t₀ by linarith)).ne' h0
  · refine ⟨_, (hmoved (t₀ + 1)).1, (hmoved _).2, hz _, fun h' he => hP _ ?_⟩
    rw [he.eq_of_nhds]
    exact hcut.pos_of_lt hφ h0.ge (by linarith)
  · obtain ⟨h, hh, hzh, ⟨t, K, hK, hKs⟩, he⟩ :=
      hN.exists_cut_eq_sub_of_finite hf.isMorse.1 hX.pseudo hf.finite_setOf_isCriticalPoint hp
    exact ⟨h, hh, (hmoved t).2.of_signs hK hKs, hzh, fun h' he' => hP _ (he'.trans he)⟩

end IsGradient

end Ends

end HandleCalculus

end
