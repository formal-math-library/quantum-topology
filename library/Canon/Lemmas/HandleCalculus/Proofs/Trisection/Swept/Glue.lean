/-
The node of a swept middle piece.
-/
import Canon.Lemmas.HandleCalculus.Model.MorseHeight
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.FieldBoxes
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Faces
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Glued.Correction
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Glued.Field
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Glued.Function
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Patching.Global
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.Straight
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.GlueFaces
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Ways
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex

/-!
# The node of a swept middle piece

Let a sweep of the side of the first piece on the boundary of the model of the middle piece of a
trisection be given.  Morse heights on the outer models and the sweep, corrected at the surface,
are raised by one field which is linear in the boxes, so some straight walls cut out the trisection
as the pieces of a Morse function, and the boxes carry their sides to the tubes of the sweep in
the level of the wall between the first two pieces.

## Main results

* `HandleCalculus.Trisect.exists_sweptNode`: the function, the field, the walls and the node.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

open PieceSplitting

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- The signs of a sweep on the boundary are those of the two faces. -/
theorem face_iff_of_sweep (hT : IsTrisection g k T) {f : Fin 3 → E4 → M}
    (hf : HasPieceMaps T k f) {U : Set (boundary (k 1)).carrier}
    (hU : U = interior ((f 1 ∘ incl) ⁻¹' T 0)) {h : E4 → ℝ} (hneg : ∀ y, h (incl y) < 0 ↔ y ∈ U)
    (hzero : ∀ y, h (incl y) = 0 ↔ y ∈ frontier U) {q : E4}
    (hq : q ∈ frontier (Trisection.model (k 1))) :
    (f 1 q ∈ T 0 ↔ h q ≤ 0) ∧ (f 1 q ∈ T 2 ↔ 0 ≤ h q) := by
  obtain ⟨y, rfl⟩ : q ∈ range (incl (k := k 1)) := by rwa [range_incl]
  have hsp := hT.isSmoothHeegaardSplitting_faces (hf.continuousOn 1) (hf.injOn 1) (hf.image_eq 1)
    (hf.isLocalDiffeomorphOn 1) (hf.corner 1)
  set A := (f 1 ∘ incl (k := k 1)) ⁻¹' T 0
  have hB : (f 1 ∘ incl (k := k 1)) ⁻¹' T ((1 : Fin 3) + 1) = (f 1 ∘ incl (k := k 1)) ⁻¹' T 2 := rfl
  have hA' : (f 1 ∘ incl (k := k 1)) ⁻¹' T ((1 : Fin 3) + 2) = A := rfl
  rw [hA', hB] at hsp
  obtain ⟨G, hG, hGi, hGA⟩ := hsp.isSmoothHandlebody_fst
  have hGc : ∀ z ∈ Manifold3.smoothHandlebody g, ContinuousAt G z := fun z hz =>
    (hG ⟨z, hz⟩).contMDiffAt.continuousAt
  have hAcl : IsClosed A := by
    rw [← hGA]
    exact ((Manifold3.isCompact_smoothHandlebody g).image_of_continuousOn fun z hz =>
      (hGc z hz).continuousWithinAt).isClosed
  have hclA : closure (interior A) = A := by
    refine subset_antisymm (closure_minimal interior_subset hAcl) ?_
    rw [← hGA]
    rintro _ ⟨z, hz, rfl⟩
    have hint : ∀ w ∈ interior (Manifold3.smoothHandlebody g),
        G w ∈ interior (G '' Manifold3.smoothHandlebody g) := fun w hw =>
      let ⟨Φ, hwΦ, hE⟩ := hG ⟨w, interior_subset hw⟩
      mem_interior.2 ⟨Φ '' (Φ.source ∩ interior (Manifold3.smoothHandlebody g)),
        (image_subset_iff.2 fun v hv => ⟨v, interior_subset hv.2, hE hv.1⟩),
        Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
          (Φ.open_source.inter isOpen_interior) inter_subset_left, w, ⟨hwΦ, hw⟩, (hE hwΦ).symm⟩
    have hsub : G '' interior (Manifold3.smoothHandlebody g) ⊆
        interior (G '' Manifold3.smoothHandlebody g) := image_subset_iff.2 hint
    exact closure_mono hsub (mem_closure_image (hGc z hz)
      (Manifold3.TunnelFilling.subset_closure_interior_smoothHandlebody g hz))
  have hU' : closure U = A := hU ▸ hclA
  have h2 : f 1 (incl y) ∈ T 2 ↔ y ∉ U := by
    subst hU
    refine ⟨fun h2 hy => ?_, fun hy => ?_⟩
    · exact (hsp.inter_eq_frontier_fst.subset ⟨interior_subset hy, h2⟩).2 hy
    · rcases hsp.union_eq_univ.ge (mem_univ y) with hyA | hyB
      · exact (hsp.inter_eq_frontier_fst.ge ⟨subset_closure hyA, hy⟩).2
      · exact hyB
  refine ⟨?_, by rw [h2, ← hneg y, not_lt]⟩
  rw [show (f 1 (incl y) ∈ T 0) = (y ∈ A) from rfl, ← hU', closure_eq_self_union_frontier,
    mem_union, ← hneg y, ← hzero y, le_iff_lt_or_eq]

/-- The segment of the side of a box back to the boundary is on the way. -/
theorem boxFlow_segment_mem_sweepWay {K : ℕ} {h : E4 → ℝ} {e : ℂ × ℂ → E4} {W L : Set (ℂ × ℂ)}
    (hB : IsSweepBox K h e W L) {s : ℝ} {w : ℂ} {t : ℝ}
    (hK : ∀ t' ∈ Icc t 0, boxFlow t' (boxSide (s, w)) ∈ L)
    (h0 : Model.height K (e (boxFlow t (boxSide (s, w)))) = 0) :
    ∀ t' ∈ Icc t 0, boxFlow t' (boxSide (s, w)) ∈ sweepWay K e L := by
  set p := boxSide (s, w)
  set u : ℝ → ℝ := fun t' => Model.height K (e (boxFlow t' p))
  have hbc : Continuous fun t' : ℝ => boxFlow t' p := by
    simp only [boxFlow_apply]
    fun_prop
  have hc : ContinuousOn u (Icc t 0) :=
    (Model.contDiff_height K).continuous.comp_continuousOn
      ((show ContinuousOn e L from fun z hz =>
        (hB.isLocalDiffeomorphAt z (hB.subset hz)).contMDiffAt.continuousAt.continuousWithinAt).comp
          hbc.continuousOn hK)
  have hd : ∀ t' ∈ Icc t 0, u t' = 0 → ∃ d < 0, HasDerivAt u d t' := fun t' ht' hu => by
    obtain ⟨d, hd, hder⟩ := hB.crossing _ (hB.subset (hK t' ht')) hu
    refine ⟨d, hd, ?_⟩
    rw [← sub_self t'] at hder
    have := hder.comp_sub_const t' t'
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    show u z = Model.height K (e (boxFlow (z - t') (boxFlow t' p)))
    rw [← boxFlow_add, sub_add_cancel]
  intro t' ht'
  rcases ht'.1.eq_or_lt with rfl | hlt
  · exact boxFlow_mem_sweepWay (ht'.2) (hK _ ht') h0.le
  · exact boxFlow_mem_sweepWay ht'.2 (hK _ ht')
      (neg_of_crossing_down hc hd h0 ⟨hlt, ht'.2⟩).le

/-- **The node of a swept middle piece.** -/
theorem exists_sweptNode (hT : IsTrisection g k T) {f₁ : E4 → M}
    (hfs : ContinuousOn f₁ (Trisection.model (k 1))) (hinj : InjOn f₁ (Trisection.model (k 1)))
    (himg : f₁ '' Trisection.model (k 1) = T 1)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f₁ (Trisection.model (k 1) \ f₁ ⁻¹' ⋂ d, T d))
    (hcorner : ∀ q ∈ Trisection.model (k 1), f₁ q ∈ ⋂ d, T d →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k 1) = {x : E4 | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f₁ (a x) = φ (cornerMap 1 x))
    {U : Set (boundary (k 1)).carrier} (hU : U = interior ((f₁ ∘ incl) ⁻¹' T 0)) {h : E4 → ℝ}
    {n : ℕ} {e : Fin n → ℂ × ℂ → E4} {W K : Fin n → Set (ℂ × ℂ)}
    {S : Fin n → ℝ × ℂ → (boundary (k 1)).carrier} (hS : IsSweep (k 1) U h e W K S) :
    ∃ (F : M → ℝ) (X : M → E4) (φ : ℝ → M → M) (Wl : WallTriple M),
      IsMorseFunction (𝓡 4) F ∧ IsPseudoGradient F X ∧
      IsFieldNode X φ ⟨Wl.right, n, fun i p => f₁ (incl (S i p))⟩ ∧
      IsWallSystem X φ Wl ∧ Wl.piece = T ∧ Wl.IsStraight ∧
      ∀ x ∈ Wl.surface, ∀ᶠ y in 𝓝 x, differential (𝓡 4) 𝓘(ℝ, ℝ) Wl.right y (X y) = 1 ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) Wl.top y (X y) = 1 := by
  classical
  have : CompactSpace M := hT.compactSpace
  have hfin : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  -- the maps of the three pieces
  obtain ⟨f, rfl, hf⟩ : ∃ f : Fin 3 → E4 → M, f 1 = f₁ ∧ HasPieceMaps T k f := by
    choose f₀ h1 h2 h3 h4 h5 using hT.piece
    refine ⟨![f₀ 0, f₁, f₀ 2], rfl,
      ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩⟩
      <;> fin_cases c
    exacts [h1 0, hfs, h1 2, h2 0, hinj, h2 2, h3 0, himg, h3 2, h4 0, hfl, h4 2, h5 0, hcorner,
      h5 2]
  obtain ⟨u, hu⟩ := exists_isFaceFunctions hT
  have hsign := fun (q : E4) (hq : q ∈ frontier (Trisection.model (k 1))) =>
    face_iff_of_sweep hT hf hU hS.neg_iff hS.zero_iff hq
  -- the ways of the boxes are off the last piece
  have hoff : ∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), f 1 (e i p) ∉ T 2 := fun i p hp h2 => by
    have hm := ((hS.isSweepBox i).sweepWay_subset hp).2
    have hfr := (hT.mem_frontier_model_iff hfs hinj himg hfl hcorner hm).2 (.inl h2)
    refine ((hsign _ hfr).2.1 h2).not_gt ((hS.isSweepBox i).neg_of_mem_sweepWay hp ?_)
    rwa [Model.frontier_model] at hfr
  have hwayc : ∀ i, IsCompact (e i '' sweepWay (k 1) (e i) (K i)) := fun i =>
    (hS.isSweepBox i).isCompact_sweepWay.image_of_continuousOn fun p hp =>
      ((hS.isSweepBox i).isLocalDiffeomorphAt p ((hS.isSweepBox i).subset
        ((hS.isSweepBox i).sweepWay_subset hp).1)).contMDiffAt.continuousAt.continuousWithinAt
  -- the corrected sweep
  obtain ⟨h', hh's, hsame, hfrv, hreg', hin', hout', hcrit', hnear', hcorner'⟩ :=
    exists_correction hT hfs hinj himg hfl hcorner hS.contDiff (fun q hq => (hsign q hq).1)
      (fun q hq => (hsign q hq).2) hS.regular hS.rise_in hS.rise_out
      (isCompact_iUnion hwayc).isClosed.isOpen_compl fun q _ hqS hqC => by
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hqC
        exact hoff i p hp (mem_iInter.1 hqS _)
  -- the heights of the outer pieces
  obtain ⟨m₀, hm₀, hm₀b, hm₀c⟩ := Model.exists_morse_height (k 0)
  obtain ⟨m₂, hm₂, hm₂b, hm₂c⟩ := Model.exists_morse_height (k 2)
  obtain ⟨ht, ht0, ht1, ht2⟩ : ∃ ht : Fin 3 → E4 → ℝ, ht 0 = m₀ ∧ ht 1 = h' ∧
      ht 2 = fun q => -m₂ q := ⟨![m₀, h', fun q => -m₂ q], rfl, rfl, rfl⟩
  have hht : ∀ c, ContDiff ℝ ∞ (ht c) := fun c => by
    fin_cases c <;> simp [ht0, ht1, ht2] <;> [exact hm₀; exact hh's; exact hm₂.neg]
  set H : Fin 3 → M → ℝ := fun c y => ht c (invFunOn (f c) (Trisection.model (k c)) y) with hH
  have hHs : ∀ c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (H c) (interior (T c)) := fun c =>
    contMDiffOn_pieceHeight hT (hf.continuousOn c) (hf.injOn c) (hf.image_eq c)
      (hf.isLocalDiffeomorphOn c) (hht c)
  have hev₀ : ∀ q, Model.height (k 0) q = 0 → ht 0 =ᶠ[𝓝 q] Model.height (k 0) := fun q hq =>
    ht0 ▸ eventually_nhdsSet_iff_forall.1 hm₀b q hq
  have hev₂ : ∀ q, Model.height (k 2) q = 0 → ht 2 =ᶠ[𝓝 q] fun z => -Model.height (k 2) z :=
    fun q hq => ht2 ▸ (eventually_nhdsSet_iff_forall.1 hm₂b q hq).mono fun z hz => by simp [hz]
  -- the zeros in the outer pieces
  have hmid : ∀ c, f c '' interior (Trisection.model (k c)) ⊆ interior (T c) := fun c =>
    IsTrisection.image_interior_subset (hf.isLocalDiffeomorphOn c) (hf.image_eq c) (hf.corner c)
  have hneg2 : fderiv ℝ (ht 2) = fun q => -fderiv ℝ m₂ q := by
    funext q
    rw [ht2, fderiv_fun_neg]
  have hnegneg : ∀ q v w, fderiv ℝ (fderiv ℝ (ht 2)) q v w = -fderiv ℝ (fderiv ℝ m₂) q v w :=
    fun q v w => by rw [hneg2, fderiv_fun_neg]; simp
  set P₀ : Set E4 := {q | q ∈ Trisection.model (k 0) ∧ fderiv ℝ (ht 0) q = 0}
  set P₂ : Set E4 := {q | q ∈ Trisection.model (k 2) ∧ fderiv ℝ (ht 2) q = 0}
  have hP₀ : ∀ q ∈ P₀, Model.height (k 0) q < 0 ∧ fderiv ℝ (ht 0) q = 0 ∧
      Injective (fderiv ℝ (fderiv ℝ (ht 0)) q) := fun q ⟨hq, hq0⟩ => by
    rw [ht0] at hq0 ⊢
    exact ⟨(hm₀c q hq hq0).1, hq0, (hm₀c q hq hq0).2.1⟩
  have hP₂ : ∀ q ∈ P₂, Model.height (k 2) q < 0 ∧ fderiv ℝ (ht 2) q = 0 ∧
      Injective (fderiv ℝ (fderiv ℝ (ht 2)) q) := fun q ⟨hq, hq0⟩ => by
    have hq' : fderiv ℝ m₂ q = 0 := by rw [hneg2] at hq0; simpa using hq0
    refine ⟨(hm₂c q hq hq').1, hq0, fun v v' e => (hm₂c q hq hq').2.1 ?_⟩
    refine ContinuousLinearMap.ext fun w => neg_injective ?_
    rw [← hnegneg, ← hnegneg, e]
  have hfin₀ : P₀.Finite := finite_critical_of_injective (hht 0) (Model.isCompact_model _)
    fun q hq hq0 => (hP₀ q ⟨hq, hq0⟩).2.2
  have hfin₂ : P₂.Finite := finite_critical_of_injective (hht 2) (Model.isCompact_model _)
    fun q hq hq0 => (hP₂ q ⟨hq, hq0⟩).2.2
  obtain ⟨i₀, e₀, N₀, D₀, hN₀, hdis₀, hrise₀, hnd₀, hD₀⟩ :=
    exists_zeroCharts hT (hf.continuousOn 0) (hf.injOn 0) (hf.image_eq 0)
      (hf.isLocalDiffeomorphOn 0) (hht 0) (hmid 0) hfin₀ hP₀
  obtain ⟨i₂, e₂, N₂, D₂, hN₂, hdis₂, hrise₂, hnd₂, hD₂⟩ :=
    exists_zeroCharts hT (hf.continuousOn 2) (hf.injOn 2) (hf.image_eq 2)
      (hf.isLocalDiffeomorphOn 2) (hht 2) (hmid 2) hfin₂ hP₂
  have hi₀ : ∀ q, i₀ q ≤ 1 := fun q => by
    obtain ⟨P, hP⟩ := (hm₀c q q.2.1 (ht0 ▸ q.2.2)).2.2
    refine index_le_one_of_pos (hN₀ q).2.2.2.1 ((D₀ q).toLinearEquiv.toLinearMap ∘ₗ P)
      fun x hx => ?_
    have e' := hD₀ q (P x)
    rw [ht0] at e'
    have := hP x hx
    show 0 < morseForm (i₀ q) (D₀ q (P x))
    linarith
  have hi₂ : ∀ q, 3 ≤ i₂ q := fun q => by
    have hq' : fderiv ℝ m₂ (q : E4) = 0 := by have := q.2.2; rw [hneg2] at this; simpa using this
    obtain ⟨P, hP⟩ := (hm₂c q q.2.1 hq').2.2
    refine three_le_index_of_neg (hN₂ q).2.2.2.1 ((D₂ q).toLinearEquiv.toLinearMap ∘ₗ P)
      fun x hx => ?_
    have e' := hD₂ q (P x)
    rw [hnegneg] at e'
    have := hP x hx
    show morseForm (i₂ q) (D₂ q (P x)) < 0
    linarith
  -- the charts of the boxes
  have : Finite P₀ := hfin₀.to_subtype
  have : Finite P₂ := hfin₂.to_subtype
  set A : Set M := (⋃ q, N₀ q) ∪ ⋃ q, N₂ q
  have hA : IsClosed A := ((isCompact_iUnion fun q => (hN₀ q).1).union
    (isCompact_iUnion fun q => (hN₂ q).1)).isClosed
  have h1A : ∀ y ∈ T 1, y ∉ A := fun y hy hyA => by
    rcases hyA with hyA | hyA <;> obtain ⟨q, hq⟩ := mem_iUnion.1 hyA
    exacts [disjoint_left.1 (hT.disjoint_interior (by decide : (0 : Fin 3) ≠ 1)) ((hN₀ q).2.2.1 hq)
      hy, disjoint_left.1 (hT.disjoint_interior (by decide : (2 : Fin 3) ≠ 1)) ((hN₂ q).2.2.1 hq)
      hy]
  obtain ⟨χ, hχ, hχdis, hχoff, hχsymm, hχmem, hχW, hχT⟩ :=
    exists_boxCharts hT hfs hinj himg hfl hS.isSweepBox hS.disjoint hoff hA
      (fun i p hp => h1A _ (himg.subset (mem_image_of_mem _
        ((hS.isSweepBox i).sweepWay_subset hp).2)))
      (G := interior {q | h' q = h q}) isOpen_interior fun i p hp => mem_interior_iff_mem_nhds.2
        (hsame _ fun hn => hn (mem_iUnion.2 ⟨i, p, hp, rfl⟩))
  -- the fields near the zeros
  choose V hV hVd using fun i => exists_chartField (hχ i) (linFieldCLM (n := 4) 2).contDiff
  choose V₀ hV₀ hV₀d using fun q => exists_chartField (hN₀ q).2.2.2.2.1
    (linFieldCLM (n := 4) (i₀ q)).contDiff
  choose V₂ hV₂ hV₂d using fun q => exists_chartField (hN₂ q).2.2.2.2.1
    (linFieldCLM (n := 4) (i₂ q)).contDiff
  -- in the middle piece the boxes read the sweep
  have hread : ∀ i z, z ∈ (χ i).target → (χ i).symm z ∈ interior (T 1) →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ H 1 ∘ (χ i).symm =ᶠ[𝓝 z] diagForm a b := fun i z hz hzi => by
    obtain ⟨a, b, ha, hb, -, hq⟩ := (hS.isSweepBox i).eq_quadratic
    refine ⟨a, b, ha, hb, ?_⟩
    filter_upwards [(χ i).open_target.mem_nhds hz,
      ((χ i).continuousAt_symm hz).preimage_mem_nhds (isOpen_interior.mem_nhds hzi)]
      with z' hz' hzi'
    rw [mem_preimage, hχsymm] at hzi'
    show H 1 ((χ i).symm z') = _
    rw [hχsymm]
    show ht 1 _ = _
    rw [(hχT i z' hz' (interior_subset hzi')).2, ht1,
      show h' _ = h _ from (interior_subset (s := {q | h' q = h q}) (hχW i z' hz').2 :),
      hq _ (hχW i z' hz').1,
      ← diagForm_boxCoords, ContinuousLinearEquiv.apply_symm_apply]
  have hrise₁ : ∀ i, ∀ y ∈ (χ i).source, y ∈ interior (T 1) → χ i y ≠ 0 →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H 1) y (V i y) := fun i y hy hyi hne => by
    rw [(hVd i y hy).2 (H 1) (((hHs 1).contMDiffAt
      (isOpen_interior.mem_nhds hyi)).mdifferentiableAt (by simp))]
    obtain ⟨a, b, ha, hb, he⟩ := hread i (χ i y) ((χ i).map_source hy)
      (by rwa [(χ i).left_inv hy])
    rw [he.fderiv_eq, linFieldCLM_apply]
    exact fderiv_diagForm_linField ha hb hne
  -- the boxes cross the face with the first piece into the middle
  have hface₁ : ∀ i, ∀ y ∈ (χ i).source, y ∈ T 0 → y ∈ T 1 →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y (V i y) := fun i y hy hy0 hy1 => by
    set z := χ i y
    have hz : z ∈ (χ i).target := (χ i).map_source hy
    have hyq : f 1 (e i (boxCoords.symm z)) = y := by rw [← hχsymm, (χ i).left_inv hy]
    obtain ⟨hm, -⟩ := hχT i z hz (hyq.symm ▸ hy1)
    have hyS : y ∉ ⋂ d, T d := fun hs =>
      disjoint_left.1 (hχoff i).1 hy (mem_iInter.1 hs _)
    obtain ⟨μ, hμ, hrate⟩ := exists_neg_rate_self hT hfs hinj himg hu hfl hcorner hm
      (by rw [hyq]; exact hy0) (by rw [hyq]; exact hyS)
    have h0 : Model.height (k 1) (e i (boxCoords.symm z)) = 0 := by
      have := (hT.mem_frontier_model_iff hfs hinj himg hfl hcorner hm).2
        (.inr (by rw [hyq]; exact hy0))
      rwa [Model.frontier_model] at this
    have hW' := (hχW i z hz).1
    set Φ : E4 → E4 := fun z => e i (boxCoords.symm z)
    have hΦ : DifferentiableAt ℝ Φ z := by
      have := (((boxCoords.symm).toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 4) (g := e i)
        (hg := (hS.isSweepBox i).isLocalDiffeomorphAt _ hW')).contMDiffAt
      exact (this.contDiffAt).differentiableAt (by simp)
    obtain ⟨d, hd, hder⟩ := (hS.isSweepBox i).crossing _ hW' h0
    have hcurve : HasDerivAt (fun t => Model.height (k 1) (e i (boxFlow t (boxCoords.symm z))))
        (fderiv ℝ (Model.height (k 1)) (Φ z) (fderiv ℝ Φ z (linField 2 z))) 0 := by
      have e1 : (fun t => Model.height (k 1) (e i (boxFlow t (boxCoords.symm z)))) =
          fun t => (Model.height (k 1) ∘ Φ) (linFlow 2 t z) := funext fun t => by
        have : linFlow 2 t z = boxCoords (boxFlow t (boxCoords.symm z)) := by
          conv_lhs => rw [← boxCoords.apply_symm_apply z]
          exact linFlow_saddleEquiv _ _ _
        simp only [comp_apply, Φ, this, ContinuousLinearEquiv.symm_apply_apply]
      rw [e1]
      have hl : HasDerivAt (fun t => linFlow 2 t z) (linField 2 z) 0 := by
        simpa [linField] using hasDerivAt_linFlow (i := 2) z 0
      exact (((Model.contDiff_height (k 1)).differentiable (by simp) (Φ z)).hasFDerivAt.comp z
        hΦ.hasFDerivAt).comp_hasDerivAt_of_eq 0 hl (by simp)
    have hlt : fderiv ℝ (Model.height (k 1)) (Φ z) (fderiv ℝ Φ z (linField 2 z)) < 0 :=
      hcurve.unique hder ▸ hd
    have hfq : MDifferentiableAt (𝓡 4) (𝓡 4) (f 1) (Φ z) :=
      (hfl ⟨_, hm, by rw [mem_preimage, hyq]; exact hyS⟩).contMDiffAt.mdifferentiableAt (by simp)
    have hum : ∀ x, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (u 1) x := fun x =>
      (hu.contMDiff 1 x).mdifferentiableAt (by simp)
    rw [(hVd i y hy).2 (u 1) (hum y), linFieldCLM_apply,
      show u 1 ∘ (χ i).symm = (u 1 ∘ f 1) ∘ Φ from funext fun z' => congrArg (u 1) (hχsymm i z'),
      fderiv_comp z (mdifferentiableAt_iff_differentiableAt.1 ((hum _).comp _ hfq)) hΦ,
      ContinuousLinearMap.comp_apply]
    have h1 := fderiv_comp_apply_differential (hum _) hfq (fderiv ℝ Φ z (linField 2 z))
    refine lt_of_lt_of_eq ?_ (h1.trans (hrate _)).symm
    nlinarith
  -- at those crossings the boxes raise the height of the first piece
  have hexit : ∀ i, ∀ y ∈ (χ i).source, y ∈ T 1 → ∀ᶠ y' in 𝓝 y, y' ∈ interior (T 0) →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H 0) y' (V i y') := fun i y hy hy1 => by
    by_cases hy0 : y ∈ T 0
    swap
    · filter_upwards [(hT.isClosed_piece 0).isOpen_compl.mem_nhds hy0] with y' hy' h'
      exact absurd (interior_subset h') hy'
    obtain ⟨q, hq, rfl⟩ := (hf.image_eq 0).symm.subset hy0
    have hyS : f 0 q ∉ ⋂ d, T d := fun hs => disjoint_left.1 (hχoff i).1 hy (mem_iInter.1 hs _)
    obtain ⟨χ₀, hχ₀, hqχ, hχq, hsymm, hev⟩ := exists_pieceChart (hf.continuousOn 0) (hf.injOn 0)
      (hf.image_eq 0) (hf.isLocalDiffeomorphOn 0) hq hyS
    set E : M → ℝ := fun y' => ht 0 (χ₀ y')
    have hEs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ E χ₀.source :=
      (hht 0).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hχ₀)
    set Z := (χ i).target ∩ (χ i).symm ⁻¹' χ₀.source
    have hop : IsOpen Z := (χ i).isOpen_inter_preimage_symm χ₀.open_source
    have hEc : ContDiffOn ℝ ∞ (E ∘ (χ i).symm) Z :=
      contMDiffOn_iff_contDiffOn.1 (hEs.comp ((contMDiffOn_symm_of_mem_maximalAtlas (hχ i)).mono
        inter_subset_left) fun z hz => hz.2)
    have hzm : χ i (f 0 q) ∈ Z :=
      ⟨(χ i).map_source hy, by rw [mem_preimage, (χ i).left_inv hy]; exact hqχ⟩
    have hcont : ContinuousAt (fun y' => fderiv ℝ (E ∘ (χ i).symm) (χ i y')
        (linField 2 (χ i y'))) (f 0 q) :=
      (((hEc.continuousOn_fderiv_of_isOpen hop (by simp)).continuousAt
        (hop.mem_nhds hzm)).clm_apply (linFieldCLM (n := 4) 2).continuous.continuousAt).comp
          ((χ i).continuousAt hy)
    have hEm : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) E (f 0 q) :=
      (hEs.contMDiffAt (χ₀.open_source.mem_nhds hqχ)).mdifferentiableAt (by simp)
    have hl := hf.isLocalDiffeomorphOn 0 ⟨q, hq, hyS⟩
    obtain ⟨w, hw⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective (V i (f 0 q))
    have hw' : mfderiv (𝓡 4) (𝓡 4) (f 0) q w = V i (f 0 q) := hw
    obtain ⟨μ, hμ, hrate⟩ := exists_pos_rate_succ hT (hf.continuousOn 0) (hf.injOn 0)
      (hf.image_eq 0) hu (hf.isLocalDiffeomorphOn 0) (hf.corner 0) hq hy1 hyS
    have hpos : 0 < fderiv ℝ (Model.height (k 0)) q w := by
      have h1 := hface₁ i _ hy hy0 hy1
      rw [← hw', show (1 : Fin 3) = 0 + 1 from rfl, hrate] at h1
      exact (pos_iff_pos_of_mul_pos h1).1 hμ
    have hq0 : Model.height (k 0) q = 0 := by
      have := (hT.mem_frontier_model_iff (hf.continuousOn 0) (hf.injOn 0) (hf.image_eq 0)
        (hf.isLocalDiffeomorphOn 0) (hf.corner 0) hq).2 (.inl hy1)
      rwa [Model.frontier_model] at this
    have hEf : E ∘ f 0 =ᶠ[𝓝 q] Model.height (k 0) := by
      filter_upwards [hev₀ q hq0, χ₀.open_target.mem_nhds (hχq ▸ χ₀.map_source hqχ)] with z hz hzt
      show ht 0 (χ₀ (f 0 z)) = _
      rw [← hsymm z hzt, χ₀.right_inv hzt, hz]
    have hval : 0 < fderiv ℝ (E ∘ (χ i).symm) (χ i (f 0 q)) (linField 2 (χ i (f 0 q))) := by
      have h1 := (hVd i _ hy).2 E hEm
      rw [linFieldCLM_apply] at h1
      have h2 := fderiv_comp_apply_differential hEm (hl.contMDiffAt.mdifferentiableAt (by simp)) w
      rw [hEf.fderiv_eq] at h2
      rw [← h1, ← hw']
      exact lt_of_lt_of_eq hpos h2
    filter_upwards [hcont.eventually (eventually_gt_nhds hval), hev,
      χ₀.open_source.mem_nhds hqχ, (χ i).open_source.mem_nhds hy,
      hev.eventually_nhds] with y' hy' _ hy'χ hy's hy'ev hy'i
    have he : H 0 =ᶠ[𝓝 y'] E := by
      filter_upwards [hy'ev, isOpen_interior.mem_nhds hy'i] with z hz hzi
      show ht 0 _ = ht 0 _
      rw [hz (interior_subset hzi)]
    refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))) _).symm
    show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) E y' (V i y')
    rw [(hVd i y' hy's).2 E ((hEs.contMDiffAt
      (χ₀.open_source.mem_nhds hy'χ)).mdifferentiableAt (by simp)), linFieldCLM_apply]
    exact hy'
  -- compact neighbourhoods of the ways and open ones on which the boxes have the right signs
  set good : Fin n → Set M := fun i => (χ i).source ∩ interior {y | y ∈ interior (T 0) →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H 0) y (V i y)}
  have hgood : ∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), f 1 (e i p) ∈ good i := fun i p hp => by
    have hs : f 1 (e i p) ∈ (χ i).source := by
      have := (χ i).map_target (hχmem i p hp)
      rwa [hχsymm, ContinuousLinearEquiv.symm_apply_apply] at this
    exact ⟨hs, mem_interior_iff_mem_nhds.2 (hexit i _ hs
      (himg.subset (mem_image_of_mem _ ((hS.isSweepBox i).sweepWay_subset hp).2)))⟩
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 4) (M := M)
  choose Lb hLbc hwayL hLbgood using fun i => exists_compact_between
    (K := f 1 '' (e i '' sweepWay (k 1) (e i) (K i)))
    ((hwayc i).image_of_continuousOn (hfs.mono (by
      rintro _ ⟨p, hp, rfl⟩; exact ((hS.isSweepBox i).sweepWay_subset hp).2)))
    ((χ i).open_source.inter isOpen_interior : IsOpen (good i))
    (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact hgood i p hp)
  -- all zeros at once
  let idx : Fin n ⊕ (P₀ ⊕ P₂) → ℕ := Sum.elim (fun _ => 2) (Sum.elim i₀ i₂)
  let ch : Fin n ⊕ (P₀ ⊕ P₂) → OpenPartialHomeomorph M E4 := Sum.elim χ (Sum.elim e₀ e₂)
  let O : Fin n ⊕ (P₀ ⊕ P₂) → Set M :=
    Sum.elim good (Sum.elim (fun q => interior (N₀ q)) fun q => interior (N₂ q))
  let pt : Fin n ⊕ (P₀ ⊕ P₂) → M :=
    Sum.elim (fun i => f 1 (e i 0)) (Sum.elim (fun q => f 0 q) fun q => f 2 q)
  let Vj : Fin n ⊕ (P₀ ⊕ P₂) → (y : M) → TangentSpace (𝓡 4) y := Sum.elim V (Sum.elim V₀ V₂)
  have hO : ∀ j, IsOpen (O j) := by
    rintro (i | q | q)
    exacts [(χ i).open_source.inter isOpen_interior, isOpen_interior, isOpen_interior]
  have hOs : ∀ j, O j ⊆ (ch j).source := by
    rintro (i | q | q)
    exacts [inter_subset_left, interior_subset.trans (hN₀ q).2.2.2.2.2.1,
      interior_subset.trans (hN₂ q).2.2.2.2.2.1]
  have hAi : ∀ i y, y ∈ (χ i).source → y ∉ A := fun i y hy => disjoint_left.1 (hχoff i).2 hy
  have hA₀ : ∀ q y, y ∈ N₀ q → y ∈ A := fun q y hy => .inl (mem_iUnion.2 ⟨q, hy⟩)
  have hA₂ : ∀ q y, y ∈ N₂ q → y ∈ A := fun q y hy => .inr (mem_iUnion.2 ⟨q, hy⟩)
  have h02 : ∀ y, y ∈ interior (T 0) → y ∉ interior (T 2) := fun y h0 h2 =>
    disjoint_left.1 (hT.disjoint_interior (by decide : (0 : Fin 3) ≠ 2)) h0 (interior_subset h2)
  have hOdis : Pairwise fun j j' => Disjoint (O j) (O j') := by
    rintro (i | q | q) (i' | q' | q') hne <;> refine disjoint_left.2 fun y hy hy' => ?_
    · exact disjoint_left.1 (hχdis fun e => hne (congrArg _ e)) hy.1 hy'.1
    · exact hAi i y hy.1 (hA₀ q' y (interior_subset hy'))
    · exact hAi i y hy.1 (hA₂ q' y (interior_subset hy'))
    · exact hAi i' y hy'.1 (hA₀ q y (interior_subset hy))
    · exact disjoint_left.1 (hdis₀ fun e => hne (congrArg _ (congrArg _ e))) (interior_subset hy)
        (interior_subset hy')
    · exact h02 y ((hN₀ q).2.2.1 (interior_subset hy)) ((hN₂ q').2.2.1 (interior_subset hy'))
    · exact hAi i' y hy'.1 (hA₂ q y (interior_subset hy))
    · exact h02 y ((hN₀ q').2.2.1 (interior_subset hy')) ((hN₂ q).2.2.1 (interior_subset hy))
    · exact disjoint_left.1 (hdis₂ fun e => hne (congrArg _ (congrArg _ e))) (interior_subset hy)
        (interior_subset hy')
  have hVs : ∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, Vj j y⟩ : TangentBundle (𝓡 4) M)) (O j) := by
    rintro (i | q | q)
    exacts [(hV i).mono (hOs (.inl i)), (hV₀ q).mono (hOs (.inr (.inl q))),
      (hV₂ q).mono (hOs (.inr (.inr q)))]
  have hmd : ∀ c y, y ∈ interior (T c) → MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (H c) y := fun c y hy =>
    ((hHs c).contMDiffAt (isOpen_interior.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcrit : ∀ c y, y ∈ interior (T c) → (IsCriticalPoint (𝓡 4) (H c) y ↔
      fderiv ℝ (ht c) (invFunOn (f c) (Trisection.model (k c)) y) = 0) := fun c y hy =>
    isCriticalPoint_pieceHeight_iff hT (hf.continuousOn c) (hf.injOn c) (hf.image_eq c)
      (hf.isLocalDiffeomorphOn c) (hht c) hy
  have hmodel : ∀ c y, y ∈ interior (T c) → ∃ q ∈ Trisection.model (k c), f c q = y ∧
      invFunOn (f c) (Trisection.model (k c)) y = q := fun c y hy => by
    obtain ⟨q, hq, rfl⟩ := (hf.image_eq c).symm.subset (interior_subset hy)
    exact ⟨q, hq, rfl, (hf.injOn c).leftInvOn_invFunOn hq⟩
  have h1c : ∀ q ∈ Trisection.model (k 1), fderiv ℝ (ht 1) q = 0 ↔ ∃ i, e i 0 = q :=
    fun q hq => by rw [ht1, hcrit' q hq]; exact hS.critical_iff q hq
  have hcenter : ∀ i, boxDomain ⊆ sweepWay (k 1) (e i) (K i) := fun i p hp =>
    .inl (mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨hp.1.le, hp.2.le⟩))
  have h0box : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  -- where a height is critical there is a zero
  have hcritpt : ∀ c y, y ∈ interior (T c) → IsCriticalPoint (𝓡 4) (H c) y → ∃ j, y = pt j := by
    intro c y hy hc
    obtain ⟨q, hq, rfl, hinv⟩ := hmodel c y hy
    rw [hcrit c _ hy, hinv] at hc
    rcases hfin c with rfl | rfl | rfl
    · exact ⟨.inr (.inl ⟨q, hq, hc⟩), rfl⟩
    · obtain ⟨i, hi⟩ := (h1c q hq).1 hc
      exact ⟨.inl i, by subst hi; rfl⟩
    · exact ⟨.inr (.inr ⟨q, hq, hc⟩), rfl⟩
  obtain ⟨X₀, hX₀, hX₀j⟩ := exists_field_of_disjoint hO hOdis hVs
  choose L₀ hL₀ hL₀p hL₀s using fun q => exists_compact_between isCompact_singleton
    isOpen_interior (singleton_subset_iff.2 (hN₀ q).2.1)
  choose L₂ hL₂ hL₂p hL₂s using fun q => exists_compact_between isCompact_singleton
    isOpen_interior (singleton_subset_iff.2 (hN₂ q).2.1)
  let L : Fin n ⊕ (P₀ ⊕ P₂) → Set M := Sum.elim Lb (Sum.elim L₀ L₂)
  have hLspec : ∀ j, IsCompact (L j) ∧ pt j ∈ interior (L j) ∧ L j ⊆ O j := by
    rintro (i | q | q)
    · exact ⟨hLbc i, hwayL i ⟨_, ⟨0, hcenter i h0box, rfl⟩, rfl⟩, hLbgood i⟩
    exacts [⟨hL₀ q, hL₀p q rfl, hL₀s q⟩, ⟨hL₂ q, hL₂p q rfl, hL₂s q⟩]
  have hLc : IsClosed (⋃ j, L j) := (isCompact_iUnion fun j => (hLspec j).1).isClosed
  have hLO : (⋃ j, L j) ⊆ ⋃ j, O j := iUnion_mono fun j => (hLspec j).2.2
  have hpiece : ∀ j y, y ∈ O j → ∀ c, y ∈ interior (T c) → ¬IsCriticalPoint (𝓡 4) (H c) y →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H c) y (Vj j y) := by
    rintro (i | q | q) y hy c hyc hncr
    · rcases hfin c with rfl | rfl | rfl
      · exact interior_subset hy.2 hyc
      · refine hrise₁ i y hy.1 hyc fun h0 => hncr ?_
        have hz : (0 : E4) ∈ (χ i).target := h0 ▸ (χ i).map_source hy.1
        have hye : y = f 1 (e i 0) := by
          rw [← (χ i).left_inv hy.1, h0, hχsymm, map_zero]
        subst hye
        rw [hcrit 1 _ hyc, hinj.leftInvOn_invFunOn (((hS.isSweepBox i).sweepWay_subset
          (hcenter i h0box)).2)]
        exact (h1c _ ((hS.isSweepBox i).sweepWay_subset (hcenter i h0box)).2).2 ⟨i, rfl⟩
      · exact absurd (interior_subset hyc) (disjoint_left.1 (hχoff i).1 hy.1)
    · have hy₀ : y ∈ N₀ q := interior_subset hy
      obtain rfl : c = 0 := by
        by_contra hne
        exact disjoint_left.1 (hT.disjoint_interior hne) hyc
          (interior_subset ((hN₀ q).2.2.1 hy₀))
      show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H 0) y (V₀ q y)
      rw [(hV₀d q y ((hN₀ q).2.2.2.2.2.1 hy₀)).2 _ (hmd 0 y hyc), linFieldCLM_apply]
      refine hrise₀ q y hy₀ fun e => hncr ?_
      subst e
      rw [hcrit 0 _ hyc, (hf.injOn 0).leftInvOn_invFunOn q.2.1]
      exact q.2.2
    · have hy₂ : y ∈ N₂ q := interior_subset hy
      obtain rfl : c = 2 := by
        by_contra hne
        exact disjoint_left.1 (hT.disjoint_interior hne) hyc
          (interior_subset ((hN₂ q).2.2.1 hy₂))
      show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H 2) y (V₂ q y)
      rw [(hV₂d q y ((hN₂ q).2.2.2.2.2.1 hy₂)).2 _ (hmd 2 y hyc), linFieldCLM_apply]
      refine hrise₂ q y hy₂ fun e => hncr ?_
      subst e
      rw [hcrit 2 _ hyc, (hf.injOn 2).leftInvOn_invFunOn q.2.1]
      exact q.2.2
  have hOpos : ∀ j y, y ∈ O j → ∀ c, y ∈ T (c + 2) ∩ T c →
      0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y (Vj j y) := by
    rintro (i | q | q) y hy c hyc
    · have h2 : y ∉ T 2 := disjoint_left.1 (hχoff i).1 hy.1
      rcases hfin c with rfl | rfl | rfl
      · exact absurd hyc.1 h2
      · show 0 < (1 : ℝ) * _
        rw [one_mul]
        exact hface₁ i y hy.1 hyc.1 hyc.2
      · exact absurd hyc.2 h2
    all_goals
      exfalso
      have hne : c ≠ c + 2 := (by decide : ∀ c : Fin 3, c ≠ c + 2) c
      obtain ⟨d, hd⟩ : ∃ d, y ∈ interior (T d) := by
        first
          | exact ⟨_, (hN₀ q).2.2.1 (interior_subset hy)⟩
          | exact ⟨_, (hN₂ q).2.2.1 (interior_subset hy)⟩
      rcases eq_or_ne d c with rfl | hdc
      · exact disjoint_left.1 (hT.disjoint_interior hne) hd hyc.1
      · exact disjoint_left.1 (hT.disjoint_interior hdc) hd hyc.2
  -- the field
  obtain ⟨X, hX, hXL, hXS, hXF, hXH⟩ := exists_field_of_heights hT hu hHs
    (exists_surfaceField hT hu hf.continuousOn hf.injOn hf.image_eq hf.isLocalDiffeomorphOn hht
      (fun c q hq hqS => by
        rcases hfin c with rfl | rfl | rfl
        · obtain ⟨a, φ, ha, hal, ha0, hpre, hφ, hcm⟩ := hf.corner 0 q hq hqS
          obtain ⟨μ, hμ, hv⟩ := (exists_outer_rate (h := ht 0) ha hal hpre).1 (by
            rw [ha0]
            exact hev₀ q (by
              have := IsTrisection.mem_frontier_of_mem_surface (hf.corner 0) hq hqS
              rwa [Model.frontier_model] at this))
          exact ⟨a, φ, ha, hal, ha0, hpre, hφ, hcm, μ, hμ, hv⟩
        · simpa [ht1] using hcorner' q hq hqS
        · obtain ⟨a, φ, ha, hal, ha0, hpre, hφ, hcm⟩ := hf.corner 2 q hq hqS
          obtain ⟨μ, hμ, hv⟩ := (exists_outer_rate (h := ht 2) ha hal hpre).2 (by
            rw [ha0]
            exact hev₂ q (by
              have := IsTrisection.mem_frontier_of_mem_surface (hf.corner 2) hq hqS
              rwa [Model.frontier_model] at this))
          exact ⟨a, φ, ha, hal, ha0, hpre, hφ, hcm, μ, hμ, hv⟩) hHs)
    (fun c x hx hxS => hf.exists_faceFields hT hu hht (fun q hq => (hev₀ q hq).fderiv_eq)
      (fun q hq => by rw [(hev₂ q hq).fderiv_eq, fderiv_fun_neg])
      (fun q hq hqS => by
        rw [ht1]
        have hS' : q ∈ frontier (Trisection.model (k 1)) → h q ≠ 0 := fun hfr h0 =>
          hqS (mem_iInter.2 fun d => by
            rcases hfin d with rfl | rfl | rfl
            exacts [(hsign q hfr).1.2 h0.le, himg.subset (mem_image_of_mem _ hq),
              (hsign q hfr).2.2 h0.ge])
        refine ⟨fun h0 => ?_, fun h2 => ?_⟩
        · have hfr := (hT.mem_frontier_model_iff hfs hinj himg hfl hcorner hq).2 (.inr h0)
          exact hin' q hfr (hfrv q hfr ▸ ((hsign q hfr).1.1 h0).lt_of_ne (hS' hfr))
        · have hfr := (hT.mem_frontier_model_iff hfs hinj himg hfl hcorner hq).2 (.inl h2)
          exact hout' q hfr (hfrv q hfr ▸ ((hsign q hfr).2.1 h2).lt_of_ne (hS' hfr).symm))
      c hx hxS)
    hLc (isOpen_iUnion hO) hLO
    (disjoint_left.2 fun y hy hyS => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      have hyO := (hLspec j).2.2 hj
      rcases j with i | q | q
      · exact disjoint_left.1 (hχoff i).1 hyO.1 (mem_iInter.1 hyS _)
      · exact disjoint_left.1 (hT.disjoint_interior (by decide : (0 : Fin 3) ≠ 1))
          ((hN₀ q).2.2.1 (interior_subset hyO)) (mem_iInter.1 hyS _)
      · exact disjoint_left.1 (hT.disjoint_interior (by decide : (2 : Fin 3) ≠ 1))
          ((hN₂ q).2.2.1 (interior_subset hyO)) (mem_iInter.1 hyS _))
    hX₀
    (fun c y hy hyc hn => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rw [hX₀j j y hj]
      exact hpiece j y hj c hyc hn)
    (fun c y hy hyc => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rw [hX₀j j y hj]
      exact hOpos j y hj c hyc)
    (fun c y hy hc => by
      obtain ⟨j, rfl⟩ := hcritpt c y hy hc
      exact mem_iUnion.2 ⟨j, interior_subset (hLspec j).2.1⟩)
  -- linear charts at the zeros
  set lc : Fin n ⊕ (P₀ ⊕ P₂) → OpenPartialHomeomorph M E4 :=
    fun j => (ch j).restr (interior (L j)) with hlc
  have hlsrc : ∀ j, (lc j).source = (ch j).source ∩ interior (L j) := fun j =>
    (ch j).restr_source' _ isOpen_interior
  have hchpt : ∀ j, (ch j) (pt j) = 0 := by
    rintro (i | q | q)
    · have h0t := hχmem i 0 (hcenter i h0box)
      rw [map_zero] at h0t
      have := (χ i).right_inv h0t
      rw [hχsymm, map_zero] at this
      exact this
    exacts [(hN₀ q).2.2.2.2.2.2, (hN₂ q).2.2.2.2.2.2]
  have hchA : ∀ j, ch j ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M := by
    rintro (i | q | q)
    exacts [hχ i, (hN₀ q).2.2.2.2.1, (hN₂ q).2.2.2.2.1]
  have hlin : ∀ j, IsLinearChart X (pt j) (idx j) (lc j) := fun j => by
    refine ⟨restr_mem_maximalAtlas' (hchA j) isOpen_interior, ?_, hchpt j, fun x hx l => ?_⟩
    · rw [hlsrc]
      exact ⟨hOs j ((hLspec j).2.2 (interior_subset (hLspec j).2.1)), (hLspec j).2.1⟩
    · rw [hlsrc] at hx
      have hxO := (hLspec j).2.2 (interior_subset hx.2)
      have hXx : X x = Vj j x :=
        (hXL (mem_iUnion.2 ⟨j, interior_subset hx.2⟩)).trans (hX₀j j x hxO)
      show differential (𝓡 4) (𝓡 4) (ch j) x (X x) l = _
      rw [hXx]
      rcases j with i | q | q
      exacts [congrArg (fun v => v l) ((hVd i x hx.1).1.trans rfl),
        congrArg (fun v => v l) ((hV₀d q x hx.1).1.trans rfl),
        congrArg (fun v => v l) ((hV₂d q x hx.1).1.trans rfl)]
  have hidx4 : ∀ j, idx j ≤ 4 := by
    rintro (i | q | q)
    exacts [by norm_num [idx], (hN₀ q).2.2.2.1, (hN₂ q).2.2.2.1]
  have hzero : ∀ j, IsLinearZero X (pt j) (idx j) := fun j =>
    ⟨hidx4 j, lc j, (hlin j).mem_atlas, (hlin j).mem_source, (hlin j).map_center,
      (hlin j).differential_apply⟩
  let pc : Fin n ⊕ (P₀ ⊕ P₂) → Fin 3 := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2)
  have hptin : ∀ j, pt j ∈ interior (T (pc j)) := by
    rintro (i | q | q)
    · refine hmid 1 ⟨_, ?_, rfl⟩
      rw [Model.interior_model]
      exact (hS.isSweepBox i).height_neg 0 (by simp) (by simp)
    exacts [(hN₀ q).2.2.1 (interior_subset (hN₀ q).2.1),
      (hN₂ q).2.2.1 (interior_subset (hN₂ q).2.1)]
  have hzeros : ∀ p, X p = 0 → ∃ j, p = pt j := fun p hp => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hT.iUnion_eq.ge (mem_univ p))
    by_cases hi : p ∈ interior (T c)
    · refine hcritpt c p hi (by_contra fun hn => ?_)
      have := hXH c p hi hn
      rw [hp, map_zero] at this
      exact lt_irrefl _ this
    · exfalso
      have hfr : p ∈ frontier (T c) := ⟨subset_closure hc, hi⟩
      rw [hT.frontier_piece] at hfr
      obtain ⟨c', hc'⟩ : ∃ c', p ∈ T (c' + 2) ∩ T c' := by
        rcases hfr.2 with h1 | h2
        · exact ⟨c + 1, by rw [(by decide : ∀ c : Fin 3, c + 1 + 2 = c) c]; exact hc, h1⟩
        · exact ⟨c, h2, hc⟩
      have := hXF c' p hc'
      rw [hp, map_zero, mul_zero] at this
      exact lt_irrefl _ this
  -- the walls
  have hX01 : ∀ x ∈ T 0 ∩ T 1, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) x (X x) := fun x hx => by
    have := hXF 1 x hx
    rwa [show crossSign 1 = 1 from rfl, one_mul] at this
  have hX12 : ∀ x ∈ T 1 ∩ T 2, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) x (X x) := fun x hx => by
    have := hXF 2 x hx
    rwa [show crossSign 2 = 1 from rfl, one_mul] at this
  have hX20 : ∀ x ∈ T 2 ∩ T 0, differential (𝓡 4) 𝓘(ℝ, ℝ) (u 0) x (X x) < 0 := fun x hx => by
    have := hXF 0 x hx
    rw [show crossSign 0 = -1 from rfl, neg_one_mul] at this
    exact neg_pos.1 this
  obtain ⟨Wl, hWp, hWs, hl, hr, ht', hpos, hneg', heq, hindep, hrate, hK0, hK1, hK2⟩ :=
    hu.exists_walls hT hX hXS hX01 hX12 hX20
      (K := fun c => pt '' {j | pc j = c}) (fun c => ((toFinite _).image _).isCompact)
      (fun c => by rintro _ ⟨j, rfl, rfl⟩; exact hptin j)
  have hptsign : ∀ j, (Wl.left (pt j) < 0 ↔ idx j ≤ 1) ∧ (Wl.right (pt j) < 0 ↔ idx j ≤ 1) ∧
      (Wl.top (pt j) < 0 ↔ idx j ≤ 2) := by
    rintro (i | q | q)
    · obtain ⟨h1, h2, h3⟩ := hK1 _ ⟨.inl i, rfl, rfl⟩
      simp [idx, h1.not_gt, h2.not_gt, h3]
    · obtain ⟨h1, h2, h3⟩ := hK0 _ ⟨.inr (.inl q), rfl, rfl⟩
      have := hi₀ q
      simp [idx, h1, h2, h3, this, this.trans one_le_two]
    · obtain ⟨h1, h2, h3⟩ := hK2 _ ⟨.inr (.inr q), rfl, rfl⟩
      have := hi₂ q
      simp [idx, h1.not_gt, h2.not_gt, h3.not_gt]
      omega
  have hndj : ∀ j, IsNondegenerateCriticalPoint (𝓡 4) (H (pc j)) (pt j) := by
    rintro (i | q | q)
    · have hin1 := hptin (.inl i)
      have hz : (0 : E4) ∈ (χ i).target := by
        have := hχmem i 0 (hcenter i h0box)
        rwa [map_zero] at this
      have hs : (χ i).symm 0 = f 1 (e i 0) := by rw [hχsymm, map_zero]
      obtain ⟨a, b, ha, hb, he⟩ := hread i 0 hz (hs.symm ▸ hin1)
      refine (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas (hχ i)
        (show f 1 (e i 0) ∈ (χ i).source by rw [← hs]; exact (χ i).map_target hz)
        BoundarylessManifold.isInteriorPoint (((hHs 1).contMDiffAt
          (isOpen_interior.mem_nhds hin1)).of_le (WithTop.coe_le_coe.2 le_top))).2 ?_
      simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_eq, comp_apply]
      rw [show χ i (f 1 (e i 0)) = 0 from hchpt (.inl i)]
      refine ⟨?_, fun v hv => injective_fderiv_fderiv_diagForm ha.ne' hb.ne' ?_⟩
      · refine he.fderiv_eq.trans (ContinuousLinearMap.ext fun v => ?_)
        rw [fderiv_diagForm_apply]
        simp
      · rw [map_zero]
        refine ContinuousLinearMap.ext fun v' => ?_
        rw [← he.fderiv.fderiv_eq]
        exact hv v'
    exacts [hnd₀ q, hnd₂ q]
  obtain ⟨φ, F, hF, hXF', hWall⟩ := exists_isWallSystem_of_heights hX hl hr ht' hpos hneg' heq
    hindep (by rw [hWp]; exact hT.iUnion_eq)
    (fun c d hcd => by rw [hWp]; exact hT.disjoint_interior hcd)
    (H := H) (fun c => by rw [hWp]; exact hHs c)
    (fun c x hx hne => by
      rw [hWp] at hx
      refine hXH c x hx fun hcr => hne ?_
      obtain ⟨j, rfl⟩ := hcritpt c x hx hcr
      exact (hzero j).field_eq_zero)
    (fun p hp => by
      obtain ⟨j, rfl⟩ := hzeros p hp
      exact ⟨pc j, idx j, hWp.symm ▸ hptin j, hzero j, hndj j, hptsign j⟩)
  -- the tubes
  have hφ := hWall.isFlow
  have hp01 : ∀ {y}, y ∈ T 0 → y ∈ T 1 → Wl.right y = 0 := fun {y} h0 h1 => by
    rw [← hWp] at h0 h1
    exact le_antisymm h0.2 h1.1
  set c : Fin n → ℂ × ℂ → M := fun i p => f 1 (e i p)
  have hsymm' : ∀ i p, (lc (.inl i)).symm (boxCoords p) = c i p := fun i p => by
    show (χ i).symm (boxCoords p) = _
    rw [hχsymm, ContinuousLinearEquiv.symm_apply_apply]
  have htgt : ∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), boxCoords p ∈ (lc (.inl i)).target := by
    intro i p hp
    have e1 : (χ i).symm (boxCoords p) = f 1 (e i p) := by
      rw [hχsymm, ContinuousLinearEquiv.symm_apply_apply]
    rw [hlc, OpenPartialHomeomorph.restr_target]
    refine ⟨hχmem i p hp, ?_⟩
    show (χ i).symm (boxCoords p) ∈ interior (interior (Lb i))
    rw [interior_interior, e1]
    exact hwayL i ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hflow : ∀ i p t, (∀ s ∈ uIcc 0 t, boxFlow s p ∈ sweepWay (k 1) (e i) (K i)) →
      φ t (c i p) = c i (boxFlow t p) := fun i p t hseg => by
    have hlf : ∀ s, linFlow 2 s (boxCoords p) = boxCoords (boxFlow s p) := fun s =>
      linFlow_saddleEquiv _ _ _
    rw [← hsymm' i p, flow_symm_of_segment (hlin (.inl i)) hφ hX fun s hs => by
      show linFlow 2 s (boxCoords p) ∈ _
      rw [hlf]; exact htgt i _ (hseg s hs)]
    show (lc (.inl i)).symm (linFlow 2 t (boxCoords p)) = _
    rw [hlf, hsymm']
  have hbox : ∀ i, IsFlowBox φ (c i) := fun i => by
    refine ⟨fun p hp => ?_, fun p hp p' hp' he' => ?_, fun p hp t ht'' => hflow i p t fun s hs =>
      hcenter i ?_⟩
    · refine (((hS.isSweepBox i).isLocalDiffeomorphAt p ((hS.isSweepBox i).subset
        ((hS.isSweepBox i).boxDomain_subset hp))).comp (K := 𝓡 4) (P := M) (g := f 1)
          (hg := hfl ⟨_, ((hS.isSweepBox i).sweepWay_subset (hcenter i hp)).2, fun hs =>
            hoff i p (hcenter i hp) (mem_iInter.1 hs _)⟩))
    · refine boxCoords.injective ((lc (.inl i)).symm.injOn (htgt i p (hcenter i hp))
        (htgt i p' (hcenter i hp')) ?_)
      rw [hsymm', hsymm']
      exact he'
    · have key : ∀ {a b x : ℝ}, a ≤ max 0 b → 0 ≤ x → x < 2 → Real.exp b * x < 2 →
          Real.exp a * x < 2 := by
        intro a b x hab hx0 h1 h2
        rcases le_max_iff.1 hab with ha | ha
        · exact (mul_le_of_le_one_left hx0 (Real.exp_le_one_iff.2 ha)).trans_lt h1
        · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) hx0).trans_lt h2
      simp only [boxDomain, mem_ofPred_eq, boxFlow_apply, norm_smul, Real.norm_eq_abs,
        Real.abs_exp] at ht'' hp ⊢
      rw [mem_uIcc] at hs
      constructor
      · exact key (show -s ≤ max 0 (-t) by
          rcases hs with h | h
          exacts [le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)])
          (norm_nonneg _) hp.1 ht''.1
      · exact key (show s ≤ max 0 t by
          rcases hs with h | h
          exacts [le_max_of_le_right h.2, le_max_of_le_left h.2])
          (norm_nonneg _) hp.2 ht''.2
  have hside : ∀ i s w, ∃ t, φ t (c i (boxSide (s, w))) = f 1 (incl (S i (s, w))) := fun i s w => by
    obtain ⟨t, ht0', hK', hSe⟩ := hS.exists_flow i s w
    have hseg := boxFlow_segment_mem_sweepWay (hS.isSweepBox i) hK' (by
      rw [← hSe]; exact height_incl _)
    refine ⟨t, (hflow i _ t fun s' hs' => hseg s' ?_).trans (congrArg (f 1) hSe.symm)⟩
    rwa [uIcc_of_ge ht0'] at hs'
  have hlevel : ∀ i p, Wl.right (f 1 (incl (S i p))) = 0 := fun i p => by
    obtain ⟨t, ht0', hK', hSe⟩ := hS.exists_flow i p.1 p.2
    have hway := boxFlow_segment_mem_sweepWay (hS.isSweepBox i) hK' (by
      rw [← hSe]; exact height_incl _) t ⟨le_rfl, ht0'⟩
    have hfr : incl (S i p) ∈ frontier (Trisection.model (k 1)) := range_incl ▸ mem_range_self _
    have hlt : h (incl (S i p)) < 0 := by
      rw [show incl (S i p) = _ from hSe]
      exact (hS.isSweepBox i).neg_of_mem_sweepWay hway (by rw [← hSe]; exact height_incl _)
    exact hp01 ((hsign _ hfr).1.2 hlt.le) (himg.subset (mem_image_of_mem _
      ((Model.isClosed_model _).frontier_subset hfr)))
  have hcross : ∀ i p, c i (boxSide p) ∈ IsFlowCut.crossed φ Wl.right ∧
      sideTube φ Wl.right (c i) p = f 1 (incl (S i p)) := fun i p => by
    obtain ⟨t, ht''⟩ := hside i p.1 p.2
    exact crossPoint_eq_of_flow_eq hr hφ ht'' (hlevel i p)
  have htubes : IsTubeSystem {x | Wl.right x = 0} fun i p => f 1 (incl (S i p)) := by
    have hfun : ∀ i, (fun p => f 1 (incl (S i p))) = sideTube φ Wl.right (c i) := fun i =>
      funext fun p => (hcross i p).2.symm
    have hcs : ∀ i, IsCrossedSide φ Wl.right (c i) := fun i q h1 h2 => by
      obtain ⟨s, hs⟩ : ∃ s : ℝ, (Circle.exp s : ℂ) = q.1 := ⟨q.1.arg, by
        have := Complex.norm_mul_exp_arg_mul_I q.1
        rw [h1, Complex.ofReal_one, one_mul] at this
        rw [Circle.coe_exp, this]⟩
      have := (hcross i (s, unsquash q.2)).1
      rwa [boxSide, hs, squash_unsquash h2] at this
    refine ⟨fun i => ?_, fun i t w => ?_, fun i p => ?_, fun i j s t w w' he' => ?_, hlevel⟩
    · rw [hfun i]; exact (contMDiff_sideTube hr hφ (hbox i) (hcs i)).1
    · show f 1 _ = f 1 _
      rw [hS.isTubes.periodic i t w]
    · rw [hfun i]; exact (contMDiff_sideTube hr hφ (hbox i) (hcs i)).2 p
    · have hm : ∀ x : (boundary (k 1)).carrier, incl x ∈ Trisection.model (k 1) := fun x =>
        (Model.isClosed_model _).frontier_subset (range_incl ▸ mem_range_self x)
      exact hS.isTubes.injective i j s t w w' (incl_injective (hinj (hm _) (hm _) he'))
  refine ⟨F, X, φ, Wl, hF, hXF', ?_, hWall, hWp, hWs,
    fun x hx => eventually_nhdsSet_iff_forall.1 hrate x hx⟩
  refine isFieldNode_of_boxes (N := ⟨Wl.right, n, fun i p => f 1 (incl (S i p))⟩) hX hφ
    hWall.isLinearZero hr hWall.right_neg_iff htubes hbox (fun i i' hii => ?_) (fun p => ?_) hside
  · refine (hχdis hii).mono ?_ ?_ <;> rintro _ ⟨p, hp, rfl⟩ <;>
      [exact (hgood i p (hcenter i hp)).1; exact (hgood i' p (hcenter i' hp)).1]
  · refine ⟨fun hp => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := hzeros p hp.field_eq_zero
      have h2 : idx j = 2 := (hzero j).unique hp
      rcases j with i | q | q
      · exact ⟨i, rfl⟩
      · exact absurd (hi₀ q) (by simp only [idx, Sum.elim_inr, Sum.elim_inl] at h2; omega)
      · exact absurd (hi₂ q) (by simp only [idx, Sum.elim_inr] at h2; omega)
    · rintro ⟨i, rfl⟩
      exact hzero (.inl i)

end HandleCalculus.Trisect

end
