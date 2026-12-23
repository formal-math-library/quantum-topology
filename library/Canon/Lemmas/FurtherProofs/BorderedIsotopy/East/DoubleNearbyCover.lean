/-
The glued surface of two merging sheets from a transfer of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGap
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbyGlued
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoublePair
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Ramification.Basic

/-!
# The glued surface from a transfer of a twisted curve

A simple twisted curve with an injective lift of the deformed projection on the old source off the
inner parts of two sheets and with a double sheet over the same half disc, the two agreeing on the
collar and apart inside, lives on the glued surface: only its projection to the strip matters.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.isGlued_of_transfer`: the source is the glued surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Strips.East.DoublePair

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

/-- **The glued surface from a transfer.**  A simple curve with a lift of the old source off the
inner parts and a double sheet, agreeing on the collar and apart inside, lives on the glued
surface. -/
theorem isGlued_of_transfer (D : DoublePair M t₀) {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ}
    (hsmall : 0 < s.1 ∧ 0 < s.2 ∧ 8 * s.1 < D.gluingRadius ∧ 8 * s.2 < D.gluingRadius)
    (hR : D.radius ≤ 1 / 2)
    (hshift : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im},
      M.data.deform b (D.sheet k w) = eastPoint (t₀ + β) w)
    (hstrip : ∀ a ∉ Pm ∪ Pp, (M.data.deform b a).re ∈ Icc (0 : ℝ) 1) (hdisj : Disjoint Pm Pp)
    {B : Set ℂ} (hB : B.Finite)
    (hdeg : ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c ∉ B →
      {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c}.ncard = H.genus)
    {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
    {J' : H.StructureFamily} {x' y' : H.Generator}
    {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {P' Q' E' : Set X'} {u' : X' → H.Surface}
    {v' : X' → ℂ} (h' : IsSimpleCurve H J' x' y' ρ' P' Q' E' u' v') {i : X → X'} {j : ℂ → X'}
    (hic : ContinuousOn i D.outer) (hii : InjOn i D.outer)
    (hcomm : ∀ a ∈ D.outer,
      completion v' P' Q' (i a) = completion (M.data.deform b) Pm Pp a)
    {R : ℝ} (hR2 : 2 * D.gluingRadius < R) (hj : IsDoubleSheet P' Q' v' (t₀ + β) R s.1 s.2 j)
    (hcollar : ∀ k, ∀ w : ℂ, D.gluingRadius ≤ ‖w‖ → ‖w‖ ≤ 2 * D.gluingRadius → 0 ≤ w.im →
      i (D.sheet k w) = j (sheetRoot s.1 s.2 k w))
    (hapart : ∀ a ∈ D.outer, ∀ z ∈ D.piece s, ‖doubleCover s.1 s.2 z‖ < D.gluingRadius →
      i a ≠ j z) :
    D.IsGlued b β s (completion v' P' Q') i j := by
  classical
  have := h'.source.1
  have := h'.source.2
  have hv' := h'.isStripMap
  obtain ⟨hp, hq, hpr, hqr⟩ := hsmall
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  set r := D.gluingRadius with hrdef
  have hsub : D.piece s ⊆ doubleDomain s.1 s.2 R := fun z hz =>
    ⟨hz.2.1, hz.1, mem_ball_zero_iff.2 (hz.2.2.trans_lt hR2)⟩
  have hball : ∀ {w : ℂ}, ‖w‖ ≤ 2 * r → 0 ≤ w.im →
      w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} := fun hw hi =>
    ⟨mem_ball_zero_iff.2 (hw.trans_lt (by linarith)), hi⟩
  -- the old points that are not in the part
  have hnot : ∀ a, a ∉ D.outer → ∃ l w, w ∈ ball (0 : ℂ) r ∩ {w | 0 ≤ w.im} ∧ a = D.sheet l w ∧
      M.data.deform b a = eastPoint (t₀ + β) w := fun a ha => by
    simp only [outer, mem_ofPred_eq, not_forall, not_not] at ha
    obtain ⟨l, w, hw, rfl⟩ := ha
    exact ⟨l, w, hw, rfl, hshift l w (hball (by linarith [mem_ball_zero_iff.1 hw.1]) hw.2)⟩
  -- the sheets over the collar are in the part
  have hsheet : ∀ l {w : ℂ}, r ≤ ‖w‖ → ‖w‖ ≤ 2 * r → 0 ≤ w.im → D.sheet l w ∈ D.outer := by
    intro l w hrw hw2 hwi l' ⟨w', hw', he⟩
    have hw'' := hball (w := w') (by linarith [mem_ball_zero_iff.1 hw'.1]) hw'.2
    obtain rfl : l' = l := D.eq_of_mem_disc (D.sheet_spec l' hw'').1
      (he ▸ (D.sheet_spec l (hball hw2 hwi)).1)
    have hwe : w' = w := by
      rw [← (D.sheet_spec l' hw'').2.1, he, (D.sheet_spec l' (hball hw2 hwi)).2.1]
    exact (hwe ▸ mem_ball_zero_iff.1 hw'.1).not_ge hrw
  -- the two maps over the strip
  have hileft : ∀ a ∈ D.outer, a ∉ Pm ∪ Pp →
      i a ∉ P' ∪ Q' ∧ v' (i a) = M.data.deform b a := fun a ha haP => by
    have he := hcomm a ha
    rw [IsStripMap.completion_of_notMem haP] at he
    have hnP : i a ∉ P' ∪ Q' := by
      rintro (hP | hQ)
      · exact (toDisc_ne (hstrip a haP)).1 (he ▸ hv'.completion_eq_one_iff.2 hP)
      · exact (toDisc_ne (hstrip a haP)).2 (he ▸ hv'.completion_eq_neg_one_iff.2 hQ)
    rw [IsStripMap.completion_of_notMem hnP] at he
    exact ⟨hnP, toDisc_inj (hv'.strip _ hnP) (hstrip a haP) he⟩
  have hright : ∀ z ∈ D.piece s, j z ∉ P' ∪ Q' ∧
      v' (j z) = eastPoint (t₀ + β) (doubleCover s.1 s.2 z) := fun z hz => hj.lifts z (hsub hz)
  refine D.isGlued_of_cover ⟨hp, hq, hpr, hqr⟩ hR hshift hstrip hdisj
    ⟨hv'.isDiscMap, hv'.isNowhereConstant⟩ (fun q => hv'.mem_boundary_iff_norm_completion q)
    hic (hj.continuousOn.mono hsub) hii (hj.injOn.mono hsub) ?_ hcomm
    (fun z hz => by rw [IsStripMap.completion_of_notMem (hright z hz).1, (hright z hz).2]) ?_
  · -- the two parts cover the source
    intro q
    set A := i '' D.outer ∪ j '' D.piece s
    suffices hqA : q ∈ A by exact hqA
    have hA : IsClosed A :=
      ((D.isClosed_outer.isCompact.image_of_continuousOn hic).union
        ((isCompact_doublePiece hp hq (2 * r)).image_of_continuousOn
          (hj.continuousOn.mono hsub))).isClosed
    obtain ⟨hle, -, hbad⟩ := h'.fibre_bounds
    set bad : Set ℂ := B ∪ {c | c.re ∈ Icc (0 : ℝ) 1 ∧
      {x | x ∉ P' ∪ Q' ∧ v' x = c}.ncard ≠ H.genus} ∪
        {eastPoint (t₀ + β) ⟨s.2 - s.1, 2 * √(s.1 * s.2)⟩}
    have hbadf : bad.Finite := (hB.union hbad).union (finite_singleton _)
    have hWfin : Aᶜ.Finite := by
      refine ((h'.punctures.1.subset subset_union_left).union
        ((hbadf.inter_of_left {c | c.re ∈ Icc (0 : ℝ) 1}).biUnion
          fun c hc => (hle c hc.2).1)).subset fun x hx => ?_
      by_cases hxP : x ∈ P' ∪ Q'
      · exact .inl hxP
      refine .inr (mem_biUnion (x := v' x) ⟨?_, hv'.strip x hxP⟩ ⟨hxP, rfl⟩)
      by_contra hgood
      have hre := hv'.strip x hxP
      set F' := {y | y ∉ P' ∪ Q' ∧ v' y = v' x}
      have hF' : F'.ncard = H.genus := not_not.1 fun hne => hgood (.inl (.inr ⟨hre, hne⟩))
      have hF'f : F'.Finite := (hle _ hre).1
      have hg : 0 < H.genus := hF' ▸ (ncard_pos hF'f).2 ⟨x, hxP, rfl⟩
      set F := {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = v' x}
      have hF : F.ncard = H.genus := hdeg _ hre fun hc => hgood (.inl (.inl hc))
      have hFf : F.Finite := finite_of_ncard_pos (hF ▸ hg)
      have himg : ∀ a ∈ F ∩ D.outer, i a ∈ F' := fun a ha =>
        ⟨(hileft a ha.2 ha.1.1).1, (hileft a ha.2 ha.1.1).2.trans ha.1.2⟩
      refine hx ?_
      by_cases hc : v' x ∈ eastPoint (t₀ + β) '' (ball 0 r ∩ {w | 0 ≤ w.im})
      · obtain ⟨w, hw, hwc⟩ := hc
        have hwD := hball (by linarith [mem_ball_zero_iff.1 hw.1]) hw.2
        set S := range fun l => D.sheet l w
        have hSF : S ⊆ F := by
          rintro _ ⟨l, rfl⟩
          exact ⟨D.sheet_notMem l hwD, (hshift l w hwD).trans hwc⟩
        have hS : S.ncard = 2 := by
          rw [ncard_range_of_injective fun l l' e => D.eq_of_mem_disc (D.sheet_spec l hwD).1
              ((show D.sheet l w = D.sheet l' w from e) ▸ (D.sheet_spec l' hwD).1),
            Nat.card_eq_fintype_card, Fintype.card_bool]
        have hFS : F \ S ⊆ D.outer := fun a ha => by_contra fun hn => by
          obtain ⟨l, w', -, rfl, he⟩ := hnot a hn
          exact ha.2 ⟨l, by rw [eastPoint_injective _ (he.symm.trans (ha.1.2.trans hwc.symm))]⟩
        obtain ⟨hRf, -, hR2'⟩ := ncard_doubleCover_fibre hp hq hw.2
        set Rt := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0 ∧ doubleCover s.1 s.2 z = w}
        have hRt : Rt.ncard = 2 :=
          hR2'.2 fun e => hgood (.inr (by rw [mem_singleton_iff, ← hwc, e]))
        have hRp : Rt ⊆ D.piece s := fun z hz => IsGlued.root_mem_piece hw.1 hz.1 hz.2.1 hz.2.2
        have hdis : Disjoint (i '' (F \ S)) (j '' Rt) := by
          rw [disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨z, hz, he⟩
          exact hapart a (hFS ha) z (hRp hz)
            (by rw [hz.2.2]; exact mem_ball_zero_iff.1 hw.1) he.symm
        have hsubF : i '' (F \ S) ∪ j '' Rt ⊆ F' := by
          rintro _ (⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩)
          · exact himg a ⟨ha.1, hFS ha⟩
          · exact ⟨(hright z (hRp hz)).1, by rw [(hright z (hRp hz)).2, hz.2.2, hwc]⟩
        have h2 : 2 ≤ H.genus := hF ▸ hS ▸ ncard_le_ncard hSF hFf
        have heq := eq_of_subset_of_ncard_le hsubF (by
          rw [ncard_union_eq hdis ((hFf.sdiff).image i) (hRf.image j),
            (hii.mono hFS).ncard_image, (hj.injOn.mono (hRp.trans hsub)).ncard_image,
            ncard_sdiff hSF (finite_range _), hS, hF, hRt, hF']
          omega) hF'f
        exact union_subset_union (image_mono hFS) (image_mono hRp)
          (heq.ge (show x ∈ F' from ⟨hxP, rfl⟩))
      · have hFo : F ⊆ D.outer := fun a ha => by_contra fun hn => by
          obtain ⟨l, w, hw, -, he⟩ := hnot a hn
          exact hc ⟨w, hw, he.symm.trans ha.2⟩
        have hsubF : i '' F ⊆ F' := image_subset_iff.2 fun a ha => himg a ⟨ha, hFo ha⟩
        have heq := eq_of_subset_of_ncard_le hsubF
          (by rw [(hii.mono hFo).ncard_image, hF, hF']) hF'f
        exact .inl (image_mono hFo (heq.ge (show x ∈ F' from ⟨hxP, rfl⟩)))
    by_contra hqA
    have h1 : ∀ᶠ x in 𝓝[≠] q, x ∈ Aᶜ :=
      eventually_nhdsWithin_of_eventually_nhds (hA.isOpen_compl.mem_nhds hqA)
    have h2 : ∀ᶠ x in 𝓝[≠] q, x ∉ Aᶜ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((hWfin.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
        self_mem_nhdsWithin] with x hx hne h
      exact hx ⟨h, hne⟩
    have := IsStripMap.neBot_punctured q
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    exact hx2 hx1
  · -- the identifications
    intro a ha z hz
    refine ⟨fun he => ?_, ?_⟩
    · have hrw : r ≤ ‖doubleCover s.1 s.2 z‖ := not_lt.1 fun hlt' => hapart a ha z hz hlt' he
      refine ⟨hrw, hii ha (hsheet _ hrw hz.2.2 (doubleCover_im_nonneg hp.le hq.le hz.1)) ?_⟩
      rw [he, hcollar _ _ hrw hz.2.2 (doubleCover_im_nonneg hp.le hq.le hz.1),
        ← eq_sheetRoot hp hq hz.1 hz.2.1 (by linarith) (by linarith)]
    · rintro ⟨hrw, rfl⟩
      rw [hcollar _ _ hrw hz.2.2 (doubleCover_im_nonneg hp.le hq.le hz.1),
        ← eq_sheetRoot hp hq hz.1 hz.2.1 (by linarith) (by linarith)]

end BorderedFloer.Isotopy.East.DoublePair

end
