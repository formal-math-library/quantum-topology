/-
The code of the diagram closed by the peripheral circle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.PeripheralGluing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedArcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedFrames
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedMarked
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.ClosedSectors
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.ReadingCode

/-!
# The code of the closed diagram

The crossings of the closed diagram are those of a code of the bordered diagram and one on each
ray where it meets the collar.  An arc of the code that ends at the puncture goes on through the
collar into the cap and comes back on the opposite ray.  So the code read off the closed diagram
is glued from that code and the code of the peripheral circle.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.IsClosing.exists_closedReading`: the code, with its
  reading.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing BorderedFloer.CodeGluing BorderedFloer.CurvePairing
  FloerTheory.BorderedUniqueness.CodeSquare
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar halfCircle)
open Function (uncurry)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

/-- The crossings of the peripheral code by the ends at its extra point. -/
theorem endOf_crossing : ∀ j : ZMod 4, Peripheral.endOf (Peripheral.crossing j) = j := by
  decide

/-- The marked corners outside the peripheral circle are those of the two corners at its extra
point beside the basepoint. -/
theorem peripheral_outside : ∀ q : Fin 5, q ≠ 0 → ∀ j : ZMod 4,
    ((q, 1) ∈ Peripheral.marked ↔ Peripheral.endOf q = 0) ∧
    ((q, 2) ∈ Peripheral.marked ↔ Peripheral.endOf q = 1) ∧
    ((0, j) ∈ faceOf Peripheral.edge (q, 1) ↔ j = Peripheral.endOf q) ∧
    ((0, j) ∈ faceOf Peripheral.edge (q, 2) ↔ j = Peripheral.endOf q - 1) ∧
    (q, 0) ∈ Peripheral.marked ∧ (q, 3) ∈ Peripheral.marked := by
  decide +kernel

/-- The ray of a crossing on the peripheral circle lies on the arc of its loop. -/
theorem matching_rimRay : ∀ q : Fin 5, q ≠ 0 → ∀ s : Fin 2, Peripheral.low q = Sum.inr s →
    s.rev = torusCircle.matching (endRay (1 - Peripheral.endOf q)) := by
  decide

variable {H : AnalyticBorderedDiagram torusCircle} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y]
  {ι : OpenPartialHomeomorph (GluedSurface cap H) Y} {ε : ℝ} {w : Y}
  (h : IsClosing H ε ι w) {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) {m : ℕ}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {v : H.Surface}
  (hcode : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c v)
  (hc : IsLoopCode p₀ edge low P) (hn : IsNiceBordered H)
include h hγ hcode hc hn

/-- **The code of the closed diagram**, glued from the code and that of the peripheral circle. -/
theorem IsClosing.exists_closedReading :
    ∃ (edge' : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 →
        Fin (Fintype.card (CloseVertex p₀)) × ZMod 4)
      (circ : Fin (Fintype.card (CloseVertex p₀)) × Bool → Fin (H.alphaCount + 2))
      (P' : Finset (Fin (Fintype.card (CloseVertex p₀)) × ZMod 4))
      (σ : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 ≃
        (FarFloer.Based.Cells.cellPair (closedDiagram h)).Dart),
      IsGluedCode p₀ edge low up P (0 : Fin 5) Peripheral.edge Peripheral.low Peripheral.up
          Peripheral.marked (closeVertex p₀) closeLower closeUpper edge' circ P' ∧
        CodeCells.IsReading (FarFloer.Based.Cells.cellPair (closedDiagram h)) w edge' circ P'
          σ := by
  classical
  set Q := FarFloer.Based.Cells.cellPair (closedDiagram h)
  have hγ' := isLoopPairAt_iff.2 hγ
  have hZ : ∀ s, torusCircle.matching (frontEnd s) = torusCircle.matching (backEnd s) := by decide
  -- the crossings
  obtain ⟨hinj, hrange⟩ := h.crossPoint_spec hγ hcode
  let X : CloseVertex p₀ → Q.Crossing := fun z =>
    ⟨crossPoint ι pt z, hrange ▸ mem_range_self z⟩
  have hXi : Injective X := fun z z' e => hinj (congrArg Subtype.val e :)
  have hXs : Surjective X := fun x => by
    obtain ⟨z, hz⟩ : x.1 ∈ range (crossPoint ι pt : CloseVertex p₀ → Y) := hrange.symm ▸ x.2
    exact ⟨z, Subtype.ext hz⟩
  -- the shifts against the frames
  choose t₁ ht₁ hev₁ hq₁ using fun p : {p // p ≠ p₀} =>
    h.exists_codeShift hγ hcode p.2 (X (.inl p)) rfl
  choose t₂ ht₂ hev₂ hin₂ hout₂ using fun q : {q : Fin 5 // q ≠ 0} =>
    h.exists_rimShift (endRay (1 - Peripheral.endOf q.1)) (X (.inr q)) rfl
  let T : CloseVertex p₀ → ZMod 4 := Sum.elim t₁ t₂
  have hT : ∀ z, T z = 0 ∨ T z = 2 := fun z => by
    rcases z with p | q
    exacts [ht₁ p, ht₂ q]
  let e := closeVertex p₀
  let σ : Fin _ × ZMod 4 ≃ Q.Dart := (e.symm.prodCongr (Equiv.refl _)).trans
    (Equiv.prodShear (Equiv.ofBijective X ⟨hXi, hXs⟩) fun z => Equiv.addRight (T z))
  have hσ : ∀ z j, σ (e z, j) = (X z, j + T z) := fun z j => by
    show (X (e.symm (e z)), j + T (e.symm (e z))) = _
    rw [Equiv.symm_apply_apply]
  set edge' := fun d => σ.symm (Q.flipDart (σ d))
  set circ := fun i : Fin (Fintype.card (CloseVertex p₀)) × Bool =>
    (Q.frame (X (e.symm i.1))).index i.2
  set P' := Finset.univ.filter fun d => Q.IsMarked {w} (σ d)
  have hfam : ∀ d, Q.family (σ d) = CodeDarts.endColour d := fun d => by
    obtain ⟨z, hz⟩ := e.surjective d.1
    rw [← Prod.mk.eta (p := d), ← hz, hσ]
    show Cells.endFamily (d.2 + T z) = Cells.endFamily d.2
    rcases hT z with e | e <;> rw [e] <;> generalize d.2 = j <;> revert j <;> decide
  have hcurve : ∀ d, Q.curveIndex (σ d) = circ (d.1, CodeDarts.endColour d) := fun d => by
    obtain ⟨z, hz⟩ := e.surjective d.1
    rw [Cells.CurvePair.curveIndex, hfam, ← Prod.mk.eta (p := d), ← hz, hσ]
    show _ = (Q.frame (X (e.symm (e z)))).index _
    rw [Equiv.symm_apply_apply]
  have hw : w ∈ Q.off := by
    rw [h.off_cellPair]
    rintro ⟨g, hg, he⟩
    exact h.notMem_target (he ▸ ι.map_source (h.curves_subset hg))
  -- the points of the quarters tell the marked corners
  have hmark : ∀ z (k : ZMod 4) (y : Y), y ∈ Q.quarter (X z, k + T z) →
      ((e z, k) ∈ P' ↔ w ∈ Q.regionOf y) := fun z k y hy => by
    refine Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)).trans ?_)
    rw [hσ, Cells.CurvePair.IsMarked]
    refine (disjoint_singleton_right.not.trans not_not).trans ?_
    have hyR := Q.quarter_subset_cornerRegion _ hy
    rw [show Q.regionOf y = Q.cornerRegion _ from (connectedComponentIn_eq hyR).symm]
    exact Iff.rfl
  -- the code's own points
  have houter : ∀ {y : H.Surface}, y ∉ H.endChart.symm '' closedBall 0 (5 / 8) →
      y ∈ (closingMap ι).source →
      y ∈ (outerMap ι).source ∧ closingMap ι y = outerMap ι y := fun hy hys =>
    ⟨(mem_outerMap_source_iff hy).2 hys, (outerMap_of_notMem hy).symm⟩
  have hread : CodeCells.IsReading Q w edge' circ P' σ :=
    { rot := fun i j => by
        obtain ⟨z, rfl⟩ := e.surjective i
        rw [hσ, hσ, add_right_comm]
      flip := fun d => σ.apply_symm_apply _
      family := hfam
      curve := hcurve
      base := fun d => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
      isDisc := fun d hm => by
        obtain ⟨y, hy, hd, hyd⟩ := h.exists_outerMap_of_notMem (Q.cornerPoint_mem_off d)
          (disjoint_singleton_right.1 (not_not.1 hm))
        obtain ⟨hsrc, hreg, -⟩ := h.regionOf_outerMap hy hd
        obtain ⟨φ⟩ := (exists_corner_of_disjoint hγ hcode hn hy hd).1
        have he : Q.cornerRegion d = outerMap ι '' connectedComponentIn _ y :=
          (congrArg Q.regionOf hyd.symm).trans hreg
        exact ⟨(Homeomorph.setCongr he).trans
          (((outerMap ι).homeomorphOfImageSubsetSource hsrc rfl).symm.trans φ)⟩
      exists_corner := fun u hu hwu => by
        obtain ⟨y, hy, hd, rfl⟩ := h.exists_outerMap_of_notMem hu hwu
        obtain ⟨p, k, hp, hR⟩ := (exists_corner_of_disjoint hγ hcode hn hy hd).2
        obtain ⟨y', hy', hy'd, hy's, hq⟩ := hq₁ ⟨p, hp⟩ k
        rw [(houter hy'd hy's).2] at hq
        refine ⟨(X (.inl ⟨p, hp⟩), k + t₁ ⟨p, hp⟩), ?_⟩
        obtain ⟨-, hreg, -⟩ := h.regionOf_outerMap hy hd
        have hmem : outerMap ι y' ∈ Q.regionOf (outerMap ι y) :=
          hreg.symm ▸ mem_image_of_mem _ (hR ▸ hy')
        exact (connectedComponentIn_eq (Q.quarter_subset_cornerRegion _ hq)).trans
          (connectedComponentIn_eq hmem).symm }
  -- the circles
  have hindex : ∀ z c u, (X z).1 ∈ range (Q.curve c u) → circ (e z, c) = u := fun z c u hu => by
    obtain ⟨v, hv⟩ := hu
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    have h' := (Q.frame (X z)).path_angle c
    show (Q.frame (X (e.symm (e z)))).index c = u
    rw [Equiv.symm_apply_apply]
    exact (Q.eq_of_path_eq (h'.trans hv.symm)).1
  -- ends joined off the crossings
  have hjoin : ∀ z z' (k k' : ZMod 4) (A : Set Y), IsPreconnected A →
      A ⊆ (Q.union false ∪ Q.union true) \ Q.crossings →
      (A ∩ Q.edgePath (X z, k + T z) '' Ioo 0 1).Nonempty →
      (A ∩ Q.edgePath (X z', k' + T z') '' Ioo 0 1).Nonempty →
      (z, k) ≠ (z', k') → edge' (e z, k) = (e z', k') := fun z z' k k' A hA hAs hm hm' hne => by
    show σ.symm _ = _
    rw [σ.symm_apply_eq, hσ, hσ]
    refine flipDart_eq_of_meets (S := (closedDiagram h).Surface) (P := Q) hA hAs hm hm'
      fun h => hne ?_
    obtain rfl := hXi (congrArg Prod.fst h)
    exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd h :))
  have hmeet : ∀ {A : Set Y} (p : {p // p ≠ p₀}) (k : ZMod 4),
      (∃ᶠ x in 𝓝 (pt p.1), (∃ r ∈ Ioo (0 : ℝ) 1,
        x = ((c p.1).symm (r * Complex.I ^ k.val) : H.Surface)) ∧ closingMap ι x ∈ A) →
      (A ∩ Q.edgePath (X (.inl p), k + t₁ p) '' Ioo 0 1).Nonempty := fun {A} p k hA => by
    obtain ⟨y, hy, ⟨r, hr, he⟩, hyA⟩ := ((hev₁ p k).and_frequently hA).exists
    exact ⟨_, hyA, hy r hr he⟩
  have hrim : ∀ (q : {q : Fin 5 // q ≠ 0}) (p : {p // p ≠ p₀}) (k j : ZMod 4),
      edge (p.1, k) = (p₀, j) → Peripheral.edge (0, 1 - j) = (q.1, 2) →
      edge' (e (.inl p), k) = (e (.inr q), 2) ∧ edge' (e (.inr q), 2) = (e (.inl p), k) := by
    intro q p k j he he'
    obtain ⟨A, hA, hAs, hm, -, hend⟩ := h.exists_codeArc hγ hcode (d := (p.1, k)) p.2
    obtain ⟨η, hη, hend⟩ := hend (congrArg Prod.fst he)
    rw [he] at hend
    have hE : endRay (1 - Peripheral.endOf q.1) = endRay j := by
      rw [← show Peripheral.crossing (1 - j) = q.1 by
        rw [peripheral_edge_zero] at he'; exact congrArg Prod.fst he', endOf_crossing,
        sub_sub_cancel]
    obtain ⟨η', hη', -, -, hout, -⟩ := hev₂ q
    set s := 1 / 2 + min η η' / 2 with hs_def
    have hlt : min η η' / 2 < min η η' := half_lt_self (lt_min hη hη')
    have hs : ∀ η'' : ℝ, min η η' ≤ η'' → s ∈ Ioo (1 / 2 : ℝ) (1 / 2 + η'') := fun η'' h' =>
      ⟨by linarith [lt_min hη hη'], by linarith⟩
    have hr : (A ∩ Q.edgePath (X (.inr q), 2 + t₂ q) '' Ioo 0 1).Nonempty :=
      ⟨_, hE ▸ hend s (hs η (min_le_left _ _)), hout s (hs η' (min_le_right _ _))⟩
    exact ⟨hjoin (.inl p) (.inr q) k 2 A hA hAs (hmeet p k hm) hr
        fun e' => Sum.inl_ne_inr (congrArg Prod.fst e'),
      hjoin (.inr q) (.inl p) 2 k A hA hAs hr (hmeet p k hm)
        fun e' => Sum.inr_ne_inl (congrArg Prod.fst e')⟩
  refine ⟨edge', circ, P', σ, ?_, hread⟩
  refine
    { edge_edge := fun d => by simp [edge', Q.flipDart_flipDart]
      edge_left := fun p p' k k' he => ?_
      edge_right := fun q q' k k' he => ?_
      edge_left_right := fun p q k k' j he he' => ?_
      edge_right_left := fun q p k k' j he he' => ?_
      circ_left := fun p => hindex _ false _ ?_
      circ_right := fun q => hindex _ false _ ?_
      circ_upper := fun z => hindex z true _ ?_
      mem_left := fun p k => ?_
      mem_right := fun q k => ?_ }
  · obtain ⟨A, hA, hAs, hm, hm', -⟩ := h.exists_codeArc hγ hcode (d := (p.1, k)) p.2
    have h' := hm' (by rw [he]; exact p'.2)
    rw [he] at h'
    refine hjoin (.inl p) (.inl p') k k' A hA hAs (hmeet p k hm) (hmeet p' k' h')
      fun h => hc.edge_ne (p.1, k) ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [he, ← Sum.inl.inj h1, h2]
  · have hne : ((Sum.inr q : CloseVertex p₀), k) ≠ (Sum.inr q', k') := fun h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Peripheral.isLoopCode.edge_ne (q.1, k) (by rw [he, ← Sum.inr.inj h1, h2])
    obtain ⟨η₁, hη₁, h0, h1, -, h3⟩ := hev₂ q
    obtain ⟨η₂, hη₂, h0', h1', -, h3'⟩ := hev₂ q'
    rw [Peripheral.edge, if_neg q.2] at he
    rcases quarter_cases k with rfl | rfl | rfl | rfl <;>
      simp [show ((2 : ZMod 4) = 0) = False by decide, show ((2 : ZMod 4) = 1) = False by decide,
        show ((3 : ZMod 4) = 0) = False by decide, show ((3 : ZMod 4) = 1) = False by decide,
        show ((3 : ZMod 4) = 2) = False by decide, show ((1 : ZMod 4) = 0) = False by decide]
        at he
    · obtain ⟨he1, rfl⟩ := he
      obtain ⟨A, hA, hAs, η, hη, hcap⟩ := h.exists_capArc (Peripheral.endOf q.1)
      have hE : endRay (1 - Peripheral.endOf q'.1) = endRay (3 - Peripheral.endOf q.1) := by
        rw [← he1, endOf_crossing]
        exact congrArg endRay ((by decide : ∀ i : ZMod 4, 1 - (i + 2) = 3 - i) _)
      set u := min η (min η₁ η₂) / 2 with hu
      have hpos : 0 < u := half_pos (lt_min hη (lt_min hη₁ hη₂))
      have hs : ∀ η' : ℝ, min η (min η₁ η₂) ≤ η' →
          1 / 2 - u ∈ Ioo (1 / 2 - η' : ℝ) (1 / 2) := fun η' h' =>
        ⟨by linarith, by linarith⟩
      obtain ⟨hA1, hA2⟩ := hcap _ (hs η (min_le_left _ _))
      exact hjoin (.inr q) (.inr q') 0 0 A hA hAs
        ⟨_, hA1, h0 _ (hs η₁ ((min_le_right _ _).trans (min_le_left _ _)))⟩
        ⟨_, hA2, hE ▸ h0' _ (hs η₂ ((min_le_right _ _).trans (min_le_right _ _)))⟩ hne
    · obtain ⟨he1, rfl⟩ := he
      obtain ⟨A, hA, hAs, η, hη, harc⟩ := h.exists_collarArc (Peripheral.endOf q.1)
      have hE : endRay (1 - Peripheral.endOf q'.1) = endRay (-Peripheral.endOf q.1) := by
        rw [← he1, endOf_crossing]
        congr 1
        ring
      set u := min η (min η₁ η₂) / 2 with hu
      have hpos : 0 < u := half_pos (lt_min hη (lt_min hη₁ hη₂))
      have hs : ∀ η' : ℝ, min η (min η₁ η₂) ≤ η' → u ∈ Ioo (0 : ℝ) η' := fun η' h' =>
        ⟨hpos, by linarith⟩
      obtain ⟨hA1, hA2⟩ := harc _ (hs η (min_le_left _ _))
      exact hjoin (.inr q) (.inr q') 1 3 A hA hAs
        ⟨_, hA1, h1 _ (hs η₁ ((min_le_right _ _).trans (min_le_left _ _)))⟩
        ⟨_, hA2, hE ▸ h3' _ (hs η₂ ((min_le_right _ _).trans (min_le_right _ _)))⟩ hne
    · exact absurd he.1.symm q'.2
    · obtain ⟨he1, rfl⟩ := he
      obtain ⟨A, hA, hAs, η, hη, harc⟩ := h.exists_collarArc (Peripheral.endOf q.1 - 1)
      have hE : endRay (1 - Peripheral.endOf q.1) = endRay (-(Peripheral.endOf q.1 - 1)) := by
        congr 1
        ring
      have hE' : endRay (1 - Peripheral.endOf q'.1) =
          endRay (1 - (Peripheral.endOf q.1 - 1)) := by
        rw [← he1, endOf_crossing]
      set u := min η (min η₁ η₂) / 2 with hu
      have hpos : 0 < u := half_pos (lt_min hη (lt_min hη₁ hη₂))
      have hs : ∀ η' : ℝ, min η (min η₁ η₂) ≤ η' → u ∈ Ioo (0 : ℝ) η' := fun η' h' =>
        ⟨hpos, by linarith⟩
      obtain ⟨hA1, hA2⟩ := harc _ (hs η (min_le_left _ _))
      exact hjoin (.inr q) (.inr q') 3 1 A hA hAs
        ⟨_, hA2, hE ▸ h3 _ (hs η₁ ((min_le_right _ _).trans (min_le_left _ _)))⟩
        ⟨_, hA1, hE' ▸ h1' _ (hs η₂ ((min_le_right _ _).trans (min_le_right _ _)))⟩ hne
  · obtain rfl : k' = 2 := by
      rw [peripheral_edge_zero] at he'
      exact (congrArg Prod.snd he').symm
    exact (hrim q p k j he he').1
  · obtain ⟨rfl, hq⟩ := peripheral_edge_eq_zero q.1 k q.2 (congrArg Prod.fst he)
    rw [he] at hq
    exact (hrim q p k' (1 - j) (by rw [← he', hc.edge_edge])
      (by rw [sub_sub_cancel, peripheral_edge_zero, ← hq])).2
  · show closingMap ι (pt p.1) ∈ range (ι ∘ closedLower H (closeLower (Sum.map _ id (low p.1))))
    obtain ⟨hm, hs, -⟩ := h.pt_mem hγ hcode p.2
    rw [range_comp]
    refine mem_image_of_mem ι ?_
    obtain ⟨u, hu⟩ := (hcode.2.1 p.1 p.2).1
    rcases hlo : low p.1 with i | s <;> rw [hlo] at hu <;>
      simp only [closedLower, Sum.map_inl, Sum.map_inr, id, Equiv.symm_apply_apply, Sum.elim_inl]
    · exact ⟨u, congrArg (right cap H) hu⟩
    · rw [show lowerCircle cap H (Sum.inr s) = gluedArcCircle cap H s from rfl,
        range_gluedArcCircle]
      exact (mem_gluedArc_iff cap H _ _).2 (.inr (.inl ⟨_,
        ⟨(hγ s).2.1 ▸ ⟨u, hu⟩, notMem_disc H hs (ball_subset_ball (by norm_num))⟩, rfl⟩))
  · show closingMap ι (rimPoint H q) ∈
      range (ι ∘ closedLower H (closeLower (Sum.map _ Fin.rev (Peripheral.low q.1))))
    obtain ⟨-, -, -, hout⟩ := rayPoint_half_mem (H := H) (endRay (1 - Peripheral.endOf q.1))
    rw [range_comp]
    refine mem_image_of_mem ι ?_
    rcases hlo : Peripheral.low q.1 with i | s
    · exact i.elim0
    simp only [closedLower, Equiv.symm_apply_apply, Sum.map_inr, id]
    rw [matching_rimRay q.1 q.2 s hlo]
    rw [show lowerCircle cap H (Sum.inr _) = gluedArcCircle cap H _ from rfl, range_gluedArcCircle]
    exact (mem_gluedArc_iff cap H _ _).2 (.inr (.inl ⟨_,
      ⟨(rayPoint_spec H _ ⟨by norm_num, by norm_num⟩).2.2.2, hout⟩, rfl⟩))
  · show (X z).1 ∈ range (ι ∘ closedUpper H (closeUpper _))
    rw [range_comp]
    rcases z with p | q <;> refine mem_image_of_mem ι ?_ <;>
      simp only [closedUpper, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
        Sum.elim_inr]
    · obtain ⟨u, hu⟩ := (hcode.2.1 p.1 p.2).2
      exact ⟨u, congrArg (right cap H) hu⟩
    · obtain ⟨u, hu⟩ := (rayPoint_half_mem (H := H) (endRay (1 - Peripheral.endOf q.1))).1
      exact ⟨u, congrArg (right cap H) hu⟩
  · obtain ⟨y, hy, hyd, hys, hyq⟩ := hq₁ p k
    rw [(houter hyd hys).2] at hyq
    refine (hmark (.inl p) k _ hyq).trans
      ((h.mem_regionOf_iff_mem hγ hcode hc.base_mem hy (houter hyd hys).1).trans
        ⟨Or.inl, fun h' => h'.elim id fun ⟨j, hj, hj0⟩ => ?_⟩)
    have : j = 0 := neg_eq_zero.1
      ((by decide : ∀ i : ZMod 4, ((0 : Fin 5), i) ∈ Peripheral.marked → i = 0) _ hj0)
    subst this
    exact (hc.mem_iff_of_mem_faceOf hj).1 hc.base_mem
  · obtain ⟨hm1, hm2, -, -, hm0, hm3⟩ := peripheral_outside q.1 q.2 0
    have hf1 := fun j => (peripheral_outside q.1 q.2 j).2.2.1
    have hf2 := fun j => (peripheral_outside q.1 q.2 j).2.2.2.1
    obtain ⟨δ, hδ, hgap, hp1, hp2⟩ := hout₂ q
    have hin : ∀ k : ZMod 4, k = 0 ∨ k = 3 → (e (.inr q), k) ∈ P' := fun k hk => by
      obtain ⟨r, hr, θ, hrs, hrq⟩ := hin₂ q k hk
      exact (hmark (.inr q) k _ hrq).2
        (h.mem_regionOf_inside hr hrs (Q.quarter_subset_off _ hrq))
    have hout : ∀ (k : ZMod 4) (d : Fin m × ZMod 4) (r θ : ℝ),
        r ∈ Ioo (1 / 2 : ℝ) (7 / 12) → chartPolar H r θ ∈ (closingMap ι).source →
        closingMap ι (chartPolar H r θ) ∈ Q.quarter (X (.inr q), k + t₂ q) →
        chartPolar H (5 * (r - 1 / 2)) θ ∈ cornerComponent c d →
        ((e (.inr q), k) ∈ P' ↔ d ∈ P) := fun k d r θ hr hrs hrq hd => by
      obtain ⟨hs', he'⟩ := closingMap_chartPolar (ι := ι) hr hrs
      refine (hmark (.inr q) k _ hrq).trans ?_
      rw [← he']
      exact h.mem_regionOf_iff_mem hγ hcode hc.base_mem hd hs'
    have hside : ∀ {r : ℝ}, r ∈ Ioo (1 / 2 : ℝ) (7 / 12) → 5 * (r - 1 / 2) ∈ Ioo (0 : ℝ) 1 :=
      fun hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rcases quarter_cases k with rfl | rfl | rfl | rfl
    · exact iff_of_true (hin 0 (.inl rfl)) (.inl hm0)
    · obtain ⟨r, hr, τ, hτ, hrs, hrq⟩ := hp1
      have hb := (mem_cornerComponent_beside_ray hγ' hZ hcode hδ hgap (hside hr) hτ).2
      rw [show 1 - Peripheral.endOf q.1 - 1 = -Peripheral.endOf q.1 by ring] at hb
      refine (hout 1 _ r _ hr hrs hrq hb).trans ⟨fun h' => .inr ⟨_, (hf1 _).2 rfl, h'⟩, ?_⟩
      rintro (h' | ⟨j, hj, h'⟩)
      · rw [hm1.1 h', neg_zero]
        exact hc.base_mem
      · rwa [← (hf1 j).1 hj]
    · obtain ⟨r, hr, τ, hτ, hrs, hrq⟩ := hp2
      have hb := (mem_cornerComponent_beside_ray hγ' hZ hcode hδ hgap (hside hr) hτ).1
      have he : (p₀, 1 - Peripheral.endOf q.1) = (p₀, -(Peripheral.endOf q.1 - 1)) := by
        rw [neg_sub]
      replace hb := congrArg (cornerComponent c) he ▸ hb
      refine (hout 2 _ r _ hr hrs hrq hb).trans ⟨fun h' => .inr ⟨_, (hf2 _).2 rfl, h'⟩, ?_⟩
      rintro (h' | ⟨j, hj, h'⟩)
      · rw [hm2.1 h', sub_self, neg_zero]
        exact hc.base_mem
      · rwa [← (hf2 j).1 hj]
    · exact iff_of_true (hin 3 (.inr rfl)) (.inl hm3)

end FloerTheory.BorderedUniqueness.Extend

end
