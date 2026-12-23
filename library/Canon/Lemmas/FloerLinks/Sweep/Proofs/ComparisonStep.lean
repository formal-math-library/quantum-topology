/-
Comparisons of two drawings of one link as carried steps.
-/
import Canon.Lemmas.FloerLinks.Sweep.IsotopyStep
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Unique

/-!
# Comparisons carry marks and dots

A comparison of two drawings of one link is the map of traces that follow the free arcs.  Two
crossings over one double point have overpasses that start off one free arc, so the renumbering
matches them, and what is constant on free arcs is the same at the two ends of every entry.

## Main results

* `FloerLinks.Sweep.joinedIn_overTail`: the overpasses at one double point start off one arc.
* `FloerLinks.Sweep.renumbering_apply`: the renumbering matches crossings at one place.
* `FloerLinks.Sweep.isCarried_of_isComparison`: **comparisons are carried**.
-/

noncomputable section

open Set GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat CategoryTheory
open FloerLinks.TraceMatching FloerLinks.LocalMaps
open scoped Manifold

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D D' : DrawnDiagram}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- The overpass of a crossing reaches the double point at the higher of the two points over it,
and before it runs over free points. -/
theorem exists_overPoint (hD : Draws D K h) (hA : CrossingsApart D) {c : Fin D.numCrossings}
    {p : ℝ × ℝ} (hp : Placement.IsCrossPoint D c p) :
    ∃ (i : Fin n) (u : ℝ → ℝ) (s₀ : ℝ), 0 < s₀ ∧ ContinuousOn u (Icc 0 s₀) ∧
      u 0 < u s₀ ∧ planeProj (K i (u s₀)) = h p ∧
      (∀ x ∈ K.carrier, planeProj x = h p → x = K i (u s₀) ∨ x 2 < K i (u s₀) 2) ∧
      (∀ s ∈ Icc 0 s₀, planeProj (K i (u s)) =
        h (AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s)) ∧
      ∀ s ∈ Ico 0 s₀, AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s ∈
        freeSupport D := by
  obtain ⟨-, -, comp, u, hu, -, hall, hover⟩ := hD
  obtain ⟨q, hq, hq₁, hq₂, -, -⟩ := Placement.exists_crossPoint c
  obtain rfl := Placement.crossPoint_unique hp hq
  obtain ⟨hp₁, hp₂⟩ := hp
  rw [segment_eq_image_lineMap] at hp₁ hp₂
  obtain ⟨s₀, hs₀, rfl⟩ := hp₁
  obtain ⟨s₁, hs₁, e₁⟩ := hp₂
  have hpos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun e => hq₁ (by
    rw [← e, AffineMap.lineMap_apply_zero])
  set o := D.overEdge c with ho
  refine ⟨comp o, u o, s₀, hpos, (hu o).1.mono (Icc_subset_Icc_right hs₀.2),
    (hu o).2.1 ⟨le_rfl, zero_le_one⟩ hs₀ hpos, (hu o).2.2 s₀ hs₀, fun x hx hxp => ?_,
    fun s hs => (hu o).2.2 s ⟨hs.1, hs.2.trans hs₀.2⟩, fun s hs => ⟨?_, fun d hd => ?_⟩⟩
  · obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨g, t, ht, e⟩ := hall i θ
    rw [e, (hu g).2.2 t ht] at hxp
    have hgp := h.injective hxp
    have hmem : AffineMap.lineMap (D.tail o) (D.head o) s₀ ∈ segment ℝ (D.tail g) (D.head g) := by
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, hgp⟩
    have hmo : AffineMap.lineMap (D.tail o) (D.head o) s₀ ∈ segment ℝ (D.tail o) (D.head o) := by
      rw [segment_eq_image_lineMap]
      exact ⟨s₀, hs₀, rfl⟩
    by_cases hg : D.IsPlain g
    · rcases mem_ends_of_isPlain hg (not_isPlain (.inl rfl)) hmem hmo with e' | e'
      exacts [absurd e' hq₁, absurd e' hq₂]
    obtain ⟨d, hdg⟩ := exists_crossing_of_not_isPlain hg
    obtain rfl := crossing_eq_of_mem hA hdg (f' := o) (.inl rfl) hmem hmo
    rw [e]
    rcases hdg with rfl | rfl
    · rw [AffineMap.lineMap_injective ℝ (D.tail_ne_head _) hgp]
      exact .inl rfl
    · exact .inr (hover d s₀ hs₀ t ht hgp.symm)
  · exact mem_iUnion.2 ⟨o, by
      rw [segment_eq_image_lineMap]
      exact ⟨s, ⟨hs.1, hs.2.le.trans hs₀.2⟩, rfl⟩⟩
  · obtain rfl := crossing_eq_of_mem hA (f := D.overEdge d) (f' := o) (.inl rfl) (.inl rfl) hd.1
      (by rw [segment_eq_image_lineMap]; exact ⟨s, ⟨hs.1, hs.2.le.trans hs₀.2⟩, rfl⟩)
    exact hs.2.ne (AffineMap.lineMap_injective ℝ (D.tail_ne_head _)
      (Placement.crossPoint_unique hd hq))

/-- **The overpasses at one double point start off one free arc.** -/
theorem joinedIn_overTail (hD : Draws D K h) (hD' : Draws D' K h') (hA : CrossingsApart D)
    (hA' : CrossingsApart D') {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} {p q : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D c p) (hq : Placement.IsCrossPoint D' c' q) (e : h p = h' q) :
    JoinedIn (h '' freeSupport D) (h (D.tail (D.overEdge c))) (h' (D'.tail (D'.overEdge c'))) := by
  obtain ⟨i, u, a, ha, hu, hua, hpa, hmax, hline, hfree⟩ := exists_overPoint hD hA hp
  obtain ⟨j, v, b, hb, hv, hvb, hqb, hmax', hline', hfree'⟩ := exists_overPoint hD' hA' hq
  have hsame : K i (u a) = K j (v b) := by
    rcases hmax' _ (mem_iUnion.2 ⟨i, u a, rfl⟩) (hpa.trans e) with h₁ | h₁
    · exact h₁
    rcases hmax _ (mem_iUnion.2 ⟨j, v b, rfl⟩) (hqb.trans e.symm) with h₂ | h₂
    exacts [h₂.symm, absurd h₁ h₂.not_gt]
  obtain ⟨rfl, l, hl⟩ := K.injective hsame
  set δ : ℝ := v b - u a with hδ
  set w := max (u 0) (v 0 - δ)
  have hw : w < u a := max_lt hua (by linarith)
  obtain ⟨s, hs, hsw⟩ := intermediate_value_Icc ha.le hu ⟨le_max_left _ _, hw.le⟩
  obtain ⟨t, ht, htw⟩ := intermediate_value_Icc (f := v) hb.le hv
    (show w + δ ∈ Icc (v 0) (v b) from ⟨by linarith [le_max_right (u 0) (v 0 - δ)], by linarith⟩)
  replace hsw : u s = w := hsw
  have hsa : s < a := lt_of_le_of_ne hs.2 fun e' => hw.ne (by rw [← hsw, e'])
  have htb : t < b := lt_of_le_of_ne ht.2 fun e' => hw.ne (by
    rw [e'] at htw
    linarith)
  -- the two overpasses meet at the parameter `w`
  have hmeet : h (AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s) =
      h' (AffineMap.lineMap (D'.tail (D'.overEdge c')) (D'.head (D'.overEdge c')) t) := by
    rw [← hline s hs, ← hline' t ht, hsw, htw]
    congr 1
    conv_lhs => rw [show w = w + δ + l * (2 * Real.pi) by linarith]
    exact ((K.periodic i).int_mul l) (w + δ)
  have seg : ∀ {E : DrawnDiagram} (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (f : Fin E.numEdges) {r : ℝ},
      0 ≤ r → (∀ z ∈ Icc 0 r, AffineMap.lineMap (E.tail f) (E.head f) z ∈ freeSupport E) →
      JoinedIn (g '' freeSupport E) (g (E.tail f))
        (g (AffineMap.lineMap (E.tail f) (E.head f) r)) :=
    fun {E} g f r hr hz => JoinedIn.ofLine
      (f := fun z => g (AffineMap.lineMap (E.tail f) (E.head f) (z * r)))
      (g.continuous.comp (AffineMap.lineMap_continuous.comp (continuous_id.mul continuous_const))
        ).continuousOn
      (by simp) (by simp) (by
        rintro _ ⟨z, hz', rfl⟩
        exact ⟨_, hz _ ⟨mul_nonneg hz'.1 hr, mul_le_of_le_one_left hr hz'.2⟩, rfl⟩)
  have h₁ := seg h (D.overEdge c) hs.1 fun z hz => hfree z ⟨hz.1, hz.2.trans_lt hsa⟩
  have h₂ := seg h' (D'.overEdge c') ht.1 fun z hz => hfree' z ⟨hz.1, hz.2.trans_lt htb⟩
  rw [← image_freeSupport_eq hD hD', ← hmeet] at h₂
  exact h₁.trans h₂.symm

variable {N : ℕ} {L : Canon.Link} {A B : Drawn L}

/-- **The renumbering of a follower matches crossings at one place.** -/
theorem renumbering_apply {ω : PlaneIsotopy}
    {σ : Fin A.diagram.numCrossings ≃ Fin B.diagram.numCrossings}
    {F : GradedChainMap N A.diagram B.diagram 0} (hF : IsTraceMap ω σ F) (hfol : Follows A B ω)
    {c : Fin A.diagram.numCrossings} {c' : Fin B.diagram.numCrossings} {p q : ℝ × ℝ}
    (hp : Placement.IsCrossPoint A.diagram c p) (hq : Placement.IsCrossPoint B.diagram c' q)
    (e : A.chart p = B.chart q) : σ c = c' := by
  have h₁ := hfol _ (tail_head_mem_plainSupport A.apart (c := c) (.inl rfl)).1
  rw [(hF.corner c).1] at h₁
  have h₂ := h₁.symm.trans (joinedIn_overTail A.draws B.draws A.apart B.apart hp hq e)
  rw [image_freeSupport_eq A.draws B.draws] at h₂
  obtain ⟨γ, hγ⟩ := h₂
  have h₃ : JoinedIn (freeSupport B.diagram) (B.diagram.tail (B.diagram.overEdge (σ c)))
      (B.diagram.tail (B.diagram.overEdge c')) :=
    ⟨(γ.map B.chart.symm.continuous).cast (B.chart.symm_apply_apply _).symm
      (B.chart.symm_apply_apply _).symm, fun t => by
        obtain ⟨z, hz, hzt⟩ := hγ t
        show B.chart.symm (γ t) ∈ freeSupport B.diagram
        rwa [← hzt, Homeomorph.symm_apply_apply]⟩
  exact Sum.inl.inj (B.diagram.crossing_injective (a₁ := .inl (σ c)) (a₂ := .inl c')
    (eq_of_joinedIn_tail B.apart (not_isPlain (.inl rfl)) (not_isPlain (.inl rfl)) h₃))

/-- Two plain segments reach one free arc of the link. -/
def OnOneFreeArc (A B : Drawn L) (e : Fin A.diagram.numEdges) (e' : Fin B.diagram.numEdges) :
    Prop :=
  A.diagram.IsPlain e ∧ B.diagram.IsPlain e' ∧
    ∃ x ∈ segment ℝ (A.diagram.tail e) (A.diagram.head e),
      ∃ y ∈ segment ℝ (B.diagram.tail e') (B.diagram.head e'),
        JoinedIn (A.chart '' freeSupport A.diagram) (A.chart x) (B.chart y)

/-- A plain segment has thickness one. -/
theorem isThinPiece_of_isPlain (hD : D.IsUncoloured) {e : Fin D.numEdges} (he : D.IsPlain e) :
    IsThinPiece D (.inl e) := fun r => by
  simp [DrawnDiagram.pieceThickness, he, hD e]

/-- The pigments of plain segments that follow each other through plain ones agree. -/
theorem pigments_eq_of_joinedIn (hD : D.IsUncoloured) (hA : CrossingsApart D) (x : Coloured N D)
    {e e' : Fin D.numEdges} (he : D.IsPlain e) (he' : D.IsPlain e') {a b : ℝ × ℝ}
    (ha : a ∈ segment ℝ (D.tail e) (D.head e)) (hb : b ∈ segment ℝ (D.tail e') (D.head e'))
    (hab : JoinedIn (freeSupport D) a b) : pigments x (.inl e) = pigments x (.inl e') :=
  apply_eq_of_joinedIn hA (fun f => pigments x (.inl f)) (fun f g hf hg hfg =>
    (isPieceColouring_pigments x).eq_of_meet (D.isThinning_pieceThickness x.1)
      (by rw [isThinPiece_of_isPlain hD hf x.1]; omega)
      (by rw [isThinPiece_of_isPlain hD hg x.1]; omega) (e := f) rfl hfg) he he' ha hb hab

/-- **A comparison is carried**: the marks at one place, the tracked segments on one arc. -/
theorem isCarried_of_isComparison {α P : Type*} {m : α → Fin A.diagram.numCrossings}
    {m' : α → Fin B.diagram.numCrossings} {f : P → Fin A.diagram.numEdges}
    {f' : P → Fin B.diagram.numEdges} {F : GradedChainMap N A.diagram B.diagram 0}
    (hF : IsComparison A B (FoamKom.homMk F))
    (hm : ∀ a p q, Placement.IsCrossPoint A.diagram (m a) p →
      Placement.IsCrossPoint B.diagram (m' a) q → A.chart p = B.chart q)
    (hπ : ∀ p, OnOneFreeArc A B (f p) (f' p)) :
    IsCarried F m m' (fun p => .inl (f p)) fun p => .inl (f' p) := by
  classical
  obtain ⟨ω, σ, G, hG, hfol, e⟩ := exists_follower hF
  have hσ : ∀ a, m' a = σ (m a) := fun a => by
    obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint (m a)
    obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint (m' a)
    exact (renumbering_apply hG hfol hp hq (hm a p q hp hq)).symm
  refine ⟨G, (FoamKom.homMk_eq_iff.1 e).symm,
    isMarkedMap_componentEntries G fun a r r' hlt => ?_, fun p => slidesTo_of_agree
      fun x y hne => ?_⟩
  · refine hG.component_eq_zero r r' ⟨m a, fun e' => ?_⟩
    have hp := hG.positive (m a)
    rw [crossingDegree, crossingDegree, DrawnDiagram.crossingSign, DrawnDiagram.crossingSign,
      hσ a, ← e'] at hlt
    by_cases hpos : A.diagram.IsPositive (m a)
    · rw [if_pos hpos, if_pos (hp.2 hpos)] at hlt
      exact lt_irrefl _ hlt
    · rw [if_neg hpos, if_neg fun h => hpos (hp.1 h)] at hlt
      exact lt_irrefl _ hlt
  · by_cases hs : ∀ c, (x.1 c : ℕ) = y.1 (σ c)
    swap
    · exact absurd (hG.component_eq_zero x.1 y.1 (not_forall.1 hs)) (component_ne_zero hne)
    obtain ⟨W, hW, hcomp⟩ := hG.component_eq x.1 y.1 hs
    rw [componentEntries, hcomp, mapEntries_zsmul, mapEntries_foamMap] at hne
    obtain ⟨Y, hY, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show colourMatrix N W x.2.1 y.2.1 ≠ 0 from fun h0 =>
        hne ((congrArg (renumberSign σ x.1 • ·) h0).trans (zsmul_zero _)))
    obtain ⟨-, hbot, htop⟩ := Finset.mem_filter.1 hY
    obtain ⟨he, he', a, ha, b, hb, hjoin⟩ := hπ p
    have haP : a ∈ plainSupport A.diagram := mem_iUnion₂.2 ⟨_, he, ha⟩
    obtain ⟨g, hg, hga⟩ := mem_iUnion₂.1 (hG.plain.subset ⟨a, haP, rfl⟩)
    have hgb : JoinedIn (freeSupport B.diagram) (ω.toFun 1 a) b := by
      have h₂ := (hfol a haP).symm.trans hjoin
      rw [image_freeSupport_eq A.draws B.draws] at h₂
      obtain ⟨γ, hγ⟩ := h₂
      exact ⟨(γ.map B.chart.symm.continuous).cast (B.chart.symm_apply_apply _).symm
        (B.chart.symm_apply_apply _).symm, fun t => by
          obtain ⟨z, hz, hzt⟩ := hγ t
          show B.chart.symm (γ t) ∈ freeSupport B.diagram
          rwa [← hzt, Homeomorph.symm_apply_apply]⟩
    show dotValue x (.inl (f p)) = dotValue y (.inl (f' p))
    rw [dotValue, dotValue, ← pigments_eq_of_joinedIn B.uncoloured B.apart y hg he' hga hb hgb,
      show pigments x (.inl (f p)) = pigments y (.inl g) from ?_]
    obtain ⟨i, hi⟩ := A.diagram.exists_pieceAt (r := x.1) (x := .inl (f p))
      (by rw [isThinPiece_of_isPlain A.uncoloured he x.1]; omega)
    obtain ⟨i', hi'⟩ := B.diagram.exists_pieceAt (r := y.1) (x := .inl g)
      (by rw [isThinPiece_of_isPlain B.uncoloured hg y.1]; omega)
    have hia : a ∈ segment ℝ ((A.diagram.resolution x.1).tail i)
        ((A.diagram.resolution x.1).head i) := by
      show a ∈ segment ℝ (A.diagram.pieceTail _) (A.diagram.pieceHead _)
      rw [hi]
      exact ha
    have hia' : ω.toFun 1 a ∈ segment ℝ ((B.diagram.resolution y.1).tail i')
        ((B.diagram.resolution y.1).head i') := by
      show ω.toFun 1 a ∈ segment ℝ (B.diagram.pieceTail _) (B.diagram.pieceHead _)
      rw [hi']
      exact hga
    rw [← hi, ← hi']
    refine (A.diagram.pieceColour_pieceAt x.2.1 i).trans
      (Eq.trans ?_ (B.diagram.pieceColour_pieceAt y.2.1 i').symm)
    rw [← hbot, ← htop]
    exact (topPigments_eq (Trace.polyhedron_of_isTraceFoam ω hW) Y hia'
      (not_isVertex_of_mem_plainSupport A.uncoloured haP) hia).symm

end FloerLinks.Sweep
