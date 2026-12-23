/-
The glued code of two codes, read off the glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Relabel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Edges
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Joined
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Marked
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.ReadingCode
import Canon.Lemmas.BorderedFloer.CodeGluing.Glued
import Canon.Lemmas.BorderedFloer.Gluing.Admissible
import Canon.Lemmas.BorderedFloer.Gluing.Nice

/-!
# The code glued from two codes

Two nice bordered diagrams of the torus circle, the first admissible and the second provincially
so, glue to a nice admissible diagram.  Codes read off them with loops at the ends give a code
of it: the crossings are those of the pieces, an arc that ends at the puncture goes on along the
neck in the other piece, and the marked corners are those in the region of the glued basepoint.

## Main results

* `FloerTheory.BorderedUniqueness.exists_gluedCode`: the code, with its reading.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric BoundaryCoordinates HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
  BorderedFloer.CodeGluing FloerTheory.BorderedPairing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open Function (uncurry)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The half axes at the extra points of the two pieces reach mirror ends. -/
theorem endRay_one_sub (j : ZMod 4) : endRay (1 - j) = (endRay j).rev := by
  revert j
  decide

theorem backEnd_rev_rev (s : Fin 2) : (backEnd s.rev).rev = backEnd s := by
  revert s
  decide

section Generic

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}
  (hZ₁ : ∀ s, W.reverse.matching (frontEnd s) = W.reverse.matching (backEnd s))
  (hZ₂ : ∀ s, W.matching (frontEnd s) = W.matching (backEnd s))
  {γ₁ : Fin 2 → Circle → L.Surface} (hγ₁ : IsLoopPairAt L γ₁)
  {γ₂ : Fin 2 → Circle → H.Surface} (hγ₂ : IsLoopPairAt H γ₂)
  {m₁ : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin L.alphaCount ⊕ Fin 2} {up₁ : Fin m₁ → Fin (L.alphaCount + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {pt₁ : Fin m₁ → L.Surface}
  {c₁ : Fin m₁ → OpenPartialHomeomorph (univ : Set L.Surface) ℂ} {w₁ : L.Surface}
  (h₁ : IsBorderedCodeAt univ L.alpha (fun j => L.beta (j.cast (add_comm _ _))) γ₁ p₁ edge₁ low₁
    up₁ P₁ pt₁ c₁ w₁) (hc₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hn₁ : IsNiceBordered L)
  {m₂ : ℕ} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin H.alphaCount ⊕ Fin 2} {up₂ : Fin m₂ → Fin (H.alphaCount + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {pt₂ : Fin m₂ → H.Surface}
  {c₂ : Fin m₂ → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₂ : H.Surface}
  (h₂ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ₂ p₂ edge₂ low₂
    up₂ P₂ pt₂ c₂ w₂) (hc₂ : IsLoopCode p₂ edge₂ low₂ P₂) (hn₂ : IsNiceBordered H)
  (hA₁ : L.IsAdmissible) (hA₂ : H.IsProvinciallyAdmissible) (hd : 0 < L.genus + H.genus)
include hZ₁ hZ₂ hγ₁ hγ₂ h₁ hc₁ hn₁ h₂ hc₂ hn₂ hA₁ hA₂

/-- The glued code of codes along the circles of the diagrams themselves. -/
theorem exists_gluedCode_aux :
    ∃ (n : ℕ) (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n)
      (a : (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2 ≃ Fin (gluedDiagram L H hd).d)
      (b : Fin (L.alphaCount + 1) ⊕ Fin (H.alphaCount + 1) ≃ Fin (gluedDiagram L H hd).d)
      (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
      (circ : Fin n × Bool → Fin (gluedDiagram L H hd).d) (P : Finset (Fin n × ZMod 4))
      (σ : Fin n × ZMod 4 ≃ (Cells.cellPair (gluedDiagram L H hd)).Dart),
      IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P ∧
        CodeCells.IsReading (Cells.cellPair (gluedDiagram L H hd)) (gluedBasepoint L H) edge circ P
          σ ∧
        (∀ p j, (σ (e (Sum.inl p), j)).1.1 = left L H (pt₁ p.1)) ∧
        (∀ q j, (σ (e (Sum.inr q), j)).1.1 = right L H (pt₂ q.1)) ∧
        IsCellCode (univ : Set (gluedDiagram L H hd).Surface)
          (uncurry (gluedDiagram L H hd).lower) (uncurry (gluedDiagram L H hd).upper)
          (gluedBasepoint L H) edge circ P ∧
        HasBigonSquareFaces edge P ∧ IsAdmissibleCode edge P := by
  classical
  obtain ⟨hUl, hUu⟩ := union_gluedPair L H hd
  -- the two pieces in the glued surface
  have hs₁ : ∀ x ∉ L.endChart.symm '' ball 0 (1 / 2), x ∈ (left L H).source :=
    fun x hx => mem_piece L H hx
  have hs₂ : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ∈ (right L H).source :=
    fun x hx => mem_piece' L H hx
  have hL₁ : ∀ x ∉ L.endChart.symm '' ball 0 (1 / 2),
      (left L H x ∈ (gluedPair L H hd).union false ↔ x ∈ L.alphaSet) :=
    fun x hx => hUl.symm ▸ left_mem_lower_iff L H hx
  have hL₂ : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2),
      (right L H x ∈ (gluedPair L H hd).union false ↔ x ∈ H.alphaSet) :=
    fun x hx => hUl.symm ▸ right_mem_lower_iff L H hx
  have hU₁ : ∀ x ∉ L.endChart.symm '' ball 0 (1 / 2),
      (left L H x ∈ (gluedPair L H hd).union true ↔ x ∈ L.betaSet) :=
    fun x hx => hUu.symm ▸ left_mem_upper_iff L H (hs₁ x hx)
  have hU₂ : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2),
      (right L H x ∈ (gluedPair L H hd).union true ↔ x ∈ H.betaSet) :=
    fun x hx => hUu.symm ▸ right_mem_upper_iff L H (hs₂ x hx)
  have hsp₁ := fun p (hp : p ≠ p₁) => crossing_spec hγ₁ hZ₁ h₁ hp
  have hsp₂ := fun q (hq : q ≠ p₂) => crossing_spec hγ₂ hZ₂ h₂ hq
  have hout₁ : ∀ p, p ≠ p₁ → pt₁ p ∉ L.endChart.symm '' ball 0 (1 / 2) := fun p hp =>
    notMem_disc L (hsp₁ p hp).2 (ball_subset_ball (by norm_num))
  have hout₂ : ∀ q, q ≠ p₂ → pt₂ q ∉ H.endChart.symm '' ball 0 (1 / 2) := fun q hq =>
    notMem_disc H (hsp₂ q hq).2 (ball_subset_ball (by norm_num))
  -- the crossings
  let X : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} → (gluedPair L H hd).Crossing := Sum.elim
    (fun p => ⟨left L H (pt₁ p.1), (hL₁ _ (hout₁ _ p.2)).2 (hsp₁ _ p.2).1.1,
      (hU₁ _ (hout₁ _ p.2)).2 (hsp₁ _ p.2).1.2⟩)
    fun q => ⟨right L H (pt₂ q.1), (hL₂ _ (hout₂ _ q.2)).2 (hsp₂ _ q.2).1.1,
      (hU₂ _ (hout₂ _ q.2)).2 (hsp₂ _ q.2).1.2⟩
  have hXi : Function.Injective X := by
    rintro (p | p) (q | q) e <;> replace e := congrArg Subtype.val e
    · exact congrArg _ (Subtype.ext
        (h₁.1.1 ((left L H).injOn (hs₁ _ (hout₁ _ p.2)) (hs₁ _ (hout₁ _ q.2)) e)))
    · exact absurd e (left_ne_right L H (hsp₁ _ p.2).2 (hs₂ _ (hout₂ _ q.2)))
    · exact absurd e.symm (left_ne_right L H (hsp₁ _ q.2).2 (hs₂ _ (hout₂ _ p.2)))
    · exact congrArg _ (Subtype.ext
        (h₂.1.1 ((right L H).injOn (hs₂ _ (hout₂ _ p.2)) (hs₂ _ (hout₂ _ q.2)) e)))
  have hXs : Function.Surjective X := fun y => by
    obtain ⟨y, hyl, hyu⟩ := y
    rw [hUl] at hyl
    rw [hUu] at hyu
    rcases exists_of_mem_crossings L H hyl hyu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨p, rfl⟩ := (h₁.1.2.2.2 x).2 (.inr (by
        rw [(curves_eq hγ₁ hZ₁ h₁).1, (curves_eq hγ₁ hZ₁ h₁).2]; exact ⟨hx.1.1, hx.2⟩))
      exact ⟨.inl ⟨p, fun e => h₁.1.2.2.1 (by
        rw [(curves_eq hγ₁ hZ₁ h₁).2, ← e]; exact hx.2)⟩, rfl⟩
    · obtain ⟨q, rfl⟩ := (h₂.1.2.2.2 x).2 (.inr (by
        rw [(curves_eq hγ₂ hZ₂ h₂).1, (curves_eq hγ₂ hZ₂ h₂).2]; exact ⟨hx.1.1, hx.2⟩))
      exact ⟨.inr ⟨q, fun e => h₂.1.2.2.1 (by
        rw [(curves_eq hγ₂ hZ₂ h₂).2, ← e]; exact hx.2)⟩, rfl⟩
  -- the shifts against the frames
  choose t₁ ht₁ hev₁ hq₁ using fun p (hp : p ≠ p₁) => exists_pieceShift hγ₁ hZ₁ h₁
    (Q := gluedPair L H hd) (left L H) hs₁ hL₁ hU₁
    (ConformalSewing.contMDiffOn_toLeft_symm.mdifferentiableOn (by simp))
    (ConformalSewing.contMDiffOn_toLeft.mdifferentiableOn (by simp)) hp (X (.inl ⟨p, hp⟩)) rfl
  choose t₂ ht₂ hev₂ hq₂ using fun q (hq : q ≠ p₂) => exists_pieceShift hγ₂ hZ₂ h₂
    (Q := gluedPair L H hd) (right L H) hs₂ hL₂ hU₂
    (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp))
    (ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp)) hq (X (.inr ⟨q, hq⟩)) rfl
  let T : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} → ZMod 4 :=
    Sum.elim (fun p => t₁ p.1 p.2) fun q => t₂ q.1 q.2
  have hT : ∀ z, T z = 0 ∨ T z = 2 := fun z => by
    rcases z with p | q
    exacts [ht₁ p.1 p.2, ht₂ q.1 q.2]
  let e := Fintype.equivFin ({p // p ≠ p₁} ⊕ {q // q ≠ p₂})
  let σ : Fin _ × ZMod 4 ≃ (gluedPair L H hd).Dart :=
    (e.symm.prodCongr (Equiv.refl _)).trans
      (Equiv.prodShear (Equiv.ofBijective X ⟨hXi, hXs⟩) fun z => Equiv.addRight (T z))
  have hσ : ∀ z j, σ (e z, j) = (X z, j + T z) := fun z j => by
    show (X (e.symm (e z)), j + T (e.symm (e z))) = _
    rw [Equiv.symm_apply_apply]
  set edge := fun d => σ.symm ((gluedPair L H hd).flipDart (σ d))
  set circ := fun i : Fin (Fintype.card ({p // p ≠ p₁} ⊕ {q // q ≠ p₂})) × Bool =>
    ((gluedPair L H hd).frame (X (e.symm i.1))).index i.2
  set P := Finset.univ.filter fun d => (gluedPair L H hd).IsMarked {gluedBasepoint L H} (σ d)
  have hfam : ∀ d, (gluedPair L H hd).family (σ d) = CodeDarts.endColour d := fun d => by
    obtain ⟨z, hz⟩ := e.surjective d.1
    rw [← Prod.mk.eta (p := d), ← hz, hσ]
    show Cells.endFamily (d.2 + T z) = Cells.endFamily d.2
    rcases hT z with e | e <;> rw [e] <;> generalize d.2 = j <;> revert j <;> decide
  have hcurve : ∀ d, (gluedPair L H hd).curveIndex (σ d) =
      circ (d.1, CodeDarts.endColour d) := fun d => by
    obtain ⟨z, hz⟩ := e.surjective d.1
    rw [Cells.CurvePair.curveIndex, hfam, ← Prod.mk.eta (p := d), ← hz, hσ]
    show _ = ((gluedPair L H hd).frame (X (e.symm (e z)))).index _
    rw [Equiv.symm_apply_apply]
  -- niceness and admissibility of the glued diagram
  have hrange : range (gluedDiagram L H hd).w = {gluedBasepoint L H} :=
    range_const (α := GluedSurface L H) (c := gluedBasepoint L H) (ι := Fin 1)
  have hoff : gluedBasepoint L H ∈ (gluedPair L H hd).off :=
    Cells.range_w_subset_off (gluedDiagram L H hd) ⟨(0 : Fin 1), rfl⟩
  have hnice := Cells.isNice_cellPair (isNiceDiagram_gluedDiagram L H hd hn₁ hn₂)
  rw [hrange] at hnice
  have hadm := isAdmissible_gluedDiagram L H hd hA₁ hA₂
  rw [PointedDiagram.IsAdmissible, hrange] at hadm
  have hread : CodeCells.IsReading (gluedPair L H hd) (gluedBasepoint L H) edge circ P σ :=
    { rot := fun i j => by
        obtain ⟨z, rfl⟩ := e.surjective i
        rw [hσ, hσ, add_right_comm]
      flip := fun d => σ.apply_symm_apply _
      family := hfam
      curve := hcurve
      base := fun d => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
      isDisc := fun d hm => by obtain ⟨-, -, -, hdisc, -⟩ := hnice.pow_next_iff hm; exact hdisc
      exists_corner := fun y hy hw => hnice.exists_corner hy (disjoint_singleton_right.2 hw) }
  -- the circles
  have hiL : Function.Bijective fun s : Fin 2 => W.reverse.matching (backEnd s) := by
    refine Finite.injective_iff_bijective.1 fun s t h => ?_
    have := matching_backEnd_ne hZ₁
    fin_cases s <;> fin_cases t <;> first | rfl | exact absurd h this | exact absurd h.symm this
  let a : (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2 ≃ Fin (L.genus + H.genus) :=
    ((Equiv.refl _).sumCongr (Equiv.ofBijective _ hiL)).trans (lowerIndex L H).symm
  let b : Fin (L.alphaCount + 1) ⊕ Fin (H.alphaCount + 1) ≃ Fin (L.genus + H.genus) :=
    ((finCongr (add_comm _ _)).sumCongr (finCongr (add_comm _ _))).trans (upperIndex L H).symm
  have hindex : ∀ z c u,
      (X z).1 ∈
        range ((gluedPair L H hd).curve c u) → circ (e z, c) = u := fun z c u hu => by
    obtain ⟨v, hv⟩ := hu
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    have h' := ((gluedPair L H hd).frame (X z)).path_angle c
    show ((gluedPair L H hd).frame (X (e.symm (e z)))).index c = u
    rw [Equiv.symm_apply_apply]
    exact ((gluedPair L H hd).eq_of_path_eq (h'.trans hv.symm)).1
  -- the marked corners
  have hmark : ∀ z (k : ZMod 4) (v : (gluedDiagram L H hd).Surface),
      v ∈ (gluedPair L H hd).quarter (X z, k + T z) →
        ((e z, k) ∈ P ↔ v ∈ baseComponent L H) := fun z k v hv => by
    have hvR := (gluedPair L H hd).quarter_subset_cornerRegion _ hv
    rw [hread.base, hσ, Cells.CurvePair.IsMarked]
    refine (disjoint_singleton_right.not.trans not_not).trans ?_
    rw [baseComponent, ← off_gluedPair L H hd]
    rw [Cells.CurvePair.cornerRegion] at hvR ⊢
    constructor
    · intro hw
      exact (connectedComponentIn_eq hw).subset hvR
    · intro hw
      exact (connectedComponentIn_eq hvR).symm.subset
        ((connectedComponentIn_eq hw).subset (mem_connectedComponentIn hoff))
  -- ends joined off the crossings
  have hjoin : ∀ z z' (k k' : ZMod 4) (A : Set (gluedDiagram L H hd).Surface), IsPreconnected A →
      A ⊆ ((gluedPair L H hd).union false ∪ (gluedPair L H hd).union true) \
        (gluedPair L H hd).crossings →
      (A ∩ (gluedPair L H hd).edgePath (X z, k + T z) '' Ioo 0 1).Nonempty →
      (A ∩ (gluedPair L H hd).edgePath (X z', k' + T z') '' Ioo 0 1).Nonempty →
      (z, k) ≠ (z', k') → edge (e z, k) = (e z', k') := fun z z' k k' A hA hAs hm hm' hne => by
    show σ.symm _ = _
    rw [σ.symm_apply_eq, hσ, hσ]
    refine flipDart_eq_of_meets hA hAs hm hm' fun h => hne ?_
    obtain rfl := hXi (congrArg Prod.fst h)
    exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd h :))
  have harc₁ := fun d hd₁ => exists_pieceArc hγ₁ hZ₁ h₁ (Q := gluedPair L H hd) (left L H) hs₁ hL₁
    hU₁ (x := fun p hp => X (.inl ⟨p, hp⟩)) hev₁ (d := d) hd₁
  have harc₂ := fun d hd₂ => exists_pieceArc hγ₂ hZ₂ h₂ (Q := gluedPair L H hd) (right L H) hs₂
    hL₂ hU₂ (x := fun q hq => X (.inr ⟨q, hq⟩)) hev₂ (d := d) hd₂
  refine ⟨_, e, a, b, edge, circ, P, σ, ?_, hread, fun p j => ?_, fun q j => ?_,
    hread.isCellCode hoff, hread.hasBigonSquareFaces hnice, hread.isAdmissibleCode hoff hnice hadm⟩
  swap
  · rw [hσ]; rfl
  swap
  · rw [hσ]; rfl
  refine
    { edge_edge := fun d => by
        simp [edge, (gluedPair L H hd).flipDart_flipDart]
      edge_left := fun p p' k k' he => ?_
      edge_right := fun q q' k k' he => ?_
      edge_left_right := fun p q k k' j he he' => ?_
      edge_right_left := fun q p k k' j he he' => ?_
      circ_left := fun p => hindex _ false _ ?_
      circ_right := fun q => hindex _ false _ ?_
      circ_upper := fun z => hindex z true _ ?_
      mem_left := fun p k => ?_
      mem_right := fun q k => ?_ }
  · obtain ⟨A, hA, hAs, hm, hm', -⟩ := harc₁ (p.1, k) p.2
    have h' := hm' (by rw [he]; exact p'.2)
    simp only [he] at h'
    refine hjoin (.inl p) (.inl p') k k' A hA hAs hm h' fun h => hc₁.edge_ne (p.1, k) ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [he, ← Sum.inl.inj h1, h2]
  · obtain ⟨A, hA, hAs, hm, hm', -⟩ := harc₂ (q.1, k) q.2
    have h' := hm' (by rw [he]; exact q'.2)
    simp only [he] at h'
    refine hjoin (.inr q) (.inr q') k k' A hA hAs hm h' fun h => hc₂.edge_ne (q.1, k) ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [he, ← Sum.inr.inj h1, h2]
  · have he'' : edge₂ (q.1, k') = (p₂, 1 - j) := by rw [← he', hc₂.edge_edge]
    obtain ⟨A, hA, hAs, hm, -, hend⟩ := harc₁ (p.1, k) p.2
    obtain ⟨B, hB, hBs, hm', -, hend'⟩ := harc₂ (q.1, k') q.2
    simp only [he, forall_true_left] at hend
    simp only [he'', endRay_one_sub, forall_true_left] at hend'
    obtain ⟨C, hC, hCs, hAC, hBC⟩ := exists_joined L H hd _ hA hB hAs hBs hend hend'
    exact hjoin (.inl p) (.inr q) k k' C hC hCs (hm.mono (inter_subset_inter_left _ hAC))
      (hm'.mono (inter_subset_inter_left _ hBC)) fun h => Sum.inl_ne_inr (congrArg Prod.fst h)
  · have he'' : edge₁ (p.1, k') = (p₁, 1 - j) := by rw [← he', hc₁.edge_edge]
    obtain ⟨A, hA, hAs, hm, -, hend⟩ := harc₂ (q.1, k) q.2
    obtain ⟨B, hB, hBs, hm', -, hend'⟩ := harc₁ (p.1, k') p.2
    simp only [he, forall_true_left] at hend
    simp only [he'', endRay_one_sub, forall_true_left] at hend'
    rw [← Fin.rev_rev (endRay j)] at hend
    obtain ⟨C, hC, hCs, hBC, hAC⟩ := exists_joined L H hd _ hB hA hBs hAs hend' hend
    exact hjoin (.inr q) (.inl p) k k' C hC hCs (hm.mono (inter_subset_inter_left _ hAC))
      (hm'.mono (inter_subset_inter_left _ hBC)) fun h => Sum.inr_ne_inl (congrArg Prod.fst h)
  · show left L H (pt₁ p.1) ∈ range (lowerCircle L H (lowerIndex L H ((lowerIndex L H).symm _)))
    rw [Equiv.apply_symm_apply]
    obtain ⟨u, hu⟩ := (h₁.2.1 p.1 p.2).1
    rcases hlo : low₁ p.1 with i | s <;> rw [hlo] at hu <;>
      simp only [Sum.map_inl, Sum.map_inr, id, Equiv.sumCongr_apply, Equiv.refl_apply,
        Equiv.ofBijective_apply]
    · exact ⟨u, congrArg (left L H) hu⟩
    · rw [show lowerCircle L H (Sum.inr _) = gluedArcCircle L H _ from rfl, range_gluedArcCircle]
      exact (mem_gluedArc_iff L H _ _).2
        (.inl ⟨_, ⟨(hγ₁ s).2.1 ▸ ⟨u, hu⟩, hout₁ _ p.2⟩, rfl⟩)
  · show right L H (pt₂ q.1) ∈ range (lowerCircle L H (lowerIndex L H ((lowerIndex L H).symm _)))
    rw [Equiv.apply_symm_apply]
    obtain ⟨u, hu⟩ := (h₂.2.1 q.1 q.2).1
    rcases hlo : low₂ q.1 with i | s <;> rw [hlo] at hu <;>
      simp only [Sum.map_inl, Sum.map_inr, Equiv.sumCongr_apply, Equiv.refl_apply,
        Equiv.ofBijective_apply]
    · exact ⟨u, congrArg (right L H) hu⟩
    · rw [show lowerCircle L H (Sum.inr _) = gluedArcCircle L H _ from rfl, range_gluedArcCircle]
      refine (mem_gluedArc_iff L H _ _).2 (.inr (.inl ⟨_, ⟨?_, hout₂ _ q.2⟩, rfl⟩))
      rw [show W.reverse.matching (backEnd s.rev) = W.matching (backEnd s.rev).rev from rfl,
        backEnd_rev_rev, ← (hγ₂ s).2.1]
      exact ⟨u, hu⟩
  · show (X z).1 ∈ range (upperCircle L H (upperIndex L H ((upperIndex L H).symm _)))
    rw [Equiv.apply_symm_apply]
    rcases z with p | q <;>
      simp only [Sum.map_inl, Sum.map_inr, Equiv.sumCongr_apply]
    · obtain ⟨u, hu⟩ := (h₁.2.1 p.1 p.2).2
      exact ⟨u, congrArg (left L H) hu⟩
    · obtain ⟨u, hu⟩ := (h₂.2.1 q.1 q.2).2
      exact ⟨u, congrArg (right L H) hu⟩
  · obtain ⟨v, hv, hvd, hvq⟩ := hq₁ p.1 p.2 k
    refine (hmark (.inl p) k _ hvq).trans ?_
    exact left_mem_base_iff hZ₁ hZ₂ hγ₁ hγ₂ h₁ hc₁ hn₁ h₂ hc₂ hn₂ (d := (p.1, k)) p.2
      (cornerSet_subset_cornerComponent hγ₁ hZ₁ h₁ (p.1, k) hv) hvd
  · obtain ⟨v, hv, hvd, hvq⟩ := hq₂ q.1 q.2 k
    refine (hmark (.inr q) k _ hvq).trans ?_
    exact right_mem_base_iff hZ₁ hZ₂ hγ₁ hγ₂ h₁ hc₁ hn₁ h₂ hc₂ hn₂ (d := (q.1, k)) q.2
      (cornerSet_subset_cornerComponent hγ₂ hZ₂ h₂ (q.1, k) hv) hvd

end Generic

/-- **The code glued from two codes**, read off the glued diagram: the crossings are those of
the pieces, and it is a nice admissible cell code. -/
theorem exists_gluedCode {L : AnalyticBorderedDiagram torusCircle.reverse}
    {H : AnalyticBorderedDiagram torusCircle}
    {g₁ m₁ : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
    {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
    {P₁ : Finset (Fin m₁ × ZMod 4)} {a₁ : Fin g₁ → Circle → L.Surface}
    {b₁ : Fin (g₁ + 1) → Circle → L.Surface} {l₁ : Fin 2 → Circle → L.Surface}
    {pt₁ : Fin m₁ → L.Surface} {c₁ : Fin m₁ → OpenPartialHomeomorph (univ : Set L.Surface) ℂ}
    {w₁ : L.Surface} {α₁ : Fin g₁ ≃ Fin L.alphaCount}
    {β₁ : Fin (g₁ + 1) ≃ Fin (1 + L.alphaCount)}
    (ha₁ : ∀ i, range (a₁ i) = range (L.alpha (α₁ i)))
    (hb₁ : ∀ j, range (b₁ j) = range (L.beta (β₁ j))) (hl₁ : IsLoopPairAt L l₁)
    (h₁ : IsBorderedCodeAt univ a₁ b₁ l₁ p₁ edge₁ low₁ up₁ P₁ pt₁ c₁ w₁)
    (hc₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hn₁ : IsNiceBordered L) (hA₁ : L.IsAdmissible)
    {g₂ m₂ : ℕ} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
    {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
    {P₂ : Finset (Fin m₂ × ZMod 4)} {a₂ : Fin g₂ → Circle → H.Surface}
    {b₂ : Fin (g₂ + 1) → Circle → H.Surface} {l₂ : Fin 2 → Circle → H.Surface}
    {pt₂ : Fin m₂ → H.Surface} {c₂ : Fin m₂ → OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    {w₂ : H.Surface} {α₂ : Fin g₂ ≃ Fin H.alphaCount}
    {β₂ : Fin (g₂ + 1) ≃ Fin (1 + H.alphaCount)}
    (ha₂ : ∀ i, range (a₂ i) = range (H.alpha (α₂ i)))
    (hb₂ : ∀ j, range (b₂ j) = range (H.beta (β₂ j))) (hl₂ : IsLoopPairAt H l₂)
    (h₂ : IsBorderedCodeAt univ a₂ b₂ l₂ p₂ edge₂ low₂ up₂ P₂ pt₂ c₂ w₂)
    (hc₂ : IsLoopCode p₂ edge₂ low₂ P₂) (hn₂ : IsNiceBordered H)
    (hA₂ : H.IsProvinciallyAdmissible) (hd : 0 < L.genus + H.genus) :
    ∃ (n : ℕ) (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n)
      (a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin (gluedDiagram L H hd).d)
      (b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin (gluedDiagram L H hd).d)
      (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
      (circ : Fin n × Bool → Fin (gluedDiagram L H hd).d) (P : Finset (Fin n × ZMod 4))
      (σ : Fin n × ZMod 4 ≃ (Cells.cellPair (gluedDiagram L H hd)).Dart),
      IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P ∧
        CodeCells.IsReading (Cells.cellPair (gluedDiagram L H hd)) (gluedBasepoint L H) edge circ P
          σ ∧
        (∀ p j, (σ (e (Sum.inl p), j)).1.1 = left L H (pt₁ p.1)) ∧
        (∀ q j, (σ (e (Sum.inr q), j)).1.1 = right L H (pt₂ q.1)) ∧
        IsCellCode (univ : Set (gluedDiagram L H hd).Surface)
          (uncurry (gluedDiagram L H hd).lower) (uncurry (gluedDiagram L H hd).upper)
          (gluedBasepoint L H) edge circ P ∧
        HasBigonSquareFaces edge P ∧ IsAdmissibleCode edge P := by
  let β₁' := β₁.trans (finCongr (add_comm 1 L.alphaCount))
  let β₂' := β₂.trans (finCongr (add_comm 1 H.alphaCount))
  have h₁' := isBorderedCodeAt_renumber α₁ β₁' (b' := fun j => L.beta (j.cast (add_comm _ _)))
    (fun i => (ha₁ i).symm) (fun j => (by simpa [β₁'] using (hb₁ j).symm)) h₁
  have h₂' := isBorderedCodeAt_renumber α₂ β₂' (b' := fun j => H.beta (j.cast (add_comm _ _)))
    (fun i => (ha₂ i).symm) (fun j => (by simpa [β₂'] using (hb₂ j).symm)) h₂
  obtain ⟨n, e, a, b, edge, circ, P, σ, hG, hrest⟩ := exists_gluedCode_aux (by decide) (by decide)
    hl₁ hl₂ h₁' (isLoopCode_relabel α₁ hc₁) hn₁ h₂' (isLoopCode_relabel α₂ hc₂) hn₂ hA₁ hA₂ hd
  refine ⟨n, e, ((α₁.sumCongr α₂).sumCongr (Equiv.refl _)).trans a, (β₁'.sumCongr β₂').trans b,
    edge, circ, P, σ, ?_, hrest⟩
  exact
    { hG with
      circ_left := fun p => (hG.circ_left p).trans
        (by simp only [Function.comp_apply]; rcases low₁ p.1 with i | s <;> rfl)
      circ_right := fun q => (hG.circ_right q).trans
        (by simp only [Function.comp_apply]; rcases low₂ q.1 with i | s <;> rfl)
      circ_upper := fun z => (hG.circ_upper z).trans (by rcases z with p | q <;> rfl) }

end FloerTheory.BorderedUniqueness

end
