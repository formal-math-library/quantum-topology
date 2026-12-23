/-
The code of a left piece inside the glued diagram with the marks of the left core.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.DartNumbering
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.LeftPolygons
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.LeftRegular
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Edges
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Joined
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Marked
import Canon.Lemmas.RiemannSurface.Sewing.Holomorphic

/-!
# The code of a left piece in the glued diagram

Let a code with loops at the ends be read off a nice left piece.  Number the darts of the glued
diagram so that at the crossings of the left piece the ends are those of the code.  With every
point outside the interior of the left core marked, the arcs between these crossings are kept
and the unmarked corners are the corners of the faces of the code that are neither marked nor
reach the extra point: a face at the extra point is a rectangle, which leaves the left core.  The
other crossings lie in the right core and all their corners are marked.

## Main results

* `FloerTheory.BorderedUniqueness.exists_leftCode`: the numbering.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric BoundaryCoordinates HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  BorderedFloer.CodeGluing FloerTheory.BorderedPairing FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}
  (hZ₁ : ∀ s, W.reverse.matching (frontEnd s) = W.reverse.matching (backEnd s))
  {γ₁ : Fin 2 → Circle → L.Surface} (hγ₁ : IsLoopPairAt L γ₁)
  {m₁ : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin L.alphaCount ⊕ Fin 2} {up₁ : Fin m₁ → Fin (L.alphaCount + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {pt₁ : Fin m₁ → L.Surface}
  {c₁ : Fin m₁ → OpenPartialHomeomorph (univ : Set L.Surface) ℂ} {w₁ : L.Surface}
  (h₁ : IsBorderedCodeAt univ L.alpha (fun j => L.beta (j.cast (add_comm _ _))) γ₁ p₁ edge₁ low₁
    up₁ P₁ pt₁ c₁ w₁) (hc₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hn₁ : IsNiceBordered L)
  (hd : 0 < L.genus + H.genus)
include hZ₁ hγ₁ h₁ hc₁ hn₁

/-- The marked corners at a crossing of the left piece. -/
theorem left_mark_iff {d : Fin m₁ × ZMod 4} (hdp : d.1 ≠ p₁) {x : L.Surface}
    (hx : x ∈ cornerComponent c₁ d) (hxd : x ∉ L.endChart.symm '' ball 0 (1 / 2)) :
    ¬Disjoint ((gluedPair L H hd).regionOf (left L H x)) (leftMarks L H hd) ↔
      ¬IsInnerCorner p₁ edge₁ P₁ d := by
  have hoff : x ∉ L.alphaSet ∪ L.betaSet := connectedComponentIn_subset _ _ hx
  have hR := cornerComponent_eq hx
  have hP := mem_iff_not_disjoint_baseRay hγ₁ hZ₁ h₁ hc₁.base_mem d
  have hreg : (gluedPair L H hd).regionOf (left L H x) = connectedComponentIn
      (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ (left L H x) :=
    congrArg (connectedComponentIn · (left L H x)) (off_gluedPair L H hd)
  by_cases hray : Disjoint (cornerComponent c₁ d) L.baseRay
  swap
  · have hb := left_mem_baseComponent L H hxd hoff (hR.symm ▸ hray)
    refine iff_of_true (not_disjoint_iff.2 ⟨gluedBasepoint L H, ?_, .inl ⟨(0 : Fin 1), rfl⟩⟩)
      fun hin => hin.1 (hP.2 hray)
    rw [hreg, ← connectedComponentIn_eq hb]
    exact mem_connectedComponentIn fun hw => connectedComponentIn_nonempty_iff.1 ⟨_, hb⟩ hw
  have hdP : d ∉ P₁ := fun h => hP.1 h hray
  rcases hn₁.2 x hoff (hR.symm ▸ hray) with ⟨hdis, -, -⟩ | ⟨q, q', hq, hrect, h2⟩
  · refine iff_of_false (not_not.2 ?_) (not_not.2
      ⟨hdP, notMem_faceOf_of_disjoint hγ₁ hZ₁ h₁ (hR ▸ hdis)⟩)
    obtain ⟨heq, -⟩ := piece_region L (left L H) (fun _ h => mem_piece L H h)
      (fun _ h => left_mem_lower_iff L H h)
      (fun _ h => left_mem_upper_iff L H (mem_piece L H h)) hoff hdis
    rw [hreg]
    refine disjoint_left.2 ?_
    rintro p hp (⟨_, rfl⟩ | ⟨-, hK⟩)
    · replace hp : gluedBasepoint L H ∈ _ := hp
      refine left_notMem_baseComponent L H hoff hdis ?_
      rw [baseComponent, ← connectedComponentIn_eq hp]
      exact mem_connectedComponentIn fun hw => connectedComponentIn_nonempty_iff.1 ⟨_, hp⟩ hw
    · rw [heq] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      exact hK (left_mem_interior_leftCore L H (notMem_disc L (disjoint_left.1 hdis hz)
        (closedBall_subset_ball (by norm_num))))
  · obtain ⟨θ, hθ⟩ := exists_quarter_mem_of_rectangle (H := H) hxd hoff hq hrect
    rw [hR] at hrect h2
    have hface := mem_faceOf_iff_of_rectangle hγ₁ hZ₁ h₁ hc₁ hdp hq hrect hray h2
    obtain ⟨j, hj, hjq⟩ := exists_cornerEnd hq
    refine iff_of_true (not_disjoint_iff.2 ⟨neckAt L H (1 / 4) θ, hreg ▸ hθ, .inr ⟨?_, ?_⟩⟩)
      fun hin => hin.2 j ((hface j).2 ⟨hj, hjq⟩)
    · show neckAt L H (1 / 4) θ ∈ (gluedPair L H hd).off
      rw [off_gluedPair L H hd]
      exact connectedComponentIn_subset _ _ hθ
    · exact fun h => quarter_notMem_leftCore θ (interior_subset h)

/-- **The code of a left piece in the glued diagram.** -/
theorem exists_leftCode [Nontrivial (Fin m₁)] :
    ∃ (n : ℕ) (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
      (circ : Fin n × Bool → Fin (gluedDiagram L H hd).d) (B : Finset (Fin n × ZMod 4))
      (σ : Fin n × ZMod 4 ≃ (Cells.cellPair (gluedDiagram L H hd)).Dart) (ι : Fin m₁ → Fin n),
      IsDartNumbering (Cells.cellPair (gluedDiagram L H hd)) (leftMarks L H hd) edge circ B σ ∧
        IsLeftEmbedding p₁ edge₁ P₁ edge B ι ∧
        (∀ p ≠ p₁, ∀ j, (σ (ι p, j)).1.1 = left L H (pt₁ p)) ∧
        ∀ q, (∀ p ≠ p₁, ι p ≠ q) → (σ (q, 0)).1.1 ∈ interior (rightCore L H) := by
  classical
  obtain ⟨hUl, hUu⟩ := union_gluedPair L H hd
  have hs₁ : ∀ x ∉ L.endChart.symm '' ball 0 (1 / 2), x ∈ (left L H).source :=
    fun x hx => mem_piece L H hx
  have hL₁ : ∀ x ∉ L.endChart.symm '' ball 0 (1 / 2),
      (left L H x ∈ (gluedPair L H hd).union false ↔ x ∈ L.alphaSet) :=
    fun x hx => hUl.symm ▸ left_mem_lower_iff L H hx
  have hU₁ : ∀ x ∉ L.endChart.symm '' ball 0 (1 / 2),
      (left L H x ∈ (gluedPair L H hd).union true ↔ x ∈ L.betaSet) :=
    fun x hx => hUu.symm ▸ left_mem_upper_iff L H (hs₁ x hx)
  have hsp₁ := fun p (hp : p ≠ p₁) => crossing_spec hγ₁ hZ₁ h₁ hp
  have hout₁ : ∀ p, p ≠ p₁ → pt₁ p ∉ L.endChart.symm '' ball 0 (1 / 2) := fun p hp =>
    notMem_disc L (hsp₁ p hp).2 (ball_subset_ball (by norm_num))
  -- the crossings: those of the piece and the others
  let X₁ : {p // p ≠ p₁} → (gluedPair L H hd).Crossing := fun p =>
    ⟨left L H (pt₁ p.1), (hL₁ _ (hout₁ _ p.2)).2 (hsp₁ _ p.2).1.1,
      (hU₁ _ (hout₁ _ p.2)).2 (hsp₁ _ p.2).1.2⟩
  have : Fintype {y : (gluedPair L H hd).Crossing // y ∉ range X₁} := Fintype.ofFinite _
  let X : {p // p ≠ p₁} ⊕ {y : (gluedPair L H hd).Crossing // y ∉ range X₁} →
      (gluedPair L H hd).Crossing := Sum.elim X₁ Subtype.val
  have hXi : Function.Injective X := by
    rintro (p | p) (q | q) e
    · exact congrArg _ (Subtype.ext (h₁.1.1 ((left L H).injOn (hs₁ _ (hout₁ _ p.2))
        (hs₁ _ (hout₁ _ q.2)) (congrArg Subtype.val e))))
    · exact absurd ⟨p, e⟩ q.2
    · exact absurd ⟨q, e.symm⟩ p.2
    · exact congrArg _ (Subtype.ext e)
  have hXs : Function.Surjective X := fun y => by
    by_cases hy : y ∈ range X₁
    · obtain ⟨p, rfl⟩ := hy; exact ⟨.inl p, rfl⟩
    · exact ⟨.inr ⟨y, hy⟩, rfl⟩
  have hright : ∀ y : {y : (gluedPair L H hd).Crossing // y ∉ range X₁},
      (y.1.1 : GluedSurface L H) ∈ interior (rightCore L H) := by
    rintro ⟨⟨y, hyl, hyu⟩, hy⟩
    rw [hUl] at hyl
    rw [hUu] at hyu
    rcases exists_of_mem_crossings L H hyl hyu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨p, rfl⟩ := (h₁.1.2.2.2 x).2 (.inr (by
        rw [(curves_eq hγ₁ hZ₁ h₁).1, (curves_eq hγ₁ hZ₁ h₁).2]; exact ⟨hx.1.1, hx.2⟩))
      exact absurd ⟨⟨p, fun e => h₁.1.2.2.1 (by
        rw [(curves_eq hγ₁ hZ₁ h₁).2, ← e]; exact hx.2)⟩, rfl⟩ hy
    · exact right_mem_interior_rightCore L H
        (notMem_disc H (crossings_notMem H hx) (closedBall_subset_ball (by norm_num)))
  -- the numbering
  choose t ht hev hq using fun p (hp : p ≠ p₁) => exists_pieceShift hγ₁ hZ₁ h₁
    (Q := gluedPair L H hd) (left L H) hs₁ hL₁ hU₁
    (ConformalSewing.contMDiffOn_toLeft_symm.mdifferentiableOn (by simp))
    (ConformalSewing.contMDiffOn_toLeft.mdifferentiableOn (by simp)) hp (X (.inl ⟨p, hp⟩)) rfl
  let T : {p // p ≠ p₁} ⊕ {y : (gluedPair L H hd).Crossing // y ∉ range X₁} → ZMod 4 :=
    Sum.elim (fun p => t p.1 p.2) fun _ => 0
  have hT : ∀ z, T z = 0 ∨ T z = 2 := fun z => by
    rcases z with p | q
    exacts [ht p.1 p.2, .inl rfl]
  let e := Fintype.equivFin ({p // p ≠ p₁} ⊕ {y : (gluedPair L H hd).Crossing // y ∉ range X₁})
  let σ : Fin _ × ZMod 4 ≃ (gluedPair L H hd).Dart :=
    (e.symm.prodCongr (Equiv.refl _)).trans
      (Equiv.prodShear (Equiv.ofBijective X ⟨hXi, hXs⟩) fun z => Equiv.addRight (T z))
  have hσ : ∀ z j, σ (e z, j) = (X z, j + T z) := fun z j => by
    show (X (e.symm (e z)), j + T (e.symm (e z))) = _
    rw [Equiv.symm_apply_apply]
  set edge := fun d => σ.symm ((gluedPair L H hd).flipDart (σ d))
  set circ := fun i : Fin (Fintype.card
      ({p // p ≠ p₁} ⊕ {y : (gluedPair L H hd).Crossing // y ∉ range X₁})) × Bool =>
    ((gluedPair L H hd).frame (X (e.symm i.1))).index i.2
  set B := Finset.univ.filter fun d => (gluedPair L H hd).IsMarked (leftMarks L H hd) (σ d)
  have hB : ∀ d, d ∈ B ↔ (gluedPair L H hd).IsMarked (leftMarks L H hd) (σ d) :=
    fun d => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hfam : ∀ d, (gluedPair L H hd).family (σ d) = CodeDarts.endColour d := fun d => by
    obtain ⟨z, hz⟩ := e.surjective d.1
    rw [← Prod.mk.eta (p := d), ← hz, hσ]
    show Cells.endFamily (d.2 + T z) = Cells.endFamily d.2
    rcases hT z with e | e <;> rw [e] <;> generalize d.2 = j <;> revert j <;> decide
  have hnum : IsDartNumbering (gluedPair L H hd) (leftMarks L H hd) edge circ B σ :=
    { rot := fun i j => by
        obtain ⟨z, rfl⟩ := e.surjective i
        rw [hσ, hσ, add_right_comm]
      flip := fun d => σ.apply_symm_apply _
      family := hfam
      curve := fun d => by
        obtain ⟨z, hz⟩ := e.surjective d.1
        rw [Cells.CurvePair.curveIndex, hfam, ← Prod.mk.eta (p := d), ← hz, hσ]
        show _ = ((gluedPair L H hd).frame (X (e.symm (e z)))).index _
        rw [Equiv.symm_apply_apply]
      base := hB }
  obtain ⟨ι, hι⟩ : ∃ ι : Fin m₁ → Fin (Fintype.card
      ({p // p ≠ p₁} ⊕ {y : (gluedPair L H hd).Crossing // y ∉ range X₁})),
      ∀ p (hp : p ≠ p₁), ι p = e (.inl ⟨p, hp⟩) := by
    obtain ⟨d, hd₁⟩ := exists_ne p₁
    exact ⟨fun p => if hp : p ≠ p₁ then e (.inl ⟨p, hp⟩) else e (.inl ⟨d, hd₁⟩),
      fun p hp => dif_pos hp⟩
  refine ⟨_, edge, circ, B, σ, ι, hnum, ⟨fun p hp p' hp' he => ?_, fun d hd₁ hd₂ => ?_,
    fun d hd₁ => ?_, fun q hq j => ?_⟩, fun p hp j => ?_, fun q hq => ?_⟩
  · rw [hι p hp, hι p' hp'] at he
    exact congrArg Subtype.val (Sum.inl.inj (e.injective he))
  · obtain ⟨A, hA, hAs, hm, hm', -⟩ := exists_pieceArc hγ₁ hZ₁ h₁ (Q := gluedPair L H hd)
      (left L H) hs₁ hL₁ hU₁ (x := fun p hp => X (.inl ⟨p, hp⟩)) hev (d := d) hd₁
    show σ.symm _ = _
    rw [hι _ hd₁, hι _ hd₂, σ.symm_apply_eq, hσ, hσ]
    refine flipDart_eq_of_meets hA hAs hm (hm' hd₂) fun h => hc₁.edge_ne d ?_
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    have h5 := Sum.inl.inj (hXi h3)
    rw [h5] at h4
    exact Prod.ext (congrArg Subtype.val h5).symm (add_right_cancel h4).symm
  · obtain ⟨v, hv, hvd, hvq⟩ := hq d.1 hd₁ d.2
    rw [hB, hι _ hd₁, hσ]
    have hvR := (gluedPair L H hd).quarter_subset_cornerRegion _ hvq
    show ¬Disjoint _ _ ↔ _
    rw [show (gluedPair L H hd).cornerRegion (X (.inl ⟨d.1, hd₁⟩), d.2 + T (.inl ⟨d.1, hd₁⟩)) =
      (gluedPair L H hd).regionOf (left L H v) from connectedComponentIn_eq hvR]
    exact left_mark_iff hZ₁ hγ₁ h₁ hc₁ hn₁ hd hd₁
      (cornerSet_subset_cornerComponent hγ₁ hZ₁ h₁ d hv) hvd
  · obtain ⟨z | y, rfl⟩ := e.surjective q
    · exact absurd (hι z.1 z.2) (hq z.1 z.2)
    rw [hB, hσ]
    obtain ⟨v, hvO, hv⟩ := mem_closure_iff.1
      ((gluedPair L H hd).mem_closure_cornerRegion (y.1, j + 0)) _ isOpen_interior (hright y)
    exact not_disjoint_iff.2 ⟨v, hv, .inr ⟨connectedComponentIn_subset _ _ hv, fun h =>
      disjoint_left.1 (disjoint_interior_cores 0) hvO h⟩⟩
  · rw [hι p hp, hσ]; rfl
  · obtain ⟨z | y, rfl⟩ := e.surjective q
    · exact absurd (hι z.1 z.2) (hq z.1 z.2)
    rw [hσ]
    exact hright y

end FloerTheory.BorderedUniqueness

end
