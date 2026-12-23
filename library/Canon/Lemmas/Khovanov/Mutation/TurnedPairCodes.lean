/-
The codes of a pair of turned links differ by turning over a disc.
-/
import Canon.Lemmas.Khovanov.Mutation.DiscMutation
import Canon.Lemmas.Khovanov.Mutation.TurnedPairFaces
import Canon.Lemmas.Khovanov.Mutation.TurnedPairLoops

/-!
# The two codes of a turned pair

If the first link of a turned pair projects regularly with a crossing between any two meetings of
a component with the wall, then codes of the two projections differ by turning over a disc and
corresponding crossings have equal signs.

## Main results

* `Knot.TurnedPair.exists_discMutation_of_markings`: for given markings of the two projections.
* `Knot.TurnedPair.exists_discMutation`: existence of such codes of the two links.
-/

open Set Diagram
open scoped Manifold

noncomputable section

namespace Knot

namespace TurnedPair

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : TurnedPair L L') {D : PlaneDiagram n} {D' : PlaneDiagram n'}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n'} {par' : P'.Dart → ℝ}
  (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
  (hcross : ∀ i s t, s < t → ‖D i s‖ = 1 → ‖D i t‖ = 1 → ∃ u ∈ Ioo s t, D i u ∈ D.crossings)

/-- The permutation of the four points by a half turn undoes itself. -/
theorem axisPerm_axisPerm (a : Fin 3) (k : ZMod 4) : axisPerm a (axisPerm a k) = k := by
  revert a k
  decide

include hD hD' hcross in
/-- The image of an end at the wall is the end at the image of the point. -/
theorem IsTransfer.isWallEnd {hM : TurnedPair L L'} {f : P.Dart → P'.Dart}
    (hf : hM.IsTransfer o o' comp par comp' par' f) (h : P.IsMarking o D comp par) {e : P.Dart}
    {k : ZMod 4} (he : IsWallEnd L o D comp par e k) :
    IsWallEnd L' o' D' comp' par' (f e)
      (if decide (‖vertProj (L (comp e) (par e))‖ < 1) then axisPerm hM.axis k else k) := by
  obtain ⟨i, a, s, hs, hr⟩ := he
  obtain ⟨i', a', b', hr', hb'⟩ := hf.exists_reaches hD hD' h hr
    (norm_ne_one_of_reaches hD hcross hr (by rw [hs, norm_vertProj_wallPoint]))
  exact ⟨i', a', b', by rw [hb', hs, sideTurn_wallPoint], hr'⟩

include hM hD hD' hcross in
/-- The arcs off the circle are kept. -/
theorem edge_transfer (h : P.IsMarking o D comp par) (h' : P'.IsMarking o' D' comp' par')
    {f : P.Dart → P'.Dart} (hf : hM.IsTransfer o o' comp par comp' par' f) {d : P.Dart}
    (hd : decide (‖vertProj (L (comp (P.edge d)) (par (P.edge d)))‖ < 1) =
      decide (‖vertProj (L (comp d) (par d))‖ < 1)) :
    P'.edge (f d) = f (P.edge d) := by
  have key : ∀ d : P.Dart, o.out d = true →
      decide (‖vertProj (L (comp (P.edge d)) (par (P.edge d)))‖ < 1) =
        decide (‖vertProj (L (comp d) (par d))‖ < 1) → P'.edge (f d) = f (P.edge d) := by
    intro d hdo hd
    obtain ⟨b, hr, hr'⟩ := h.exists_reaches_edge hdo
    obtain ⟨i', a', b', hq, hb'⟩ := hf.exists_reaches hD hD' h hr
      (hM.norm_ne_one_of_edge hD hcross h hr hr' hd)
    obtain ⟨-, hne, ho, hfree⟩ := id hq
    refine h'.edge_eq_of_reaches hq ⟨L'.injective ?_, hne.symm, ?_, uIoo_comm a' b' ▸ hfree⟩
    · rw [(hf _).1, hb', ← PlaneDiagram.link_apply_eq_of_sameParam L hr'.1, ← hd]
      rfl
    · rw [(hf d).2, hdo] at ho
      rw [(hf _).2, o.out_edge, hdo, hd]
      generalize (decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.insideReversed) = σ at ho ⊢
      cases σ
      · have hlt : a' < b' := ho.1 rfl
        simp [hlt.le]
      · have hgt : b' < a' :=
          lt_of_le_of_ne (not_lt.1 fun hlt => Bool.false_ne_true (ho.2 hlt)) hne.symm
        simp [hgt]
  cases ho : o.out d
  · have := key (P.edge d) (by simp [o.out_edge, ho]) (by rw [P.edge_edge]; exact hd.symm)
    rw [P.edge_edge] at this
    rw [← this, P'.edge_edge]
  · exact key d ho hd

include hM hD hD' hcross in
/-- **The codes of a turned pair differ by turning over a disc.**  The ends through the circle are
the ends at the wall, and corresponding crossings have the same sign. -/
theorem exists_discMutation_of_markings (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par') :
    ∃ μ : PD.DiscMutation P P', (∀ k, IsWallEnd L o D comp par (μ.innerEnd k) k) ∧
      (∀ k, IsWallEnd L o D comp par (μ.outerEnd k) k) ∧
      (∃ flip : Bool, ∀ d, o'.out (μ.dart d) = (o.out d != (μ.inside d.1 && flip))) ∧
      ∀ c, P'.sign o' (μ.crossing c) = P.sign o c := by
  have hcross' := hM.exists_mem_crossings_symm hD hcross hD'
  obtain ⟨crossing, f, hfst, hf⟩ := hM.exists_isTransfer hD hD' h h'
  have hfst' : ∀ d e, d.1 = e.1 → (f d).1 = (f e).1 := fun d e he => by rw [hfst, hfst, he]
  set side : P.Dart → Bool := fun d => decide (‖vertProj (L (comp d) (par d))‖ < 1) with hsd
  have hside : ∀ d, side (d.1, 0) = side d := fun d => by
    rw [hsd]
    simp only [norm_eq_of_fst_eq hD h (d := (d.1, 0)) (e := d) rfl]
  have hside' : ∀ d, decide (‖vertProj (L' (comp' (f d)) (par' (f d)))‖ < 1) = side d := fun d => by
    rw [(hf d).1, norm_vertProj_move]
  choose inner hin huin using fun k => hM.existsUnique_wallEnd hD hcross h k true
  choose outer hout huout using fun k => hM.existsUnique_wallEnd hD hcross h k false
  have edge_inner : ∀ k, P.edge (inner k) = outer k := fun k =>
    hM.edge_eq_of_isWallEnd hD hcross h (hin k).2 (hout k).2 (by rw [(hin k).1, (hout k).1]; simp)
  have hWin : ∀ k, IsWallEnd L' o' D' comp' par' (f (inner k)) (axisPerm hM.axis k) := fun k => by
    simpa only [(hin k).1, if_true] using hf.isWallEnd hD hD' hcross h (hin k).2
  have hWout : ∀ k, IsWallEnd L' o' D' comp' par' (f (outer k)) k := fun k => by
    simpa only [(hout k).1, Bool.false_eq_true, if_false] using
      hf.isWallEnd hD hD' hcross h (hout k).2
  have edge_f_inner : ∀ k, P'.edge (f (inner k)) = f (outer (axisPerm hM.axis k)) := fun k =>
    hM.symm.edge_eq_of_isWallEnd hD' hcross' h' (hWin k) (hWout _)
      (by rw [hside', hside', hsd]; simp only [(hin k).1, (hout _).1]; simp)
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := hM.exists_colouring hD hcross h
  refine ⟨
    { crossing := crossing
      dart := f
      inside := fun c => side (c, 0)
      innerEnd := inner
      outerEnd := outer
      perm := axisPerm hM.axis
      reverses := hM.reverses
      axis := ?_
      dart_fst := hfst
      dart_rot := fun d => ?_
      isOver_dart := fun d => ?_
      innerEnd_injective := ?_
      inside_innerEnd := fun k => by rw [hside]; exact (hin k).1
      inside_outerEnd := fun k => by rw [hside]; exact (hout k).1
      edge_innerEnd := edge_inner
      edge_crossing := fun d hd => ?_
      edge_dart_innerEnd := edge_f_inner
      edge_dart := fun d hd => ?_
      exists_colouring := ⟨χ, hχ1, hχ2, fun k => hχ3 k _ _
        (decide_eq_false_iff_not.1 (hout k).1) (hout k).2
        (decide_eq_true_iff.1 (hin (k + 1)).1) (hin (k + 1)).2⟩
      sameFace := fun k => ?_
      sameFace_dart := fun k => ?_
      loops_eq := ?_ }, fun k => (hin k).2, fun k => (hout k).2, ⟨hM.insideReversed, fun d => ?_⟩,
    fun c => ?_⟩
  · unfold reverses
    obtain ha | ha | ha :=
      (by decide : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2) hM.axis <;> rw [ha] <;>
      simp +decide
  · rw [hside]
    exact hf.map_rot hfst' hD hD' h h' d
  · rw [hside]
    exact hf.map_isOver hD hD' h h' d
  · intro k k' hk
    exact wallEnd_unique hD hcross (hin k).2 (hk ▸ (hin k').2)
  · rw [hside, hside] at hd
    obtain ⟨k, hk⟩ := hM.exists_isWallEnd_of_edge hD h hd
    refine ⟨k, ?_⟩
    cases hs : side d
    · exact Or.inr (huout k d ⟨hs, hk⟩)
    · exact Or.inl (huin k d ⟨hs, hk⟩)
  · rw [hside, hside] at hd
    exact hM.edge_transfer hD hD' hcross h h' hf hd
  · refine (hM.sameCycle_or_not_reflTransGen hD hcross h (decide_eq_false_iff_not.1 (hout k).1)
      (hout k).2 (decide_eq_true_iff.1 (hin (k + 1)).1) (hin (k + 1)).2).imp_right fun hnot hrt =>
        hnot ?_
    refine Relation.ReflTransGen.head ⟨(outer k).2, ?_⟩ hrt
    rw [Prod.mk.eta, ← edge_inner k, P.edge_edge]
  · have h1 : ¬ ‖vertProj (L' (comp' (f (outer k))) (par' (f (outer k))))‖ < 1 :=
      decide_eq_false_iff_not.1 ((hside' _).trans (hout k).1)
    have h2 : ‖vertProj (L' (comp' (f (inner (axisPerm hM.axis (k + 1)))))
        (par' (f (inner (axisPerm hM.axis (k + 1))))))‖ < 1 :=
      decide_eq_true_iff.1 ((hside' _).trans (hin _).1)
    have h3 := hWin (axisPerm hM.axis (k + 1))
    rw [axisPerm_axisPerm] at h3
    refine (hM.symm.sameCycle_or_not_reflTransGen hD' hcross' h' h1 (hWout k) h2 h3).imp_right
      fun hnot hrt => hnot (hrt.tail ⟨(f (outer (k + 1))).2, ?_⟩)
    have := edge_f_inner (axisPerm hM.axis (k + 1))
    rw [axisPerm_axisPerm] at this
    rw [Prod.mk.eta, ← this, P'.edge_edge]
  · rw [h'.loops_eq, h.loops_eq]
    exact hM.card_free_eq hD hD' hcross hcross'
  · show o'.out (f d) = (o.out d != (side (d.1, 0) && hM.insideReversed))
    rw [hside]
    exact (hf d).2
  · show P'.sign o' (crossing c) = _
    rw [← hfst (c, 0)]
    exact hf.sign_eq hfst' hD hD' h h' (c, 0)

include hM hD hcross in
/-- **Codes of a turned pair.**  The two links have diagrams whose codes differ by turning over a
disc and give corresponding crossings the same sign. -/
theorem exists_discMutation :
    ∃ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation) (μ : PD.DiscMutation P P'),
      P.IsDiagramOf o L ∧ P'.IsDiagramOf o' L' ∧ ∀ c, P'.sign o' (μ.crossing c) = P.sign o c := by
  obtain ⟨D', hD'⟩ := hM.exists_isProjectionOf hD
  obtain ⟨P, o, comp, par, h⟩ := PD.exists_presents D
  obtain ⟨P', o', comp', par', h'⟩ := PD.exists_presents D'
  obtain ⟨μ, -, -, -, hs⟩ := hM.exists_discMutation_of_markings hD hD' hcross h h'
  exact ⟨P, o, P', o', μ, PD.Presents.isDiagramOf ⟨comp, par, h⟩ hD,
    PD.Presents.isDiagramOf ⟨comp', par', h'⟩ hD', hs⟩

end TurnedPair

end Knot
