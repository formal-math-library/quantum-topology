/-
The digon in the middle corner of a braid-like third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWalkLocal
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturalityLocal

/-!
# The digon of the middle corner

With thick edges at the first and last crossing of a triangle and the middle one smoothed, two
sides run between the thick edges: the direct arc and the one through the middle crossing.  One
unit of flow round this digon doubles the direct side and takes the other away.  Both steps between
the two webs have degree minus one and exits, and their cycle misses the other crossings.

* `GlFoam.DrawnDiagram.IsMiddleCorner`: the states.
* `GlFoam.DrawnDiagram.IsBraidTriangle.isThinning_digon`: the web of the collapsed digon.
* `GlFoam.DrawnDiagram.IsBraidTriangle.isCycleStep_digon`: the step.
* `GlFoam.DrawnDiagram.IsBraidTriangle.hasWeightDegree_digon`: its two degrees.
* `GlFoam.DrawnDiagram.IsBraidTriangle.hasExits_digon`: its exits.
-/

namespace GlFoam

/-- The first step round the digon: up the direct side. -/
def digonHead (l : Bool) : LocalStep (Fin 3) :=
  ⟨0, if l then 7 else 5, true⟩

/-- The other steps up the direct side. -/
def digonUp (l : Bool) : List (LocalStep (Fin 3)) :=
  if l then [⟨2, 0, true⟩] else [⟨0, 6, true⟩, ⟨2, 1, true⟩, ⟨2, 4, true⟩]

/-- The steps down the side through the middle crossing. -/
def digonDown (l : Bool) : List (LocalStep (Fin 3)) :=
  if l then [⟨2, 4, false⟩, ⟨2, 1, false⟩, ⟨1, 7, false⟩, ⟨1, 2, false⟩, ⟨1, 0, false⟩,
    ⟨0, 6, false⟩, ⟨0, 5, false⟩]
  else [⟨2, 0, false⟩, ⟨1, 6, false⟩, ⟨1, 3, false⟩, ⟨1, 1, false⟩, ⟨0, 7, false⟩]

/-- The walk round the digon. -/
abbrev digonWalk (l : Bool) : List (LocalStep (Fin 3)) :=
  digonHead l :: (digonUp l ++ digonDown l)

/-- The arcs of a triangle. -/
def triangleNext (l : Bool) (x : Fin 3 × Bool) : Fin 3 × Bool :=
  if x.1 = 0 then (if x.2 = l then (1, l) else (2, l)) else (2, !l)

/-- The thicknesses at the crossings in the middle corner. -/
def middleLabel (i : Fin 3) : Fin 8 → ℕ :=
  if i = 1 then ![1, 1, 1, 1, 0, 0, 1, 1] else ![1, 1, 2, 0, 1, 1, 1, 1]

/-- The walk round the digon is a local walk. -/
theorem isLocalWalk_digon (l : Bool) :
    IsLocalWalk (triangleNext l) middleLabel 1 (!l) (digonWalk l) := by
  revert l
  decide

/-- A piece that leaves a crossing on the walk is followed by an arc of the triangle. -/
theorem exitSide_digonWalk : ∀ l : Bool, ∀ s ∈ digonWalk l, ∀ b,
    LocalStep.exitSide s.piece = some b → s.crossing = 0 ∨ s.crossing = 1 ∧ b = !l := by
  decide

/-- The walk uses pieces of thickness one, and after the step no new piece is present. -/
theorem middleLabel_digonWalk (l : Bool) : (∀ s ∈ digonWalk l, middleLabel s.crossing s.piece = 1) ∧
    ∀ i k, ((middleLabel i k : ℤ) + 1 * LocalStep.flow (digonWalk l) i k).toNat ≠ 0 →
      middleLabel i k ≠ 0 := by
  revert l
  decide

/-- A sign that changes twice round a cycle. -/
theorem sum_change_of_two {n : ℕ} [NeZero n] {b : Fin n → Bool} {m : ℕ} (hm : 0 < m) (hmn : m < n)
    (hb : ∀ j : Fin n, b j = decide (j.val < m)) (w : ℤ) :
    ∑ j, (if b (j - 1) = b j then 0 else w) = 2 * w := by
  have key : ∀ j : Fin n, b (j - 1) = b j ↔ j ≠ 0 ∧ j ≠ ⟨m, hmn⟩ := fun j => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hb, hb, decide_eq_decide, Fin.coe_sub_one]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
  have hne : (0 : Fin n) ≠ ⟨m, hmn⟩ := fun e => by simp [Fin.ext_iff] at e; omega
  simp only [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    show (Finset.univ.filter fun j : Fin n => ¬ (j ≠ 0 ∧ j ≠ ⟨m, hmn⟩)) = {0, ⟨m, hmn⟩} by
      ext j; simp; tauto,
    Finset.card_pair hne]
  simp

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {l : Bool} {c : Fin 3 → Fin D.numCrossings} {r : D.State}

/-- A middle corner: thick edges at the first and last crossing, the middle one smoothed. -/
structure IsMiddleCorner (c : Fin 3 → Fin D.numCrossings) (r : D.State) : Prop where
  /-- The first crossing has a thick edge. -/
  first : (r (c 0) : ℕ) = 1
  /-- The middle crossing is smoothed. -/
  second : (r (c 1) : ℕ) = 0
  /-- The last crossing has a thick edge. -/
  third : (r (c 2) : ℕ) = 1

/-- The thicknesses at the crossings of a middle corner. -/
theorem IsMiddleCorner.pieceThickness_eq (hr : IsMiddleCorner c r) (hD : D.IsUncoloured) (i : Fin 3)
    (k : Fin 8) : D.pieceThickness r (.inr (c i, k)) = middleLabel i k := by
  fin_cases i
  · simp [middleLabel, pieceThickness_crossing hD hr.first]
  · simp [middleLabel, pieceThickness_smooth hD hr.second]
  · simp [middleLabel, pieceThickness_crossing hD hr.third]

/-- The thicknesses after the collapse of the digon. -/
noncomputable def digonThickness (D : DrawnDiagram) (l : Bool) (c : Fin 3 → Fin D.numCrossings)
    (r : D.State) : D.Piece → ℕ :=
  D.shiftThickness (D.pieceThickness r) 1 (D.localWalk c (digonWalk l))

/-- The cycle round the digon. -/
noncomputable def digonCycle (D : DrawnDiagram) (l : Bool) (c : Fin 3 → Fin D.numCrossings)
    (j : Fin (D.localWalk c (digonWalk l)).length) : ℝ × ℝ :=
  D.stepStart ((D.localWalk c (digonWalk l)).get j)

/-- The steps up the direct side come first. -/
theorem digonWalk_get (j : Fin (D.localWalk c (digonWalk l)).length) :
    ((D.localWalk c (digonWalk l)).get j).2 =
      decide (j.val < (D.localWalk c (digonHead l :: digonUp l)).length) := by
  have e : D.localWalk c (digonWalk l) =
      D.localWalk c (digonHead l :: digonUp l) ++ D.localWalk c (digonDown l) := by
    simp [localWalk, digonWalk]
  have dir : ∀ (L : List (LocalStep (Fin 3))) (b : Bool), (∀ s ∈ L, s.up = b) →
      ∀ u ∈ D.localWalk c L, u.2 = b := fun L b hb u hu => by
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
    exact (mem_localBlock.1 hu).1.trans (hb s hs)
  have hu : ∀ s ∈ digonHead l :: digonUp l, s.up = true :=
    (by decide : ∀ l, ∀ s ∈ digonHead l :: digonUp l, s.up = true) l
  have hd : ∀ s ∈ digonDown l, s.up = false :=
    (by decide : ∀ l, ∀ s ∈ digonDown l, s.up = false) l
  have hj := j.isLt
  simp only [List.get_eq_getElem, List.getElem_of_eq e j.isLt]
  by_cases h : j.val < (D.localWalk c (digonHead l :: digonUp l)).length
  · rw [List.getElem_append_left h, decide_eq_true h]
    exact dir _ _ hu _ (List.getElem_mem h)
  · rw [List.getElem_append_right (not_lt.1 h), decide_eq_false h]
    exact dir _ _ hd _ (List.getElem_mem _)

/-- Both sides of the digon have steps. -/
theorem digonWalk_length (c : Fin 3 → Fin D.numCrossings) :
    0 < (D.localWalk c (digonHead l :: digonUp l)).length ∧
      (D.localWalk c (digonHead l :: digonUp l)).length <
        (D.localWalk c (digonWalk l)).length := by
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne _), ?_⟩
  obtain ⟨s, L, hs⟩ : ∃ s L, digonDown l = s :: L := by cases l <;> exact ⟨_, _, rfl⟩
  rw [show D.localWalk c (digonWalk l) =
    D.localWalk c (digonHead l :: digonUp l) ++ D.localWalk c (digonDown l) by
      simp [localWalk, digonWalk], List.length_append, hs]
  exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (NeZero.ne _))

/-- The cycle misses the inner points of the other crossings. -/
theorem digonCycle_ne_node {d : Fin D.numCrossings} (hd : ∀ i, c i ≠ d)
    (j : Fin (D.localWalk c (digonWalk l)).length) (k : Fin 8) (hk : 4 ≤ k) :
    D.digonCycle l c j ≠ D.node d k :=
  stepStart_ne_node_of_ne (List.get_mem _ j) hd hk

namespace IsBraidTriangle

variable (h : D.IsBraidTriangle l c) (hr : IsMiddleCorner c r) (hD : D.IsUncoloured)

include h in
/-- The arcs after the pieces of the walk. -/
theorem arcEnd_digonWalk : ∀ s ∈ digonWalk l, ∀ b, LocalStep.exitSide s.piece = some b →
    D.arcEnd (c s.crossing, b) = Prod.map c id (triangleNext l (s.crossing, b)) := by
  intro s hs b hb
  rcases exitSide_digonWalk l s hs b hb with e | ⟨e, rfl⟩ <;> rw [e]
  · rcases Bool.eq_or_eq_not b l with rfl | rfl
    · simpa [triangleNext] using h.arc₀₁
    · simpa [triangleNext] using h.arc₀₂
  · simpa [triangleNext] using h.arc₁₂

include h hr hD

/-- The thicknesses of the collapsed digon give a web. -/
theorem isThinning_digon : D.IsThinning r (D.digonThickness l c r) :=
  isThinning_localWalk h.injective (isLocalWalk_digon l) (D.isThinning_pieceThickness r)
    (hr.pieceThickness_eq hD) h.arcEnd_digonWalk (fun _ _ => rfl) fun i k hk => by
      rw [hr.pieceThickness_eq hD]
      exact (middleLabel_digonWalk l).2 i k (by exact_mod_cast hk)

/-- **The step round the digon.** -/
theorem isCycleStep_digon :
    IsCycleStep (D.resolution r) (D.pieceWeb (h.isThinning_digon hr hD)) 1 (D.digonCycle l c)
      (!l) :=
  isCycleStep_localWalk h.injective (isLocalWalk_digon l) (D.isThinning_pieceThickness r)
    (hr.pieceThickness_eq hD) h.arcEnd_digonWalk (h.isThinning_digon hr hD)

/-- The sides of the cycle. -/
theorem digon_side (j : Fin (D.localWalk c (digonWalk l)).length) :
    D.IsValidPiece ((D.localWalk c (digonWalk l)).get j).1 ∧
      D.pieceThickness r ((D.localWalk c (digonWalk l)).get j).1 = 1 ∧
      D.digonThickness l c r ((D.localWalk c (digonWalk l)).get j).1 =
        (if ((D.localWalk c (digonWalk l)).get j).2 then 2 else 0) ∧
      D.stepEnd ((D.localWalk c (digonWalk l)).get j) = D.digonCycle l c (j + 1) := by
  have hv : ∀ z, D.pieceThickness r z ≠ 0 ∨ D.digonThickness l c r z ≠ 0 → D.IsValidPiece z :=
    fun z hz => hz.elim D.isValidPiece_of_present fun h0 =>
      D.isValidPiece_of_present fun e => h0 ((h.isThinning_digon hr hD).vanish z e)
  have hg : D.pieceThickness r ((D.localWalk c (digonWalk l)).get j).1 = 1 := by
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 (List.get_mem (D.localWalk c (digonWalk l)) j)
    rcases (mem_localBlock.1 hu).2 with e | e
    · rw [e, hr.pieceThickness_eq hD, (middleLabel_digonWalk l).1 s hs]
    · obtain ⟨e', he, hp⟩ := plain_of_mem_localRun e
      rw [he]
      simp [pieceThickness, hp, hD e']
  have hinj : Function.Injective fun j => ((D.localWalk c (digonWalk l)).get j).1 := fun a b e =>
    Fin.ext (((nodup_localWalk (D := D) h.injective (isLocalWalk_digon l)).getElem_inj_iff
      (hi := by simp) (hj := by simp)).1 (by simpa using e))
  refine ⟨hv _ (.inl (by rw [hg]; simp)), hg, ?_,
    (isClearCorner_localWalk h.injective (isLocalWalk_digon l) (hr.pieceThickness_eq hD)
      h.arcEnd_digonWalk hv j).1⟩
  rw [digonThickness, shiftThickness, D.walkFlow_apply hinj, hg]
  cases ((D.localWalk c (digonWalk l)).get j).2 <;> rfl

open Classical in
/-- The flow of a web on the pieces along a side of the digon. -/
theorem netFlow_digon {r' : D.State} {g : D.Piece → ℕ} (hg : D.IsThinning r' g)
    (j : Fin (D.localWalk c (digonWalk l)).length) :
    (D.pieceWeb hg).netFlow (D.digonCycle l c j) (D.digonCycle l c (j + 1)) =
      (if ((D.localWalk c (digonWalk l)).get j).2 then 1 else -1) *
        g ((D.localWalk c (digonWalk l)).get j).1 := by
  obtain ⟨hv, -, -, he⟩ := h.digon_side hr hD j
  have key := D.sum_pieceSign (f := fun x => (g x : ℤ))
    (fun y hy => by simp [hg.of_not_valid hy]) hv
  rw [netFlow_pieceWeb, ← he, digonCycle]
  generalize (D.localWalk c (digonWalk l)).get j = u at key ⊢
  obtain ⟨x, b⟩ := u
  cases b
  · refine Eq.trans ?_ ((congrArg Neg.neg key).trans (neg_one_mul _).symm)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_neg, pieceSign, neg_sub]
    rfl
  · exact key.trans (one_mul _).symm

open Classical in
/-- **Both steps round the digon have degree minus one.** -/
theorem hasWeightDegree_digon :
    SlabFoam.HasWeightDegree N ((h.isCycleStep_digon hr hD).slab 1) (-1) ∧
      SlabFoam.HasWeightDegree N ((h.isCycleStep_digon hr hD).symm.slab 1) (-1) := by
  have H := h.isCycleStep_digon hr hD
  set b := fun j => ((D.localWalk c (digonWalk l)).get j).2 with hb
  have hsum : ∀ w : ℤ, ∑ j, (if b (j - 1) = b j then 0 else w) = 2 * w :=
    sum_change_of_two (digonWalk_length c).1 (digonWalk_length c).2 fun j => digonWalk_get j
  have before : ∀ j, (D.resolution r).netFlow (D.digonCycle l c j) (D.digonCycle l c (j + 1)) =
      if b j then 1 else -1 := fun j => by
    rw [← D.pieceWeb_pieceThickness r, h.netFlow_digon hr hD, (h.digon_side hr hD j).2.1]
    exact mul_one _
  have after : ∀ j, (D.pieceWeb (h.isThinning_digon hr hD)).netFlow (D.digonCycle l c j)
      (D.digonCycle l c (j + 1)) = if b j then 2 else 0 := fun j => by
    rw [h.netFlow_digon hr hD, (h.digon_side hr hD j).2.2.1]
    show _ = if ((D.localWalk c (digonWalk l)).get j).2 then _ else _
    split_ifs <;> simp
  constructor
  · refine H.hasWeightDegree 1 (MvPolynomial.isHomogeneous_one _ _) ?_
    have e : ∀ k, legWeight N 1
        ((D.resolution r).netFlow (D.digonCycle l c (k - 1)) (D.digonCycle l c k))
        ((D.resolution r).netFlow (D.digonCycle l c k) (D.digonCycle l c (k + 1))) =
        if b (k - 1) = b k then 0 else (N : ℤ) - 2 := fun k => by
      have e₀ := before (k - 1)
      rw [sub_add_cancel] at e₀
      rw [e₀, before k]
      cases b (k - 1) <;> cases b k <;> simp [legWeight] <;> ring
    rw [Finset.sum_congr rfl fun k _ => e k, hsum]
    push_cast
    ring
  · refine H.symm.hasWeightDegree 1 (MvPolynomial.isHomogeneous_one _ _) ?_
    set W := D.pieceWeb (h.isThinning_digon hr hD)
    set P := D.digonCycle l c
    have swap : ∀ p q, W.netFlow q p = -W.netFlow p q := fun p q => by simp [PlaneWeb.netFlow]
    have e : ∀ j, legWeight N 1 (W.netFlow (P (j.rev - 1).rev) (P j.rev.rev))
        (W.netFlow (P j.rev.rev) (P (j.rev + 1).rev)) =
        if b (j - 1) = b j then 0 else (N : ℤ) - 2 := fun j => by
      have e₀ := after (j - 1)
      rw [sub_add_cancel] at e₀
      rw [show (j.rev - 1).rev = j + 1 by rw [Fin.rev_sub, Fin.rev_rev],
        show (j.rev + 1).rev = j - 1 by rw [Fin.rev_add, Fin.rev_rev], Fin.rev_rev,
        swap _ (P (j + 1)), swap (P (j - 1)), e₀, after j]
      cases b (j - 1) <;> cases b j <;> simp [legWeight] <;> ring
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Function.comp_apply]
    rw [Finset.sum_congr rfl fun j _ => e j, hsum]
    push_cast
    ring

/-- The cycle, run either way, has exits on all webs on pieces. -/
theorem hasExits_digon {s s' : D.State} {g g' : D.Piece → ℕ} (hg : D.IsThinning s g)
    (hg' : D.IsThinning s' g') :
    HasExits (D.pieceWeb hg) (D.pieceWeb hg') (D.digonCycle l c) ∧
      HasExits (D.pieceWeb hg) (D.pieceWeb hg') fun j => D.digonCycle l c j.rev := by
  obtain ⟨hlo, hhi⟩ := digonWalk_length (D := D) (l := l) c
  set i : Fin (D.localWalk c (digonWalk l)).length := ⟨0, by omega⟩
  set j : Fin (D.localWalk c (digonWalk l)).length := ⟨_, hhi⟩
  obtain ⟨vi, -, -, ei⟩ := h.digon_side hr hD i
  obtain ⟨vj, -, -, ej⟩ := h.digon_side hr hD j
  have bi := digonWalk_get (D := D) (c := c) i
  rw [decide_eq_true (show i.val < _ from hlo)] at bi
  have bj := digonWalk_get (D := D) (c := c) j
  rw [decide_eq_false (show ¬ j.val < _ from lt_irrefl _)] at bj
  have si : D.digonCycle l c i = D.pieceTail ((D.localWalk c (digonWalk l)).get i).1 := by
    rw [digonCycle, stepStart, bi]
    rfl
  have sj : D.digonCycle l c j = D.pieceHead ((D.localWalk c (digonWalk l)).get j).1 := by
    rw [digonCycle, stepStart, bj]
    rfl
  rw [stepEnd, bi] at ei
  rw [stepEnd, bj] at ej
  refine ⟨hasExits_pieceWeb hg hg' vi vj ⟨si.symm, ei⟩ ⟨ej, sj.symm⟩,
    hasExits_pieceWeb hg hg' (i := (j + 1).rev) (j := (i + 1).rev) vj vi ?_ ?_⟩
  · rw [Fin.rev_rev, show ((j + 1).rev + 1).rev = j by
      rw [Fin.rev_add, Fin.rev_rev, add_sub_cancel_right]]
    exact ⟨ej, sj.symm⟩
  · rw [Fin.rev_rev, show ((i + 1).rev + 1).rev = i by
      rw [Fin.rev_add, Fin.rev_rev, add_sub_cancel_right]]
    exact ⟨si.symm, ei⟩

end IsBraidTriangle

end DrawnDiagram

end GlFoam
