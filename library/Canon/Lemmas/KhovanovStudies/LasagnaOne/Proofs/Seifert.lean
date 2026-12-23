/-
The parity of the circles of the oriented resolution of a drawn link.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.Lemmas.Perm.CycleSign

/-!
# Seifert circles and components

The segments of a drawn link follow each other by a permutation with one cycle for each
component.  Exchanging the two segments of each crossing gives the permutation whose cycles are
the circles of the oriented resolution.  Comparing signs, the circles, the crossings and the
components have an even sum, so the root level of a drawn link has the parity of its components.

## Main results

* `KhovanovStudies.LasagnaOne.even_rootLevel_add_numComponents`
-/

noncomputable section

open GlFoam FoamCat Equiv
open FloerLinks

namespace KhovanovStudies.LasagnaOne

set_option maxSynthPendingDepth 3

variable (X : DrawnLink)

/-- Base points of the cycles of the successor, one for each component. -/
theorem exists_componentBases :
    ∃ f : Fin X.numComponents → Fin X.diagram.numEdges,
      ∀ e, ∃! i, X.diagram.succEdge.SameCycle (f i) e := by
  obtain ⟨-, -, comp, u, hu, hnext, hcover, hover⟩ := X.draws
  choose f s hs hf using fun i => hcover i 0
  have hcomp : ∀ i, comp (f i) = i := fun i => ((X.link.injective (hf i)).1).symm
  have hsucc : ∀ e, comp (X.diagram.succEdge e) = comp e := fun e =>
    (X.link.injective (hnext e _ (X.diagram.tail_succEdge e))).1
  have hsame : ∀ a b, X.diagram.succEdge.SameCycle a b → comp a = comp b := by
    intro a b h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, hsucc]
      exact ih ⟨m, rfl⟩
  refine ⟨f, fun e => ⟨comp e, ?_, fun i hi => (hcomp i).symm.trans (hsame _ _ hi)⟩⟩
  by_contra hne
  set i := comp e
  let image : Fin X.diagram.numEdges → Set (EuclideanSpace ℝ (Fin 3)) := fun a =>
    (fun t => X.link i (u a t)) '' Set.Icc 0 1
  let A := {a | comp a = i ∧ X.diagram.succEdge.SameCycle (f i) a}
  let B := {a | comp a = i ∧ ¬ X.diagram.succEdge.SameCycle (f i) a}
  have hclosed : ∀ S : Set (Fin X.diagram.numEdges), IsClosed (⋃ a ∈ S, image a) := fun S =>
    S.toFinite.isClosed_biUnion fun a _ => (isCompact_Icc.image_of_continuousOn
      ((X.link.contMDiff i).continuous.comp_continuousOn (hu a).1)).isClosed
  have hcov : Set.range (X.link i) ⊆ (⋃ a ∈ A, image a) ∪ ⋃ a ∈ B, image a := by
    rintro _ ⟨θ, rfl⟩
    obtain ⟨a, t, ht, ha⟩ := hcover i θ
    have hi : i = comp a := (X.link.injective ha).1
    have hmem : X.link i θ ∈ image a := ⟨t, ht, by rw [ha, hi]⟩
    by_cases h : X.diagram.succEdge.SameCycle (f i) a
    · exact .inl (Set.mem_biUnion ⟨hi.symm, h⟩ hmem)
    · exact .inr (Set.mem_biUnion ⟨hi.symm, h⟩ hmem)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have hA : (Set.range (X.link i) ∩ ⋃ a ∈ A, image a).Nonempty :=
    ⟨_, Set.mem_range_self (u (f i) 0), Set.mem_biUnion ⟨hcomp i, Perm.SameCycle.refl _ _⟩
      ⟨0, h0, rfl⟩⟩
  have hB : (Set.range (X.link i) ∩ ⋃ a ∈ B, image a).Nonempty :=
    ⟨_, Set.mem_range_self (u e 0), Set.mem_biUnion ⟨rfl, hne⟩ ⟨0, h0, rfl⟩⟩
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1
    (isConnected_range (X.link.contMDiff i).continuous).isPreconnected _ _ (hclosed A) (hclosed B)
    hcov hA hB
  obtain ⟨a, ⟨hai, hac⟩, t, ht, rfl⟩ := Set.mem_iUnion₂.1 hzA
  obtain ⟨b, ⟨hbi, hbc⟩, t', ht', hz⟩ := Set.mem_iUnion₂.1 hzB
  have hp : AffineMap.lineMap (X.diagram.tail a) (X.diagram.head a) t =
      AffineMap.lineMap (X.diagram.tail b) (X.diagram.head b) t' :=
    X.chart.injective (by rw [← (hu a).2.2 t ht, ← (hu b).2.2 t' ht', hai, hbi]
                          exact congrArg planeProj hz.symm)
  have hab : a ≠ b := fun h => hbc (h ▸ hac)
  by_cases hx : ∀ c, ¬(X.diagram.overEdge c = a ∧ X.diagram.underEdge c = b) ∧
      ¬(X.diagram.overEdge c = b ∧ X.diagram.underEdge c = a)
  · have hmem := X.diagram.meet a b hab hx
      (show AffineMap.lineMap (X.diagram.tail a) (X.diagram.head a) t ∈
          segment ℝ (X.diagram.tail a) (X.diagram.head a) ∩ segment ℝ (X.diagram.tail b) (X.diagram.head b) from
        ⟨segment_eq_image_lineMap ℝ (X.diagram.tail a) (X.diagram.head a) ▸ Set.mem_image_of_mem _ ht,
          by rw [hp]; exact segment_eq_image_lineMap ℝ (X.diagram.tail b) (X.diagram.head b) ▸
            Set.mem_image_of_mem _ ht'⟩)
    obtain ⟨ha, hb⟩ := hmem
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · obtain ⟨q, hq, -⟩ := X.diagram.existsUnique_prev a
      exact hab ((X.diagram.existsUnique_next q).unique hq.symm
        ((hb.symm.trans ha).trans hq.symm))
    · have h' : X.diagram.tail a = X.diagram.head b := ha.symm.trans hb
      exact hbc (hac.trans (Perm.SameCycle.symm ⟨1, by
        rw [zpow_one]
        exact (X.diagram.existsUnique_next b).unique (X.diagram.tail_succEdge b) h'⟩))
    · have h' : X.diagram.tail b = X.diagram.head a := hb.symm.trans ha
      exact hbc (hac.trans ⟨1, by
        rw [zpow_one]
        exact (X.diagram.existsUnique_next a).unique (X.diagram.tail_succEdge a) h'⟩)
    · exact hab (X.diagram.head_injective (ha.symm.trans hb))
  · obtain ⟨c, hc⟩ := not_forall.1 hx
    rcases not_and_or.1 hc with hc | hc <;> obtain ⟨h₁, h₂⟩ := not_not.1 hc
    · have := hover c t ht t' ht' (by rw [h₁, h₂]; exact hp)
      rw [h₁, h₂, hai, hbi] at this
      exact absurd (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hz) (ne_of_lt this)
    · have := hover c t' ht' t ht (by rw [h₁, h₂]; exact hp.symm)
      rw [h₁, h₂, hai, hbi] at this
      exact absurd (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hz.symm) (ne_of_lt this)

variable (D : DrawnDiagram)

/-- The exchange of the two segments of every crossing. -/
def strandSwap : Perm (Fin D.numEdges) :=
  Perm.extendDomain (Equiv.sumComm (Fin D.numCrossings) (Fin D.numCrossings))
    (Equiv.ofInjective _ D.strands_injective)

/-- The exchange takes left to right. -/
theorem strandSwap_left (c : Fin D.numCrossings) :
    strandSwap D (D.leftStrand c) = D.rightStrand c :=
  Perm.extendDomain_apply_image (Equiv.sumComm _ _) (Equiv.ofInjective _ D.strands_injective)
    (Sum.inl c)

/-- The exchange takes right to left. -/
theorem strandSwap_right (c : Fin D.numCrossings) :
    strandSwap D (D.rightStrand c) = D.leftStrand c :=
  Perm.extendDomain_apply_image (Equiv.sumComm _ _) (Equiv.ofInjective _ D.strands_injective)
    (Sum.inr c)

/-- The exchange fixes plain segments. -/
theorem strandSwap_plain {e : Fin D.numEdges} (h : D.IsPlain e) : strandSwap D e = e :=
  Perm.extendDomain_apply_not_subtype _ _ fun ⟨x, hx⟩ => (D.isPlain_iff e).1 h x hx

/-- The exchange is made of as many transpositions as there are crossings. -/
theorem sign_strandSwap : Perm.sign (strandSwap D) = (-1) ^ D.numCrossings := by
  classical
  unfold strandSwap
  rw [Perm.sign_extendDomain]
  let e : Fin D.numCrossings × Bool ≃ Fin D.numCrossings ⊕ Fin D.numCrossings :=
    (Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)
  have h : Equiv.sumComm (Fin D.numCrossings) (Fin D.numCrossings) =
      (e.symm.trans (Equiv.prodCongrRight fun _ => Equiv.swap false true)).trans e := by
    refine Equiv.ext fun x => ?_
    rcases x with c | c <;> simp [e]
  rw [h, Perm.sign_symm_trans_trans, Perm.sign_prodCongrRight]
  simp

/-- The successor in the oriented resolution. -/
def seifertNext : Perm (Fin D.numEdges) := D.succEdge * strandSwap D

/-- The segment from which the path of a piece of the oriented resolution starts. -/
def pieceOwner : D.Piece → Fin D.numEdges
  | .inl e => e
  | .inr (c, k) => if k = 0 ∨ k = 2 ∨ k = 7 then D.leftStrand c else D.rightStrand c

/-- The segment whose path runs through an inner point. -/
def nodeOwner (c : Fin D.numCrossings) (k : Fin 8) : Fin D.numEdges :=
  if k = 4 ∨ k = 7 then D.leftStrand c else D.rightStrand c

variable {D} (hD : D.IsUncoloured)

include hD in
/-- The pieces present in the oriented resolution. -/
theorem present_iff {x : D.Piece} :
    D.pieceThickness (RootValue.orientedState D) x ≠ 0 ↔
      match x with
      | .inl e => D.IsPlain e
      | .inr (_, k) => k ≠ 4 ∧ k ≠ 5 := by
  rcases x with e | ⟨c, k⟩
  · by_cases h : D.IsPlain e <;> simp [DrawnDiagram.pieceThickness, h, hD e]
  · rw [RootValue.pieceThickness_ladder hD]
    fin_cases k <;> simp [RootValue.orientedState, ladderLabel]

include hD in
/-- The ends of a piece of the oriented resolution. -/
theorem end_cases {x : D.Piece} (hx : D.pieceThickness (RootValue.orientedState D) x ≠ 0)
    {p : ℝ × ℝ} (hp : D.pieceTail x = p ∨ D.pieceHead x = p) :
    p = D.tail (pieceOwner D x) ∨ p = D.head (strandSwap D (pieceOwner D x)) ∨
      ∃ c k, (4 : Fin 8) ≤ k ∧ p = D.node c k ∧ pieceOwner D x = nodeOwner D c k := by
  rcases x with e | ⟨c, k⟩
  · have he : D.IsPlain e := (present_iff hD).1 hx
    rcases hp with rfl | rfl
    · exact .inl rfl
    · refine .inr (.inl ?_)
      show D.head e = D.head (strandSwap D e)
      rw [strandSwap_plain D he]
  · obtain ⟨h4, h5⟩ := (present_iff hD).1 hx
    rcases hp with rfl | rfl
    · have hk : ∀ k : Fin 8, k ≠ 4 → k ≠ 5 →
          (4 ≤ ladderSource k ∧ ((k = 0 ∨ k = 2 ∨ k = 7) ↔
            (ladderSource k = 4 ∨ ladderSource k = 7))) ∨ k = 0 ∨ k = 1 := by decide
      rcases hk k h4 h5 with ⟨hle, hiff⟩ | rfl | rfl
      · exact .inr (.inr ⟨c, ladderSource k, hle, rfl, if_congr hiff rfl rfl⟩)
      · exact .inl rfl
      · exact .inl rfl
    · have hk : ∀ k : Fin 8, k ≠ 4 → k ≠ 5 →
          (4 ≤ ladderTarget k ∧ ((k = 0 ∨ k = 2 ∨ k = 7) ↔
            (ladderTarget k = 4 ∨ ladderTarget k = 7))) ∨ k = 6 ∨ k = 7 := by decide
      rcases hk k h4 h5 with ⟨hle, hiff⟩ | rfl | rfl
      · exact .inr (.inr ⟨c, ladderTarget k, hle, rfl, if_congr hiff rfl rfl⟩)
      · exact .inr (.inl (congrArg D.head (strandSwap_right D c)).symm)
      · exact .inr (.inl (congrArg D.head (strandSwap_left D c)).symm)

include hD in
/-- Pieces that share an end lie on one cycle. -/
theorem sameCycle_of_shared {x y : D.Piece}
    (hx : D.pieceThickness (RootValue.orientedState D) x ≠ 0)
    (hy : D.pieceThickness (RootValue.orientedState D) y ≠ 0) {p : ℝ × ℝ}
    (hpx : D.pieceTail x = p ∨ D.pieceHead x = p) (hpy : D.pieceTail y = p ∨ D.pieceHead y = p) :
    (seifertNext D).SameCycle (pieceOwner D x) (pieceOwner D y) := by
  have hstep : ∀ a b, D.tail a = D.head (strandSwap D b) → seifertNext D b = a := fun a b h =>
    (D.existsUnique_next _).unique (D.tail_succEdge _) h
  rcases end_cases hD hx hpx with h | h | ⟨c, k, hk, h, ho⟩ <;>
    rcases end_cases hD hy hpy with h' | h' | ⟨c', k', hk', h', ho'⟩
  · have := (D.existsUnique_prev (pieceOwner D x)).exists
    obtain ⟨a, ha⟩ := this
    rw [(D.existsUnique_next a).unique ha.symm ((h'.symm.trans h).trans ha.symm)]
  · exact (Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hstep _ _ (h.symm.trans h')⟩)
  · exact absurd (h'.symm.trans h) (D.inner_ne_end c' hk' _).1
  · exact ⟨1, by rw [zpow_one]; exact hstep _ _ (h'.symm.trans h)⟩
  · rw [(strandSwap D).injective (D.head_injective (h.symm.trans h'))]
  · exact absurd (h'.symm.trans h) (D.inner_ne_end c' hk' _).2
  · exact absurd (h.symm.trans h') (D.inner_ne_end c hk _).1
  · exact absurd (h.symm.trans h') (D.inner_ne_end c hk _).2
  · obtain ⟨rfl, rfl⟩ := D.inner_inj hk (h.symm.trans h')
    rw [ho, ho']

include hD in
open Classical in
/-- Base points of the cycles of the successor in the oriented resolution, one for each circle. -/
theorem exists_circleBases :
    ∃ f : Fin ((D.resolution (RootValue.orientedState D)).circlesOf Finset.univ) →
        Fin D.numEdges, ∀ e, ∃! i, (seifertNext D).SameCycle (f i) e := by
  set r := RootValue.orientedState D
  set Γ := D.resolution r
  let R : ↥(Finset.univ : Finset (Fin Γ.numEdges)) → ↥(Finset.univ : Finset (Fin Γ.numEdges)) →
      Prop := fun i j =>
    ∃ p, (Γ.tail i.1 = p ∨ Γ.head i.1 = p) ∧ (Γ.tail j.1 = p ∨ Γ.head j.1 = p)
  let own : ↥(Finset.univ : Finset (Fin Γ.numEdges)) → Fin D.numEdges := fun i =>
    pieceOwner D (D.pieceAt r i.1)
  have howner : ∀ i j, Quot.mk R i = Quot.mk R j →
      (seifertNext D).SameCycle (own i) (own j) := fun i j h => by
    have hgen := Quot.eqvGen_exact h
    clear h
    induction hgen with
    | rel a b hab =>
      obtain ⟨p, ha, hb⟩ := hab
      exact sameCycle_of_shared hD (D.pieceThickness_pieceAt r _) (D.pieceThickness_pieceAt r _)
        ha hb
    | refl => exact Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hlink : ∀ {i j} (x y : D.Piece), D.pieceAt r i = x → D.pieceAt r j = y →
      (∃ p, (D.pieceTail x = p ∨ D.pieceHead x = p) ∧ (D.pieceTail y = p ∨ D.pieceHead y = p)) →
      Quot.mk R ⟨i, Finset.mem_univ _⟩ = Quot.mk R ⟨j, Finset.mem_univ _⟩ := by
    rintro i j x y rfl rfl h
    exact Quot.sound h
  let start : Fin D.numEdges → D.Piece := fun e =>
    if hl : ∃ c, D.leftStrand c = e then .inr (hl.choose, 0)
    else if hr : ∃ c, D.rightStrand c = e then .inr (hr.choose, 1) else .inl e
  let last : Fin D.numEdges → D.Piece := fun e =>
    if hl : ∃ c, D.leftStrand c = e then .inr (hl.choose, 7)
    else if hr : ∃ c, D.rightStrand c = e then .inr (hr.choose, 6) else .inl e
  have hinl : ∀ c c', D.leftStrand c = D.leftStrand c' → c = c' := fun c c' h =>
    Sum.inl_injective (D.strands_injective (a₁ := .inl c) (a₂ := .inl c') h)
  have hinr : ∀ c c', D.rightStrand c = D.rightStrand c' → c = c' := fun c c' h =>
    Sum.inr_injective (D.strands_injective (a₁ := .inr c) (a₂ := .inr c') h)
  have hlr : ∀ c, ¬ ∃ c', D.leftStrand c' = D.rightStrand c := fun c ⟨c', h⟩ =>
    Sum.inl_ne_inr (D.strands_injective (a₁ := .inl c') (a₂ := .inr c) h)
  have hsL : ∀ c, start (D.leftStrand c) = .inr (c, 0) ∧ last (D.leftStrand c) = .inr (c, 7) :=
    fun c => by
    have h : ∃ c', D.leftStrand c' = D.leftStrand c := ⟨c, rfl⟩
    simp only [start, last, dif_pos h, hinl _ _ h.choose_spec, and_self]
  have hsR : ∀ c, start (D.rightStrand c) = .inr (c, 1) ∧ last (D.rightStrand c) = .inr (c, 6) :=
    fun c => by
    have h : ∃ c', D.rightStrand c' = D.rightStrand c := ⟨c, rfl⟩
    simp only [start, last, dif_neg (hlr c), dif_pos h, hinr _ _ h.choose_spec, and_self]
  have hsP : ∀ e, D.IsPlain e → start e = .inl e ∧ last e = .inl e := fun e he => by
    have hl : ¬ ∃ c, D.leftStrand c = e := fun ⟨c, h⟩ => (D.isPlain_iff e).1 he (.inl c) h
    have hr : ¬ ∃ c, D.rightStrand c = e := fun ⟨c, h⟩ => (D.isPlain_iff e).1 he (.inr c) h
    simp only [start, last, dif_neg hl, dif_neg hr, and_self]
  have hkinds : ∀ e, (∃ c, D.leftStrand c = e) ∨ (∃ c, D.rightStrand c = e) ∨ D.IsPlain e := by
    intro e
    by_contra h
    simp only [not_or, D.isPlain_iff, not_forall, not_not] at h
    obtain ⟨hl, hr, ⟨c | c, hc⟩⟩ := h
    exacts [hl ⟨c, hc⟩, hr ⟨c, hc⟩]
  have hpres : ∀ e, D.pieceThickness r (start e) ≠ 0 ∧ D.pieceThickness r (last e) ≠ 0 ∧
      pieceOwner D (start e) = e ∧ D.pieceTail (start e) = D.tail e ∧
      D.pieceHead (last e) = D.head (strandSwap D e) := fun e => by
    rcases hkinds e with ⟨c, rfl⟩ | ⟨c, rfl⟩ | he
    · rw [(hsL c).1, (hsL c).2, strandSwap_left]
      exact ⟨(present_iff hD).2 ⟨by decide, by decide⟩, (present_iff hD).2 ⟨by decide, by decide⟩, rfl, rfl, rfl⟩
    · rw [(hsR c).1, (hsR c).2, strandSwap_right]
      exact ⟨(present_iff hD).2 ⟨by decide, by decide⟩, (present_iff hD).2 ⟨by decide, by decide⟩, rfl, rfl, rfl⟩
    · rw [(hsP e he).1, (hsP e he).2, strandSwap_plain D he]
      exact ⟨(present_iff hD).2 he, (present_iff hD).2 he, rfl, rfl, rfl⟩
  choose startAt hstartAt using fun e => D.exists_pieceAt (hpres e).1
  choose lastAt hlastAt using fun e => D.exists_pieceAt (hpres e).2.1
  let cls : Fin D.numEdges → Quot R := fun e => Quot.mk R ⟨startAt e, Finset.mem_univ _⟩
  have hclass : ∀ i, Quot.mk R i = cls (own i) := by
    rintro ⟨i, hi⟩
    have hp := D.pieceThickness_pieceAt r i
    generalize hx : D.pieceAt r i = x at hp
    have hown : own ⟨i, hi⟩ = pieceOwner D x := congrArg (pieceOwner D) hx
    rw [hown]
    have hlink' : ∀ y, start (pieceOwner D x) = y →
        (∃ p, (D.pieceTail x = p ∨ D.pieceHead x = p) ∧
          (D.pieceTail y = p ∨ D.pieceHead y = p)) → Quot.mk R ⟨i, hi⟩ = cls (pieceOwner D x) :=
      fun y hy h => hlink x y hx ((hstartAt _).trans hy) h
    have htwo : ∀ y z : D.Piece, D.pieceThickness r y ≠ 0 → start (pieceOwner D x) = z →
        (∃ p, (D.pieceTail x = p ∨ D.pieceHead x = p) ∧ (D.pieceTail y = p ∨ D.pieceHead y = p)) →
        (∃ p, (D.pieceTail y = p ∨ D.pieceHead y = p) ∧ (D.pieceTail z = p ∨ D.pieceHead z = p)) →
        Quot.mk R ⟨i, hi⟩ = cls (pieceOwner D x) := fun y z hy hz h h' => by
      obtain ⟨j, hj⟩ := D.exists_pieceAt hy
      exact (hlink x y hx hj h).trans (hlink y z hj ((hstartAt _).trans hz) h')
    rcases x with e | ⟨c, k⟩
    · exact hlink' _ (hsP e ((present_iff hD).1 hp)).1 ⟨_, .inl rfl, .inl rfl⟩
    · obtain ⟨h4, h5⟩ := (present_iff hD).1 hp
      fin_cases k
      · exact hlink' _ (hsL c).1 ⟨_, .inl rfl, .inl rfl⟩
      · exact hlink' _ (hsR c).1 ⟨_, .inl rfl, .inl rfl⟩
      · exact hlink' _ (hsL c).1 ⟨D.node c 4, .inl rfl, .inr rfl⟩
      · exact hlink' _ (hsR c).1 ⟨D.node c 5, .inl rfl, .inr rfl⟩
      · exact absurd rfl h4
      · exact absurd rfl h5
      · exact htwo (.inr (c, 3)) _ ((present_iff hD).2 ⟨by decide, by decide⟩) (hsR c).1
          ⟨D.node c 6, .inl rfl, .inr rfl⟩ ⟨D.node c 5, .inl rfl, .inr rfl⟩
      · exact htwo (.inr (c, 2)) _ ((present_iff hD).2 ⟨by decide, by decide⟩) (hsL c).1
          ⟨D.node c 7, .inl rfl, .inr rfl⟩ ⟨D.node c 4, .inl rfl, .inr rfl⟩
  have hlastOwner : ∀ e, pieceOwner D (last e) = e := fun e => by
    rcases hkinds e with ⟨c, rfl⟩ | ⟨c, rfl⟩ | he
    · rw [(hsL c).2]; rfl
    · rw [(hsR c).2]; rfl
    · rw [(hsP e he).2]; rfl
  have hnext : ∀ e, cls (seifertNext D e) = cls e := fun e => by
    have h : D.tail (seifertNext D e) = D.head (strandSwap D e) := D.tail_succEdge _
    rw [show cls (seifertNext D e) = Quot.mk R ⟨lastAt e, Finset.mem_univ _⟩ from
      hlink _ _ (hstartAt _) (hlastAt _)
        ⟨_, .inl (hpres _).2.2.2.1, .inr ((hpres e).2.2.2.2.trans h.symm)⟩,
      hclass, show own ⟨lastAt e, Finset.mem_univ _⟩ = e from
        (congrArg (pieceOwner D) (hlastAt e)).trans (hlastOwner e)]
  have : Finite (Quot R) := Finite.of_surjective _ Quot.mk_surjective
  have E : Quot R ≃ Fin (Γ.circlesOf Finset.univ) := Finite.equivFin (Quot R)
  refine ⟨fun i => own (E.symm i).out, fun e => ⟨E (cls e), ?_, fun i hi => ?_⟩⟩
  · have h := howner (E.symm (E (cls e))).out ⟨startAt e, Finset.mem_univ _⟩
      ((Quot.out_eq _).trans (E.symm_apply_apply _))
    rwa [show own ⟨startAt e, Finset.mem_univ _⟩ = e from
      (congrArg (pieceOwner D) (hstartAt e)).trans (hpres e).2.2.1] at h
  · rw [← E.apply_symm_apply i, ← Quot.out_eq (E.symm i), hclass]
    obtain ⟨m, hm⟩ := hi.exists_nat_pow_eq
    refine congrArg E ?_
    rw [← hm]
    clear hm hi
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, hnext, ← ih]

/-- **The root level of a drawn link has the parity of its components.** -/
theorem even_rootLevel_add_numComponents :
    Even (LocalMaps.rootLevel X.diagram + (X.numComponents : ℤ)) := by
  classical
  obtain ⟨f, hf⟩ := exists_componentBases X
  obtain ⟨g, hg⟩ := exists_circleBases (D := X.diagram) X.uncoloured
  have h₁ := Perm.sign_eq_neg_one_pow_of_existsUnique_sameCycle _ f hf
  have h₂ := Perm.sign_eq_neg_one_pow_of_existsUnique_sameCycle _ g hg
  set C := (X.diagram.resolution (RootValue.orientedState X.diagram)).circlesOf Finset.univ
  rw [seifertNext, map_mul, h₁, sign_strandSwap, ← pow_add] at h₂
  have he : Even (X.diagram.numEdges + X.numComponents + X.diagram.numCrossings +
      (X.diagram.numEdges + C)) := by
    rw [← neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide), pow_add, h₂, ← pow_add]
    exact (Even.add_self _).neg_one_pow
  have hw : Even ((∑ c : Fin X.diagram.numCrossings, if X.diagram.IsPositive c then (1 : ℤ) else -1)
      - X.diagram.numCrossings) := by
    have : (X.diagram.numCrossings : ℤ) = ∑ _c : Fin X.diagram.numCrossings, (1 : ℤ) := by simp
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.even_sum _ fun c _ => by split_ifs <;> decide
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := hw
  refine ⟨(a : ℤ) + b - X.diagram.numEdges, ?_⟩
  unfold LocalMaps.rootLevel
  show (C : ℤ) + _ + _ = _
  omega

end KhovanovStudies.LasagnaOne

end
