/-
The value of the arches at a vertex, read off the order of their places.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.PlanarArches
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackArches

/-!
# The value of the arches at a vertex

Below the crossing the points of the loop and the legs are read in the order of their places in the
body, under any labels of the points of the rows. So read, the diagram of the arches has as value
the cups that join the two ends of every chord.

## Main results

* `LatticeConjectures.Skein.StackProfile.pointList_archBoundary`,
  `LatticeConjectures.Skein.StackProfile.pointList_couponRow`: the two rows in that order.
* `LatticeConjectures.Skein.StackProfile.exists_isCups_archData`: the value of the arches.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB
open LatticeConjectures.Modular (isExit wordObj IsCups)
open LatticeConjectures.Skein.ThickGraph (loopPoint)
open TangleB.RibbonCat (signedObj)

noncomputable section

namespace LatticeConjectures.Skein.StackProfile

universe u w v t

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {C : Type w} {K : StackProfile} {G : ThickGraph Γ}
  {X : C} {dir : Bool} {v : V} {α : Type t} {lab : α → StackLabel L p v}
  {pts : α → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {l : List α}

/-- **The row of the arches**, read in the order of the places in the body. -/
theorem pointList_archBoundary
    (hpts : ∀ a ∈ l, ∀ q, lab a = Sum.inl q →
      pts a = ((1 / 2, K.archPlace G v q), (1, 0), X, isExit L q.1 == dir))
    (hl : l.Pairwise fun a b => G.lowPosition (lab a) < G.lowPosition (lab b))
    (hmem : ∀ i, (∃ a ∈ l, lab a = i) ↔ i.isLeft) :
    (K.archBoundary G X dir v L p).pointList = l.map pts := by
  refine ((K.archBoundary G X dir v L p).eq_pointList ?_ fun z => ?_).symm
  · refine List.pairwise_map.2 (hl.imp_of_mem fun {a b} ha hb h => Or.inl ?_)
    obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 ((hmem _).1 ⟨a, ha, rfl⟩)
    obtain ⟨q', hq'⟩ := Sum.isLeft_iff.1 ((hmem _).1 ⟨b, hb, rfl⟩)
    rw [hq, hq'] at h
    simp only [hpts a ha q hq, hpts b hb q' hq', archPlace]
    have hm := fun q : LoopEnd L p v => K.mem_range_across (Ioo_subset_Icc_self
      (ThickGraph.lowPosition_mem_box (G := G) (Sum.inl q : StackLabel L p v)).1)
    linarith [K.rowAt_lt_rowAt (hm q) (hm q') h]
  · simp only [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 ((hmem _).1 ⟨a, ha, rfl⟩)
      exact ⟨q, (hpts a ha q hq).symm⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨a, ha, hq⟩ := (hmem (Sum.inl q)).2 rfl
      exact ⟨a, ha, hpts a ha q hq⟩

/-- **The row of the coupon**, read in the order of the places of the legs. -/
theorem pointList_couponRow {BC : Boundary C} {pt : D → C × Bool}
    (hBC : ∀ a, a ∈ BC.pts ↔ ∃ d : {d : D // Γ.vert d = v},
      a = ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0), (pt d.1).1, (pt d.1).2))
    (hpts : ∀ a ∈ l, ∀ d, lab a = Sum.inr d →
      pts a = ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0), pt d.1))
    (hl : l.Pairwise fun a b => G.lowPosition (lab a) < G.lowPosition (lab b))
    (hmem : ∀ i, (∃ a ∈ l, lab a = i) ↔ i.isRight) : BC.pointList = l.map pts := by
  refine (BC.eq_pointList ?_ fun z => ?_).symm
  · refine List.pairwise_map.2 (hl.imp_of_mem fun {a b} ha hb h => Or.inl ?_)
    obtain ⟨d, hd⟩ := Sum.isRight_iff.1 ((hmem _).1 ⟨a, ha, rfl⟩)
    obtain ⟨d', hd'⟩ := Sum.isRight_iff.1 ((hmem _).1 ⟨b, hb, rfl⟩)
    rw [hd, hd'] at h
    simp only [hpts a ha d hd, hpts b hb d' hd']
    have hm := fun d : {d : D // Γ.vert d = v} => K.mem_range_across (Ioo_subset_Icc_self
      (ThickGraph.lowPosition_mem_box (G := G) (Sum.inr d : StackLabel L p v)).1)
    have h' := K.rowAt_lt_rowAt (hm d) (hm d') h
    simp only [ThickGraph.lowPosition, Sum.elim_inr] at h'
    linarith
  · simp only [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨d, hd⟩ := Sum.isRight_iff.1 ((hmem _).1 ⟨a, ha, rfl⟩)
      exact (hBC _).2 ⟨d, hpts a ha d hd⟩
    · intro hz
      obtain ⟨d, rfl⟩ := (hBC z).1 hz
      obtain ⟨a, ha, hd⟩ := (hmem (Sum.inr d)).2 rfl
      exact ⟨a, ha, hpts a ha d hd⟩

/-- A chord turns an exit into an entry and back. -/
theorem isExit_chord_loopEnd (q : LoopEnd L p v) : isExit L (L.chord q.1) = !isExit L q.1 := by
  obtain ⟨k, hk | hk⟩ := exists_chordAt q
  · have h₁ := isExit_chordEnd k true
    have h₂ := isExit_chordEnd k false
    simp only [chordEnd, if_true, Bool.false_eq_true, if_false, ← hk] at h₁ h₂
    rw [h₁, h₂]
    rfl
  · have h₁ := isExit_chordEnd k true
    have h₂ := isExit_chordEnd k false
    simp only [chordEnd, if_true, Bool.false_eq_true, if_false] at h₁ h₂
    rw [hk, L.chord_chord, h₁, h₂]
    rfl

variable [DecidableEq V] [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of the arches**: the cups joining the ends of the chords, for any pairing of the
points that is that of the ribbon structure. -/
theorem exists_isCups_archData (hθ : TensorCat.IsRibbon θ) (hK : 1 ≤ K.upright 1)
    (hpts : ∀ a ∈ l, ∀ q, lab a = Sum.inl q →
      pts a = ((1 / 2, K.archPlace G v q), (1, 0), X, isExit L q.1 == dir))
    (hl : l.Pairwise fun a b => G.lowPosition (lab a) < G.lowPosition (lab b))
    (hmem : ∀ i, (∃ a ∈ l, lab a = i) ↔ i.isLeft) {σ : α → α}
    (hσ : ∀ a ∈ l, ∀ q : LoopEnd L p v, lab a = Sum.inl q →
      σ a ∈ l ∧ ∃ h, lab (σ a) = Sum.inl ⟨L.chord q.1, h⟩)
    (cup : ∀ a, 𝟙_ C ⟶ signedObj ((pts a).2.2.1, (pts a).2.2.2) ⊗
      signedObj ((pts (σ a)).2.2.1, (pts (σ a)).2.2.2))
    (hcup : ∀ a ∈ l, ∀ h : ((pts (σ a)).2.2.1, (pts (σ a)).2.2.2) =
        ((pts a).2.2.1, !(pts a).2.2.2),
      cup a ≫ signedObj ((pts a).2.2.1, (pts a).2.2.2) ◁ eqToHom (congrArg signedObj h) =
        (letterPairing θ ((pts a).2.2.1, (pts a).2.2.2)).coevaluation') :
    ∃ (f : 𝟙_ C ⟶ wordObj (fun a => signedObj ((pts a).2.2.1, (pts a).2.2.2)) l)
      (e : wordObj (fun a => signedObj ((pts a).2.2.1, (pts a).2.2.2)) l =
        Autonomous.listObj signedObj (K.archBoundary G X dir v L p).colWord),
      IsCups (obj := fun a => signedObj ((pts a).2.2.1, (pts a).2.2.2)) σ cup l f ∧
        (K.archData G X dir v hK L p).diagram.presentedVal hθ Boundary.isCentred_empty
            isCentred_archBoundary =
          eqToHom Boundary.evalObj_empty ≫ f ≫ eqToHom e ≫
            (K.archBoundary G X dir v L p).evalObjIso.inv := by
  have hflip : ∀ a ∈ l, ((pts (σ a)).2.2.1, (pts (σ a)).2.2.2) =
      ((pts a).2.2.1, !(pts a).2.2.2) := by
    intro a ha
    obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 ((hmem _).1 ⟨a, ha, rfl⟩)
    obtain ⟨hm, h, hq'⟩ := hσ a ha q hq
    rw [hpts a ha q hq, hpts _ hm _ hq']
    simp only [isExit_chord_loopEnd, Bool.beq_eq_decide_eq]
    cases isExit L q.1 <;> cases dir <;> rfl
  have hmin := archData_minimum (G := G) (X := X) (dir := dir) (L := L) (p := p) (v := v) hK
  have hends : ∀ a ∈ l, ∀ b ∈ l, ∀ r e e', a ≠ b →
      (K.archData G X dir v hK L p).diagram.strand r (level e) =
        ((pts a).1.1, (pts a).1.2, level true) →
      (K.archData G X dir v hK L p).diagram.strand r (level e') =
        ((pts b).1.1, (pts b).1.2, level true) → b = σ a := by
    intro a ha b hb r
    change Fin (Fintype.card (ChordAt L p v)) at r
    intro e e' hne h₁ h₂
    obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 ((hmem _).1 ⟨a, ha, rfl⟩)
    obtain ⟨q', hq'⟩ := Sum.isLeft_iff.1 ((hmem _).1 ⟨b, hb, rfl⟩)
    have key : ∀ (a : α) (c : LoopEnd L p v) (e : Bool), a ∈ l → lab a = Sum.inl c →
        (K.archData G X dir v hK L p).diagram.strand r (level e) =
          ((pts a).1.1, (pts a).1.2, level true) →
        c = chordEnd ((Fintype.equivFin (ChordAt L p v)).symm r) e := fun a c e ha hc h => by
      have h' := (archData_ends (G := G) (X := X) (dir := dir) hK r e).symm.trans h
      rw [hpts a ha c hc] at h'
      exact (archPlace_injective (congrArg (fun z => z.2.1) h')).symm
    obtain rfl := key a q e ha hq h₁
    obtain rfl := key b q' e' hb hq' h₂
    have hinj : ∀ a ∈ l, ∀ b ∈ l, lab a = lab b → a = b := fun a ha b hb h =>
      List.inj_on_of_nodup_map (List.pairwise_map.2 (hl.imp fun {_ _} (h : _ < _) e =>
        h.ne (congrArg G.lowPosition e))) ha hb h
    obtain ⟨hm, h, hσq⟩ := hσ a ha _ hq
    refine hinj b hb _ hm ?_
    rw [hσq, hq']
    refine congrArg Sum.inl (Subtype.ext ?_)
    cases e <;> cases e' <;>
      first | exact absurd (hinj a ha b hb (hq.trans hq'.symm)) hne
            | simp [chordEnd, L.chord_chord]
  obtain ⟨f, hf, hval⟩ := exists_isCups_presentedVal hθ (K.archData G X dir v hK L p).diagram
    rfl (fun _ => rfl) isCentred_archBoundary
    (CurvesData.inCentrePlane_diagram _ fun i => (hmin i).1)
    (fun i s _ h => (hmin i).2.1 s h) (fun i s _ s' _ h h' => (hmin i).2.2 s s' h h') pts σ l
    (pointList_archBoundary hpts hl hmem) hends hflip cup (fun a ha => hcup a ha (hflip a ha))
  exact ⟨f, _, hf, hval⟩

end LatticeConjectures.Skein.StackProfile
