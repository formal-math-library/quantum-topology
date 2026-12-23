/-
The Tait graph data of a connected sum of alternating codes.
-/
import Canon.Diagram.Reduced
import Canon.Lemmas.ColoredJones.Tail.NahmLabels
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.ConnectSumCircles
import Canon.Lemmas.Diagram.ConnectSumCounts
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Diagram.Reduced

/-!
# The Tait graph data of a connected sum

Join two alternating codes along arcs given by under darts `a` and `b`.  The circles of the all-`A`
state and the faces of the Tait graph are those of the two codes with the two at `a` and at `b`
identified, and the incidences and crossings are those of the two codes side by side.  So a
labelling of the sum is a pair of labellings that agree at `a` and `b`, and the forms `A` and
`2 B` add up, less `2` times each of the two shared labels for `2 B`, with the sign reversed on
the face.

## Main definitions

* `FurtherTheory.NahmSum.sumCircleInl`, `FurtherTheory.NahmSum.sumCircleInr`,
  `FurtherTheory.NahmSum.sumFaceInl`, `FurtherTheory.NahmSum.sumFaceInr`: the maps of circles and
  faces into those of the sum.
* `FurtherTheory.NahmSum.restrictInl`, `FurtherTheory.NahmSum.restrictInr`: the parts of a
  labelling of the sum.
-/

open Finset
open ColoredJones.Tail
open Diagram

namespace FurtherTheory

namespace NahmSum

/-- The labellings of the vertices and faces. -/
abbrev Labelling (D : PD) : Type :=
  (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ

/-- The circle of the all-`A` state at a numbered incidence. -/
abbrev vertexAt (D : PD) (e : D.Crossing × Fin 2) : D.Circle fun _ : Fin D.numCrossings => false :=
  D.incidenceVertex (D.underEquiv e)

/-- The face at a numbered incidence. -/
abbrev faceAt (D : PD) (e : D.Crossing × Fin 2) : D.TaitFace :=
  D.incidenceFace (D.underEquiv e)

section One

variable {D : PD}

/-- A labelling lies in `Λ` when it is `0` on the chosen face and not negative on each
incidence. -/
theorem mem_nahmLattice_iff {p₀ : D.TaitFace} {l : Labelling D} :
    l ∈ D.nahmLattice p₀ ↔ l (Sum.inr p₀) = 0 ∧
      ∀ e, 0 ≤ l (Sum.inl (vertexAt D e)) + l (Sum.inr (faceAt D e)) := by
  refine and_congr_right fun _ => ⟨fun hl e => ?_, fun hl v p hm => ?_⟩
  · exact hl _ _ (card_pos.2 ⟨D.underEquiv e, by simp⟩)
  · obtain ⟨i, hi⟩ := card_pos.1 hm
    obtain ⟨rfl, rfl⟩ := (mem_filter.1 hi).2
    obtain ⟨e, rfl⟩ := D.underEquiv.surjective i
    exact hl e

/-- The faces are the circles of the all-`B` state: two incidences of an alternating code border
one face exactly when they lie on one of these circles. -/
theorem incidenceFace_eq_iff (h : D.IsAlternating) (i j : D.TaitIncidence) :
    D.incidenceFace i = D.incidenceFace j ↔
      D.dartCircle (fun _ => true) i.1 = D.dartCircle (fun _ => true) j.1 := by
  constructor
  · intro he
    rw [D.dartCircle_eq_iff_circleSetoid]
    refine (StateCircles.circle_of_sameCycle (k := false) h (fun x => ?_) (fun x hx => ?_) i.2
      (Quotient.exact he : D.nextCorner.SameCycle i.1 j.1)).2
    · by_cases hx : D.isOver x = true
      · rw [D.smooth_isOver x hx, PD.isOver_rot_eq_not]
      · have := PD.isOver_rot_eq_not D (x.1, x.2 - 1)
        simp only [PD.rot, sub_add_cancel] at this
        rw [D.smooth_not_isOver x (by simpa using hx), this, Bool.not_not]
    · rw [PD.smooth_isOver D _ (by rw [h, hx]; rfl), PD.nextCorner_apply]
  · exact fun he => Quotient.sound (h.sameCycle_of_dartCircle_eq i.2 j.2 he)

/-- A circle, when every component meets a crossing, passes through a dart. -/
theorem exists_dartCircle_eq (hl : D.loops = 0) (s : D.State) (C : D.Circle s) :
    ∃ d, D.dartCircle s d = C := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨i, -⟩
  · exact ⟨d, rfl⟩
  · exact (Fin.cast hl i).elim0

/-- The quadratic form as a sum over the crossings. -/
theorem nahmA_eq_sum (l : Labelling D) :
    D.nahmA l = ∑ c : D.Crossing,
      ((∑ j : Fin 2, (l (Sum.inl (vertexAt D (c, j))) + l (Sum.inr (faceAt D (c, j)))) ^ 2) -
        (l (Sum.inl (D.dartCircle (fun _ => false) (c, 0))) -
          l (Sum.inl (D.dartCircle (fun _ => false) (c, 2)))) ^ 2) := by
  unfold PD.nahmA
  simp only [mul_assoc]
  rw [Fintype.sum_sum_type, PD.sum_degree_inl fun v => l (Sum.inl v) ^ 2,
    PD.sum_degree_inr fun p => l (Sum.inr p) ^ 2,
    PD.sum_mult fun v p => l (Sum.inl v) * l (Sum.inr p), sum_sub_distrib]
  congr 1
  rw [← Fintype.sum_prod_type (f := fun e : D.Crossing × Fin 2 =>
    (l (Sum.inl (vertexAt D e)) + l (Sum.inr (faceAt D e))) ^ 2), mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

/-- Twice the linear form by the labels at the incidences. -/
theorem nahmTwiceB_eq_sum (l : Labelling D) :
    D.nahmTwiceB l = 2 * (∑ v, l (Sum.inl v)) +
      (∑ e, l (Sum.inr (faceAt D e))) - 2 * ∑ p, l (Sum.inr p) := by
  unfold PD.nahmTwiceB
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  rw [PD.sum_degree_inr fun p => l (Sum.inr p)]
  ring

end One

/-! ### The maps into the sum -/

variable {D₁ D₂ : PD} (a : D₁.Dart) (b : D₂.Dart)

/-- The circle of the sum that holds a circle of the first code, in a constant state. -/
def sumCircleInl (k : Bool) :
    (D₁.Circle fun _ => k) → (D₁.connectSum a D₂ b).Circle fun _ => k :=
  Sum.elim (fun d => (D₁.connectSum a D₂ b).dartCircle _ (PD.sumInl a b d.1))
    fun i => (D₁.connectSum a D₂ b).loopCircle _ (Fin.castAdd D₂.loops i)

/-- The circle of the sum that holds a circle of the second code, in a constant state. -/
def sumCircleInr (k : Bool) :
    (D₂.Circle fun _ => k) → (D₁.connectSum a D₂ b).Circle fun _ => k :=
  Sum.elim (fun d => (D₁.connectSum a D₂ b).dartCircle _ (PD.sumInr a b d.1))
    fun i => (D₁.connectSum a D₂ b).loopCircle _ (Fin.natAdd D₁.loops i)

/-- The circle through a dart of the first code goes to the circle through its copy. -/
theorem sumCircleInl_dartCircle (k : Bool) (d : D₁.Dart) :
    sumCircleInl a b k (D₁.dartCircle (fun _ => k) d) =
      (D₁.connectSum a D₂ b).dartCircle (fun _ => k) (PD.sumInl a b d) := by
  show (D₁.connectSum a D₂ b).dartCircle _ (PD.sumInl a b (D₁.circleRoot _ d)) = _
  refine (PD.connectSum_dartCircle_sumInl_eq_sumInl_iff D₁.isPlanar D₂.isPlanar _ _ _).2 ?_
  exact (D₁.dartCircle_eq_iff_circleSetoid _ _ _).2
    (Setoid.symm' _ (D₁.circleSetoid_circleRoot _ d))

/-- The circle through a dart of the second code goes to the circle through its copy. -/
theorem sumCircleInr_dartCircle (k : Bool) (d : D₂.Dart) :
    sumCircleInr a b k (D₂.dartCircle (fun _ => k) d) =
      (D₁.connectSum a D₂ b).dartCircle (fun _ => k) (PD.sumInr a b d) := by
  show (D₁.connectSum a D₂ b).dartCircle _ (PD.sumInr a b (D₂.circleRoot _ d)) = _
  refine (PD.connectSum_dartCircle_sumInr_eq_sumInr_iff D₁.isPlanar D₂.isPlanar _ _ _).2 ?_
  exact (D₂.dartCircle_eq_iff_circleSetoid _ _ _).2
    (Setoid.symm' _ (D₂.circleSetoid_circleRoot _ d))

variable {a b}

/-- A connected sum of alternating codes along two under darts is alternating. -/
theorem isAlternating_connectSum (h₁ : D₁.IsAlternating) (h₂ : D₂.IsAlternating)
    (ha : D₁.isOver a = false) (hb : D₂.isOver b = false) :
    (D₁.connectSum a D₂ b).IsAlternating := by
  intro x
  have hea : D₁.isOver (D₁.edge a) = true := by rw [h₁, ha]; rfl
  have heb : D₂.isOver (D₂.edge b) = true := by rw [h₂, hb]; rfl
  rcases PD.exists_sumInl_or_sumInr x with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [PD.connectSum_isOver_sumInl]
    by_cases hd : d = a
    · subst hd
      rw [PD.connectSum_edge_sumInl_self, PD.connectSum_isOver_sumInr, heb, ha]
      rfl
    by_cases hd' : d = D₁.edge a
    · subst hd'
      rw [PD.connectSum_edge_sumInl_edge, PD.connectSum_isOver_sumInr, hb, hea]
      rfl
    rw [PD.connectSum_edge_sumInl_of_ne hd hd', PD.connectSum_isOver_sumInl, h₁]
  · rw [PD.connectSum_isOver_sumInr]
    by_cases hd : d = b
    · subst hd
      rw [PD.connectSum_edge_sumInr_self, PD.connectSum_isOver_sumInl, hea, hb]
      rfl
    by_cases hd' : d = D₂.edge b
    · subst hd'
      rw [PD.connectSum_edge_sumInr_edge, PD.connectSum_isOver_sumInl, ha, heb]
      rfl
    rw [PD.connectSum_edge_sumInr_of_ne hd hd', PD.connectSum_isOver_sumInr, h₂]

/-- A connected sum of `A`-adequate codes is `A`-adequate. -/
theorem isAAdequate_connectSum (hA₁ : D₁.IsAAdequate) (hA₂ : D₂.IsAAdequate) :
    (D₁.connectSum a D₂ b).IsAAdequate := by
  refine (PD.isAAdequate_iff_dartCircle_ne _).2 fun c => ?_
  rcases PD.exists_castAdd_or_natAdd c with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact fun he => (PD.isAAdequate_iff_dartCircle_ne D₁).1 hA₁ c
      ((PD.connectSum_dartCircle_sumInl_eq_sumInl_iff D₁.isPlanar D₂.isPlanar (fun _ => false)
        (c, 0) (c, 2)).1 he)
  · exact fun he => (PD.isAAdequate_iff_dartCircle_ne D₂).1 hA₂ c
      ((PD.connectSum_dartCircle_sumInr_eq_sumInr_iff D₁.isPlanar D₂.isPlanar (fun _ => false)
        (c, 0) (c, 2)).1 he)

/-- A connected sum of codes in one piece is in one piece. -/
theorem numPieces_connectSum (hP₁ : D₁.numPieces = 1) (hP₂ : D₂.numPieces = 1)
    (hl₁ : D₁.loops = 0) (hl₂ : D₂.loops = 0) : (D₁.connectSum a D₂ b).numPieces = 1 := by
  have h := (PD.isConnected_iff_numPieces_add_loops _).1
    (PD.isConnected_connectSum (a := a) (b := b)
    ((PD.isConnected_iff_numPieces_add_loops _).2 (by omega : D₁.numPieces + D₁.loops = 1))
    ((PD.isConnected_iff_numPieces_add_loops _).2 (by omega : D₂.numPieces + D₂.loops = 1)))
  rw [PD.connectSum_loops, hl₁, hl₂] at h
  exact h

section Sum

variable (h₁ : D₁.IsAlternating) (h₂ : D₂.IsAlternating) (ha : D₁.isOver a = false)
  (hb : D₂.isOver b = false)
include h₁ h₂ ha hb

/-- The face of the sum that holds a face of the first code. -/
def sumFaceInl : D₁.TaitFace → (D₁.connectSum a D₂ b).TaitFace :=
  Quotient.lift
    (fun i : D₁.TaitIncidence => (D₁.connectSum a D₂ b).incidenceFace
      ⟨PD.sumInl a b i.1, (PD.connectSum_isOver_sumInl i.1).trans i.2⟩)
    fun i j hij => (incidenceFace_eq_iff (isAlternating_connectSum h₁ h₂ ha hb) _ _).2
      ((PD.connectSum_dartCircle_sumInl_eq_sumInl_iff D₁.isPlanar D₂.isPlanar _ _ _).2
        ((incidenceFace_eq_iff h₁ i j).1 (Quotient.sound hij)))

/-- The face of the sum that holds a face of the second code. -/
def sumFaceInr : D₂.TaitFace → (D₁.connectSum a D₂ b).TaitFace :=
  Quotient.lift
    (fun i : D₂.TaitIncidence => (D₁.connectSum a D₂ b).incidenceFace
      ⟨PD.sumInr a b i.1, (PD.connectSum_isOver_sumInr i.1).trans i.2⟩)
    fun i j hij => (incidenceFace_eq_iff (isAlternating_connectSum h₁ h₂ ha hb) _ _).2
      ((PD.connectSum_dartCircle_sumInr_eq_sumInr_iff D₁.isPlanar D₂.isPlanar _ _ _).2
        ((incidenceFace_eq_iff h₂ i j).1 (Quotient.sound hij)))

omit h₁ h₂ ha hb in
/-- The numbered under darts of the first crossings are those of the first code. -/
theorem underEnd_castAdd (c : D₁.Crossing) (j : Fin 2) :
    ((D₁.connectSum a D₂ b).underEquiv (Fin.castAdd D₂.numCrossings c, j)).1 =
      PD.sumInl a b (D₁.underEquiv (c, j)).1 := by
  rw [PD.sumInl_mk]
  refine Prod.ext rfl ?_
  show (if (D₁.connectSum a D₂ b).oddOver _ then (0 : ZMod 4) else 1) + _ = _
  rw [PD.connectSum_oddOver_castAdd]
  rfl

omit h₁ h₂ ha hb in
/-- The numbered under darts of the last crossings are those of the second code. -/
theorem underEnd_natAdd (c : D₂.Crossing) (j : Fin 2) :
    ((D₁.connectSum a D₂ b).underEquiv (Fin.natAdd D₁.numCrossings c, j)).1 =
      PD.sumInr a b (D₂.underEquiv (c, j)).1 := by
  rw [PD.sumInr_mk]
  refine Prod.ext rfl ?_
  show (if (D₁.connectSum a D₂ b).oddOver _ then (0 : ZMod 4) else 1) + _ = _
  rw [PD.connectSum_oddOver_natAdd]
  rfl

omit h₁ h₂ ha hb in
/-- The circle at an incidence of a first crossing. -/
theorem vertexAt_castAdd (c : D₁.Crossing) (j : Fin 2) :
    vertexAt (D₁.connectSum a D₂ b) (Fin.castAdd D₂.numCrossings c, j) =
      sumCircleInl a b false (vertexAt D₁ (c, j)) := by
  show PD.dartCircle _ _ _ = sumCircleInl a b false (D₁.dartCircle _ _)
  rw [sumCircleInl_dartCircle, underEnd_castAdd]

omit h₁ h₂ ha hb in
/-- The circle at an incidence of a last crossing. -/
theorem vertexAt_natAdd (c : D₂.Crossing) (j : Fin 2) :
    vertexAt (D₁.connectSum a D₂ b) (Fin.natAdd D₁.numCrossings c, j) =
      sumCircleInr a b false (vertexAt D₂ (c, j)) := by
  show PD.dartCircle _ _ _ = sumCircleInr a b false (D₂.dartCircle _ _)
  rw [sumCircleInr_dartCircle, underEnd_natAdd]

omit h₁ h₂ ha hb in
/-- The circle at a dart of a first crossing. -/
theorem dartCircle_castAdd (c : D₁.Crossing) (i : ZMod 4) :
    (D₁.connectSum a D₂ b).dartCircle (fun _ => false) (Fin.castAdd D₂.numCrossings c, i) =
      sumCircleInl a b false (D₁.dartCircle (fun _ => false) (c, i)) :=
  (sumCircleInl_dartCircle a b false (c, i)).symm

omit h₁ h₂ ha hb in
/-- The circle at a dart of a last crossing. -/
theorem dartCircle_natAdd (c : D₂.Crossing) (i : ZMod 4) :
    (D₁.connectSum a D₂ b).dartCircle (fun _ => false) (Fin.natAdd D₁.numCrossings c, i) =
      sumCircleInr a b false (D₂.dartCircle (fun _ => false) (c, i)) :=
  (sumCircleInr_dartCircle a b false (c, i)).symm

/-- The face at an incidence of a first crossing. -/
theorem faceAt_castAdd (c : D₁.Crossing) (j : Fin 2) :
    faceAt (D₁.connectSum a D₂ b) (Fin.castAdd D₂.numCrossings c, j) =
      sumFaceInl h₁ h₂ ha hb (faceAt D₁ (c, j)) :=
  congrArg (PD.incidenceFace _) (Subtype.ext (underEnd_castAdd c j))

/-- The face at an incidence of a last crossing. -/
theorem faceAt_natAdd (c : D₂.Crossing) (j : Fin 2) :
    faceAt (D₁.connectSum a D₂ b) (Fin.natAdd D₁.numCrossings c, j) =
      sumFaceInr h₁ h₂ ha hb (faceAt D₂ (c, j)) :=
  congrArg (PD.incidenceFace _) (Subtype.ext (underEnd_natAdd c j))

/-- The part of a labelling of the sum on the first code. -/
def restrictInl (l : Labelling (D₁.connectSum a D₂ b)) : Labelling D₁ :=
  Sum.elim (fun v => l (Sum.inl (sumCircleInl a b false v)))
    fun p => l (Sum.inr (sumFaceInl h₁ h₂ ha hb p))

/-- The part of a labelling of the sum on the second code. -/
def restrictInr (l : Labelling (D₁.connectSum a D₂ b)) : Labelling D₂ :=
  Sum.elim (fun v => l (Sum.inl (sumCircleInr a b false v)))
    fun p => l (Sum.inr (sumFaceInr h₁ h₂ ha hb p))

/-- The quadratic forms add up. -/
theorem nahmA_connectSum (l : Labelling (D₁.connectSum a D₂ b)) :
    (D₁.connectSum a D₂ b).nahmA l =
      D₁.nahmA (restrictInl h₁ h₂ ha hb l) + D₂.nahmA (restrictInr h₁ h₂ ha hb l) := by
  rw [nahmA_eq_sum, nahmA_eq_sum, nahmA_eq_sum]
  refine (Fin.sum_univ_add (a := D₁.numCrossings) (b := D₂.numCrossings) _).trans ?_
  refine congrArg₂ (· + ·) (sum_congr rfl fun c _ => ?_) (sum_congr rfl fun c _ => ?_)
  · simp only [vertexAt_castAdd, faceAt_castAdd h₁ h₂ ha hb]
    refine congrArg (_ - ·) ?_
    exact congrArg₂ (fun u v => (l (Sum.inl u) - l (Sum.inl v)) ^ 2) (dartCircle_castAdd c 0)
      (dartCircle_castAdd c 2)
  · simp only [vertexAt_natAdd, faceAt_natAdd h₁ h₂ ha hb]
    refine congrArg (_ - ·) ?_
    exact congrArg₂ (fun u v => (l (Sum.inl u) - l (Sum.inl v)) ^ 2) (dartCircle_natAdd c 0)
      (dartCircle_natAdd c 2)

end Sum

/-- Two injective maps that cover a finite type and meet in one value give its sums. -/
theorem sum_add_eq_sum_add_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    {f : α → γ} {g : β → γ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hcover : ∀ z, (∃ x, f x = z) ∨ ∃ y, g y = z) {x₀ : α} {y₀ : β} (h₀ : f x₀ = g y₀)
    (hmeet : ∀ x y, f x = g y → x = x₀) (F : γ → ℤ) :
    ∑ z, F z + F (f x₀) = ∑ x, F (f x) + ∑ y, F (g y) := by
  have hU : (univ : Finset γ) = univ.image f ∪ univ.image g := by
    ext z
    simpa using hcover z
  have hI : univ.image f ∩ univ.image g = {f x₀} := by
    ext z
    simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
    refine ⟨?_, fun hz => hz ▸ ⟨⟨x₀, rfl⟩, y₀, h₀.symm⟩⟩
    rintro ⟨⟨x, rfl⟩, y, hy⟩
    rw [hmeet x y hy.symm]
  rw [← sum_image hf.injOn, ← sum_image hg.injOn, ← sum_union_inter, hI, sum_singleton, ← hU]

end NahmSum

end FurtherTheory
