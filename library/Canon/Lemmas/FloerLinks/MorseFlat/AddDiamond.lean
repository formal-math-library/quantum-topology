/-
A drawn diagram with one more small circle in a disc that it misses.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.DrawnCurves
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle

/-!
# A diagram with one more diamond

The diagram before a flat birth and the one after it differ by a scaled diamond in a round disc
that the first diagram misses.

## Main definitions

* `FloerLinks.MorseFlat.MissesDisc`: segments and crossings are away from the disc.
* `FloerLinks.MorseFlat.addDiamond`: the diagram with the diamond added.

## Main results

* `FloerLinks.MorseFlat.agreeOutside_addDiamond`: the two agree outside the disc.
* `FloerLinks.MorseFlat.diagramSupport_addDiamond`: the points of the new diagram.
-/

open GlFoam FoamCat FoamCat.DrawnCurves FoamCat.RoundCircle
open Set

noncomputable section

namespace FloerLinks.MorseFlat

/-- No segment and no quadrilateral of a crossing meets the set. -/
def MissesDisc (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ e, Disjoint (segment ℝ (D.tail e) (D.head e)) U) ∧
    ∀ c, Disjoint (convexHull ℝ (corners D c)) U

theorem MissesDisc.mono {D : DrawnDiagram} {U V : Set (ℝ × ℝ)} (h : MissesDisc D U) (hV : V ⊆ U) :
    MissesDisc D V :=
  ⟨fun e => (h.1 e).mono_right hV, fun c => (h.2 c).mono_right hV⟩

variable (c : ℝ × ℝ) (l : ℝ)

/-- The place of a point of the model in the disc. -/
def place (p : ℝ × ℝ) : ℝ × ℝ := c + l • p

variable {c l}

theorem place_injective (hl : l ≠ 0) : Function.Injective (place c l) := fun p q h => by
  simpa [place, hl] using h

theorem place_lineMap (p q : ℝ × ℝ) (s : ℝ) :
    place c l (AffineMap.lineMap p q s) = AffineMap.lineMap (place c l p) (place c l q) s := by
  simp only [place, AffineMap.lineMap_apply_module]
  module

theorem image_place_segment (p q : ℝ × ℝ) :
    place c l '' segment ℝ p q = segment ℝ (place c l p) (place c l q) := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
  exact image_congr fun s _ => place_lineMap p q s

theorem taxi_corner (j : Fin 4) : taxi (corner j) = 1 := by
  fin_cases j <;> simp [corner, taxi]

theorem segment_corner_taxi_le (ccw : Bool) (e : Fin 4) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ ((diamond ccw 1 one_pos).tail e) ((diamond ccw 1 one_pos).head e)) :
    taxi p ≤ 1 := by
  have hend : ∀ j, corner j ∈ {q : ℝ × ℝ | taxi q ≤ 1} := fun j => (taxi_corner j).le
  have hconv : Convex ℝ {q : ℝ × ℝ | taxi q ≤ 1} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, taxi] at hx hy ⊢
    calc |(a • x + b • y).1| + |(a • x + b • y).2|
        ≤ (|a * x.1| + |b * y.1|) + (|a * x.2| + |b * y.2|) := by
          simpa using add_le_add (abs_add_le (a * x.1) (b * y.1)) (abs_add_le (a * x.2) (b * y.2))
      _ = a * (|x.1| + |x.2|) + b * (|y.1| + |y.2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          ring
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  refine hconv.segment_subset ?_ ?_ hp <;> cases ccw <;> simp only [Bool.false_eq_true, ↓reduceIte]
    <;> exact hend _

theorem place_mem_roundDisc {R : ℝ} (hl : 0 ≤ l) (hlR : l ≤ R) {p : ℝ × ℝ} (hp : taxi p ≤ 1) :
    place c l p ∈ roundDisc c R := by
  simp only [roundDisc, place, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, add_sub_cancel_left, mul_pow]
  have h1 : eucl p ^ 2 ≤ 1 := by
    nlinarith [eucl_le_taxi p, Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2), taxi_nonneg p,
      show eucl p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) from rfl]
  rw [eucl_sq] at h1
  nlinarith [pow_le_pow_left₀ hl hlR 2, sq_nonneg l]

variable (D : DrawnDiagram) (c l) (ccw : Bool)

/-- The start of a segment of the new diagram. -/
def newTail : Fin (D.numEdges + 4) → ℝ × ℝ :=
  Fin.addCases D.tail fun j => place c l ((diamond ccw 1 one_pos).tail j)

/-- The end of a segment of the new diagram. -/
def newHead : Fin (D.numEdges + 4) → ℝ × ℝ :=
  Fin.addCases D.head fun j => place c l ((diamond ccw 1 one_pos).head j)

variable {c l D ccw}

theorem newTail_left (e : Fin D.numEdges) :
    newTail c l D ccw (Fin.castAdd 4 e) = D.tail e := Fin.addCases_left e

theorem newHead_left (e : Fin D.numEdges) :
    newHead c l D ccw (Fin.castAdd 4 e) = D.head e := Fin.addCases_left e

theorem newTail_right (j : Fin 4) :
    newTail c l D ccw (Fin.natAdd D.numEdges j) = place c l ((diamond ccw 1 one_pos).tail j) :=
  Fin.addCases_right j

theorem newHead_right (j : Fin 4) :
    newHead c l D ccw (Fin.natAdd D.numEdges j) = place c l ((diamond ccw 1 one_pos).head j) :=
  Fin.addCases_right j

theorem segment_new_subset {R : ℝ} (hl : 0 < l) (hlR : l ≤ R) (j : Fin 4) :
    segment ℝ (newTail c l D ccw (Fin.natAdd D.numEdges j))
      (newHead c l D ccw (Fin.natAdd D.numEdges j)) ⊆ roundDisc c R := by
  rw [newTail_right, newHead_right, ← image_place_segment]
  rintro _ ⟨p, hp, rfl⟩
  exact place_mem_roundDisc hl.le hlR (segment_corner_taxi_le ccw j hp)

/-- A point of an old segment is on no new one. -/
theorem notMem_segment_new (hl : 0 < l) (hD : MissesDisc D (roundDisc c l)) (e : Fin D.numEdges)
    (j : Fin 4) {p : ℝ × ℝ} (hp : p ∈ segment ℝ (D.tail e) (D.head e)) :
    p ∉ segment ℝ (newTail c l D ccw (Fin.natAdd D.numEdges j))
      (newHead c l D ccw (Fin.natAdd D.numEdges j)) := fun h =>
  disjoint_left.1 (hD.1 e) hp (segment_new_subset hl le_rfl j h)

variable (c l D ccw)

/-- The diagram with a scaled diamond added in a disc that it misses. -/
def addDiamond (hl : 0 < l) (hD : MissesDisc D (roundDisc c l)) : DrawnDiagram where
  numEdges := D.numEdges + 4
  tail := newTail c l D ccw
  head := newHead c l D ccw
  colour := Fin.addCases D.colour fun _ => 1
  colour_pos e := by
    induction e using Fin.addCases <;> simp [D.colour_pos]
  tail_ne_head e := by
    induction e using Fin.addCases with
    | left e => simpa [newTail, newHead] using D.tail_ne_head e
    | right j =>
      simpa [newTail, newHead] using
        (place_injective (c := c) hl.ne').ne ((diamond ccw 1 one_pos).tail_ne_head j)
  existsUnique_next e := by
    induction e using Fin.addCases with
    | left e =>
      obtain ⟨e', he, hu⟩ := D.existsUnique_next e
      refine ⟨Fin.castAdd 4 e', by simpa [newTail, newHead] using he, fun f hf => ?_⟩
      induction f using Fin.addCases with
      | left f => exact congrArg _ (hu f (by simpa [newTail, newHead] using hf))
      | right j =>
        have hf' : D.head e = newTail c l D ccw (Fin.natAdd D.numEdges j) := by
          rw [hf, newHead_left]
        exact absurd (left_mem_segment ℝ _ _)
          (hf' ▸ notMem_segment_new hl hD e j (right_mem_segment ℝ _ _))
    | right j =>
      obtain ⟨j', hj, hu⟩ := (diamond ccw 1 one_pos).existsUnique_next j
      refine ⟨Fin.natAdd _ j', (newTail_right j').trans ((congrArg _ hj).trans (newHead_right j).symm),
        fun f hf => ?_⟩
      induction f using Fin.addCases with
      | left f =>
        have hf' : D.tail f = newHead c l D ccw (Fin.natAdd D.numEdges j) := by
          rw [← hf, newTail_left]
        exact absurd (right_mem_segment ℝ _ _)
          (hf' ▸ notMem_segment_new hl hD f j (left_mem_segment ℝ _ _))
      | right i =>
        simp only [newTail, newHead, Fin.addCases_right] at hf
        exact congrArg _ (hu i (place_injective hl.ne' hf))
  existsUnique_prev e := by
    induction e using Fin.addCases with
    | left e =>
      obtain ⟨e', he, hu⟩ := D.existsUnique_prev e
      refine ⟨Fin.castAdd 4 e', by simpa [newTail, newHead] using he, fun f hf => ?_⟩
      induction f using Fin.addCases with
      | left f => exact congrArg _ (hu f (by simpa [newTail, newHead] using hf))
      | right j =>
        have hf' : D.tail e = newHead c l D ccw (Fin.natAdd D.numEdges j) := by
          rw [hf, newTail_left]
        exact absurd (right_mem_segment ℝ _ _)
          (hf' ▸ notMem_segment_new hl hD e j (left_mem_segment ℝ _ _))
    | right j =>
      obtain ⟨j', hj, hu⟩ := (diamond ccw 1 one_pos).existsUnique_prev j
      refine ⟨Fin.natAdd _ j', (newHead_right j').trans ((congrArg _ hj).trans (newTail_right j).symm),
        fun f hf => ?_⟩
      induction f using Fin.addCases with
      | left f =>
        have hf' : D.head f = newTail c l D ccw (Fin.natAdd D.numEdges j) := by
          rw [← hf, newHead_left]
        exact absurd (left_mem_segment ℝ _ _)
          (hf' ▸ notMem_segment_new hl hD f j (right_mem_segment ℝ _ _))
      | right i =>
        simp only [newTail, newHead, Fin.addCases_right] at hf
        exact congrArg _ (hu i (place_injective hl.ne' hf))
  colour_next e e' h := by
    induction e using Fin.addCases with
    | left e =>
      induction e' using Fin.addCases with
      | left f => simpa using D.colour_next e f (by simpa [newTail, newHead] using h)
      | right j =>
        have h' : D.head e = newTail c l D ccw (Fin.natAdd D.numEdges j) := by
          rw [h, newHead_left]
        exact absurd (left_mem_segment ℝ _ _)
          (h' ▸ notMem_segment_new hl hD e j (right_mem_segment ℝ _ _))
    | right i =>
      induction e' using Fin.addCases with
      | left f =>
        have h' : D.tail f = newHead c l D ccw (Fin.natAdd D.numEdges i) := by
          rw [← h, newTail_left]
        exact absurd (right_mem_segment ℝ _ _)
          (h' ▸ notMem_segment_new hl hD f i (left_mem_segment ℝ _ _))
      | right j => simp
  numCrossings := D.numCrossings
  overEdge x := Fin.castAdd 4 (D.overEdge x)
  underEdge x := Fin.castAdd 4 (D.underEdge x)
  crossing_injective := by
    rw [show Sum.elim (fun x => Fin.castAdd 4 (D.overEdge x))
        (fun x => Fin.castAdd 4 (D.underEdge x)) =
      Fin.castAdd 4 ∘ Sum.elim D.overEdge D.underEdge from (Sum.comp_elim _ _ _).symm]
    exact (Fin.castAdd_injective _ 4).comp D.crossing_injective
  crosses x := by
    simpa [newTail, newHead] using D.crosses x
  meet e e' hne hx := by
    induction e using Fin.addCases with
    | left e =>
      induction e' using Fin.addCases with
      | left f =>
        simp only [newTail, newHead, Fin.addCases_left]
        exact D.meet e f (fun h => hne (congrArg _ h)) fun x =>
          ⟨fun h => (hx x).1 ⟨congrArg _ h.1, congrArg _ h.2⟩,
            fun h => (hx x).2 ⟨congrArg _ h.1, congrArg _ h.2⟩⟩
      | right j =>
        rintro p ⟨hp, hp'⟩
        simp only [newTail, newHead, Fin.addCases_left] at hp
        exact absurd (segment_new_subset hl le_rfl j hp') (disjoint_left.1 (hD.1 e) hp)
    | right i =>
      induction e' using Fin.addCases with
      | left f =>
        rintro p ⟨hp, hp'⟩
        simp only [newTail, newHead, Fin.addCases_left] at hp'
        exact absurd (segment_new_subset hl le_rfl i hp) (disjoint_left.1 (hD.1 f) hp')
      | right j =>
        simp only [newTail, newHead, Fin.addCases_right]
        rw [← image_place_segment, ← image_place_segment,
          ← image_inter (place_injective hl.ne')]
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨h₁, h₂⟩ :=
          (diamond ccw 1 one_pos).meet i j (fun h => hne (congrArg _ h)) (fun x => x.elim0) hp
        exact ⟨h₁.imp (congrArg _) fun h => congrArg _ (mem_singleton_iff.1 h),
          h₂.imp (congrArg _) fun h => congrArg _ (mem_singleton_iff.1 h)⟩
  quad_edge x e h₁ h₂ := by
    induction e using Fin.addCases with
    | left e =>
      simp only [newTail, newHead, Fin.addCases_left]
      exact D.quad_edge x e (fun h => h₁ (congrArg _ h)) (fun h => h₂ (congrArg _ h))
    | right j =>
      rintro p ⟨hp, hp'⟩
      refine absurd (segment_new_subset hl le_rfl j hp') (disjoint_left.1 (hD.2 x) ?_)
      simpa [newTail, newHead, corners] using hp
  quad_quad x x' h := by
    simpa [newTail, newHead] using D.quad_quad x x' h

variable {c l D ccw}

/-- The points of the new diagram. -/
theorem diagramSupport_addDiamond (hl : 0 < l) (hD : MissesDisc D (roundDisc c l)) :
    diagramSupport (addDiamond c l D ccw hl hD) =
      diagramSupport D ∪ place c l '' diagramSupport (diamond ccw 1 one_pos) := by
  ext p
  simp only [diagramSupport, mem_iUnion, mem_union, image_iUnion, image_place_segment]
  constructor
  · rintro ⟨e, he⟩
    change Fin (D.numEdges + 4) at e
    induction e using Fin.addCases with
    | left e => exact Or.inl ⟨e, by simpa [addDiamond, newTail, newHead] using he⟩
    | right j => exact Or.inr ⟨j, by simpa [addDiamond, newTail, newHead] using he⟩
  · rintro (⟨e, he⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd 4 e, by simpa [addDiamond, newTail, newHead] using he⟩
    · exact ⟨Fin.natAdd _ j, by simpa [addDiamond, newTail, newHead] using hj⟩

theorem isUncoloured_addDiamond (hl : 0 < l) (hD : MissesDisc D (roundDisc c l))
    (hu : D.IsUncoloured) : (addDiamond c l D ccw hl hD).IsUncoloured := by
  intro e
  change Fin (D.numEdges + 4) at e
  show Fin.addCases D.colour (fun _ => 1) e = 1
  induction e using Fin.addCases with
  | left e => simpa using hu e
  | right j => simp

theorem crossingsApart_addDiamond (hl : 0 < l) (hD : MissesDisc D (roundDisc c l))
    (ha : CrossingsApart D) : CrossingsApart (addDiamond c l D ccw hl hD) := by
  intro e e' h
  change Fin (D.numEdges + 4) at e e'
  have hplain : ∀ j, (addDiamond c l D ccw hl hD).IsPlain (Fin.natAdd _ j) := fun j x =>
    ⟨fun h => absurd (congrArg Fin.val h) (by simp [addDiamond]; omega),
      fun h => absurd (congrArg Fin.val h) (by simp [addDiamond]; omega)⟩
  induction e using Fin.addCases with
  | right j => exact Or.inl (hplain j)
  | left f =>
    induction e' using Fin.addCases with
    | right j => exact Or.inr (hplain j)
    | left f' =>
      have h' : D.tail f' = D.head f := by simpa [addDiamond, newTail, newHead] using h
      exact (ha f f' h').imp (fun hp x => ⟨fun q => (hp x).1 (Fin.castAdd_injective _ 4 q),
        fun q => (hp x).2 (Fin.castAdd_injective _ 4 q)⟩) (fun hp x =>
          ⟨fun q => (hp x).1 (Fin.castAdd_injective _ 4 q),
            fun q => (hp x).2 (Fin.castAdd_injective _ 4 q)⟩)

/-- The diagram and the one with the diamond agree outside a larger disc that it misses too. -/
theorem agreeOutside_addDiamond {R : ℝ} (hl : 0 < l) (hlR : l ≤ R)
    (hD : MissesDisc D (roundDisc c l)) (hDR : MissesDisc D (roundDisc c R))
    (hu : D.IsUncoloured) :
    AgreeOutside D (addDiamond c l D ccw hl hD) (roundDisc c R) D.numCrossings := by
  have hR : 0 < R := hl.trans_le hlR
  have hsub : interior (roundDisc c R) ⊆ roundDisc c R := interior_subset
  have hout : ∀ e, segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc c R) = ∅ := fun e =>
    disjoint_iff_inter_eq_empty.1 ((hDR.1 e).mono_right hsub)
  have hno : ∀ e, ¬ InDisc D (roundDisc c R) e := fun e h =>
    disjoint_left.1 (hDR.1 e) (left_mem_segment ℝ _ _) h.1
  have hin : ∀ j, InDisc (addDiamond c l D ccw hl hD) (roundDisc c R) (Fin.natAdd _ j) := fun j =>
    ⟨segment_new_subset hl hlR j (left_mem_segment ℝ _ _),
      segment_new_subset hl hlR j (right_mem_segment ℝ _ _)⟩
  refine ⟨strictConvex_roundDisc c R, isCompact_roundDisc c R,
    ⟨c, lt_mem_interior (by simp; positivity)⟩, hu, isUncoloured_addDiamond hl hD hu,
    ⟨le_rfl, fun e => Or.inr (hout e), fun x _ =>
      disjoint_iff_inter_eq_empty.1 ((hDR.2 x).mono_right hsub), fun x hx => absurd x.2 hx.not_gt⟩,
    ⟨le_rfl, fun e => ?_, fun x _ => ?_, fun x hx => absurd x.2 hx.not_gt⟩, ?_, ?_⟩
  · change Fin (D.numEdges + 4) at e
    induction e using Fin.addCases with
    | left e => exact Or.inr (by simpa [addDiamond, newTail, newHead] using hout e)
    | right j => exact Or.inl (hin j)
  · refine disjoint_iff_inter_eq_empty.1 ?_
    simpa [addDiamond, newTail, newHead, corners] using (hDR.2 x).mono_right hsub
  · ext p
    constructor
    · rintro ⟨e, -, rfl⟩
      exact ⟨Fin.castAdd 4 e, fun h => hno e (by simpa [InDisc, addDiamond, newTail, newHead] using h),
        by simp [addDiamond, newTail, newHead]⟩
    · rintro ⟨e, he, rfl⟩
      change Fin (D.numEdges + 4) at e
      induction e using Fin.addCases with
      | left e => exact ⟨e, hno e, by simp [addDiamond, newTail, newHead]⟩
      | right j => exact absurd (hin j) he
  · intro x x' h _
    obtain rfl : x = x' := Fin.ext h
    simp [addDiamond, newTail, newHead]

end FloerLinks.MorseFlat

end
