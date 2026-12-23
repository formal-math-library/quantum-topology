/-
The pieces of ribbons in and outside filled boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Outer
import Canon.Lemmas.RibbonGraph.Assembly

/-!
# The pieces of ribbons in and outside filled boxes

When the boxes are filled by straight diagrams between their boundaries, each free base of an
outer piece meets exactly one free base of a diagram, with the same colour and direction, and the
two pieces continue one another smoothly.

## Main definitions

* `LatticeConjectures.Skein.Filling`: boxes, data outside them and straight diagrams in them.
* `LatticeConjectures.Skein.Filling.matching`: the bases that meet.

## Main results

* `LatticeConjectures.Skein.Filling.fits`: matched pieces fit together.
* `LatticeConjectures.Skein.Filling.curve_injective`: pieces meet only in matched bases.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Chain
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}

/-- Boxes, the data outside them and straight diagrams between their boundaries. -/
structure Filling (σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A B : ι → Boundary C) where
  /-- The data outside the boxes. -/
  outer : Shape C
  /-- The diagrams in the boxes. -/
  inner : ∀ j, Diagram (A j) (B j)
  boxes : IsBoxes σ
  isOuter : IsOuter σ A B outer
  straight : ∀ j, (inner j).IsStraight

namespace Filling

variable {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A B : ι → Boundary C} (F : Filling σ A B)

/-- The pieces: the ribbons outside the boxes and those of the diagrams. -/
abbrev Piece : Type :=
  Fin F.outer.graph.ribbons ⊕ Σ j, Fin (F.inner j).graph.ribbons

/-- The core curves of the pieces. -/
def curve : F.Piece → ℝ → ℝ × ℝ × ℝ
  | .inl r => F.outer.strand r
  | .inr p => fun s => σ p.1 ((F.inner p.1).strand p.2 s)

/-- The framings of the pieces. -/
def frame : F.Piece → ℝ → ℝ × ℝ × ℝ
  | .inl r => F.outer.framing r
  | .inr p => fun s =>
    fderiv ℝ (σ p.1) ((F.inner p.1).strand p.2 s) ((F.inner p.1).framing p.2 s)

/-- The directions of the pieces. -/
def dir : F.Piece → Bool
  | .inl r => F.outer.graph.dir r
  | .inr p => (F.inner p.1).graph.dir p.2

/-- The colours of the pieces. -/
def col : F.Piece → C
  | .inl r => F.outer.colouring.ribbon r
  | .inr p => (F.inner p.1).colouring.ribbon p.2

/-- Whether a piece is an annulus. -/
def annular : F.Piece → Bool
  | .inl r => F.outer.graph.annular r
  | .inr p => (F.inner p.1).graph.annular p.2

/-- A base of a piece that is free in its data. -/
def IsOpenBase : F.Piece × Bool → Prop
  | (.inl r, e) => F.outer.graph.IsFree (r, e)
  | (.inr p, e) => (F.inner p.1).graph.IsFree (p.2, e)

/-- A free base is not a base of an annulus. -/
theorem annular_of_isOpenBase {z : F.Piece × Bool} (h : F.IsOpenBase z) :
    F.annular z.1 = false := by
  rcases z with ⟨r | p, e⟩ <;> exact h.1

/-- The point of a base of a piece. -/
def pos (z : F.Piece × Bool) : ℝ × ℝ × ℝ :=
  F.curve z.1 (level z.2)

/-- The curves of the pieces are smooth. -/
theorem curve_contDiff (p : F.Piece) : ContDiff ℝ ∞ (F.curve p) := by
  rcases p with r | p
  · exact F.isOuter.strand_contDiff r
  · exact (F.boxes.contDiff p.1).comp ((F.inner p.1).strand_contDiff p.2)

/-- The framings of the pieces are smooth. -/
theorem frame_contDiff (p : F.Piece) : ContDiff ℝ ∞ (F.frame p) := by
  rcases p with r | p
  · exact F.isOuter.framing_contDiff r
  · exact contDiff_fderiv_comp_apply (F.boxes.contDiff p.1) ((F.inner p.1).strand_contDiff p.2)
      ((F.inner p.1).framing_contDiff p.2)

/-- The points of the ribbons of a diagram lie in the closed cube. -/
theorem strand_mem_Icc (j : ι) (r : Fin (F.inner j).graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (F.inner j).strand r s ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have h := (F.inner j).mem_openSquare_and_mem_Icc_of_mem_support
    (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  rw [mem_Icc_space_iff]
  exact ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2, h.2⟩

/-- The side of the face on which a piece lies: below a top and above a bottom inside the
boxes. -/
def side (p : F.Piece) (top : Bool) : Bool :=
  if p.isRight then top else !top

/-- A free base of a piece leaves a face of a box vertically, to its side, at a point of the
boundary with its colour and direction. -/
theorem exists_face {z : F.Piece × Bool} (h : F.IsOpenBase z) :
    ∃ j top, ∃ a ∈ (if top then B j else A j).pts, F.col z.1 = a.2.2.1 ∧
      a.2.2.2 = ((z.2 == F.dir z.1) == F.side z.1 top) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), F.curve z.1 (fromEnd z.2 t) =
          σ j (a.1.1, a.1.2, level top + outward (F.side z.1 top) * t) ∧
        F.frame z.1 (fromEnd z.2 t) = fderiv ℝ (σ j)
          (a.1.1, a.1.2, level top + outward (F.side z.1 top) * t) (a.2.1.1, a.2.1.2, 0) := by
  rcases z with ⟨r | ⟨j, r⟩, e⟩
  · obtain ⟨j, top, a, ha, hc, hd, he⟩ := F.isOuter.free_end (r, e) h
    refine ⟨j, top, a, ha, hc, hd, he.mono fun t ht => ?_⟩
    have hs : level top + outward (!top) * t = level top - outward top * t := by
      cases top <;> simp [outward, sub_eq_add_neg]
    simp only [side, Sum.isRight_inl, Bool.false_eq_true, if_false, hs]
    exact ht
  · obtain ⟨top, a, ha, hc, hd, he⟩ := F.straight j (r, e) h
    refine ⟨j, top, a, ha, hc, hd, he.mono fun t ht => ?_⟩
    simp only [side, Sum.isRight_inr, if_true, curve, frame, ht.1, ht.2]
    exact ⟨trivial, trivial⟩

/-- The point of a free base is a point of a face. -/
theorem pos_eq_of_eventually {z : F.Piece × Bool} {j : ι} {top : Bool} {p : ℝ × ℝ} {σ' : ℝ}
    {w : ℝ × ℝ × ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), F.curve z.1 (fromEnd z.2 t) = σ j (p.1, p.2, level top + σ' * t) ∧
      F.frame z.1 (fromEnd z.2 t) = fderiv ℝ (σ j) (p.1, p.2, level top + σ' * t) w) :
    F.pos z = σ j (facePoint top p) := by
  have h0 := h.self_of_nhds.1
  rwa [fromEnd_zero, mul_zero, add_zero] at h0

/-- Two free bases on one side with one point are the same base. -/
theorem eq_of_pos_eq {z z' : F.Piece × Bool} (h : F.IsOpenBase z) (h' : F.IsOpenBase z')
    (hside : z.1.isRight = z'.1.isRight) (hp : F.pos z = F.pos z') : z = z' := by
  rcases z with ⟨r | ⟨j, r⟩, e⟩ <;> rcases z' with ⟨r' | ⟨j', r'⟩, e'⟩ <;>
    first | (simp at hside; done) | skip
  · obtain ⟨rfl, hs | ⟨han, -⟩⟩ := F.isOuter.strand_injective r r'
      _ (level_mem_Icc e) _ (level_mem_Icc e') hp
    · rw [level_injective hs]
    · exact absurd han (by rw [h.1]; simp)
  · obtain ⟨rfl, hx⟩ :=
      F.boxes.eq_of_eq (F.strand_mem_Icc j r (level_mem_Icc e))
        (F.strand_mem_Icc j' r' (level_mem_Icc e')) hp
    obtain ⟨rfl, hs | ⟨han, -⟩⟩ := (F.inner j).strand_injective r r' _ _
      (level_mem_Icc e) (level_mem_Icc e') hx
    · rw [level_injective hs]
    · exact absurd han (by rw [h.1]; simp)

/-- Two free bases at one point, one of them outside the boxes. -/
def IsPartner (z z' : F.Piece × Bool) : Prop :=
  z' ≠ z ∧ F.IsOpenBase z ∧ F.IsOpenBase z' ∧ F.pos z' = F.pos z

variable {F} in
/-- Being partners is symmetric. -/
theorem IsPartner.symm {z z' : F.Piece × Bool} (h : F.IsPartner z z') : F.IsPartner z' z :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩

variable {F} in
/-- Of two partners one is outside the boxes and the other inside. -/
theorem IsPartner.isRight_ne {z z' : F.Piece × Bool} (h : F.IsPartner z z') :
    z'.1.isRight ≠ z.1.isRight :=
  fun he => h.1 (F.eq_of_pos_eq h.2.2.1 h.2.1 he h.2.2.2)

variable {F} in
/-- A base has one partner at most. -/
theorem IsPartner.unique {z z' z'' : F.Piece × Bool} (h : F.IsPartner z z')
    (h' : F.IsPartner z z'') : z' = z'' :=
  F.eq_of_pos_eq h.2.2.1 h'.2.2.1
    ((Bool.eq_not.2 h.isRight_ne).trans (Bool.eq_not.2 h'.isRight_ne).symm)
    (h.2.2.2.trans h'.2.2.2.symm)

/-- Every free base has a partner. -/
theorem exists_partner {z : F.Piece × Bool} (h : F.IsOpenBase z) : ∃ z', F.IsPartner z z' := by
  obtain ⟨j, top, a, ha, -, -, he⟩ := F.exists_face h
  have hz := F.pos_eq_of_eventually he
  rcases z with ⟨r | ⟨i, r⟩, e⟩
  · obtain ⟨b, hb, hb'⟩ := (F.inner j).boundary_covered top a ha
    refine ⟨(.inr ⟨j, b.1⟩, b.2), by simp, h, hb, ?_⟩
    rw [hz, pos, curve]
    exact congrArg (σ j) hb'
  · obtain ⟨b, hb, hb'⟩ := F.isOuter.boundary_covered j top a ha
    exact ⟨(.inl b.1, b.2), by simp, h, hb, hb'.trans hz.symm⟩

open Classical in
/-- The base that a base is joined to: the other base of an annulus, the partner of a free base,
itself otherwise. -/
def mate (z : F.Piece × Bool) : F.Piece × Bool :=
  if F.annular z.1 then turn z
  else if h : ∃ z', F.IsPartner z z' then h.choose else z

/-- A base of an annulus is joined to the other base of the annulus. -/
theorem mate_of_annular {z : F.Piece × Bool} (h : F.annular z.1 = true) : F.mate z = turn z := by
  simp [mate, h]

/-- A base is joined to its partner. -/
theorem mate_of_isPartner {z z' : F.Piece × Bool} (h : F.IsPartner z z') : F.mate z = z' := by
  have hz : ∃ w, F.IsPartner z w := ⟨z', h⟩
  rw [mate, F.annular_of_isOpenBase h.2.1, if_neg (by simp), dif_pos hz]
  exact hz.choose_spec.unique h

/-- A base that is not free and not of an annulus is joined to nothing. -/
theorem mate_of_not {z : F.Piece × Bool} (ha : F.annular z.1 = false) (h : ¬F.IsOpenBase z) :
    F.mate z = z := by
  rw [mate, ha, if_neg (by simp), dif_neg]
  rintro ⟨z', hz'⟩
  exact h hz'.2.1

/-- A base that is not its own mate is a base of an annulus or has a partner. -/
theorem mate_cases {z : F.Piece × Bool} (h : F.mate z ≠ z) :
    (F.annular z.1 = true ∧ F.mate z = turn z) ∨ F.IsPartner z (F.mate z) := by
  cases ha : F.annular z.1
  · by_cases hz : F.IsOpenBase z
    · obtain ⟨z', hz'⟩ := F.exists_partner hz
      exact Or.inr (F.mate_of_isPartner hz' ▸ hz')
    · exact absurd (F.mate_of_not ha hz) h
  · exact Or.inl ⟨rfl, F.mate_of_annular ha⟩

/-- The matching of the bases that meet. -/
def matching : Matching F.Piece where
  mate := F.mate
  mate_mate z := by
    by_cases h : F.mate z = z
    · rw [h, h]
    rcases F.mate_cases h with ⟨ha, he⟩ | hp
    · rw [he, F.mate_of_annular (z := turn z) ha, turn_turn]
    · exact F.mate_of_isPartner hp.symm

variable {F} in
/-- Partners have one colour and fit together in direction, core and framing. -/
theorem IsPartner.joined {z z' : F.Piece × Bool} (h : F.IsPartner z z') :
    F.col z'.1 = F.col z.1 ∧ (F.dir z'.1 == !z'.2) = (F.dir z.1 == z.2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), F.curve z.1 (fromEnd z.2 t) = F.curve z'.1 (fromEnd z'.2 (-t)) ∧
        F.frame z.1 (fromEnd z.2 t) = F.frame z'.1 (fromEnd z'.2 (-t)) := by
  obtain ⟨j, top, a, ha, hc, hd, he⟩ := F.exists_face h.2.1
  obtain ⟨j', top', a', ha', hc', hd', he'⟩ := F.exists_face h.2.2.1
  have hp := h.2.2.2
  rw [F.pos_eq_of_eventually he, F.pos_eq_of_eventually he'] at hp
  obtain ⟨rfl, hf⟩ := F.boxes.eq_of_eq (facePoint_mem (Boundary.mem_openSquare _ _ ha'))
    (facePoint_mem (Boundary.mem_openSquare _ _ ha)) hp
  obtain ⟨rfl, hpos⟩ := facePoint_inj hf
  obtain rfl := Boundary.position_injective _ _ ha' _ ha hpos
  have hne := h.isRight_ne
  have hs : F.side z'.1 top' = !F.side z.1 top' := by
    simp only [side]
    cases hz : z.1.isRight <;> cases hz' : z'.1.isRight <;> simp_all
  refine ⟨hc'.trans hc.symm, ?_, ?_⟩
  · rw [hd, hs] at hd'
    revert hd'
    generalize F.side z.1 top' = s
    cases s <;> cases F.dir z.1 <;> cases z.2 <;> cases F.dir z'.1 <;> cases z'.2 <;> simp
  · have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    filter_upwards [he, ht.eventually he'] with t h1 h2
    rw [h1.1, h1.2, h2.1, h2.2, hs]
    have hneg : outward (!F.side z.1 top') * -t = outward (F.side z.1 top') * t := by
      cases F.side z.1 top' <;> simp [outward]
    rw [hneg]
    exact ⟨rfl, rfl⟩

/-- Joined bases have one colour. -/
theorem mate_col (z : F.Piece × Bool) : F.col (F.mate z).1 = F.col z.1 := by
  by_cases h : F.mate z = z
  · rw [h]
  rcases F.mate_cases h with ⟨-, he⟩ | hp
  · rw [he]; rfl
  · exact hp.joined.1

/-- Joined bases agree in direction. -/
theorem mate_dir (z : F.Piece × Bool) (h : F.mate z ≠ z) :
    (F.dir (F.mate z).1 == !(F.mate z).2) = (F.dir z.1 == z.2) := by
  rcases F.mate_cases h with ⟨-, he⟩ | hp
  · rw [he]
    simp [turn]
  · exact hp.joined.2.1

/-- The curves and framings of annuli have period `1`. -/
theorem periodic {p : F.Piece} (h : F.annular p = true) :
    Function.Periodic (F.curve p) 1 ∧ Function.Periodic (F.frame p) 1 := by
  rcases p with r | p
  · exact F.isOuter.annular_periodic r h
  · obtain ⟨h1, h2⟩ := (F.inner p.1).annular_periodic p.2 h
    exact ⟨fun s => congrArg (σ p.1) (h1 s), fun s => by simp only [frame, h1 s, h2 s]⟩

/-- Matched pieces fit together. -/
theorem fits (x : F.Piece × Bool) (hx : F.mate (turn x) ≠ turn x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), trav F.curve x (1 + t) = trav F.curve (F.mate (turn x)) t ∧
      trav F.frame x (1 + t) = trav F.frame (F.mate (turn x)) t := by
  rcases F.mate_cases hx with ⟨ha, he⟩ | hp
  · obtain ⟨h1, h2⟩ := F.periodic (show F.annular x.1 = true from ha)
    rw [he, turn_turn]
    refine Eventually.of_forall fun t => ?_
    obtain ⟨p, e⟩ := x
    cases e
    · simp only [trav, Bool.false_eq_true, if_false, add_comm (1 : ℝ) t]
      exact ⟨h1 t, h2 t⟩
    · simp only [trav, if_true]
      rw [show 1 - (1 + t) = -t by ring, show 1 - t = -t + 1 by ring, h1, h2]
      exact ⟨rfl, rfl⟩
  · filter_upwards [hp.joined.2.2] with t ht
    simp only [trav_eq_fromEnd]
    have e1 : fromEnd x.2 (-(1 + t)) = fromEnd (turn x).2 t := by
      simp only [fromEnd, turn_snd, level_not]
      cases x.2 <;> simp [outward] <;> ring
    rw [e1]
    exact ht

/-- A point of an outer piece in a box is at a base with a partner in the box. -/
theorem exists_partner_of_mem {j : ι} {r : Fin F.outer.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : F.outer.strand r s ∈ σ j '' Icc 0 1) :
    ∃ e top, ∃ a ∈ (if top then B j else A j).pts, s = level e ∧ F.IsOpenBase (.inl r, e) ∧
      F.outer.strand r s = σ j (facePoint top a.1) := by
  obtain ⟨e, he, rfl⟩ := F.isOuter.strand_box j r s hs h
  obtain ⟨i, top, a, ha, -, -, hee⟩ := F.exists_face (z := (.inl r, e)) he
  have hpos : F.outer.strand r (level e) = σ i (facePoint top a.1) :=
    F.pos_eq_of_eventually (z := (.inl r, e)) hee
  obtain ⟨x, hx, hxe⟩ := h
  obtain ⟨rfl, -⟩ := F.boxes.eq_of_eq hx (facePoint_mem (Boundary.mem_openSquare _ _ ha))
    (hxe.trans hpos)
  exact ⟨e, top, a, ha, rfl, he, hpos⟩

/-- Pieces meet only at matched bases. -/
theorem curve_injective (p p' : F.Piece) (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : F.curve p s = F.curve p' s') :
    (p = p' ∧ s = s') ∨
      ∃ e e', s = level e ∧ s' = level e' ∧ F.mate (p, e) = (p', e') ∧ (p, e) ≠ (p', e') := by
  have annulus : ∀ {p : F.Piece} {s s' : ℝ}, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
      F.annular p = true → |s - s'| = 1 →
        ∃ e e', s = level e ∧ s' = level e' ∧ F.mate (p, e) = (p, e') ∧ (p, e) ≠ (p, e') := by
    intro p s s' hs hs' ha hd
    rcases abs_eq (zero_le_one' ℝ) |>.1 hd with hd | hd
    · refine ⟨true, false, ?_, ?_, F.mate_of_annular ha, by simp⟩ <;>
        simp [level] <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    · refine ⟨false, true, ?_, ?_, F.mate_of_annular ha, by simp⟩ <;>
        simp [level] <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  have mixed : ∀ (r : Fin F.outer.graph.ribbons) (q : Σ j, Fin (F.inner j).graph.ribbons)
      (s s' : ℝ), s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
      F.curve (.inl r) s = F.curve (.inr q) s' → ∃ e e', s = level e ∧ s' = level e' ∧
        F.IsPartner (.inl r, e) (.inr q, e') := by
    intro r q s s' hs hs' h
    have hq := F.strand_mem_Icc q.1 q.2 hs'
    obtain ⟨e, top, a, ha, rfl, ho, hp⟩ :=
      F.exists_partner_of_mem (j := q.1) hs ⟨_, hq, h.symm⟩
    have hx : (F.inner q.1).strand q.2 s' = facePoint top a.1 :=
      F.boxes.injOn q.1 hq (facePoint_mem (Boundary.mem_openSquare _ _ ha)) (h.symm.trans hp)
    by_cases hfree : ∃ e', (F.inner q.1).graph.IsFree (q.2, e') ∧ s' = level e'
    · obtain ⟨e', hf, rfl⟩ := hfree
      exact ⟨e, e', rfl, rfl, by simp, ho, hf, h.symm⟩
    · refine absurd ((F.inner q.1).strand_mem_openCube q.2 s' hs' fun e' he' hse =>
        hfree ⟨e', he', hse⟩) ?_
      rw [hx]
      exact facePoint_notMem_openCube _ _
  rcases p with r | ⟨j, r⟩ <;> rcases p' with r' | ⟨j', r'⟩
  · obtain ⟨rfl, rfl | ⟨ha, hd⟩⟩ := F.isOuter.strand_injective r r' s hs s' hs' h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (annulus hs hs' ha hd)
  · obtain ⟨e, e', h1, h2, hp⟩ := mixed r ⟨j', r'⟩ s s' hs hs' h
    exact Or.inr ⟨e, e', h1, h2, F.mate_of_isPartner hp, hp.1.symm⟩
  · obtain ⟨e', e, h1, h2, hp⟩ := mixed r' ⟨j, r⟩ s' s hs' hs h.symm
    exact Or.inr ⟨e, e', h2, h1, F.mate_of_isPartner hp.symm, hp.1⟩
  · obtain ⟨rfl, hx⟩ :=
      F.boxes.eq_of_eq (F.strand_mem_Icc j r hs) (F.strand_mem_Icc j' r' hs') h
    obtain ⟨rfl, rfl | ⟨ha, hd⟩⟩ := (F.inner j).strand_injective r r' s s' hs hs' hx
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (annulus hs hs' ha hd)

/-- A vector and an independent framing stay independent in the boxes. -/
theorem independent (p : F.Piece) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (F.curve p) s, F.frame p s] := by
  rcases p with r | p
  · exact F.isOuter.framing_independent r s hs
  · change LinearIndependent ℝ ![deriv (fun s => σ p.1 ((F.inner p.1).strand p.2 s)) s,
      fderiv ℝ (σ p.1) ((F.inner p.1).strand p.2 s) ((F.inner p.1).framing p.2 s)]
    rw [deriv_comp_space (F.boxes.differentiable p.1 _)
      (((F.inner p.1).strand_contDiff p.2).differentiable (by simp) _)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 ((F.inner p.1).framing_independent p.2 s hs) a b
      (F.boxes.injective_fderiv _ _ (hab.trans (map_zero _).symm))

end Filling

end LatticeConjectures.Skein
