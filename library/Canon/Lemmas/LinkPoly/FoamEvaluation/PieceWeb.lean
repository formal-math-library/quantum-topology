/-
Webs on the pieces of a resolution with other thicknesses.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweep

/-!
# Webs on the pieces of a resolution

New thicknesses of the pieces of a resolution, conserved at every point and zero where the
resolution has no piece, give a plane web.  Such webs come in where a move merges or removes parts
of a resolution, and a resolution is one of them.

* `GlFoam.DrawnDiagram.IsThinning`: the hypotheses on the thicknesses.
* `GlFoam.DrawnDiagram.pieceWeb`: the web.
* `GlFoam.DrawnDiagram.netFlow_pieceWeb`: its flows as sums over the pieces.
* `GlFoam.DrawnDiagram.exists_present_resolution`: its segments are segments of the resolution, so
  it is swept where that is.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

open Classical in
/-- New thicknesses `g` of the pieces: conserved, and zero where the resolution `r` has no
piece. -/
structure IsThinning (r : D.State) (g : D.Piece → ℕ) : Prop where
  /-- No new pieces. -/
  vanish : ∀ x, D.pieceThickness r x = 0 → g x = 0
  /-- What comes in goes out. -/
  flow : ∀ p, ∑ x, (g x : ℤ) *
    ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) = 0

/-- The numbers of the pieces of positive thickness. -/
def pieceSupport (g : D.Piece → ℕ) : Finset (Fin (D.numEdges + D.numCrossings * 8)) :=
  Finset.univ.filter fun k => g (D.pieceNumber.symm k) ≠ 0

/-- These pieces in their order. -/
def supportAt (g : D.Piece → ℕ) (i : Fin (D.pieceSupport g).card) : D.Piece :=
  D.pieceNumber.symm ((D.pieceSupport g).orderEmbOfFin rfl i)

variable {D} {g : D.Piece → ℕ} {r : D.State}

/-- The pieces of the web have positive thickness. -/
theorem thickness_supportAt (i : Fin (D.pieceSupport g).card) : g (D.supportAt g i) ≠ 0 :=
  (Finset.mem_filter.1 ((D.pieceSupport g).orderEmbOfFin_mem rfl i)).2

/-- Different segments are different pieces. -/
theorem supportAt_injective : Function.Injective (D.supportAt g) :=
  D.pieceNumber.symm.injective.comp ((D.pieceSupport g).orderEmbOfFin rfl).injective

/-- A piece of positive thickness is a segment. -/
theorem exists_supportAt {x : D.Piece} (hx : g x ≠ 0) : ∃ i, D.supportAt g i = x := by
  have hm : D.pieceNumber x ∈ D.pieceSupport g := by simpa [pieceSupport] using hx
  obtain ⟨i, hi⟩ : D.pieceNumber x ∈ Set.range ((D.pieceSupport g).orderEmbOfFin rfl) := by
    rwa [Finset.range_orderEmbOfFin]
  exact ⟨i, by rw [supportAt, hi, Equiv.symm_apply_apply]⟩

/-- A sum over the segments of a function that vanishes off the support is a sum over the
pieces. -/
theorem sum_supportAt {M : Type*} [AddCommMonoid M] (F : D.Piece → M)
    (hF : ∀ x, g x = 0 → F x = 0) : ∑ i, F (D.supportAt g i) = ∑ x, F x :=
  Fintype.sum_of_injective (D.supportAt g) supportAt_injective _ _
    (fun x hx => hF x (by_contra fun h => hx (exists_supportAt h))) fun _ => rfl

/-- Every piece of the web is one of the resolution. -/
theorem IsThinning.exists_pieceAt (h : D.IsThinning r g) (i : Fin (D.pieceSupport g).card) :
    ∃ j, D.pieceAt r j = D.supportAt g i := by
  have hx : D.pieceThickness r (D.supportAt g i) ≠ 0 := fun h0 =>
    thickness_supportAt i (h.vanish _ h0)
  have hm : D.pieceNumber (D.supportAt g i) ∈ D.present r := by simpa [present] using hx
  obtain ⟨j, hj⟩ : D.pieceNumber (D.supportAt g i) ∈
      Set.range ((D.present r).orderEmbOfFin rfl) := by
    rwa [Finset.range_orderEmbOfFin]
  exact ⟨j, by rw [pieceAt, hj, Equiv.symm_apply_apply]⟩

variable (D) in
/-- The thicknesses of a resolution. -/
theorem isThinning_pieceThickness (r : D.State) : D.IsThinning r (D.pieceThickness r) := by
  classical
  refine ⟨fun _ => id, fun p => ?_⟩
  have h := (D.piece_flow r p).1
  simp only [endWeight, id] at h
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [sub_eq_zero]
  exact_mod_cast h

/-- **The web of thicknesses on the pieces.** -/
noncomputable def pieceWeb (h : D.IsThinning r g) : PlaneWeb where
  numEdges := (D.pieceSupport g).card
  tail i := D.pieceTail (D.supportAt g i)
  head i := D.pieceHead (D.supportAt g i)
  thickness i := g (D.supportAt g i)
  thickness_pos i := Nat.pos_of_ne_zero (thickness_supportAt i)
  tail_ne_head i := D.pieceTail_ne_pieceHead _
  meet i j hij := D.piece_meet r (fun e => hij (supportAt_injective e))
    (fun h0 => thickness_supportAt i (h.vanish _ h0))
    (fun h0 => thickness_supportAt j (h.vanish _ h0))
  flow p := by
    classical
    have hp := h.flow p
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, sub_eq_zero] at hp
    simp only [Finset.sum_filter]
    rw [sum_supportAt (fun x => if D.pieceHead x = p then g x else 0) (fun x hx => by simp [hx]),
      sum_supportAt (fun x => if D.pieceTail x = p then g x else 0) (fun x hx => by simp [hx])]
    exact_mod_cast hp
  degree p hp := by
    classical
    choose j hj using h.exists_pieceAt
    have hle : (Finset.univ.filter fun i =>
        D.pieceTail (D.supportAt g i) = p ∨ D.pieceHead (D.supportAt g i) = p).card ≤ 3 := by
      have h3 : (Finset.univ.filter fun i => (D.resolution r).tail i = p ∨
          (D.resolution r).head i = p).card ≤ 3 := by
        by_cases hmem : p ∈ Set.range (D.resolution r).tail ∪ Set.range (D.resolution r).head
        · have h23 := (D.resolution r).degree p hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at h23
          omega
        · simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at hmem
          simp [hmem]
      refine le_trans (Finset.card_le_card_of_injOn (t := Finset.univ.filter fun i =>
        (D.resolution r).tail i = p ∨ (D.resolution r).head i = p) j (fun i hi => ?_)
        fun a _ b _ hab => ?_) (by convert h3)
      · have hi' := (Finset.mem_filter.1 hi).2
        rw [← hj i] at hi'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩
      · exact supportAt_injective (by rw [← hj a, ← hj b, hab])
    have hge : 2 ≤ (Finset.univ.filter fun i =>
        D.pieceTail (D.supportAt g i) = p ∨ D.pieceHead (D.supportAt g i) = p).card := by
      have hflow := h.flow p
      rw [← sum_supportAt (g := g) (fun x => (g x : ℤ) *
        ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0))
        fun x hx => by simp [hx]] at hflow
      rw [Set.mem_union, Set.mem_range, Set.mem_range] at hp
      obtain ⟨i, hi⟩ : ∃ i, D.pieceTail (D.supportAt g i) = p ∨
          D.pieceHead (D.supportAt g i) = p :=
        hp.elim (fun ⟨i, hi⟩ => ⟨i, .inl hi⟩) fun ⟨i, hi⟩ => ⟨i, .inr hi⟩
      by_contra hlt
      have hone : ∀ i', (D.pieceTail (D.supportAt g i') = p ∨
          D.pieceHead (D.supportAt g i') = p) → i' = i := fun i' hi' =>
        Finset.card_le_one.1 (Nat.lt_succ_iff.1 (not_le.1 hlt)) i' (by simp [hi']) i (by simp [hi])
      rw [Finset.sum_eq_single i (fun i' _ hne => ?_) (by simp)] at hflow
      · have hpos := thickness_supportAt i
        have hne := D.pieceTail_ne_pieceHead (D.supportAt g i)
        rcases hi with hi | hi
        · simp [hi, show D.pieceHead (D.supportAt g i) ≠ p from fun e => hne (hi.trans e.symm),
            hpos] at hflow
        · simp [hi, show D.pieceTail (D.supportAt g i) ≠ p from fun e => hne (e.trans hi.symm),
            hpos] at hflow
      · have := mt (hone i') hne
        rw [not_or] at this
        simp [this.1, this.2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have : (Finset.univ.filter fun i =>
        D.pieceTail (D.supportAt g i) = p ∨ D.pieceHead (D.supportAt g i) = p).card = 2 ∨
      (Finset.univ.filter fun i =>
        D.pieceTail (D.supportAt g i) = p ∨ D.pieceHead (D.supportAt g i) = p).card = 3 := by
      omega
    convert this

/-- A resolution is the web of its thicknesses. -/
theorem pieceWeb_pieceThickness (r : D.State) :
    D.pieceWeb (D.isThinning_pieceThickness r) = D.resolution r :=
  rfl

open Classical in
/-- The flow from a point straight to another is a sum over the pieces. -/
theorem netFlow_pieceWeb (h : D.IsThinning r g) (p q : ℝ × ℝ) :
    (D.pieceWeb h).netFlow p q = ∑ x, (g x : ℤ) *
      ((if D.pieceTail x = p ∧ D.pieceHead x = q then 1 else 0) -
        if D.pieceTail x = q ∧ D.pieceHead x = p then 1 else 0) := by
  rw [← sum_supportAt (g := g) (fun x => (g x : ℤ) *
      ((if D.pieceTail x = p ∧ D.pieceHead x = q then 1 else 0) -
        if D.pieceTail x = q ∧ D.pieceHead x = p then 1 else 0)) fun x hx => by simp [hx]]
  simp only [PlaneWeb.netFlow, Finset.sum_filter, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero]
  rfl

/-- At most three segments of two webs on pieces of resolutions leave a point. -/
theorem ncard_union_pieceWeb_le {r' : D.State} {g' : D.Piece → ℕ} (h : D.IsThinning r g)
    (h' : D.IsThinning r' g') (p : ℝ × ℝ) :
    Set.ncard {q | ∃ x, (unionTail (D.pieceWeb h) (D.pieceWeb h') x = p ∧
        unionHead (D.pieceWeb h) (D.pieceWeb h') x = q) ∨
      (unionTail (D.pieceWeb h) (D.pieceWeb h') x = q ∧
        unionHead (D.pieceWeb h) (D.pieceWeb h') x = p)} ≤ 3 := by
  refine le_trans (Set.ncard_le_ncard ?_ ?_) (D.ncard_neighbours_le p)
  · rintro q ⟨x | x, hx⟩
    · exact ⟨_, fun e he => D.isPlain_of_present r (he ▸ mt (h.vanish _) (thickness_supportAt x)),
        hx⟩
    · exact ⟨_, fun e he => D.isPlain_of_present r' (he ▸ mt (h'.vanish _) (thickness_supportAt x)),
        hx⟩
  · refine ((Set.finite_range D.pieceTail).union (Set.finite_range D.pieceHead)).subset ?_
    rintro q ⟨x, -, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
    exacts [.inr ⟨x, rfl⟩, .inl ⟨x, rfl⟩]

/-- The segments of the web are segments of the resolution. -/
theorem exists_present_resolution (h : D.IsThinning r g) :
    ∃ j : Fin (D.pieceWeb h).numEdges → Fin (D.resolution r).numEdges, Function.Injective j ∧
      ∀ i, (D.resolution r).tail (j i) = (D.pieceWeb h).tail i ∧
        (D.resolution r).head (j i) = (D.pieceWeb h).head i := by
  choose j hj using h.exists_pieceAt
  exact ⟨j, fun a b hab => supportAt_injective (by rw [← hj a, ← hj b, hab]),
    fun i => ⟨congrArg D.pieceTail (hj i), congrArg D.pieceHead (hj i)⟩⟩

/-- The web is swept where the resolution is. -/
theorem isSweep_pieceWeb (h : D.IsThinning r g) {ε : ℝ} (hs : (D.resolution r).IsSweep ε) :
    (D.pieceWeb h).IsSweep ε := by
  classical
  obtain ⟨j, hinj, hj⟩ := exists_present_resolution h
  have hsub : (D.pieceWeb h).points ⊆ (D.resolution r).points := fun p hp => by
    simp only [PlaneWeb.points, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      at hp ⊢
    rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [.inl ⟨j i, (hj i).1⟩, .inr ⟨j i, (hj i).2⟩]
  refine ⟨hs.injOn.mono (Finset.coe_subset.2 hsub), fun p => ?_, fun p => ?_⟩
  · refine le_trans (Finset.card_le_card_of_injOn j (fun i hi => ?_) hinj.injOn) (hs.upper p)
    simpa [PlaneWeb.upperEnds, (hj i).1, (hj i).2] using hi
  · refine le_trans (Finset.card_le_card_of_injOn j (fun i hi => ?_) hinj.injOn) (hs.lower p)
    simpa [PlaneWeb.lowerEnds, (hj i).1, (hj i).2] using hi

end DrawnDiagram

end GlFoam
