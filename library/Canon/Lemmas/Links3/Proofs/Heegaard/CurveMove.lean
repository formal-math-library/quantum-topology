import Canon.Lemmas.Links3.Proofs.Heegaard.SquareMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Slide
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.SlideSwap
import Canon.Published3.Heegaard.CurveMove

/-!
# Finger moves and handleslides in the map of a curve system

The algorithm for nice diagrams works with the quadrants at the crossings: there the darts of the
new diagram are the old ones and new ones with names, and formulas give the four involutions. In the
cell decomposition made by the circles, these two operations are a finger move and a handleslide.

## Main results

* `Published3.Links.CurveMove.isFingerMove_push`: pushing an edge across a chain of edges.
* `Published3.Links.CurveMove.isFingerMove_finger`: pushing an edge across one edge.
* `Published3.Links.CurveMove.isHandleslide_slide`: sliding an edge over a circle.
-/

open Function Equiv Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace Published3.Links.CurveMove

open Links.SquareMap

variable {M N : Canon.Floer.Heegaard.SquareMap}

attribute [local implicit_reducible] SquareMap.push SquareMap.finger SquareMap.slide

/-! ### The cell decomposition -/

/-- Around a crossing, from a half-edge on a `β` circle. -/
theorem rot_of_true {x : M.Dart} (h : M.parity x = true) : (toMap M).rot x = M.fA x := by
  change cond _ _ _ = _
  rw [h, cond_true]

/-- Around a crossing, from a half-edge on an `α` circle. -/
theorem rot_of_false {x : M.Dart} (h : M.parity x = false) : (toMap M).rot x = M.fB x := by
  change cond _ _ _ = _
  rw [h, cond_false]

/-- Back around a crossing, from a half-edge on a `β` circle. -/
theorem rot_inv_of_true {x : M.Dart} (h : M.parity x = true) : (toMap M).rot⁻¹ x = M.fB x := by
  change cond _ _ _ = _
  rw [h, cond_true]

/-- Back around a crossing, from a half-edge on an `α` circle. -/
theorem rot_inv_of_false {x : M.Dart} (h : M.parity x = false) : (toMap M).rot⁻¹ x = M.fA x := by
  change cond _ _ _ = _
  rw [h, cond_false]

/-- The other half of an edge on a `β` circle. -/
theorem flip_of_true {x : M.Dart} (h : M.parity x = true) :
    (toMap M).flip x = M.fB (M.sB x) := by
  change cond _ _ _ = _
  rw [h, cond_true]

/-- The other half of an edge on an `α` circle. -/
theorem flip_of_false {x : M.Dart} (h : M.parity x = false) :
    (toMap M).flip x = M.fA (M.sA x) := by
  change cond _ _ _ = _
  rw [h, cond_false]

/-- Straight on at a crossing. -/
theorem rot_rot (x : M.Dart) : (toMap M).rot ((toMap M).rot x) = M.fA (M.fB x) := by
  cases h : M.parity x
  · rw [rot_of_false h, rot_of_true (by simp [h])]
  · rw [rot_of_true h, rot_of_false (by simp [h]), M.fA_fB]

/-- The cell decomposition is made by two families of circles. -/
theorem isCurveDiagram_toMap (M : Canon.Floer.Heegaard.SquareMap) :
    Heegaard.IsCurveDiagram (toMap M) (betaEdges M) := fun x => by
  refine ⟨?_, ?_, ?_⟩
  · rw [rot_rot]
    exact fun h => M.fA_ne_fB x (by simpa using (congrArg M.fA h).symm)
  · rw [rot_rot, rot_rot, M.fA_fB (M.fA (M.fB x)), M.fA_fA, M.fB_fB]
  · rw [edge_mem_betaEdges, edge_mem_betaEdges]
    cases h : M.parity x
    · simp [rot_of_false h, h]
    · simp [rot_of_true h, h]

/-- If the old darts keep their place at the crossings and their parity, then the old crossings and
the two families of circles are kept. -/
theorem isKeptBy_toMap {ι : M.Dart → N.Dart} (hA : ∀ x, N.fA (ι x) = ι (M.fA x))
    (hB : ∀ x, N.fB (ι x) = ι (M.fB x)) (hp : ∀ x, N.parity (ι x) = M.parity x) :
    Heegaard.IsKeptBy (toMap M) (betaEdges M) (toMap N) (betaEdges N) ι := by
  refine ⟨isCurveDiagram_toMap N, fun x => ?_, fun x => ?_⟩
  · cases h : M.parity x
    · rw [rot_of_false h, rot_of_false ((hp x).trans h), hB]
    · rw [rot_of_true h, rot_of_true ((hp x).trans h), hA]
  · rw [edge_mem_betaEdges, edge_mem_betaEdges, hp]

/-- If the regions with base points correspond under a map of the darts, there is a bijection
between them. -/
theorem exists_equiv_markedFaces {ι : M.Dart → N.Dart} (hm : ∀ x, M.marked x → N.marked (ι x))
    (hs : ∀ x y, M.marked x → M.marked y → (N.SameFace (ι x) (ι y) ↔ M.SameFace x y))
    (hN : ∀ z, N.marked z → ∃ x, M.marked x ∧ N.SameFace (ι x) z) :
    ∃ w : markedFaces M ≃ markedFaces N, ∀ x (hx : M.marked x),
      (w ⟨(toMap M).face x, x, hx, rfl⟩ : Quotient _) = (toMap N).face (ι x) := by
  choose r hr hrf using fun f : markedFaces M => f.2
  have hinj : Injective fun f : markedFaces M =>
      (⟨(toMap N).face (ι (r f)), ι (r f), hm _ (hr f), rfl⟩ : markedFaces N) := fun f g h => by
    have h' := (hs _ _ (hr f) (hr g)).1 (face_eq_iff.1 (congrArg Subtype.val h))
    exact Subtype.ext ((hrf f).symm.trans ((face_eq_iff.2 h').trans (hrf g)))
  have key : ∀ x (hx : M.marked x), (toMap N).face (ι (r ⟨(toMap M).face x, x, hx, rfl⟩)) =
      (toMap N).face (ι x) := fun x hx =>
    face_eq_iff.2 ((hs _ _ (hr _) hx).2 (face_eq_iff.1 (hrf _)))
  refine ⟨Equiv.ofBijective _ ⟨hinj, ?_⟩, key⟩
  rintro ⟨_, z, hz, rfl⟩
  obtain ⟨x, hx, h⟩ := hN z hz
  exact ⟨⟨_, x, hx, rfl⟩, Subtype.ext ((key x hx).trans (face_eq_iff.2 h))⟩

/-! ### Fingers -/

section Push

variable {n : ℕ} {t : M.Dart} {a : Fin (n + 1) → M.Dart}

/-- The ends of an edge across the `β` axis. -/
theorem fB_betaEnd (b k : Bool) : M.fB (betaEnd t (b, k)) = betaEnd t (b, !k) := by
  cases b <;> cases k <;> simp [betaEnd]

/-- The ends of an edge across the `α` axis. -/
theorem fA_alphaEnd (i : Fin (n + 1)) (b k : Bool) :
    M.fA (alphaEnd a (i, b, k)) = alphaEnd a (i, b, !k) := by
  cases b <;> cases k <;> simp [alphaEnd]

/-- The parity at the four ends of the pushed edge. -/
theorem parity_betaEnd (b k : Bool) : M.parity (betaEnd t (b, k)) = (M.parity t ^^ !b ^^ k) := by
  cases b <;> cases k <;> simp [betaEnd]

/-- The parity at the four ends of a crossed edge. -/
theorem parity_alphaEnd (h : M.CanPush t a) (i : Fin (n + 1)) (b k : Bool) :
    M.parity (alphaEnd a (i, b, k)) = (!M.parity t ^^ b ^^ k) := by
  cases b <;> cases k <;> simp [alphaEnd, h.parity_eq]

/-- The other half of the pushed edge. -/
theorem flip_betaEnd {b k : Bool} (h : M.parity (betaEnd t (b, k)) = true) :
    (toMap M).flip (betaEnd t (b, k)) = betaEnd t (!b, !k) := by
  rw [flip_of_true h, sB_betaEnd, fB_betaEnd]

/-- The other half of a crossed edge. -/
theorem flip_alphaEnd {i : Fin (n + 1)} {b k : Bool} (h : M.parity (alphaEnd a (i, b, k)) = false) :
    (toMap M).flip (alphaEnd a (i, b, k)) = alphaEnd a (i, !b, !k) := by
  rw [flip_of_false h, sA_alphaEnd, fA_alphaEnd]

/-- A half-edge on a `β` circle that is at an end of the pushed edge is a half of this edge. -/
theorem edge_betaEnd {b k : Bool} (h : M.parity (betaEnd t (b, k)) = true) :
    (toMap M).edge (betaEnd t (b, k)) = (toMap M).edge (betaEnd t (M.parity t, false)) := by
  refine ((toMap M).edge_eq_iff _ _).2 ?_
  rw [flip_betaEnd h]
  rw [parity_betaEnd] at h
  cases hp : M.parity t <;> cases b <;> cases k <;> simp [hp] at h ⊢

/-- A half-edge on an `α` circle that is at an end of a crossed edge is a half of this edge. -/
theorem edge_alphaEnd (h : M.CanPush t a) {i : Fin (n + 1)} {b k : Bool}
    (hp : M.parity (alphaEnd a (i, b, k)) = false) : (toMap M).edge (alphaEnd a (i, b, k)) =
      (toMap M).edge (alphaEnd a (i, !M.parity t, false)) := by
  refine ((toMap M).edge_eq_iff _ _).2 ?_
  rw [flip_alphaEnd hp]
  rw [parity_alphaEnd h] at hp
  cases ht : M.parity t <;> cases b <;> cases k <;> simp [ht] at hp ⊢

/-- The only marked ends of crossed edges are on the far side of the last one. -/
theorem eq_of_marked_alphaEnd (h : M.CanPush t a) {i : Fin (n + 1)} {b k : Bool}
    (hm : M.marked (alphaEnd a (i, b, k))) : i = Fin.last n ∧ k = true := by
  have hm := (sameFace_alphaEnd i b k).marked_iff.2 hm
  cases k
  · exact absurd hm (h.not_marked_near i)
  · induction i using Fin.lastCases with
    | last => exact ⟨rfl, rfl⟩
    | cast i => exact absurd hm (h.not_marked_far i)

/-- The only marked ends of the pushed edge are on its far side. -/
theorem eq_of_marked_betaEnd (h : ¬ M.marked t) {b k : Bool} (hm : M.marked (betaEnd t (b, k))) :
    k = true := by
  cases k
  · exact absurd ((sameFace_betaEnd b false).marked_iff.2 hm) h
  · rfl

/-- A region with a base point stays connected when a finger is pushed. -/
theorem sameFace_push_iff (h : M.CanPush t a) {x y : M.Dart} (hx : M.marked x) :
    (M.push t a h).SameFace (.inl x) (.inl y) ↔ M.SameFace x y := by
  let P := M.push t a h
  refine ⟨fun hs => ?_, fun hs => hs.lift (N := P) Sum.inl fun z hz => ?_⟩
  · have := hs.mem_of_closed (T := {z : P.Dart | (∃ x', M.SameFace x x' ∧ z = .inl x') ∨
      (∃ b, M.SameFace x (M.fA (a (Fin.last n))) ∧ z = .inr (Fin.last n, b, true, false)) ∨
      ∃ b, M.SameFace x (M.fB t) ∧ z = .inr (0, b, false, true)}) ?_ (.inl ⟨x, .refl _, rfl⟩)
    · obtain ⟨x', hs, he⟩ | ⟨b, -, he⟩ | ⟨b, -, he⟩ := this
      · exact Sum.inl_injective he ▸ hs
      · cases he
      · cases he
    · rintro z (⟨z, hz, rfl⟩ | ⟨b, hz, rfl⟩ | ⟨b, hz, rfl⟩)
      · refine ⟨?_, ?_⟩
        · by_cases hq : ∃ q, alphaEnd a q = z
          · obtain ⟨⟨i, b, k⟩, rfl⟩ := hq
            obtain ⟨rfl, rfl⟩ := eq_of_marked_alphaEnd h (hz.marked_iff.1 hx)
            exact .inr (.inl ⟨b, hz.trans (sameFace_alphaEnd _ b true).symm,
              push_sA_alphaEnd h _ _ _⟩)
          · exact .inl ⟨_, sameFace_sA_right.2 hz, push_sA_inl h hq⟩
        · by_cases hq : ∃ q, betaEnd t q = z
          · obtain ⟨⟨b, k⟩, rfl⟩ := hq
            obtain rfl := eq_of_marked_betaEnd h.not_marked (hz.marked_iff.1 hx)
            exact .inr (.inr ⟨b, hz.trans (sameFace_betaEnd b true).symm, push_sB_betaEnd h _ _⟩)
          · exact .inl ⟨_, sameFace_sB_right.2 hz, push_sB_inl h hq⟩
      · exact ⟨.inl ⟨_, hz.trans (sameFace_alphaEnd _ b true), push_sA_inr_outer h _ _ _⟩,
          .inr (.inl ⟨!b, hz, push_sB_last h _ _⟩)⟩
      · exact ⟨.inr (.inr ⟨!b, hz, push_sA_inr_inner h _ _ _⟩),
          .inl ⟨_, hz.trans (sameFace_betaEnd b true), push_sB_zero h _ _⟩⟩
  · have hm := hz.marked_iff.1 hx
    refine ⟨?_, ?_⟩
    · by_cases hq : ∃ q, alphaEnd a q = z
      · obtain ⟨⟨i, b, k⟩, rfl⟩ := hq
        obtain ⟨rfl, rfl⟩ := eq_of_marked_alphaEnd h hm
        rw [sA_alphaEnd, ← sameFace_sA_left, ← sameFace_sA_right, push_sA_alphaEnd,
          push_sA_alphaEnd, ← push_sB_last h b false]
        exact sameFace_sB _
      · exact push_sA_inl h hq ▸ sameFace_sA _
    · by_cases hq : ∃ q, betaEnd t q = z
      · obtain ⟨⟨b, k⟩, rfl⟩ := hq
        obtain rfl := eq_of_marked_betaEnd h.not_marked hm
        rw [sB_betaEnd, ← sameFace_sB_left, ← sameFace_sB_right, push_sB_betaEnd,
          push_sB_betaEnd, ← push_sA_inr_inner h 0 b false]
        exact sameFace_sA _
      · exact push_sB_inl h hq ▸ sameFace_sB _

/-- The regions with base points correspond when a finger is pushed. -/
theorem exists_equiv_push (h : M.CanPush t a) :
    ∃ w : markedFaces M ≃ markedFaces (M.push t a h), ∀ x (hx : M.marked x),
      (w ⟨(toMap M).face x, x, hx, rfl⟩ : Quotient _) =
        (toMap (M.push t a h)).face (.inl x) := by
  refine exists_equiv_markedFaces (N := M.push t a h) (ι := Sum.inl) (fun x hx => hx)
    (fun x y hx _ => sameFace_push_iff h hx) ?_
  rintro (x | ⟨i, b, _ | _, _ | _⟩) hz
  · exact ⟨x, hz, .refl _⟩
  · exact hz.elim
  · obtain ⟨rfl, hm⟩ := hz
    exact ⟨_, (sameFace_betaEnd b true).marked_iff.1 hm, push_sB_betaEnd h b true ▸ sameFace_sB _⟩
  · exact ⟨_, (sameFace_alphaEnd i b true).marked_iff.1 hz,
      push_sA_alphaEnd h i b true ▸ sameFace_sA _⟩
  · exact hz.elim

/-- The new darts are the four at each of the new crossings. -/
theorem bijective_push (h : M.CanPush t a) : Bijective (Sum.elim Sum.inl
    fun q : (Fin (n + 1) ⊕ Fin (n + 1)) × Fin 4 => (toMap (M.push t a h)).rot^[q.2]
      (Sum.elim (fun i => .inr (i, M.parity t, true, true))
        (fun i => .inr (i, !M.parity t, true, false)) q.1)) := by
  refine Surjective.bijective_of_nat_card_le ?_ ?_
  · rintro (x | ⟨i, b, f, k⟩)
    · exact ⟨.inl x, rfl⟩
    obtain rfl | rfl : b = M.parity t ∨ b = !M.parity t := by cases b <;> cases M.parity t <;> simp
    · cases f <;> cases k
      exacts [⟨.inr (.inl i, 2), by simp [toMap, SquareMap.rot, push]⟩,
        ⟨.inr (.inl i, 3), by simp [toMap, SquareMap.rot, push]⟩,
        ⟨.inr (.inl i, 1), by simp [toMap, SquareMap.rot, push]⟩, ⟨.inr (.inl i, 0), rfl⟩]
    · cases f <;> cases k
      exacts [⟨.inr (.inr i, 3), by simp [toMap, SquareMap.rot, push]⟩,
        ⟨.inr (.inr i, 2), by simp [toMap, SquareMap.rot, push]⟩, ⟨.inr (.inr i, 0), rfl⟩,
        ⟨.inr (.inr i, 1), by simp [toMap, SquareMap.rot, push]⟩]
  · simp only [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_bool]
    omega

/-- **Fingers.** Pushing an edge of a `β` circle across a chain of edges of `α` circles is a finger
move, if each edge crossed leads to the region from which the next one is crossed and the regions
on the way are different. -/
theorem isFingerMove_push (h : M.CanPush t a) (h₀ : M.SameFace t (a 0))
    (h₁ : ∀ i : Fin n, M.SameFace (M.fA (a i.castSucc)) (a i.succ))
    (h₂ : ∀ i j, M.SameFace (a i) (a j) → i = j) :
    Heegaard.IsFingerMove (toMap M) (betaEdges M) (markedFaces M) (toMap (M.push t a h))
      (betaEdges (M.push t a h)) (markedFaces (M.push t a h)) Sum.inl
      (betaEnd t (M.parity t, false)) (fun i => alphaEnd a (i, !M.parity t, false))
      (fun i => .inr (i, M.parity t, true, true)) fun i => .inr (i, !M.parity t, true, false) where
  isKeptBy := isKeptBy_toMap (N := M.push t a h) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  edge_mem := by
    refine ⟨edge_mem_betaEdges.2 ?_, fun i => edge_mem_betaEdges.not.2 ?_⟩
    · simp [parity_betaEnd]
    · simp [parity_alphaEnd h]
  face_zero := face_eq_iff.2 <| (sameFace_alphaEnd 0 _ false).symm.trans <|
    h₀.symm.trans (sameFace_betaEnd _ false)
  face_succ i := by
    rw [flip_alphaEnd (by simp [parity_alphaEnd h])]
    exact face_eq_iff.2 <| (sameFace_alphaEnd _ _ false).symm.trans <|
      (h₁ i).symm.trans (sameFace_alphaEnd _ _ true)
  face_injective i j hij := h₂ i j <| (sameFace_alphaEnd i _ false).trans <|
    (face_eq_iff.1 hij).trans (sameFace_alphaEnd j _ false).symm
  bijective := bijective_push h
  flip_apply d hd hd' := by
    cases hp : M.parity d
    · rw [flip_of_false hp, flip_of_false (M := M.push t a h) (x := .inl d) hp, push_sA_inl h]
      · rfl
      · rintro ⟨⟨i, b, k⟩, rfl⟩
        exact hd' i (edge_alphaEnd h hp)
    · rw [flip_of_true hp, flip_of_true (M := M.push t a h) (x := .inl d) hp, push_sB_inl h]
      · rfl
      · rintro ⟨⟨b, k⟩, rfl⟩
        exact hd (edge_betaEnd hp)
  flip_crossed i := by
    have h₁ : M.parity (alphaEnd a (i, !M.parity t, false)) = false := by simp [parity_alphaEnd h]
    refine ⟨?_, ?_, ?_⟩
    · rw [flip_of_false (M := M.push t a h) (x := .inl _) h₁, push_sA_alphaEnd]
      rfl
    · rw [rot_rot, flip_of_false (M := M.push t a h) (by simp [push])]
      simp [push, pushSA]
    · rw [rot_rot, flip_of_false (M := M.push t a h) (by simp [push]), flip_alphaEnd h₁]
      simp [push, pushSA, fA_alphaEnd]
  flip_pushed := by
    have h₁ : M.parity (betaEnd t (M.parity t, false)) = true := by simp [parity_betaEnd]
    refine ⟨?_, ?_⟩
    · rw [rot_inv_of_false (M := M.push t a h) (by simp [push]),
        flip_of_true (M := M.push t a h) (x := .inl _) h₁, push_sB_betaEnd]
      rfl
    · rw [rot_inv_of_false (M := M.push t a h) (by simp [push]), flip_betaEnd h₁,
        flip_of_true (M := M.push t a h) (x := .inl _) (by simp [push, parity_betaEnd]),
        push_sB_betaEnd]
      rfl
  flip_side i := by
    refine ⟨?_, ?_⟩
    · rw [rot_inv_of_false (M := M.push t a h) (by simp [push]),
        rot_of_false (M := M.push t a h) (by simp [push]),
        flip_of_true (M := M.push t a h) (by simp [push])]
      simp [push, pushSB]
    · rw [rot_inv_of_false (M := M.push t a h) (by simp [push]),
        rot_of_false (M := M.push t a h) (by simp [push]),
        flip_of_true (M := M.push t a h) (by simp [push])]
      simp [push, pushSB]
  flip_tip := by
    rw [rot_of_false (M := M.push t a h) (by simp [push]),
      rot_of_false (M := M.push t a h) (by simp [push]),
      flip_of_true (M := M.push t a h) (by simp [push])]
    simp [push, pushSB]
  basepoint := by
    obtain ⟨w, hw⟩ := exists_equiv_push h
    refine ⟨w, ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨x, rfl, (hw x hx).symm⟩

end Push

/-- **One finger.** Pushing an edge of a `β` circle across one edge of an `α` circle is a finger
move. -/
theorem isFingerMove_finger {t a : M.Dart} (h : M.CanFinger t a) :
    Heegaard.IsFingerMove (toMap M) (betaEdges M) (markedFaces M) (toMap (M.finger t a h))
      (betaEdges (M.finger t a h)) (markedFaces (M.finger t a h)) Sum.inl
      (betaEnd t (M.parity t, false))
      (fun i : Fin 1 => alphaEnd (fun _ => a) (i, !M.parity t, false))
      (fun i => .inr (i, M.parity t, true, true)) fun i => .inr (i, !M.parity t, true, false) :=
  isFingerMove_push h.canPush h.sameFace (fun i => i.elim0)
    fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-! ### Slides -/

/-- The next half-edge on the same `β` circle. -/
theorem straightOn_apply {x : M.Dart} (h : M.parity x = true) :
    Heegaard.straightOn (toMap M) x = M.fA (M.sB x) := by
  change (toMap M).rot ((toMap M).rot ((toMap M).flip x)) = _
  rw [rot_rot, flip_of_true h, M.fB_fB]

/-- Each edge on one side of a `β` circle has an end from which it leads in the direction of the
circle. -/
theorem sameCycle_of_mem_side {u x : M.Dart} (hu : M.parity u = true) (hx : x ∈ M.side u) :
    (Heegaard.straightOn (toMap M)).SameCycle u (bif M.parity x then x else M.sB x) := by
  induction hx with
  | refl => rw [hu]; exact .refl _ _
  | @tail x y _ hxy ih =>
    cases hp : M.parity x <;> rw [hp] at ih <;> rcases hxy with rfl | rfl <;>
      simp only [M.parity_sB, M.parity_fA, hp, Bool.not_false, Bool.not_true, cond_true,
        cond_false, M.sB_sB] at ih ⊢
    · exact ih
    · have h := straightOn_apply (x := M.sB x) (by simp [hp])
      rw [M.sB_sB] at h
      exact h ▸ Perm.sameCycle_apply_right.2 ih
    · exact ih
    · have h := straightOn_apply (x := M.sB (M.fA x)) (by simp [hp])
      rw [M.sB_sB, M.fA_fA] at h
      rw [← h] at ih
      exact Perm.sameCycle_apply_right.1 ih

/-- The darts on a `β` circle in the direction of one of them are half of the quadrants on the side
of the circle. -/
theorem sameCycle_straightOn_iff {u c : M.Dart} (hu : M.parity u = true) :
    (Heegaard.straightOn (toMap M)).SameCycle u c ↔ c ∈ M.side u ∧ M.parity c = true := by
  refine ⟨fun h => ?_, fun ⟨hc, hp⟩ => ?_⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact ⟨self_mem_side u, hu⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, straightOn_apply ih.2]
      exact ⟨(fA_mem_side u).2 ((sB_mem_side u).2 ih.1), by simp [ih.2]⟩
  · have := sameCycle_of_mem_side hu hc
    rwa [hp] at this

section Slide

variable {t e : M.Dart}

/-- The parity at the two ends of the edge slid over. -/
theorem parity_slideEnd (b : Bool) : M.parity (slideEnd e b : M.Dart) = (M.parity e ^^ b) := by
  cases b <;> simp [slideEnd]

/-- The two ends of the edge slid over are on the same side of its circle. -/
theorem side_slideEnd (b : Bool) : M.side (slideEnd e b : M.Dart) = M.side e := by
  cases b
  · rfl
  · exact side_sB e

/-- The darts on the circle slid over, in the direction that has the region of the band on its
left. -/
theorem sameCycle_slideEnd_iff (h : M.CanSlide t e) {c : M.Dart} :
    (Heegaard.straightOn (toMap M)).SameCycle (slideEnd e (!M.parity t)).1 c ↔
      c ∈ M.side e ∧ M.parity c = true := by
  rw [sameCycle_straightOn_iff, side_slideEnd]
  simp [parity_slideEnd, h.parity_eq]

/-- The new darts are the four at each of the new crossings. -/
theorem bijective_slide (h : M.CanSlide t e) : Bijective (Sum.elim Sum.inl
    fun q : Heegaard.CircleDart (toMap M) (slideEnd e (!M.parity t)).1 × Fin 4 =>
      (toMap (M.slide t e h)).rot^[q.2]
        (.inr (⟨q.1, ((sameCycle_slideEnd_iff h).1 q.1.2).1⟩, false))) := by
  have hp (c : Heegaard.CircleDart (toMap M) (slideEnd e (!M.parity t)).1) :
      M.parity c = true := ((sameCycle_slideEnd_iff h).1 c.2).2
  refine ⟨?_, ?_⟩
  · rintro (x | ⟨c, j⟩) (y | ⟨c', j'⟩) hxy
    · exact congrArg _ (Sum.inl_injective hxy)
    · fin_cases j' <;> simp [toMap, SquareMap.rot, slide, hp] at hxy
    · fin_cases j <;> simp [toMap, SquareMap.rot, slide, hp] at hxy
    · have hne : (c : M.Dart) ≠ M.fA c' := M.ne_of_parity (by simp [hp])
      have hne' : (c' : M.Dart) ≠ M.fA c := M.ne_of_parity (by simp [hp])
      fin_cases j <;> fin_cases j' <;>
        simp [toMap, SquareMap.rot, slide, hp, M.fA_injective.eq_iff] at hxy ⊢
      all_goals first
        | exact absurd hxy hne
        | exact absurd hxy.symm hne'
        | rw [Subtype.ext hxy]
  · rintro (x | ⟨⟨x, hx⟩, k⟩)
    · exact ⟨.inl x, rfl⟩
    · cases hx' : M.parity x
      · let c : Heegaard.CircleDart (toMap M) (slideEnd e (!M.parity t)).1 :=
          ⟨M.fA x, (sameCycle_slideEnd_iff h).2 ⟨(fA_mem_side e).2 hx, by simp [hx']⟩⟩
        cases k
        · exact ⟨.inr (c, 1), by simp [toMap, SquareMap.rot, slide, hx', c]⟩
        · exact ⟨.inr (c, 2), by simp [toMap, SquareMap.rot, slide, hx', c]⟩
      · let c : Heegaard.CircleDart (toMap M) (slideEnd e (!M.parity t)).1 :=
          ⟨x, (sameCycle_slideEnd_iff h).2 ⟨hx, hx'⟩⟩
        cases k
        · exact ⟨.inr (c, 0), rfl⟩
        · exact ⟨.inr (c, 3), by simp [toMap, SquareMap.rot, slide, hx', c]⟩

/-- The other end of the edge slid over. -/
theorem sB_slideEnd (b : Bool) : M.sB (slideEnd e b) = slideEnd e (!b) := by
  cases b <;> simp [slideEnd]

/-- Both ends of the edge slid over lie in the region of the band. -/
theorem sameFace_slideEnd (b : Bool) : M.SameFace e (slideEnd e b) := by
  cases b
  · exact .refl _
  · exact sameFace_sB e

/-- A region with a base point stays connected when an edge is slid. -/
theorem sameFace_slide_iff (h : M.CanSlide t e) {x y : M.Dart} (hx : M.marked x)
    (hy : M.marked y) : (M.slide t e h).SameFace (.inl x) (.inl y) ↔ M.SameFace x y := by
  let S := M.slide t e h
  have hside : ∀ {z}, M.marked z → z ∉ M.side e := fun hz hm => h.not_marked_side _ hm hz
  have hA : ∀ {z}, M.marked z → S.sA (.inl z) = .inl (M.sA z) := fun {z} hz => by
    simp [S, slide, slideSA, hside hz, hside ((M.marked_sA z).2 hz)]
  have hend (b : Bool) : S.sB (.inl (slideEnd e b).1) = .inl (slideEnd e (!b)).1 := by
    rw [← sB_slideEnd]
    exact slide_sB_inl h fun ⟨q, hq⟩ => h.notMem_side q (hq ▸ (slideEnd e b).2)
  refine ⟨fun hs => ?_, fun hs => hs.lift (N := S) Sum.inl fun z hz => ?_⟩
  · have := hs.mem_of_closed (T := {z : S.Dart | (∃ x', M.SameFace x x' ∧ z = .inl x') ∨
      ∃ b, M.SameFace x (M.fB t) ∧ (z = .inl (slideEnd e b).1 ∨ z = .inr (slideEnd e b, true))})
      ?_ (.inl ⟨x, .refl _, rfl⟩)
    · obtain ⟨x', hs, he⟩ | ⟨b, -, he | he⟩ := this
      · exact Sum.inl_injective he ▸ hs
      · exact absurd (Sum.inl_injective he ▸ (slideEnd e b).2) (hside hy)
      · cases he
    · rintro z (⟨z, hz, rfl⟩ | ⟨b, hz, rfl | rfl⟩)
      · have hm := hz.marked_iff.1 hx
        refine ⟨.inl ⟨_, sameFace_sA_right.2 hz, hA hm⟩, ?_⟩
        by_cases hq : ∃ q, betaEnd t q = z
        · obtain ⟨⟨b, k⟩, rfl⟩ := hq
          obtain rfl := eq_of_marked_betaEnd h.not_marked hm
          exact .inr ⟨b, hz.trans (sameFace_betaEnd b true).symm, .inr (slide_sB_betaEnd h _ _)⟩
        · exact .inl ⟨_, sameFace_sB_right.2 hz, slide_sB_inl h hq⟩
      · exact ⟨.inr ⟨b, hz, .inr (slide_sA_inl h (slideEnd e b).2)⟩, .inr ⟨!b, hz, .inl (hend b)⟩⟩
      · exact ⟨.inr ⟨b, hz, .inl rfl⟩, .inl ⟨_, hz.trans (sameFace_betaEnd b true),
          slide_sB_end h (slideEnd e b).2 b rfl true⟩⟩
  · have hm := hz.marked_iff.1 hx
    refine ⟨hA hm ▸ sameFace_sA _, ?_⟩
    by_cases hq : ∃ q, betaEnd t q = z
    · obtain ⟨⟨b, k⟩, rfl⟩ := hq
      obtain rfl := eq_of_marked_betaEnd h.not_marked hm
      rw [sB_betaEnd, ← sameFace_sB_left, ← sameFace_sB_right, slide_sB_betaEnd,
        slide_sB_betaEnd, ← sameFace_sA_left, ← sameFace_sA_right]
      exact (hend b ▸ sameFace_sB _ : S.SameFace (.inl (slideEnd e b).1) (.inl (slideEnd e !b).1))
    · exact slide_sB_inl h hq ▸ sameFace_sB _

/-- The regions with base points correspond when an edge is slid. -/
theorem exists_equiv_slide (h : M.CanSlide t e) :
    ∃ w : markedFaces M ≃ markedFaces (M.slide t e h), ∀ x (hx : M.marked x),
      (w ⟨(toMap M).face x, x, hx, rfl⟩ : Quotient _) =
        (toMap (M.slide t e h)).face (.inl x) := by
  refine exists_equiv_markedFaces (N := M.slide t e h) (ι := Sum.inl) (fun x hx => .inr hx)
    (fun x y => sameFace_slide_iff h) ?_
  have key (hm : M.marked (M.fB t)) {x : M.side e} (hx : (x : M.Dart) = e ∨ (x : M.Dart) = M.sB e) :
      ∃ y, M.marked y ∧ (M.slide t e h).SameFace (.inl y) (.inr (x, true)) := by
    obtain ⟨b, rfl⟩ : ∃ b, slideEnd e b = x :=
      hx.elim (fun hx => ⟨false, Subtype.ext hx.symm⟩) fun hx => ⟨true, Subtype.ext hx.symm⟩
    exact ⟨_, (sameFace_betaEnd b true).marked_iff.1 hm, slide_sB_betaEnd h b true ▸ sameFace_sB _⟩
  rintro (x | ⟨x, _ | _⟩) hz
  · obtain ⟨hx, hm⟩ | hx := hz
    · have hx' : x ∈ M.side e := hx.elim (fun hx => hx ▸ self_mem_side e)
        fun hx => hx ▸ (sB_mem_side e).2 (self_mem_side e)
      obtain ⟨y, hy, hs⟩ := key hm (x := ⟨x, hx'⟩) hx
      exact ⟨y, hy, by rwa [← sameFace_sA_right, slide_sA_inl h hx']⟩
    · exact ⟨x, hx, .refl _⟩
  · exact hz.elim
  · exact key hz.2 hz.1

/-- **Slides.** Sliding an edge of a `β` circle over another `β` circle is a handleslide. -/
theorem isHandleslide_slide (h : M.CanSlide t e) :
    Heegaard.IsHandleslide (toMap M) (betaEdges M) (markedFaces M) (toMap (M.slide t e h))
      (betaEdges (M.slide t e h)) (markedFaces (M.slide t e h)) Sum.inl
      (betaEnd t (M.parity t, false)) (slideEnd e (!M.parity t)).1
      fun c => .inr (⟨c, ((sameCycle_slideEnd_iff h).1 c.2).1⟩, false) where
  isKeptBy := isKeptBy_toMap (N := M.slide t e h) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  edge_mem := by
    refine ⟨edge_mem_betaEdges.2 ?_, edge_mem_betaEdges.2 ?_⟩
    · simp [parity_betaEnd]
    · simp [parity_slideEnd, h.parity_eq]
  not_sameCycle := by
    rw [sameCycle_slideEnd_iff h, sameCycle_slideEnd_iff h, flip_betaEnd (by simp [parity_betaEnd])]
    exact ⟨fun h' => h.notMem_side _ h'.1, fun h' => h.notMem_side _ h'.1⟩
  face_eq := face_eq_iff.2 <| (sameFace_betaEnd _ false).symm.trans <|
    h.sameFace.trans (sameFace_slideEnd _)
  bijective := bijective_slide h
  flip_apply d hd hd' := by
    cases hp : M.parity d
    · have h₁ : d ∉ M.side e := fun hm =>
        hd' ⟨M.fA d, (sameCycle_slideEnd_iff h).2 ⟨(fA_mem_side e).2 hm, by simp [hp]⟩⟩
          (by rw [rot_of_true (by simp [hp]), M.fA_fA])
      have h₂ : M.sA d ∉ M.side e := fun hm =>
        hd' ⟨M.sA d, (sameCycle_slideEnd_iff h).2 ⟨hm, by simp [hp]⟩⟩
          (((toMap M).edge_eq_iff _ _).2 (.inr (by
            rw [rot_of_true (by simp [hp]), flip_of_false hp])))
      rw [flip_of_false hp, flip_of_false (M := M.slide t e h) (x := .inl d) hp]
      simp [slide, slideSA, h₁, h₂]
    · rw [flip_of_true hp, flip_of_true (M := M.slide t e h) (x := .inl d) hp, slide_sB_inl h]
      · rfl
      · rintro ⟨⟨b, k⟩, rfl⟩
        exact hd (edge_betaEnd hp)
  flip_left c := by
    obtain ⟨hc, hp⟩ := (sameCycle_slideEnd_iff h).1 c.2
    rw [rot_of_true hp, flip_of_false (M := M.slide t e h) (x := .inl _) (by simp [slide, hp]),
      slide_sA_inl h ((fA_mem_side e).2 hc),
      rot_inv_of_true (M := M.slide t e h) (by simp [slide, hp])]
    simp [slide]
  flip_beyond c hc' := by
    obtain ⟨hc, hp⟩ := (sameCycle_slideEnd_iff h).1 c.2
    have hf : (toMap M).flip ((toMap M).rot c) = M.sA c := by
      rw [rot_of_true hp, flip_of_false (by simp [hp]), M.sA_fA, M.fA_fA]
    have hA : M.sA c ∉ M.side e := fun hm =>
      hc' ⟨M.fA (M.sA c), (sameCycle_slideEnd_iff h).2 ⟨(fA_mem_side e).2 hm, by simp [hp]⟩⟩
        (by rw [hf, rot_of_true (by simp [hp]), M.fA_fA])
    rw [hf, rot_of_true (M := M.slide t e h) (by simp [slide, hp]),
      flip_of_false (M := M.slide t e h) (by simp [slide, hp])]
    simp [slide, slideSA, M.sA_fA, fA_mem_side, hA]
  flip_between c c' hc' := by
    obtain ⟨hc, hp⟩ := (sameCycle_slideEnd_iff h).1 c.2
    obtain ⟨hc₁, hp₁⟩ := (sameCycle_slideEnd_iff h).1 c'.2
    rw [rot_of_true hp, flip_of_false (by simp [hp]), M.sA_fA, M.fA_fA, rot_of_true hp₁] at hc'
    rw [rot_of_true (M := M.slide t e h) (by simp [slide, hp]),
      rot_of_true (M := M.slide t e h) (by simp [slide, hp₁]),
      flip_of_false (M := M.slide t e h) (by simp [slide, hp])]
    simp [slide, slideSA, M.sA_fA, hc', hc₁]
  flip_copy c c' hc hc' := by
    obtain ⟨hc₁, hp⟩ := (sameCycle_slideEnd_iff h).1 c.2
    rw [straightOn_apply hp] at hc'
    have hne (b : Bool) : (c : M.Dart) ≠ slideEnd e b := fun hb => by
      have hb' := congrArg M.parity hb
      rw [hp, parity_slideEnd, h.parity_eq] at hb'
      have : b = !M.parity t := by cases b <;> simpa using hb'
      exact hc (this ▸ hb)
    have hne₁ : (c : M.Dart) ≠ e := hne false
    have hne₂ : (c : M.Dart) ≠ M.sB e := hne true
    rw [rot_rot, flip_of_true (M := M.slide t e h) (by simp [slide, hp])]
    simp [slide, slideSB, hne₁, hne₂, hc']
  flip_into c hc := by
    rw [straightOn_apply (by simp [parity_slideEnd, h.parity_eq]), sB_slideEnd, Bool.not_not] at hc
    rw [rot_rot, flip_of_true (M := M.slide t e h) (x := .inl _) (by simp [slide, parity_betaEnd]),
      slide_sB_betaEnd]
    simp [slide, hc]
  flip_back c hc := by
    rw [flip_betaEnd (by simp [parity_betaEnd]),
      flip_of_true (M := M.slide t e h) (by simp [slide, hc, parity_slideEnd, h.parity_eq]),
      slide_sB_end h _ _ hc, slide_fB_inl, fB_betaEnd]
  basepoint := by
    obtain ⟨w, hw⟩ := exists_equiv_slide h
    refine ⟨w, ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    have key : ∀ y, M.SameFace x y → M.parity y = true → ∃ d, (toMap M).edge d ∈ betaEdges M ∧
        ¬ (Heegaard.straightOn (toMap M)).SameCycle (slideEnd e (!M.parity t)).1 d ∧
        (toMap M).face d = (toMap M).face x ∧
        (toMap (M.slide t e h)).face (.inl d) = w ⟨(toMap M).face x, x, hx, rfl⟩ := by
      intro y hy hp
      have hm := hy.marked_iff.1 hx
      refine ⟨y, edge_mem_betaEdges.2 hp, fun hc => ?_, (face_eq_iff.2 hy).symm, ?_⟩
      · exact h.not_marked_side y ((sameCycle_slideEnd_iff h).1 hc).1 hm
      · rw [hw x hx]
        exact face_eq_iff.2 ((sameFace_slide_iff h hm hx).2 hy.symm)
    cases hp : M.parity x
    · exact .inr (key _ (sameFace_sA x) (by simp [hp]))
    · exact .inr (key x (.refl _) hp)

end Slide

end Published3.Links.CurveMove
