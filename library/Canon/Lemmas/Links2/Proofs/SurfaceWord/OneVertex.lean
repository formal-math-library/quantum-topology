/-
Words of polygons whose vertices are all glued to one point.
-/
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Walk
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Walk
import Canon.Published2.SurfaceSymbol.Vertices

/-!
# Words with one vertex

Polygons are glued along sides with equal letters.  The proofs say that all vertices become one
point when the constant maps are the only ones that place the ends of the letters in two points so
that all words are closed paths.  The official version generates the equivalence relation of the
vertices by the gluing.  The two agree when every letter occurs.

## Main definitions and results

* `Published2.Links.SurfaceWord.corner`: the vertex at an end of the letter of a side.
* `Published2.Links.SurfaceWord.oneVertex_iff`: the two conditions.
* `Published2.Links.SurfaceWord.portOneVertex_iff`: the same for the other copy in the proofs.
-/

open Canon.SurfaceWord (IsWalk IsClosedWalk OneVertex)
open Published2.SurfaceSymbol (HasOneVertex)

namespace Published2.Links.SurfaceWord

variable {α ι V : Type*}

/-- A nonempty word is a path from `p` to `q` when its first letter begins at `p`, each letter
begins where the one before it ends, and the last letter ends at `q`. -/
theorem isWalk_cons_iff {φ : α × Bool → V} {l : α × Bool} {L : List (α × Bool)} {p q : V} :
    IsWalk φ p (l :: L) q ↔ φ (l.1, !l.2) = p ∧
      (∀ k : Fin L.length, φ ((l :: L).get k.castSucc) = φ ((L.get k).1, !(L.get k).2)) ∧
        φ ((l :: L).get (Fin.last L.length)) = q := by
  induction L generalizing l p with
  | nil => exact and_congr_right fun _ => (and_iff_right fun k => k.elim0).symm
  | cons m L ih =>
    rw [Canon.SurfaceWord.isWalk_cons, ih]
    refine and_congr_right fun _ => ?_
    rw [← and_assoc]
    refine and_congr ⟨fun h k => ?_, fun h => ⟨(h 0).symm, fun k => h k.succ⟩⟩ Iff.rfl
    exact Fin.cases h.1.symm h.2 k

/-- A word is a closed path when, in the cyclic order, each letter begins where the one before it
ends. -/
theorem isClosedWalk_iff [Nonempty V] {φ : α × Bool → V} {L : List (α × Bool)} :
    IsClosedWalk φ L ↔ ∀ k : Fin L.length,
      φ (L.get k) = φ ((L.get (finRotate _ k)).1, !(L.get (finRotate _ k)).2) := by
  cases L with
  | nil => exact ⟨fun _ k => k.elim0, fun _ => ⟨Classical.arbitrary V, rfl⟩⟩
  | cons l L =>
    have h0 : finRotate (l :: L).length (Fin.last L.length) = 0 := finRotate_last
    have hs (k : Fin L.length) : finRotate (l :: L).length k.castSucc = k.succ :=
      finRotate_of_lt k.2
    simp only [IsClosedWalk, isWalk_cons_iff, exists_eq_left']
    constructor
    · rintro ⟨h1, h2⟩ k
      refine Fin.lastCases (motive := fun k => φ ((l :: L).get k) = φ
        (((l :: L).get (finRotate _ k)).1, !((l :: L).get (finRotate _ k)).2)) ?_ (fun k => ?_) k
      · rw [h0]; exact h2
      · rw [hs]; exact h1 k
    · intro h
      refine ⟨fun k => ?_, ?_⟩
      · have := h k.castSucc
        rwa [hs] at this
      · have := h (Fin.last _)
        rwa [h0] at this

variable (w : ι → List (α × Bool))

/-- The signed letter of a side of the polygons with the boundary words `w`. -/
abbrev letter (s : Σ i, Fin (w i).length) : α × Bool :=
  (w s.1).get s.2

/-- The vertex that follows a vertex on its polygon. -/
abbrev next (s : Σ i, Fin (w i).length) : Σ i, Fin (w i).length :=
  ⟨s.1, finRotate _ s.2⟩

/-- The vertex at one end of the letter of a side: at its head for `b = true`, at its tail
otherwise. -/
def corner (s : Σ i, Fin (w i).length) (b : Bool) : Σ i, Fin (w i).length :=
  if (letter w s).2 = b then next w s else s

/-- Two vertices are glued when they lie at the same end of the letters of two sides with the same
letter. -/
def Glued (p q : Σ i, Fin (w i).length) : Prop :=
  ∃ s t b, (letter w s).1 = (letter w t).1 ∧ p = corner w s b ∧ q = corner w t b

/-- The official notion in terms of the ends of letters. -/
theorem hasOneVertex_iff : HasOneVertex w ↔ ∃ v, ∀ u, Relation.EqvGen (Glued w) v u := by
  have h : Glued w = fun p q => ∃ s t, (letter w s).1 = (letter w t).1 ∧
      (p = (if (letter w s).2 then s else next w s) ∧ q = (if (letter w t).2 then t else next w t) ∨
        p = (if (letter w s).2 then next w s else s) ∧
          q = (if (letter w t).2 then next w t else t)) := by
    have hc : ∀ s, corner w s false = if (letter w s).2 then s else next w s := fun s => by
      rw [corner]
      cases (letter w s).2 <;> rfl
    refine funext fun p => funext fun q => propext (exists_congr fun s => exists_congr fun t => ?_)
    rw [← hc, ← hc, exists_and_left, Bool.exists_bool]
    rfl
  rw [h]
  rfl

variable {w}

/-- Every vertex is an end of the letter of its own side. -/
theorem corner_not (s : Σ i, Fin (w i).length) : corner w s (!(letter w s).2) = s :=
  if_neg fun h => by simp at h

/-- All words are closed paths for a map that places the ends of the letters exactly when it comes
from a map that places the vertices of the polygons. -/
theorem forall_isClosedWalk_iff [Nonempty V] {φ : α × Bool → V} : (∀ i, IsClosedWalk φ (w i)) ↔
    ∃ g : (Σ i, Fin (w i).length) → V, ∀ s b, φ ((letter w s).1, b) = g (corner w s b) := by
  simp only [isClosedWalk_iff]
  constructor
  · refine fun h => ⟨fun s => φ ((letter w s).1, !(letter w s).2), fun s b => ?_⟩
    by_cases hb : (letter w s).2 = b
    · rw [corner, if_pos hb, ← hb]
      exact h s.1 s.2
    · rw [corner, if_neg hb, Bool.eq_not_of_ne (Ne.symm hb)]
  · rintro ⟨g, hg⟩ i k
    have h1 := hg ⟨i, k⟩ (letter w ⟨i, k⟩).2
    have h2 := hg (next w ⟨i, k⟩) (!(letter w (next w ⟨i, k⟩)).2)
    rw [corner, if_pos rfl] at h1
    rw [corner_not] at h2
    exact h1.trans h2.symm

/-- For a nonempty set of letters the words have one vertex in the sense of the proofs when they
have one vertex in the official sense and every letter occurs in them. -/
theorem oneVertex_iff_of_nonempty [Nonempty α] :
    OneVertex w ↔ HasOneVertex w ∧ ∀ a, ∃ i, ∃ l ∈ w i, l.1 = a := by
  classical
  constructor
  · intro h
    have hocc : ∀ a, ∃ i, ∃ l ∈ w i, l.1 = a := fun a => by
      by_contra! ha
      have := h (fun l => decide (l = (a, true))) (fun i => ⟨false,
        Canon.SurfaceWord.isWalk_of_forall_eq fun l hl b => decide_eq_false fun e =>
          ha i l hl (congrArg Prod.fst e)⟩) (a, true) (a, false)
      simp at this
    refine ⟨?_, hocc⟩
    have hside : ∀ a, ∃ s, (letter w s).1 = a := fun a => by
      obtain ⟨i, l, hl, rfl⟩ := hocc a
      obtain ⟨k, rfl⟩ := List.get_of_mem hl
      exact ⟨⟨i, k⟩, rfl⟩
    choose side hside using hside
    refine (hasOneVertex_iff w).2 ⟨side (Classical.arbitrary α), fun u => ?_⟩
    set v := side (Classical.arbitrary α)
    have hg : ∀ s b, decide (Relation.EqvGen (Glued w) v (corner w (side (letter w s).1) b)) =
        decide (Relation.EqvGen (Glued w) v (corner w s b)) := fun s b => by
      have hr : Glued w (corner w (side (letter w s).1) b) (corner w s b) :=
        ⟨_, _, b, hside _, rfl, rfl⟩
      exact decide_eq_decide.2 ⟨fun h => h.trans _ _ _ (.rel _ _ hr),
        fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ hr))⟩
    have key := h (fun l => decide (Relation.EqvGen (Glued w) v (corner w (side l.1) l.2)))
      (forall_isClosedWalk_iff.2 ⟨fun c => decide (Relation.EqvGen (Glued w) v c), hg⟩)
      ((letter w v).1, !(letter w v).2) ((letter w u).1, !(letter w u).2)
    rw [hg, hg, corner_not, corner_not, decide_eq_decide] at key
    exact key.1 (.refl v)
  · rintro ⟨hw, hocc⟩ φ hφ
    obtain ⟨v, hv⟩ := (hasOneVertex_iff w).1 hw
    obtain ⟨g, hg⟩ := forall_isClosedWalk_iff.1 hφ
    have hgv : ∀ p q, Relation.EqvGen (Glued w) p q → g p = g q := fun p q h => by
      induction h with
      | rel p q h =>
        obtain ⟨s, t, b, hst, rfl, rfl⟩ := h
        rw [← hg, ← hg, hst]
      | refl p => rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih ih' => exact ih.trans ih'
    have key : ∀ x, φ x = g v := fun x => by
      obtain ⟨i, l, hl, hx⟩ := hocc x.1
      obtain ⟨k, rfl⟩ := List.get_of_mem hl
      have := hg ⟨i, k⟩ x.2
      rw [hgv _ _ (hv (corner w ⟨i, k⟩ x.2)), ← this]
      exact congrArg φ (Prod.ext hx.symm rfl)
    exact fun x y => (key x).trans (key y).symm

/-- **The notions of one vertex agree, except for letters that do not occur.**  A family of words
has one vertex in the sense of `Canon.SurfaceWord.OneVertex` exactly when it has one vertex in the
official sense and every letter occurs in it, or there are no letters.  In the second case the
polygons have no sides, and officially no vertex. -/
theorem oneVertex_iff :
    OneVertex w ↔ IsEmpty α ∨ HasOneVertex w ∧ ∀ a, ∃ i, ∃ l ∈ w i, l.1 = a := by
  rcases isEmpty_or_nonempty α with h | h
  · exact iff_of_true (fun _ _ x => h.elim x.1) (Or.inl h)
  · rw [oneVertex_iff_of_nonempty, or_iff_right (not_isEmpty_iff.2 h)]

/-- The same for the other copy `Port.SurfaceWord.OneVertex`. -/
theorem portOneVertex_iff :
    Port.SurfaceWord.OneVertex w ↔ IsEmpty α ∨ HasOneVertex w ∧ ∀ a, ∃ i, ∃ l ∈ w i, l.1 = a := by
  have h : ∀ (φ : α × Bool → Bool) (L : List (α × Bool)) (p q : Bool),
      Port.SurfaceWord.IsWalk φ p L q ↔ IsWalk φ p L q := fun φ L => by
    induction L with
    | nil => exact fun _ _ => Iff.rfl
    | cons l L ih => exact fun _ q => and_congr_right fun _ => ih (φ l) q
  rw [← oneVertex_iff]
  simp only [Port.SurfaceWord.OneVertex, Port.SurfaceWord.IsClosedWalk, h]
  rfl

end Published2.Links.SurfaceWord
