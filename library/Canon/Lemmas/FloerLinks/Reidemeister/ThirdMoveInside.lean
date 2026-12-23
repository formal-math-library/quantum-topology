/-
The standard five crossings of a third move inside the disc of any diagram.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstStraight
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPlaces

/-!
# Diagrams with the five standard crossings in the disc

A diagram that is the standard ambient diagram in the disc has there five crossings with the
standard ladders, four of them forming the word `1 2 1 2` with the arcs of the standard picture.
So the nodes and the edges of the local model lie at standard places, whatever lies outside.

* `FloerLinks.ThirdMove.splitInside`: the crossings, outer and inner.
* `FloerLinks.ThirdMove.node_inside`: the ladders of the inner ones.
* `FloerLinks.ThirdMove.isBraidWord`: four of them form the word.
* `FloerLinks.ThirdMove.modelNode_inside`: the sixteen nodes.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FoamCat

namespace FloerLinks.ThirdMove

/-- The disc is convex. -/
theorem convex_disc : Convex ℝ disc :=
  (strictConvex_roundDisc _ _).convex

/-- The disc has an interior. -/
theorem nonempty_interior_disc : (interior disc).Nonempty :=
  ⟨(4, 12), lt_mem_interior (by norm_num)⟩

/-- A crossing of the ambient diagram by its place. -/
def ambientCrossing (a : Fin 5) : Fin allPlaces.length :=
  ⟨a, by simp [allPlaces]⟩

/-- The place of a crossing of the ambient diagram. -/
theorem get_ambientCrossing (a : Fin 5) : allPlaces.get (ambientCrossing a) = origin a := by
  fin_cases a <;> rfl

variable {E : DrawnDiagram} {m : ℕ} (hs : SameInside ambient E disc 0 m)

include hs in
/-- There are five crossings more. -/
theorem numCrossings_inside : E.numCrossings = m + 5 := by
  have h : allPlaces.length + m = E.numCrossings + 0 := hs.2.1
  simp [allPlaces] at h
  omega

/-- **The crossings**: the outer ones, then the five. -/
def splitInside : Fin m ⊕ Fin 5 ≃ Fin E.numCrossings :=
  finSumFinEquiv.trans (finCongr (numCrossings_inside hs).symm)

/-- The number of an outer crossing. -/
theorem val_splitInside_inl (j : Fin m) : (splitInside hs (.inl j) : ℕ) = j := rfl

/-- The number of an inner crossing. -/
theorem val_splitInside_inr (a : Fin 5) : (splitInside hs (.inr a) : ℕ) = m + a := rfl

/-- The four crossings of the word. -/
def wordCrossing (i : Fin 4) : Fin E.numCrossings :=
  splitInside hs (.inr i.castSucc)

/-- The inner crossings have the standard ladders and signs. -/
theorem node_inside (a : Fin 5) :
    (∀ k, E.node (splitInside hs (.inr a)) k = intPoint (Lattice.innerNode (origin a) k)) ∧
      (E.IsPositive (splitInside hs (.inr a)) ↔ (a : ℕ) < 4) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs.2.2 (ambientCrossing a) (splitInside hs (.inr a)) (Nat.zero_le _)
    (by simp [ambientCrossing, val_splitInside_inr]; omega)
  obtain ⟨hn, hp⟩ := node_congr h₁ h₂ h₃ h₄
  refine ⟨fun k => ?_, hp.symm.trans (isPositive_ambient _)⟩
  rw [← congrFun hn k, Lattice.node_diagram, get_ambientCrossing]

/-- The lower and the upper triangle are positive. -/
theorem isPositive_inside :
    (∀ i, E.IsPositive (splitInside hs (.inr (lowerThree i)))) ∧
      ∀ i, E.IsPositive (splitInside hs (.inr (upperThree i))) :=
  ⟨fun i => (node_inside hs _).2.2 (by fin_cases i <;> decide),
    fun i => (node_inside hs _).2.2 (by fin_cases i <;> decide)⟩

/-- The ends of the strands at an inner crossing. -/
theorem strand_inside (a : Fin 5) (l : Bool) :
    E.tail (E.strand (splitInside hs (.inr a), l)) =
        intPoint (Lattice.innerNode (origin a) (bif l then 0 else 1)) ∧
      E.head (E.strand (splitInside hs (.inr a), l)) =
        intPoint (Lattice.innerNode (origin a) (bif l then 2 else 3)) := by
  refine ⟨?_, ?_⟩
  · cases l
    · exact (node_inside hs a).1 1
    · exact (node_inside hs a).1 0
  · cases l
    · exact (node_inside hs a).1 3
    · exact (node_inside hs a).1 2

variable (hf : FitsDisc E disc m)
include hs hf

/-- The plain segments of the ambient diagram in the disc are plain in the diagram. -/
theorem exists_link (n : Fin 13) :
    ∃ e, E.IsPlain e ∧ InDisc E disc e ∧ E.tail e = intPoint (links.getD n (0, 0)).1 ∧
      E.head e = intPoint (links.getD n (0, 0)).2 := by
  have hlt : 10 + (n : ℕ) < (Lattice.segments allPlaces links).length := by
    have : (Lattice.segments allPlaces links).length = 36 := by decide
    omega
  have hseg : ∀ n : Fin 13, ∀ e : Fin (Lattice.segments allPlaces links).length,
      (e : ℕ) = 10 + n → Lattice.seg allPlaces links e = links.getD n (0, 0) ∧
        Inside (Lattice.seg allPlaces links e) ∧
        ∀ x, Lattice.strandIndex allPlaces links x ≠ e := by
    decide +kernel
  obtain ⟨h₁, h₂, h₃⟩ := hseg n ⟨_, hlt⟩ rfl
  obtain ⟨e, he, ht, hh⟩ := exists_inDisc_of_sameInside hs (e := ⟨_, hlt⟩) ((inDisc_iff _).2 h₂)
  refine ⟨e, isPlain_of_sameInside convex_disc nonempty_interior_disc hs hf he ht
    (fun c => ⟨h₃ _, h₃ _⟩), he, ?_, ?_⟩
  · rw [← ht, ← h₁]
  · rw [← hh, ← h₁]

/-- An arc with one plain segment: its end, its length and the segment. -/
theorem arc_link {x y : Fin 5 × Bool} {n : Fin 13}
    (hx : Lattice.innerNode (origin x.1) (bif x.2 then 2 else 3) = (links.getD n (0, 0)).1)
    (hy : Lattice.innerNode (origin y.1) (bif y.2 then 0 else 1) = (links.getD n (0, 0)).2) :
    E.arcEnd (splitInside hs (.inr x.1), x.2) = (splitInside hs (.inr y.1), y.2) ∧
      E.arcLength (splitInside hs (.inr x.1), x.2) = 1 ∧
      E.tail (E.succEdge (E.strand (splitInside hs (.inr x.1), x.2))) =
        intPoint (links.getD n (0, 0)).1 ∧
      E.head (E.succEdge (E.strand (splitInside hs (.inr x.1), x.2))) =
        intPoint (links.getD n (0, 0)).2 := by
  obtain ⟨e, hp, -, ht, hh⟩ := exists_link hs hf n
  have nxt : ∀ {a b}, E.head a = E.tail b → E.succEdge a = b := fun h =>
    E.tail_injective ((E.tail_succEdge _).trans h)
  have s₁ : E.succEdge (E.strand (splitInside hs (.inr x.1), x.2)) = e :=
    nxt (by rw [(strand_inside hs x.1 x.2).2, ht, hx])
  have plain : ∀ j < 1, E.IsPlain (E.succEdge^[j + 1]
      (E.strand (splitInside hs (.inr x.1), x.2))) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    show E.IsPlain (E.succEdge _)
    rwa [s₁]
  have two : E.succEdge^[1 + 1] (E.strand (splitInside hs (.inr x.1), x.2)) =
      E.strand (splitInside hs (.inr y.1), y.2) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s₁]
    exact nxt (by rw [(strand_inside hs y.1 y.2).1, hh, hy])
  refine ⟨arcEnd_eq_of_iterate two plain, ?_, by rw [s₁, ht], by rw [s₁, hh]⟩
  classical
  refine (Nat.find_eq_iff _).2 ⟨?_, fun j hj h => h (plain j hj)⟩
  rw [two]
  exact E.not_isPlain_strand _

/-- **Four of the crossings form the word `1 2 1 2`.** -/
theorem isBraidWord : E.IsBraidWord (wordCrossing hs) := by
  have hinj : ∀ i j, wordCrossing hs i = wordCrossing hs j → i = j := fun i j h =>
    Fin.castSucc_injective _ (Sum.inr_injective ((splitInside hs).injective h))
  refine ⟨hinj, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (hinj _ _ h) (by decide)
  · exact (arc_link hs hf (x := (0, true)) (y := (1, true)) (n := 10) (by decide) (by decide)).1
  · exact (arc_link hs hf (x := (1, false)) (y := (2, false)) (n := 11) (by decide) (by decide)).1
  · exact (arc_link hs hf (x := (0, false)) (y := (2, true)) (n := 3) (by decide) (by decide)).1
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (hinj _ _ h) (by decide)
  · exact (arc_link hs hf (x := (1, false)) (y := (2, false)) (n := 11) (by decide) (by decide)).1
  · exact (arc_link hs hf (x := (2, true)) (y := (3, true)) (n := 12) (by decide) (by decide)).1
  · exact (arc_link hs hf (x := (1, true)) (y := (3, false)) (n := 4) (by decide) (by decide)).1

omit hf in
/-- **The nodes of the local model.** -/
theorem modelNode_inside (v : Fin 16) :
    E.modelNode (wordCrossing hs) v =
      intPoint (Lattice.innerNode (origin (nodeCrossing v).castSucc) (nodePlace v)) :=
  (node_inside hs _).1 _

end FloerLinks.ThirdMove
