/-
The circle without crossings and the curl have homotopy equivalent complexes.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DrawnCurves
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.SameCode

/-!
# The complexes of a circle without crossings

All diagrams of one circle without crossings have homotopy equivalent complexes, and by the first
Reidemeister move the drawn curl has that complex too.

## Main definition and results

* `FoamCat.IsPlainCircle D`: one circle without crossings.
* `FoamCat.IsPlainCircle.gradedHomotopyEquivalent`: two circles have equivalent complexes.
* `FoamCat.IsPlainCircle.gradedHomotopyEquivalent_curl`: so have a circle and the curl.
-/

open GlFoam

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A relation of each number with the next one leads everywhere round a circle. -/
private theorem reflTransGen_fin {m : ℕ} {r : Fin (m + 1) → Fin (m + 1) → Prop}
    (h : ∀ e, r e (e + 1)) (e e' : Fin (m + 1)) : Relation.ReflTransGen r e e' := by
  have key : ∀ k : ℕ, Relation.ReflTransGen r e (e + Fin.ofNat (m + 1) k) := fun k => by
    induction k with
    | zero => exact (add_zero e).symm ▸ .refl
    | succ k ih =>
      refine ih.tail ?_
      convert h _ using 1
      rw [add_assoc]
      exact congrArg (e + ·) (Fin.ext (by simp [Fin.val_add]))
  simpa using key (e' - e).val

/-- The diagram `D` is one circle without crossings, of colour one. -/
structure IsPlainCircle (D : DrawnDiagram) : Prop where
  numCrossings : D.numCrossings = 0
  colour : ∀ e, D.colour e = 1
  reaches : ∀ e e', Relation.ReflTransGen D.Follows e e'
  nonempty : Nonempty (Fin D.numEdges)

namespace IsPlainCircle

variable {D : DrawnDiagram}

/-- The circle is the only component. -/
theorem nonempty_unique (h : IsPlainCircle D) : Nonempty (Unique D.PlainLoop) := by
  have : IsEmpty (Fin D.numCrossings) := by rw [h.numCrossings]; infer_instance
  obtain ⟨e⟩ := h.nonempty
  have hu : ∀ e, {x | Relation.ReflTransGen D.Follows e x} = Set.univ := fun e =>
    Set.eq_univ_of_forall (h.reaches e)
  exact ⟨⟨⟨⟨Set.univ, e, (hu e).symm, fun _ _ c => isEmptyElim c⟩⟩,
    fun ⟨S, e, hS, _⟩ => Subtype.ext (hS.trans (hu e))⟩⟩

theorem diamond : IsPlainCircle (DrawnCurves.diamond true 1 one_pos) :=
  ⟨rfl, fun _ => rfl, reflTransGen_fin fun _ => rfl, ⟨0⟩⟩

/-- Two circles have equivalent complexes. -/
theorem gradedHomotopyEquivalent (h : IsPlainCircle D) {D' : DrawnDiagram} (h' : IsPlainCircle D')
    (N : ℕ) : D.GradedHomotopyEquivalent N ℤ D' := by
  have e : IsEmpty (Fin D.numCrossings) := by rw [h.numCrossings]; infer_instance
  have e' : IsEmpty (Fin D'.numCrossings) := by rw [h'.numCrossings]; infer_instance
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := And.intro h.nonempty_unique h'.nonempty_unique
  exact DrawnDiagram.CodeMatch.gradedHomotopyEquivalent_of_one ⟨Equiv.equivOfIsEmpty _ _,
    fun c => isEmptyElim c, fun x => isEmptyElim x.1, Equiv.ofUnique _ _⟩ h.colour h'.colour N

end IsPlainCircle

section Curl

open GlFoam.DrawnDiagram

/-- The segments of the curl follow each other in their order. -/
private theorem follows_curl (e : Fin 6) : (Witness.curl true 1 one_pos).Follows e (e + 1) := by
  fin_cases e <;> simp [Follows]

/-- The segments of the curl at its crossing. -/
private theorem strand_curl (l : Bool) :
    (Witness.curl true 1 one_pos).strand (0, l) = bif l then 0 else 3 := by
  have h : (Witness.curl true 1 one_pos).IsPositive 0 := by simp [IsPositive, det2]
  cases l <;> simp [strand, leftStrand, rightStrand, h]

/-- The arcs of the curl lead from each of the two segments at its crossing to the other. -/
private theorem arcEnd_curl (l : Bool) :
    (Witness.curl true 1 one_pos).arcEnd (0, l) = (0, !l) := by
  have hp : ∀ e : Fin 6, e ≠ 0 → e ≠ 3 → (Witness.curl true 1 one_pos).IsPlain e ∧
      (Witness.curl true 1 one_pos).Follows e (e + 1) := fun e h h' =>
    ⟨by simp [IsPlain, h.symm, h'.symm], follows_curl e⟩
  refine strand_injective _ (((arcTo_iff _ _ _).1 ⟨not_isPlain_strand _ _, ?_⟩).symm)
  rw [strand_curl, strand_curl]
  cases l
  · exact ⟨_, follows_curl 3, .tail (.single (hp 4 (by decide) (by decide)))
      (hp 5 (by decide) (by decide))⟩
  · exact ⟨_, follows_curl 0, .tail (.single (hp 1 (by decide) (by decide)))
      (hp 2 (by decide) (by decide))⟩

/-- A circle is the curl without its crossing. -/
private theorem nonempty_curlMatch {D : DrawnDiagram} (h : IsPlainCircle D) :
    Nonempty (CurlMatch D (Witness.curl true 1 one_pos)) := by
  have hc : ∀ x y : Fin 1 × Bool, (Witness.curl true 1 one_pos).arcPerm.SameCycle x y := by
    rintro ⟨c, l⟩ ⟨c', l'⟩
    obtain ⟨rfl, rfl⟩ := And.intro (Subsingleton.elim c 0) (Subsingleton.elim c' 0)
    by_cases h : l' = l
    · exact h ▸ .refl _ _
    · exact ⟨1, (arcEnd_curl l).trans (by rw [Bool.eq_not_of_ne h])⟩
  have h1 : IsEmpty (Witness.curl true 1 one_pos).PlainLoop := ⟨fun ⟨S, e, hS, hp⟩ => by
    refine (Witness.curl true 1 one_pos).not_isPlain_strand (0, true) (hp _ ?_)
    rw [hS]
    exact reflTransGen_fin follows_curl _ _⟩
  have h0 : IsEmpty (Fin D.numCrossings) := by rw [h.numCrossings]; infer_instance
  obtain ⟨h2⟩ := h.nonempty_unique
  let h3 : Unique (cyclesWithin (Witness.curl true 1 one_pos).arcPerm
      {x | x.1 ∈ ({0} : Set (Fin 1))}) :=
    ⟨⟨⟨Set.univ, (0, true), (Set.eq_univ_of_forall (hc _)).symm, fun x _ => Subsingleton.elim _ _⟩⟩,
      fun ⟨S, x, hS, _⟩ => Subtype.ext (hS.trans (Set.eq_univ_of_forall (hc x)))⟩
  have h4 : IsEmpty {c : Fin 1 // c ∉ ({0} : Set (Fin 1))} :=
    ⟨fun c => c.2 (Subsingleton.elim _ _)⟩
  exact ⟨0, true, arcEnd_curl false, Equiv.equivOfIsEmpty _ _, fun c => isEmptyElim c,
    fun x => isEmptyElim x.1, (Equiv.ofUnique _ _).trans (Equiv.emptySum _ _).symm⟩

/-- **The first move**: a circle and the curl have homotopy equivalent complexes. -/
theorem IsPlainCircle.gradedHomotopyEquivalent_curl {D : DrawnDiagram} (h : IsPlainCircle D)
    {N : ℕ} (hN : 2 ≤ N) : GradedHomotopyEquivalent N ℤ D (Witness.curl true 1 one_pos) := by
  obtain ⟨m⟩ := nonempty_curlMatch h
  exact m.gradedHomotopyEquivalent h.colour (fun _ => rfl) hN

end Curl

end FoamCat

end
