/-
Straight strands at any marked points of a cut cable give the cable back.
-/
import Canon.Lemmas.FurtherNotions.CutCable.DroppedMarks
import Canon.Lemmas.FurtherNotions.CutCable.PictureComplex

/-!
# Straight strands at any marked points

A cut cable has boxes at any number of marked points.  With straight strands in all of them its
complex is that of the cable: two collections of marked points are parts of a third one, and marked
points with straight strands may be left out.

## Main results

* `FurtherNotions.CutCable.nonempty_iso_straightComplex`: the marked points do not matter.
* `FurtherNotions.CutCable.nonempty_iso_cableComplex_of_marks`: they give the cable back.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD

variable (R : Type) [CommRing R] {P : PD} {o : P.Orientation} {k : ℕ} {e : P.Component ≃ Fin k}
  {n : Fin k → ℕ}

/-- With straight strands in the boxes the places and the number of the marked points do not
matter. -/
theorem nonempty_iso_straightComplex (hn : ∀ i, 0 < n i) {r r' : ℕ} {l : Fin r → ℕ}
    {l' : Fin r' → ℕ} (ov : P.Crossing → Bool)
    (Ω : MarkedPoints o (colourMult e n) l) (Ω' : MarkedPoints o (colourMult e n) l') :
    Nonempty (markedComplex (R := R) Ω ov (fun _ => BddTangleComplex.id) ≅
      markedComplex Ω' ov fun _ => BddTangleComplex.id) := by
  let Ω₁ : MarkedPoints o (colourMult e n)
      (fun j => colourMult e n (bandComponent (Fin.append Ω.1 Ω'.1 j))) :=
    ⟨Fin.append Ω.1 Ω'.1, fun _ => rfl, fun i => by
      obtain ⟨j, hj⟩ := Ω.2.2 i
      exact ⟨Fin.castAdd _ j, by rw [Fin.append_left, hj]⟩⟩
  let I (w : ℕ) : BddTangleComplex R w := BddTangleComplex.id
  have hI (S : Finset (Fin (r + r'))) : keptBoxes I
      (fun j => colourMult e n (bandComponent (Fin.append Ω.1 Ω'.1 j))) S = fun _ => I _ :=
    funext fun _ => ite_self _
  obtain ⟨E₁⟩ := nonempty_iso_markedComplex (Ω := Ω₁) Ω (Fin.strictMono_castAdd _)
    (funext (Fin.append_left _ _)) hn ov I (S := Finset.univ.image (Fin.castAdd _)) (by simp)
  obtain ⟨E₂⟩ := nonempty_iso_markedComplex (Ω := Ω₁) Ω' (Fin.strictMono_natAdd _)
    (funext (Fin.append_right _ _)) hn ov I (S := Finset.univ.image (Fin.natAdd _)) (by simp)
  rw [hI] at E₁ E₂
  exact ⟨E₁.symm ≪≫ E₂⟩

/-- **Straight strands in the boxes at any marked points give the complex of the cable.**  The other
holes of the cut cable are filled with the crossings of the cable. -/
theorem nonempty_iso_cableComplex_of_marks (hn : ∀ i, 0 < n i) {r : ℕ} {l : Fin r → ℕ}
    (Ω : MarkedPoints o (colourMult e n) l) :
    Nonempty (((cutCable e n).1 Ω).aboveComplexOp (isDrawable Ω) (Or.inl rfl)
        (cableHoles R (P.cable (colourMult e n)) l (rel_next_of_stepsByOne (Or.inl rfl) 0) fun j =>
          diagramComplex R (ComplexShape.up ℤ)
            (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id (l j))))
        (boundedAbove_cableHoles R _ l _ fun _ => boundedAbove_diagramComplex R _ _) ≅
      cableComplex R e n (Or.inl rfl)) := by
  have key {r : ℕ} {l : Fin r → ℕ} (Ω : MarkedPoints o (colourMult e n) l) (d : ℤ)
      (hd : (ComplexShape.up ℤ).Rel 0 d) (X) (hX : ∀ i, boundedAbove (X i))
      (h : X = cableHoles R (P.cable (colourMult e n)) l hd fun j => diagramComplex R _
        (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id (l j)))) :
      ((cutCable e n).1 Ω).aboveComplexOp (isDrawable Ω) (Or.inl rfl) X hX =
        markedComplex Ω P.oddOver fun _ => BddTangleComplex.id := by
    obtain rfl : d = 1 := by simpa using hd.symm
    obtain rfl : X = boxedFill (crossingsOf R (colourMult e n) P.oddOver)
        fun j => BddTangleComplex.id := h.trans (funext fun
      | Sum.inl _ => rfl
      | Sum.inr _ => rfl)
    rfl
  have hcut (q : Quotient P.componentSetoid) :
      ∃ d, Quotient.mk P.componentSetoid d = q ∧ o.out d = true := by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    rcases h : o.out d with - | -
    · exact ⟨P.edge d, Sum.inl_injective (P.componentOf_edge d), by simp [o.out_edge, h]⟩
    · exact ⟨d, rfl, h⟩
  choose f hf hf' using hcut
  obtain ⟨E⟩ := nonempty_iso_straightComplex R hn P.oddOver Ω (cutMarks e n hn ⟨f, hf, hf'⟩)
  obtain ⟨F⟩ := nonempty_iso_cableComplex (c := .up ℤ) R e n hn ⟨f, hf, hf'⟩ (Or.inl rfl)
  exact ⟨eqToIso (key Ω _ _ _ _ rfl) ≪≫ E ≪≫ eqToIso (key _ _ _ _ _ rfl).symm ≪≫ F⟩

end FurtherNotions.CutCable
