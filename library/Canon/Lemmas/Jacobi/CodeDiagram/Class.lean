import Canon.Lemmas.Jacobi.CodeDiagram.Pairing
import Canon.Lemmas.Jacobi.SupportDiagrams

/-!
# The class of a chord diagram on several circles among Jacobi diagrams

The class `Jacobi.SupportSpace.chordClass k D` of a chord diagram `D` on `n` circles in the space
of Jacobi diagrams on `n` circles is the class of the diagram of any Gauss code of `D`
(`Jacobi.SupportSpace.chordClass_mk`), and it lies in the part of degree the number of chords
(`Jacobi.SupportSpace.chordClass_mem_degreePart`).
-/

noncomputable section

namespace Jacobi

open ChordDiagram

variable {n : ℕ}

namespace SupportSpace

variable (k : Type*) [CommRing k]

/-- The class of the diagram of a Gauss code, read from the class of the same diagram on
sites. -/
theorem ofTangle_of_codeTangle {w : Fin n → List ℕ} (hw : IsCode w) :
    ofTangle (closed := fun _ : Fin n => true)
        (TangleSpace.of k (skeletonKinds fun _ : Fin n => true) (codeTangle w hw))
      = of k _ (ListedDiagram.ofCode w hw) :=
  ofTangle_of (k := k) (closed := fun _ : Fin n => true) (codeTangle w hw)

/-- The diagrams of two Gauss codes that differ by rotations of the words and a renaming of the
letters have the same class. -/
theorem of_ofCode_rotate_map {w : Fin n → List ℕ} (hw : IsCode w) (r : Fin n → ℕ) (f : ℕ → ℕ)
    (hv : IsCode fun c => ((w c).rotate (r c)).map f) :
    of k (fun _ : Fin n => true) (ListedDiagram.ofCode _ hv)
      = of k _ (ListedDiagram.ofCode w hw) := by
  rw [← ofTangle_of_codeTangle k hv, ← ofTangle_of_codeTangle k hw]
  exact congrArg _ (of_codeTangle_rotate_map k hw r f hv)

/-- The class of the chord diagram of a Gauss code is the class of the diagram of the code. -/
theorem chordClass_mk {w : Fin n → List ℕ} (hw : IsCode w) :
    chordClass k (OnCircles.mk w hw) = of k _ (ListedDiagram.ofCode w hw) := by
  unfold chordClass
  rw [OnCircles.lift_mk _ (fun w r hw => ?_) (fun w g hw hg => ?_) hw, dif_pos hw]
  · have hv : IsCode fun c => ((w c).rotate (r c)).map id := by
      simpa using hw.rotate r
    have h := of_ofCode_rotate_map k hw r id hv
    rw [dif_pos (hw.rotate r), dif_pos hw, ← h]
    simp only [List.map_id]
  · have hv : IsCode fun c => ((w c).rotate 0).map g := by
      simpa using hw.map g hg
    have h := of_ofCode_rotate_map k hw (fun _ => 0) g hv
    rw [dif_pos (hw.map g hg), dif_pos hw, ← h]
    simp only [List.rotate_zero]

/-- The class of the chord diagram without chords is the class of the empty diagram. -/
theorem chordClass_empty :
    chordClass k (OnCircles.mk (fun _ : Fin n => ([] : List ℕ)) isCode_empty)
      = of k _ (ListedDiagram.empty (Fin n)) := by
  rw [chordClass_mk]
  have hL : IsEmpty (Σ c : Fin n, Fin ((fun _ : Fin n => ([] : List ℕ)) c).length) :=
    ⟨fun p => p.2.elim0⟩
  refine (of_iso (k := k) (closed := fun _ : Fin n => true)
    (D := ListedDiagram.ofCode (fun _ : Fin n => ([] : List ℕ)) isCode_empty)
    (E := ListedDiagram.empty (Fin n))
    ⟨Equiv.equivEmpty (Fin 0), @Equiv.equivEmpty _ hL, ?_, fun x => ?_⟩).symm
  · ext a
    rcases a with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  · simp only [if_true]
    change ([] : List Empty).IsRotated ((codePlaces (fun _ : Fin n => ([] : List ℕ)) x).map _)
    have : codePlaces (fun _ : Fin n => ([] : List ℕ)) x = [] := rfl
    rw [this]
    exact List.IsRotated.refl _

/-- The degree of the diagram of a Gauss code is half the total length of the code. -/
theorem degree_ofCode {w : Fin n → List ℕ} (hw : IsCode w) :
    (ListedDiagram.ofCode w hw).degree = (∑ c, (w c).length) / 2 := by
  change (Fintype.card (Fin 0) + Fintype.card (Σ c : Fin n, Fin (w c).length)) / 2 = _
  rw [Fintype.card_fin, zero_add, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- The class of a chord diagram lies in the part of degree the number of its chords. -/
theorem chordClass_mem_degreePart (D : OnCircles n) :
    chordClass k D ∈ degreePart k (fun _ : Fin n => true) D.order := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [chordClass_mk, OnCircles.order_mk, ← degree_ofCode hw]
  exact of_mem_degreePart _

end SupportSpace

end Jacobi

end
