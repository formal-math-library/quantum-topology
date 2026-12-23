/-
A row of clasps between two diagrams.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.StandardPlaces

/-!
# A row of clasps between two diagrams

When a row of clasps stands on a diagram and below another one, its arcs and the arcs that it meets
close up to circles, two for each clasp.  The components of the stack are listed here by the pieces
of the three diagrams of which they consist.

## Main definitions

* `FurtherTheory.CylinderValues.lowerLists`, `FurtherTheory.CylinderValues.upperLists`: the pieces
  of the components.

## Main results

* `FurtherTheory.CylinderValues.exists_stack_of_linkage`.
* `FurtherTheory.CylinderValues.exists_stack_claspRow`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations FiniteTypeFoundations.QTangleDecomposition CompositeKernel Jacobi

/-- **A stack with given components**: two diagrams that fit stand above each other, and the pieces
of the components can be prescribed. -/
theorem exists_stack_of_linkage {X Y Z : Type} {A : QTangleDecomposition Y}
    {B : QTangleDecomposition Z} (hm : A.bottom = B.top) {closed : X → Bool} {c : X → List (Y ⊕ Z)}
    (hL : Linkage A B closed c) : ∃ D : QTangleDecomposition X, D.IsStack A B c ∧
      D.slabWord = B.slabWord ++ A.slabWord ∧ D.closed = closed ∧ ∀ x, closed x = false →
        D.entryPlace x = Sum.elim A.entryPlace B.entryPlace ((c x).head (hL.ne_nil x)) ∧
        D.exitPlace x = Sum.elim A.exitPlace B.exitPlace ((c x).getLast (hL.ne_nil x)) := by
  obtain ⟨n, E, c', hE, hw, -, -⟩ := exists_stack A B hm
  obtain ⟨π, hπ, hπ'⟩ := hE.exists_pieces hL
  refine ⟨E.renamed π.symm, ?_, hw, funext fun x => (hπ' x).1, fun x hx => ?_⟩
  · have h := hπ.renamed π.symm
    simpa only [Equiv.symm_symm, Equiv.symm_apply_apply] using h
  · obtain ⟨h1, h2⟩ := (hπ' x).2 hx
    have h := E.renamed_places π.symm (π x)
    rw [Equiv.symm_apply_apply] at h
    exact ⟨h.1.trans h1, h.2.trans h2⟩

variable {g f h k l : ℕ}

/-- The components of the stack of a row of clasps on a lower diagram. -/
def lowerLists :
    (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k)) :=
  Sum.elim
    (Sum.elim (fun i => [.inl (.inl i)]) fun i => [.inr (.inl (.inl i)), .inl (.inr i)])
    (Sum.elim (fun j => [.inr (.inl (.inr j))]) fun a => [.inr (.inr a)])

/-- The components of the stack of an upper diagram on a row of clasps and a lower diagram. -/
def upperLists : Components g f h (Fin k) (Fin l) →
    List ((ArcIndex h g ⊕ Fin l) ⊕ ((Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k))) :=
  Sum.elim (Sum.elim (fun i => [.inl (.inl (.inl i))]) fun j => [.inr (.inr (.inl j))])
    (Sum.elim
      (fun p => if p.1 = 0 then [.inl (.inl (.inr p.2)), .inr (.inl (.inl p.2))]
        else [.inr (.inl (.inr p.2))])
      (Sum.elim (fun a => [.inr (.inr (.inr a))]) fun b => [.inl (.inr b)]))

/-- Lists without repetitions in which every piece has one owner cut the components into pieces. -/
theorem isCutting_of_owner {X Y : Type} {c : X → List Y} (own : Y → X) (hn : ∀ x, (c x).Nodup)
    (h : ∀ x, ∀ y ∈ c x, own y = x) (h' : ∀ y, y ∈ c (own y)) : IsCutting c :=
  ⟨hn, fun x x' hne y hy hy' => hne ((h x y hy).symm.trans (h x' y hy')), fun y => ⟨own y, h' y⟩⟩

/-- The lower lists contain every piece once. -/
theorem isCutting_lowerLists : IsCutting (lowerLists (g := g) (f := f) (k := k)) := by
  refine isCutting_of_owner (Sum.elim Sum.inl
    (Sum.elim (Sum.elim (fun i => .inl (.inr i)) fun j => .inr (.inl j)) fun a => .inr (.inr a)))
    ?_ ?_ ?_
  · rintro ((i | i) | (j | a)) <;> simp [lowerLists]
  · rintro ((i | i) | (j | a)) <;> simp [lowerLists]
  · rintro ((i | i) | ((i | j) | a)) <;> simp [lowerLists]

/-- The upper lists contain every piece once. -/
theorem isCutting_upperLists :
    IsCutting (upperLists (g := g) (f := f) (h := h) (k := k) (l := l)) := by
  refine isCutting_of_owner (Sum.elim
    (Sum.elim (Sum.elim (fun i => .inl (.inl i)) fun i => .inr (.inl (0, i)))
      fun b => .inr (.inr (.inr b)))
    (Sum.elim (Sum.elim (fun i => .inr (.inl (0, i))) fun i => .inr (.inl (1, i)))
      (Sum.elim (fun j => .inl (.inr j)) fun a => .inr (.inr (.inl a))))) ?_ ?_ ?_
  · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
      simp [upperLists]
  · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
      simp [upperLists]
  · rintro (((i | i) | b) | ((i | i) | (j | a))) <;> simp [upperLists]

/-- **A row of clasps between two diagrams**: the stack has the standard places, its word is that of
the three diagrams one after the other, and its components consist of the listed pieces. -/
theorem exists_stack_claspRow {DN : QTangleDecomposition (ArcIndex h g ⊕ Fin l)}
    {DT : QTangleDecomposition (ArcIndex g g)} {DM : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hN : HasStandardPlaces DN) (hTc : ∀ a, DT.closed a = false)
    (hTi : ∀ a, DT.entryPlace a = endPlace a false) (hTo : ∀ a, DT.exitPlace a = endPlace a true)
    (hM : HasStandardPlaces DM) (hNT : DN.bottom = DT.top) (hTM : DT.bottom = DM.top) {n : ℕ}
    (e : Fin n ≃ (Fin 2 × Fin g) ⊕ (Fin k ⊕ Fin l)) :
    ∃ (D : QTangleDecomposition (ArcIndex h f ⊕ Fin n))
      (D₂ : QTangleDecomposition ((Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k)))
      (c : ArcIndex h f ⊕ Fin n →
        List ((ArcIndex h g ⊕ Fin l) ⊕ ((Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k))))
      (c₂ : (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k))),
      HasStandardPlaces D ∧ D.slabWord = DM.slabWord ++ DT.slabWord ++ DN.slabWord ∧
      D.IsStack DN D₂ c ∧ D₂.IsStack DT DM c₂ ∧
      ∀ y, composePieces c (keepLeftPieces (ArcIndex h g ⊕ Fin l) c₂)
        (Sum.map id e.symm y) = pieces y := by
  obtain ⟨hMc, hMi, hMo⟩ := hM
  obtain ⟨hNc, hNi, hNo⟩ := hN
  have hL : Linkage DT DM (Sum.elim (Sum.elim (fun _ => false) fun _ => true)
      (Sum.elim (fun _ => false) fun _ => true)) lowerLists := by
    refine ⟨⟨isCutting_lowerLists, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro ((i | i) | (j | a)) <;> simp [lowerLists, skeletonKinds, hTc, hMc]
    · rintro ((i | i) | (j | a)) <;> simp [lowerLists]
    · rintro ((i | i) | (j | a)) <;> simp [lowerLists, Link, hTc, hMc, hTi, hMo, endPlace]
    · rintro ((i | i) | (j | a)) hw <;> simp at hw <;>
        simp [lowerLists, StartsOutside, EndsOutside, hTc, hMc, hTi, hTo, hMi, hMo, endPlace]
    · rintro ((i | i) | (j | a)) hw <;> simp at hw
      · exact Or.inr (by simp [lowerLists, Link, hTc, hMc, hTo, hMi, endPlace])
      · exact Or.inl ⟨_, rfl, hMc _⟩
  obtain ⟨D₂, hs₂, hw₂, hc₂, hp₂⟩ := exists_stack_of_linkage hTM hL
  have hL' : Linkage DN D₂ (Sum.isRight : Components g f h (Fin k) (Fin l) → Bool) upperLists := by
    have hpT : ∀ i, D₂.entryPlace (.inl (.inl i)) = endPlace (g := g) (f := g) (.inl i) false ∧
        D₂.exitPlace (.inl (.inl i)) = endPlace (g := g) (f := g) (.inl i) true := fun i => by
      simpa [lowerLists, hTi, hTo] using hp₂ (.inl (.inl i)) rfl
    have hpM : ∀ j, D₂.entryPlace (.inr (.inl j)) = endPlace (g := g) (f := f) (.inr j) false ∧
        D₂.exitPlace (.inr (.inl j)) = endPlace (g := g) (f := f) (.inr j) true := fun j => by
      simpa [lowerLists, hMi, hMo] using hp₂ (.inr (.inl j)) rfl
    refine ⟨⟨isCutting_upperLists, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
        simp [upperLists, skeletonKinds, hNc, hc₂]
    · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
        simp [upperLists]
    · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
        simp [upperLists, Link, hNc, hc₂, hNo, hpT, endPlace]
    · rintro ((i | j) | x) hw <;> simp at hw <;>
        simp [upperLists, StartsOutside, EndsOutside, hNc, hc₂, hNi, hNo, hpM, endPlace]
    · rintro (x | (⟨p, i⟩ | (a | b))) hw <;> simp at hw
      · fin_cases p
        · exact Or.inr (by simp [upperLists, Link, hNc, hc₂, hNi, hpT, endPlace])
        · exact Or.inl ⟨_, rfl, by simp [hc₂]⟩
      · exact Or.inl ⟨_, rfl, by simp [hc₂]⟩
      · exact Or.inl ⟨_, rfl, hNc _⟩
  obtain ⟨D, hs, hw, hc, hp⟩ := exists_stack_of_linkage (hNT.trans hs₂.top.symm) hL'
  let ξ : Components g f h (Fin k) (Fin l) ≃ ArcIndex h f ⊕ Fin n :=
    Equiv.sumCongr (Equiv.refl _) e.symm
  have hξ : ∀ y, Sum.map id e.symm y = ξ y := fun y => rfl
  refine ⟨D.renamed ξ, D₂, fun x => upperLists (ξ.symm x), lowerLists, ⟨fun x => ?_, fun i => ?_,
    fun i => ?_⟩, hw.trans (congrArg (· ++ DN.slabWord) hw₂), hs.renamed ξ, hs₂, fun y => ?_⟩
  · change D.closed (ξ.symm x) = _
    rw [hc]
    rcases x with x | x <;> rfl
  · refine (D.renamed_places ξ (.inl i)).1.trans ((hp _ rfl).1.trans ?_)
    rcases i with i | i
    · exact hNi (.inl i)
    · exact (hp₂ (.inr (.inl i)) rfl).1.trans (hMi (.inr i))
  · refine (D.renamed_places ξ (.inl i)).2.trans ((hp _ rfl).2.trans ?_)
    rcases i with i | i
    · exact hNo (.inl i)
    · exact (hp₂ (.inr (.inl i)) rfl).2.trans (hMo (.inr i))
  · rw [composePieces, hξ]
    simp only [Equiv.symm_apply_apply]
    rcases y with (i | j) | (⟨p, i⟩ | (a | b)) <;> [skip; skip; fin_cases p; skip; skip] <;>
      simp [upperLists, pieces, keptPiece, middlePiece, outerEnd, claspEnd, keepLeftPieces,
        lowerLists]

end FurtherTheory.CylinderValues

end
