import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.StrandChords

/-!
# Values of the pairing of Jacobi diagrams along a concatenation of skeletons

A cap over a cup is a circle, and the pairing is then the product of closed diagrams. Two caps
over two cups that join them into one circle: the chord between the caps paired with the chord
between the cups gives two crossing chords. A strand and a cap over a cup and a strand form one
strand, the zigzag.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram SmallDiagram

variable (k : Type*) [CommRing k]

/-- For a cap over a cup the pairing is the product of closed diagrams: the classes of `D` on the
cap and of `E` on the cup go to the product of the classes of `D` and `E` on the Wilson loop. -/
theorem compose_capCup_of_of [Invertible (2 : k)] (D E : TangleDiagram Unit) :
    compose k _ _ _ _ isConcatenation_capCup (of k _ D) (of k _ E)
      = (of k (fun _ : Unit => SiteKind.circle) D : ClosedSpace k) * of k _ E := by
  rw [compose_of_of, ClosedSpace.of_mul_of]
  refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
  cases t
  change (([()].flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
      ++ (([] : List Unit).flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L))
    ++ (((([] : List Unit).flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
      ++ ([()].flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L)) ++ [])
    = (if () = () then (D.legs ()).map Sum.inl else []) ++ (E.legs ()).map Sum.inr
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil,
    List.nil_append, if_true]

/-- The four legs of the chord between two caps and the chord between two cups, in the order in
which they are met along the circle: the first cap, the first cup, the second cap, the second
cup. -/
def capsCupsLeg : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim (fun i => if i = 0 then 0 else 2) (fun i => if i = 0 then 1 else 3)
  invFun j := if j = 0 then Sum.inl 0 else if j = 1 then Sum.inr 0 else
    if j = 2 then Sum.inl 1 else Sum.inr 1
  left_inv := by decide
  right_inv := by decide

/-- The chord between two caps beside the chord between two cups, with the caps and the cups
joined into one circle, is the diagram of two crossing chords. -/
theorem iso_join_beside_chord_crossedChords (κ : Unit → SiteKind) :
    Iso κ (((strandChord (0 : Fin 2) 1).beside (strandChord (0 : Fin 2) 1)).join
        (fun _ : Unit => [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1])
        isConcatenation_capsCups.toIsCutting)
      crossedChords := by
  refine ⟨Equiv.sumEmpty Empty Empty, capsCupsLeg, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · exact SiteKind.SameLegs.of_eq _ rfl

/-- Two caps over two cups: the chord between the caps paired with the chord between the cups is
the diagram of two crossing chords on the Wilson loop. -/
theorem compose_capsCups_chord_chord :
    compose k _ _ _ _ isConcatenation_capsCups (of k _ (strandChord (0 : Fin 2) 1))
        (of k _ (strandChord (0 : Fin 2) 1))
      = of k (fun _ : Unit => SiteKind.circle) crossedChords := by
  rw [compose_of_of]
  exact (of_iso (iso_join_beside_chord_crossedChords _)).symm

/-- The chord between the strand and the cap of the zigzag, with nothing on the cup and the
second strand, is a chord with both legs on the one strand of the zigzag. -/
theorem iso_join_beside_chord_empty (κ : Unit → SiteKind) :
    Iso κ (((strandChord (0 : Fin 2) 1).beside (empty (Fin 2))).join
        (fun _ : Unit => [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1])
        isConcatenation_zigzag.toIsCutting)
      (strandChord () ()) := by
  refine ⟨Equiv.sumEmpty Empty Empty, Equiv.sumEmpty (Fin 2) Empty, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · exact SiteKind.SameLegs.of_eq _ rfl

/-- The zigzag: the chord between the first strand and the cap, paired with the empty diagram on
the cup and the second strand, is the chord with both legs on the one strand. -/
theorem compose_zigzag_chord_empty :
    compose k _ _ _ _ isConcatenation_zigzag (of k _ (strandChord (0 : Fin 2) 1))
        (of k _ (empty (Fin 2)))
      = of k (fun _ : Unit => SiteKind.interval) (strandChord () ()) := by
  rw [compose_of_of]
  exact (of_iso (iso_join_beside_chord_empty _)).symm

end TangleSpace

end Jacobi

end
