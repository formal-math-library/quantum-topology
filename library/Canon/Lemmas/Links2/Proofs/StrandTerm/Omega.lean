/-
The chord between two strands, as a Jacobi diagram, is the element `Ω_ij`.
-/
import Canon.Aarhus.Proofs.RationalSurgery.HopfValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Jacobi.Ring.BaseSeries
import Canon.Lemmas.Jacobi.StrandResolution.Algebra
import Canon.Lemmas.Jacobi.Strands.Symmetry.HalfTurn
import Canon.StrandChord.Omega

/-!
# The chord between two strands

`Aarhus.strandTerm i j` is the class of the Jacobi diagram on `m` strands with no trivalent vertex
and one chord, which joins the strands `i` and `j`.  The official notion is the element `Ω_ij`,
`StrandChord.LinesAlgebra.omega`, of the algebra of chord diagrams on `m` lines.  The two algebras
are isomorphic by `Jacobi.StrandResolution.downAlgEquiv`, which reads a chord diagram as a Jacobi
diagram.

## Main results

* `Published2.Links.StrandTerm.downAlgEquiv_omega`: the isomorphism carries `Ω_ij` to
  `Aarhus.strandTerm i j`, for all `i` and `j`, also for `i = j`.
-/

open StrandChord Jacobi Jacobi.StrandResolution FiniteTypeFoundations

namespace Published2.Links.StrandTerm

variable {X : Type} [DecidableEq X]

/-- The chord between two strands does not change when all strands are turned. -/
theorem glue_turnAll_chord (i j : X) :
    (Diagram.chord i j).glue (fun x : X => (x, 0)) (fun _ => true) = Diagram.chord i j := by
  rcases eq_or_ne i j with rfl | h
  · exact Diagram.glue_turnAll_chord_self i
  · exact Diagram.glue_turnAll_chord h

/-- The chord diagram with one chord, read as a Jacobi diagram, is the chord between the strands. -/
theorem iso_chordTangle_chord (i j : X) (κ : X → SiteKind) :
    TangleDiagram.Iso κ (SmallDiagram.strandChord i j) (chordTangle (Diagram.chord i j)) := by
  let key : Fin 2 → X × ℕ := ![(i, 0), (j, 1)]
  have hkey : Function.Injective key := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [key]
  have hτ : Function.Involutive (Equiv.swap (0 : Fin 2) 1) := Equiv.swap_apply_self _ _
  have hτ' : ∀ l, Equiv.swap (0 : Fin 2) 1 l ≠ l := by decide
  have hval : Raw.IsValid ({s((i, 0), (j, 1))} : Finset (Sym2 (X × ℕ))) :=
    Raw.isValid_singleton (by simp)
  have e := chordTangle_ofRaw_iso (key := key) hτ hτ' hkey hval
    (fun a => by fin_cases a <;> simp [key, Sym2.eq_swap])
    (fun z hz => by
      obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
      rw [Finset.mem_singleton.mp hc, Sym2.mem_iff] at hzc
      rcases hzc with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]) κ
  refine TangleDiagram.Iso.trans (TangleDiagram.Iso.of_pair (D := SmallDiagram.strandChord i j)
    (E := placedTangle key _ hτ hτ') (Equiv.equivOfIsEmpty Empty (Fin 0)) (Equiv.refl (Fin 2))
    ?_ fun s => ?_) e
  · rintro (⟨v, _⟩ | (l : Fin 2))
    · exact v.elim
    · fin_cases l <;> rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    change sortByHeight key s =
      ((if s = i then [(0 : Fin 2)] else []) ++ (if s = j then [1] else [])).map id
    rw [List.map_id]
    refine eq_of_increasing (key := key) (pairwise_sortByHeight hkey s) ?_ fun a => ?_
    · split_ifs <;> simp [key]
    · rw [mem_sortByHeight]
      fin_cases a <;> simp [key, eq_comm]

variable (k : Type*) [CommRing k] [Fintype X]

/-- The isomorphism of the algebras of diagrams on strands carries the chord diagram with one
chord between `i` and `j` to the Jacobi diagram with that chord. -/
theorem downAlgEquiv_chord (i j : X) :
    downAlgEquiv k X (ChordAlgebra.of k X (Diagram.chord i j)) =
      TangleSpace.of k (fun _ : X => SiteKind.interval) (SmallDiagram.strandChord i j) := by
  change downEquiv k X _ = _
  rw [downEquiv_apply, turnAll_of, glue_turnAll_chord, chordsToJacobi_of]
  exact TangleSpace.of_iso (k := k) (iso_chordTangle_chord i j _)

/-- **The chord between two strands is `Ω_ij`**: the isomorphism from the algebra of chord diagrams
on `m` lines to the algebra of Jacobi diagrams on `m` strands carries the official `Ω_ij` to
`Aarhus.strandTerm i j`, for all strands `i` and `j`, equal ones included. -/
theorem downAlgEquiv_omega {m : ℕ} (i j : Fin m) :
    downAlgEquiv ℂ (Fin m) (LinesAlgebra.omega ℂ i j) = Aarhus.strandTerm i j :=
  downAlgEquiv_chord ℂ i j

end Published2.Links.StrandTerm
