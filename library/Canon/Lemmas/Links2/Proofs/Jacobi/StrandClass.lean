/-
The classes of chord diagrams on strands and the official ones.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Algebra
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Turn
import Canon.Published2.ChordsAsJacobi

/-!
# Chord diagrams on strands as Jacobi diagrams

Both `SkeinStructure.LoopExpansion.strandClass` and the official
`Published2.ChordsAsJacobi.spaceMap` read a chord diagram on strands as a Jacobi diagram without
trivalent vertices. The first one runs down the strands, the official one runs up. So they agree
after all strands are turned upside down.

## Main statements

* `Published2.Links.Jacobi.diagramClass_eq`: the classes of a chord diagram.
* `Published2.Links.Jacobi.strandClass_eq_spaceMap`: the linear maps.
-/

noncomputable section

open Jacobi Jacobi.StrandResolution StrandChord SkeinStructure.LoopExpansion

namespace Published2.Links.Jacobi

variable (k : Type*) [CommRing k] {X : Type} [DecidableEq X]

/-- A chord diagram turned upside down and then read down the strands is the chord diagram read up
the strands. -/
theorem diagramClass_glue (κ : X → SiteKind) (D : StrandChord.Diagram X) :
    diagramClass k κ (D.glue (fun x => (x, 0)) fun _ => true) =
      TangleSpace.of k κ (ChordsAsJacobi.diagram D) := by
  have hv : Raw.IsValid (D.chords.image (Sym2.map (StrandChord.Diagram.gluePt (fun a : X => (a, 0))
      (fun _ => true) (2 * D.degree)))) :=
    D.isValid_chords.image fun x hx y hy h =>
      StrandChord.Diagram.gluePt_injOn piece_injective _
        (height_lt_two_mul_degree D ⟨x, hx⟩) (height_lt_two_mul_degree D ⟨y, hy⟩) h
  rw [diagramClass, StrandChord.Diagram.glue, chordTangleClass_ofRaw hv,
    chordTangleClass_eq hv
      (τ := FiniteTypeFoundations.partner (T := D.chords))
      (hτ := FiniteTypeFoundations.partner_involutive D.isValid_chords)
      (hτ' := FiniteTypeFoundations.partner_ne D.isValid_chords)
      (pos := turnPoint (fun _ => true) D)
      (hpos := turnPoint_injective _ D)
      (fun z => Finset.mem_image.2
        ⟨_, FiniteTypeFoundations.mk_partner_mem z, Sym2.map_mk _ _ _⟩)
      (fun z hz => by
        rw [Raw.points_image] at hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨⟨y, hy⟩, rfl⟩)]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl (Fin 0)) (Equiv.refl _)
    ?_ fun t => SiteKind.SameLegs.of_eq _ (Eq.trans ?_ (List.map_id _).symm))
  · rintro (⟨v, -⟩ | l)
    · exact v.elim0
    · rfl
  · refine (IsStrandList.unique (pos := turnPoint (fun _ => true) D) (i := t) ?_
      (isStrandList_strandList _ (turnPoint_injective _ D) t)).symm
    refine ⟨fun a => (FiniteTypeFoundations.mem_sortByHeight _).trans Iff.rfl, ?_⟩
    refine (FiniteTypeFoundations.pairwise_sortByHeight Subtype.val_injective t).imp_of_mem
      fun {a b} ha hb hab => ?_
    replace ha : a.1.1 = t := (FiniteTypeFoundations.mem_sortByHeight _).1 ha
    replace hb : b.1.1 = t := (FiniteTypeFoundations.mem_sortByHeight _).1 hb
    refine (StrandChord.Diagram.gluePt_lt_iff (fun u v e => congrArg Prod.fst e) _
      (height_lt_two_mul_degree D b) (height_lt_two_mul_degree D a) (hb.trans ha.symm)).2 ?_
    simpa [ha, hb] using hab

/-- **The maps agree** on the chord diagrams on strands modulo the four-term relations, if the
strands are turned upside down: `SkeinStructure.LoopExpansion.strandClass` is the official map after
the involution `Jacobi.StrandResolution.turnAll`, for every choice of the strands that are closed to
circles. -/
theorem strandClass_eq_spaceMap (closed : X → Bool) (x : ChordAlgebra k X) :
    strandClass k (skeletonKinds closed)
        (FiniteTypeFoundations.skeletonKinds_interval_or_circle closed) x =
      ChordsAsJacobi.spaceMap k closed (turnAll x) := by
  conv_lhs => rw [← turnAll_turnAll x]
  generalize turnAll x = y
  induction y using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    rw [map_smul, map_smul, map_smul, turnAll_of, strandClass_of, diagramClass_glue]
    exact congrArg _ (FiniteTypeFoundations.chordsToJacobi_of k closed D).symm

/-- **The classes agree**: the class of a chord diagram on strands in the proofs is the official
class of the diagram turned upside down. -/
theorem diagramClass_eq (closed : X → Bool) (D : StrandChord.Diagram X) :
    diagramClass k (skeletonKinds closed) D =
      ChordsAsJacobi.diagramClass k closed (D.glue (fun x => (x, 0)) fun _ => true) := by
  have h := strandClass_eq_spaceMap k closed (ChordAlgebra.of k X D)
  rw [strandClass_of, turnAll_of] at h
  exact h.trans (FiniteTypeFoundations.chordsToJacobi_of k closed _)

omit [DecidableEq X] in
/-- The skeletons of intervals and circles are those of the official map. -/
theorem exists_eq_skeletonKinds {κ : X → SiteKind}
    (h : ∀ x, κ x = SiteKind.interval ∨ κ x = SiteKind.circle) :
    ∃ closed : X → Bool, κ = skeletonKinds closed := by
  classical
  refine ⟨fun x => κ x = SiteKind.circle, funext fun x => ?_⟩
  rcases h x with h | h <;> simp [skeletonKinds, h]

end Published2.Links.Jacobi
