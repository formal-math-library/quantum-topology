import Canon.Aarhus.Proofs.RationalSurgery.ChainClosure
import Canon.Kontsevich.LoopExpansion.Proofs.OpenHopf
import Canon.Lemmas.SharedLemmasB.ChordCodes
import Canon.Lemmas.SharedLemmasB.LinearChords.FourTerm
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedReads
import Canon.Topology.Knot.FiniteType.ChordDiagram.Long

/-!
# Closing a strand of chord diagrams and of Jacobi diagrams

`Aarhus.closeCircles m` closes the `m` strands of Jacobi diagrams to circles.  A long chord diagram
is a Jacobi diagram on one strand without trivalent vertices, and a chord diagram on a circle is one
on a circle.  On the classes of these diagrams the closing of one strand is the official closure
map `LinearChordDiagram.closeUp` of chord diagrams modulo the four-term relations.

## Main results

* `Published3.Links.ClosingStrands.closeCircles_onStrand`: the two maps agree.
-/

noncomputable section

namespace Published3.Links.ClosingStrands

open Jacobi SharedLemmasB.ChordCodes SharedLemmasB.LinearChords FiniteTypeFoundations StrandChord

/-- The legs of the Jacobi diagram of a long chord diagram, each named by the first end point of its
chord. -/
def name (D : LinearChordDiagram) (z : (chordTangle (toStrand D)).L) : ℕ :=
  min z.1.2 (D.pair z.1.2)

/-- An end point of a long chord diagram lies below twice the number of its chords. -/
theorem snd_lt {D : LinearChordDiagram} {z : Fin 1 × ℕ} (h : z ∈ Raw.points (toStrand D).chords) :
    z.2 < 2 * D.degree := by
  rw [chords_toStrand, mem_points_drawn] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact hi

/-- The chords of a long chord diagram join the end points that it pairs. -/
theorem mem_chords_iff {D : LinearChordDiagram} {x y : Fin 1 × ℕ}
    (h : x ∈ Raw.points (toStrand D).chords) :
    s(x, y) ∈ (toStrand D).chords ↔ y.2 = D.pair x.2 := by
  have hx := snd_lt h
  have e : ∀ z : Fin 1 × ℕ, z = (0, z.2) := fun z => Prod.ext (Subsingleton.elim _ _) rfl
  rw [chords_toStrand, e x, e y, mem_drawn_iff]
  exact ⟨fun h => h.2.symm, fun h => ⟨hx, h.symm⟩⟩

/-- Two legs have the same name exactly when they are the ends of one chord. -/
theorem isChordNaming_name (D : LinearChordDiagram) :
    Aarhus.IsChordNaming (chordTangle (toStrand D)) (name D) := by
  intro l l' hne
  change {z // z ∈ Raw.points (toStrand D).chords} at l l'
  have h1 : l'.1.2 ≠ l.1.2 := fun h => hne (Subtype.ext (Prod.ext (Subsingleton.elim _ _) h.symm))
  have h2 := mem_chords_iff (y := l'.1) l.2
  refine (D.isNaming_min _ (snd_lt l.2) _ (snd_lt l'.2)).trans ⟨fun h => ?_, fun h => .inr ?_⟩
  · show (Sum.inr (partner l) : (Fin 0 × Fin 3) ⊕ _) = Sum.inr l'
    rw [partner_eq (toStrand D).isValid_chords (h2.2 (h.resolve_left h1))]
  · have h' : (Sum.inr (partner l) : (Fin 0 × Fin 3) ⊕ _) = Sum.inr l' := h
    exact h2.1 (Sum.inr_injective h' ▸ mk_partner_mem l)

/-- The names along the strand are the Gauss code of the diagram. -/
theorem map_name_legs (D : LinearChordDiagram) :
    (fun i => ((chordTangle (toStrand D)).legs i).map (name D)) =
      D.namedWord fun j => min j (D.pair j) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  show (sortByHeight (fun z : {z // z ∈ Raw.points (toStrand D).chords} => z.1) 0).map
    ((fun z : Fin 1 × ℕ => min z.2 (D.pair z.2)) ∘ Subtype.val) = _
  rw [← List.map_map, map_val_sortByHeight, List.map_map, count_toStrand]
  rfl

/-- The class of the Gauss code of a long chord diagram on a circle is that of its Jacobi diagram,
with the strand closed. -/
theorem circleClass_circleClass (D : LinearChordDiagram) :
    SkeinStructure.LoopExpansion.circleClass ℂ 1 (D.circleClass ℂ) =
      TangleSpace.of ℂ _ (chordTangle (toStrand D)) := by
  have : IsEmpty (chordTangle (toStrand D)).V := inferInstanceAs (IsEmpty (Fin 0))
  have h := Aarhus.of_mem_closurePairs (chordTangle (toStrand D)) (name D) (isChordNaming_name D)
  rw [map_name_legs, ← LinearChordDiagram.circleClass_eq_ofWords D.isNaming_min] at h
  exact (SkeinStructure.LoopExpansion.circleClass_eq_closeCircles h).trans
    (TangleSpace.closeStrands_of ..)

/-- The class of a long chord diagram in the space of Jacobi diagrams on a strand. -/
def onStrand (n : ℕ) : LinearChordDiagram.FramedModule ℂ n →ₗ[ℂ]
    TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval) :=
  Submodule.liftQ _ (Finsupp.linearCombination ℂ fun D =>
    TangleSpace.of ℂ _ (chordTangle (toStrand D.1))) <| Submodule.span_le.2 <| by
  rintro _ ⟨D, h, h4, rfl⟩
  obtain ⟨E, p, q, r, hpq, h1, h2, h3, h4⟩ := exists_fourTerm h4
  have key := congrArg (chordsToJacobi ℂ fun _ : Fin 1 => false) (ChordAlgebra.of_fourTerm ℂ hpq r)
  rw [map_add, map_add, ← h1, ← h2, ← h3, ← h4] at key
  simp only [chordsToJacobi_of] at key
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  have key' : TangleSpace.of ℂ (fun _ : Fin 1 => SiteKind.interval) (chordTangle (toStrand (D 0))) +
      TangleSpace.of ℂ _ (chordTangle (toStrand (D 2))) =
    TangleSpace.of ℂ _ (chordTangle (toStrand (D 1))) +
      TangleSpace.of ℂ _ (chordTangle (toStrand (D 3))) := key
  rw [← sub_eq_zero.2 key'.symm]
  abel

/-- The class of a long chord diagram on a strand is that of the same Jacobi diagram. -/
theorem onStrand_mk {n : ℕ} (D : {D : LinearChordDiagram // D.degree = n}) :
    onStrand n (Submodule.Quotient.mk (Finsupp.single D 1)) =
      TangleSpace.of ℂ _ (chordTangle (toStrand D.1)) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- The class of a chord diagram in the space of Jacobi diagrams on a circle. -/
def onCircle (n : ℕ) : ChordDiagram.FramedModule ℂ n →ₗ[ℂ]
    TangleSpace ℂ (fun _ : Fin 1 => SiteKind.circle) :=
  SkeinStructure.LoopExpansion.circleClass ℂ 1 ∘ₗ
    Submodule.liftQ _ (Finsupp.linearCombination ℂ fun C =>
      Quot.lift (fun D => D.circleClass ℂ) (fun _ _ h => circleClass_eq_of_isCutShift ℂ h) C.1)
      (Submodule.span_le.2 <| by
  rintro _ ⟨D, h, h4, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  have key : (D 1).circleClass ℂ + (D 3).circleClass ℂ =
      (D 0).circleClass ℂ + (D 2).circleClass ℂ := circleClass_isFourTerm ℂ h4
  refine Eq.trans ?_ (sub_eq_zero.2 key)
  show (D 1).circleClass ℂ - (D 0).circleClass ℂ + (D 3).circleClass ℂ - (D 2).circleClass ℂ = _
  abel)

/-- The class of a chord diagram on a circle is that of the Jacobi diagram of a long chord diagram
that closes to it, with its strand closed. -/
theorem onCircle_mk {n : ℕ} (D : LinearChordDiagram) (hD : D.degree = n) :
    onCircle n (Submodule.Quotient.mk (Finsupp.single ⟨.mk D, hD⟩ 1)) =
      TangleSpace.of ℂ _ (chordTangle (toStrand D)) := by
  refine (congrArg (SkeinStructure.LoopExpansion.circleClass ℂ 1)
    ((Submodule.liftQ_apply _ _ _).trans ?_)).trans (circleClass_circleClass D)
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- **The two maps agree.**  Closing the strand of the Jacobi diagrams of long chord diagrams is
the closure map of chord diagrams. -/
theorem closeCircles_onStrand (n : ℕ) (x : LinearChordDiagram.FramedModule ℂ n) :
    Aarhus.closeCircles 1 (onStrand n x) = onCircle n (LinearChordDiagram.closeUp ℂ n x) := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction r using Finsupp.induction_linear with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
  | add r s hr hs => simp only [Submodule.Quotient.mk_add, map_add, hr, hs]
  | single D c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul, map_smul,
      map_smul, map_smul, map_smul]
    have h : LinearChordDiagram.closeUp ℂ n (Submodule.Quotient.mk (Finsupp.single D 1)) =
        Submodule.Quotient.mk (Finsupp.single ⟨.mk D.1, D.2⟩ 1) := by
      refine (Submodule.mapQ_apply _ _ _ _).trans ?_
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [h, onStrand_mk, onCircle_mk D.1 D.2, TangleSpace.closeStrands_of]

end Published3.Links.ClosingStrands
