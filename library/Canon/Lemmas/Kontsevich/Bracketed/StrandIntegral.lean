import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.StrandChord.ClosuresChords
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.TurnLine

/-!
# Integrals of diagrams of strands

The integral of a q-tangle diagram all of whose components are arcs is an element of the completed
algebra of diagrams on the strands.  For a diagram without minima it is read off from the values of
the levels.

## Main definitions

* `FurtherNotions.BracketedIntegral.diagramIntegral Φ D`: the integral of the diagram.

## Main results

* `FurtherNotions.BracketedIntegral.exists_component_diagramIntegral`: diagrams without minima.
* `FurtherNotions.BracketedIntegral.compositeValue_of_levels_eq_nil`,
  `FurtherNotions.BracketedIntegral.compositeValue_of_length_eq_one`: diagrams with at most one level.
-/

open FiniteTypeFoundations Kontsevich StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The integral `Z` of a q-tangle diagram all of whose components are arcs, for the series `Φ` on
three strands, as an element of the completed algebra of diagrams on the strands. -/
def diagramIntegral {m : ℕ} (Φ : CompletedChordAlgebra K (Fin 3))
    (D : QTangleDecomposition (Fin m)) :
    GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
  let Z : GradedCompletion.space
      (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
    completedChordsToJacobi K (fun _ => false) (D.withNu Φ D.numMinima)
  ⟨PowerSeries.mk Z.1, fun d => (PowerSeries.coeff_mk d Z.1).symm ▸ Z.2 d⟩

/-- A diagram without minima needs no `ν`. -/
theorem withNu_of_numMinima_eq_zero {X : Type} [Fintype X] [DecidableEq X]
    (D : QTangleDecomposition X) (Φ : CompletedChordAlgebra K (Fin 3)) {n : X → ℕ}
    (hn : ∀ x, n x = 0) : D.withNu Φ n = D.compositeValue Φ := by
  refine (congrArg (· * D.compositeValue Φ) (List.prod_eq_one fun y hy => ?_)).trans (one_mul _)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  rw [hn, pow_zero]
  exact map_one _

section Chords

variable {X : Type} [DecidableEq X]

omit [Algebra ℚ K] in
/-- The diagram without chords is the diagram without legs. -/
theorem of_chordTangle_one (κ : X → SiteKind) :
    TangleSpace.of K κ (chordTangle (1 : StrandChord.Diagram X)) =
      TangleSpace.of K κ (TangleDiagram.empty X) := by
  have h1 : IsEmpty (chordTangle (1 : StrandChord.Diagram X)).L :=
    ⟨fun z => by simpa [StrandChord.Raw.points] using z.2⟩
  have h2 : IsEmpty (TangleDiagram.empty X).L := inferInstanceAs (IsEmpty Empty)
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := TangleDiagram.empty X)
    (E := chordTangle (1 : StrandChord.Diagram X)) (Equiv.equivOfIsEmpty Empty (Fin 0))
    (Equiv.equivOfIsEmpty _ _) (fun a => ?_) fun x => SiteKind.SameLegs.of_eq _ ?_)
  · rcases a with ⟨v, -⟩ | l
    · exact v.elim
    · exact isEmptyElim l
  · exact (List.eq_nil_iff_forall_not_mem.2 fun l _ => isEmptyElim l).trans
      (List.eq_nil_iff_forall_not_mem.2 fun l _ => isEmptyElim l).symm

omit [Algebra ℚ K] in
/-- One chord between two strands, read as a Jacobi diagram. -/
theorem of_chordTangle_chord {z s : X} (h : z ≠ s) (κ : X → SiteKind) :
    TangleSpace.of K κ (chordTangle (StrandChord.Diagram.chord z s)) =
      TangleSpace.of K κ (SmallDiagram.strandChord z s) := by
  let τ : Fin 2 → Fin 2 := Fin.rev
  have hτ : Function.Involutive τ := Fin.rev_rev
  have hτ' : ∀ l, τ l ≠ l := by decide
  let key : Fin 2 → X × ℕ := ![(z, 0), (s, 1)]
  have hkey : Function.Injective key := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [key]
  have hval : Raw.IsValid ({s((z, 0), (s, 1))} : Finset (Sym2 (X × ℕ))) :=
    Raw.isValid_singleton (by simp [h])
  refine (TangleSpace.of_iso (chordTangle_ofRaw_iso (key := key) hτ hτ' hkey hval ?_ ?_ κ)).trans
    (TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := placedTangle key τ hτ hτ')
      (E := SmallDiagram.strandChord z s) (Equiv.equivOfIsEmpty (Fin 0) Empty) (Equiv.refl _)
      ?_ fun t => SiteKind.SameLegs.of_eq _ ?_)).symm
  · intro a
    fin_cases a <;> simp [key, τ, Sym2.eq_swap]
  · intro x hx
    obtain ⟨e, he, hxe⟩ := Raw.mem_points.mp hx
    rw [Finset.mem_singleton.mp he, Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · rintro (⟨v, -⟩ | a)
    · exact v.elim0
    · fin_cases a <;> rfl
  · refine Eq.trans ?_ (List.map_id _).symm
    show (SmallDiagram.strandChord z s).legs t = sortByHeight key t
    refine (eq_of_increasing (key := key) (pairwise_sortByHeight hkey t) ?_ fun a => ?_).symm
    · by_cases hz : t = z
      · subst hz
        simp [SmallDiagram.strandChord, h]
      · by_cases hs : t = s
        · subst hs
          simp [SmallDiagram.strandChord, hz]
        · simp [SmallDiagram.strandChord, hz, hs]
    · rw [mem_sortByHeight]
      fin_cases a <;> simp [SmallDiagram.strandChord, key, eq_comm]

end Chords

/-- **The integral of a diagram without minima**, degree by degree: its chord diagrams are read as
Jacobi diagrams on the strands, lower factors first. -/
theorem exists_component_diagramIntegral {m : ℕ}
    (Φ : CompletedChordAlgebra K (Fin 3)) (D : QTangleDecomposition (Fin m))
    (hD : ∀ i, D.numMinima i = 0) :
    ∃ c : ChordAlgebra K (Fin m) →ₗ[K] TangleSpace K (fun _ : Fin m => SiteKind.interval),
      (∀ E, c (.of K _ E) = .of K _ (chordTangle E)) ∧ (∀ a (d : ℕ), c (a ^ d) = c a ^ d) ∧
        ∀ d, GradedCompletion.component _ d (diagramIntegral Φ D) =
          c (GradedCompletion.component _ d (D.compositeValue Φ)) := by
  let Z : GradedCompletion.space (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
    completedChordsToJacobi K (fun _ => false)
      (D.withNu Φ D.numMinima)
  obtain ⟨c, hc⟩ : ∃ c : ChordAlgebra K (Fin m) →ₗ[K] TangleSpace K (fun _ : Fin m =>
    SiteKind.interval), c = chordsToJacobi K fun _ => false := ⟨_, rfl⟩
  have hof : ∀ E, c (.of K _ E) = .of K _ (chordTangle E) := hc ▸ chordsToJacobi_of K _
  have hmul : ∀ a b, c (a * b) = c b * c a := hc ▸ chordsToJacobi_mul K fun _ => Or.inl rfl
  refine ⟨c, hof, fun a d => ?_, fun d => ?_⟩
  · induction d with
    | zero => rw [pow_zero, pow_zero, ← map_one (ChordAlgebra.of K _), hof, of_chordTangle_one]; rfl
    | succ d ih => rw [pow_succ, hmul, ih, pow_succ']
  rw [hc, ← withNu_of_numMinima_eq_zero D _ hD]
  exact PowerSeries.coeff_mk d Z.1

omit [Algebra ℚ K] in
variable (K) in
/-- **Diagrams of chords on falling strands**, read as Jacobi diagrams: the products are in one
order. -/
theorem exists_fallingHom (m : ℕ) : ∃ s : ChordAlgebra K (Fin m) →ₐ[K]
    TangleSpace K (fun _ : Fin m => SiteKind.interval),
      (∀ c : ChordAlgebra K (Fin m) →ₗ[K] TangleSpace K (fun _ : Fin m => SiteKind.interval),
        (∀ E, c (.of K _ E) = .of K _ (chordTangle E)) →
          ∀ a, s a = c (ChordAlgebra.glue K (fun a => (a, 0)) (fun _ => true) a)) ∧
      ∀ i j, i ≠ j → s (.of K _ (StrandChord.Diagram.chord i j)) =
        .of K _ (SmallDiagram.strandChord i j) := by
  have hp : Function.Injective fun a : Fin m => (a, 0) := fun _ _ h => (Prod.mk.inj h).1
  obtain ⟨c, hc⟩ : ∃ c : ChordAlgebra K (Fin m) →ₗ[K] TangleSpace K (fun _ : Fin m =>
    SiteKind.interval), c = chordsToJacobi K fun _ => false := ⟨_, rfl⟩
  have hof : ∀ E, c (.of K _ E) = .of K _ (chordTangle E) := hc ▸ chordsToJacobi_of K _
  have hmul : ∀ a b, c (a * b) = c b * c a := hc ▸ chordsToJacobi_mul K fun _ => Or.inl rfl
  refine ⟨AlgHom.ofLinearMap (c ∘ₗ ChordAlgebra.glue K (fun a => (a, 0)) fun _ => true) ?_ ?_,
    fun c' hc' a => LinearMap.congr_fun (LinearMap.ext_on_range (ChordAlgebra.span_range_of K)
      fun E => (hof E).trans (hc' E).symm) _, fun i j hij => ?_⟩
  · rw [LinearMap.comp_apply, ChordAlgebra.glue_one hp, ← map_one (ChordAlgebra.of K _), hof,
      of_chordTangle_one]
    rfl
  · intro a b
    rw [LinearMap.comp_apply, ChordAlgebra.glue_mul_of_last_turned (S := Set.univ) hp
      (fun _ _ => ⟨rfl, fun _ hab h => absurd h hab⟩) _ (ChordAlgebra.mem_supportedOn_univ _), hmul]
    rfl
  · refine Eq.trans (congrArg c ?_) ((hof _).trans (of_chordTangle_chord hij _))
    rw [ChordAlgebra.glue_of K hp, StrandChord.Diagram.glueSign_chord_true hij, one_smul,
      StrandChord.Diagram.glue_self_eq_ofRaw, StrandChord.Diagram.chords_chord hij,
      Finset.image_singleton, Sym2.map_mk, if_pos rfl, if_pos rfl,
      StrandChord.Diagram.count_chord hij, StrandChord.Diagram.count_chord hij,
      if_pos (Or.inl rfl), if_pos (Or.inr rfl), StrandChord.Diagram.chord_eq_ofRaw hij]
    rfl

section Levels

variable {X : Type} [DecidableEq X]

omit [DecidableEq X] in
/-- The first point of a component is its piece number `0`. -/
theorem piece_eq {D : QTangleDecomposition X} {s : D.Strand} {x : X} {l : List (ℕ × ℕ)}
    (h : D.walk x = s.1 :: l) : D.piece s = (x, 0) := by
  have hx : D.componentOf s = x := (D.componentOf_eq_iff s x).2 (h ▸ List.mem_cons_self)
  rw [QTangleDecomposition.piece, hx, h, List.idxOf_cons_self]

/-- A diagram without levels has the value `1`. -/
theorem compositeValue_of_levels_eq_nil {D : QTangleDecomposition X} (hD : D.levels = [])
    (Φ : CompletedChordAlgebra K (Fin 3)) : D.compositeValue Φ = 1 := by
  rw [QTangleDecomposition.compositeValue, List.prod_eq_one fun y hy => ?_,
    CompletedChordAlgebra.glue_one D.piece_injective]
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  exact absurd j.2 (by simp [hD])

/-- The value of a diagram with one level is that of the level, on the components through the points
above it. -/
theorem compositeValue_of_length_eq_one {D : QTangleDecomposition X} (hD : D.levels.length = 1)
    (j : Fin D.levels.length)
    (hj : ∀ i : Fin D.levels[j].shape.width, ((j : ℕ), (i : ℕ)) ∈ QTangle.points D.top D.levels)
    (Φ : CompletedChordAlgebra K (Fin 3)) : D.compositeValue Φ =
      glue K (fun i => D.piece ⟨_, hj i⟩) (fun i => !D.isUp ((j : ℕ), (i : ℕ)))
        (D.levels[j].shape.value Φ) := by
  have h : ∀ {n : ℕ} (hn : n = 1) (f : Fin n → CompletedChordAlgebra K D.Strand) (j : Fin n),
      (List.ofFn f).prod = f j := by
    rintro n rfl f j
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Subsingleton.elim j 0]
  rw [QTangleDecomposition.compositeValue, h hD _ j]
  refine CompletedChordAlgebra.glue_pull_of_injective (R := K) (e := fun i => ⟨_, hj i⟩)
    (fun s i => ?_) D.piece_injective _ _
  constructor
  · intro hs
    split_ifs at hs with h'
    cases hs
    exact Subtype.ext (Prod.ext h'.1.symm rfl)
  · rintro rfl
    exact dif_pos ⟨rfl, i.2⟩

end Levels

end FurtherNotions.BracketedIntegral

end
