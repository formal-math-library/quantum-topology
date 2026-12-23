/-
The colourings of the Conway and Kinoshita–Terasaka diagrams by the elements of order three of
`PSL(2, 7)`.
-/
import Canon.Knot.ConwayKnot
import Canon.Lemmas.Knot.OrderThreeQuandle

/-!
# Colourings that separate the Conway knot from the Kinoshita–Terasaka knot

The diagram of the Conway knot has more colourings by the elements of order three of `PSL(2, 7)`
than the diagram of the Kinoshita–Terasaka knot: with the colour of one dart given there are at
least eight on the first and at most seven on the second, so at least 448 and at most 392 in all.

The second bound is a search over the colours of two further arcs; the colours of all the other
arcs follow from these three by the rules at eight of the crossings.

## Main results

* `Knot.OrderThree.le_numQuandleColourings_conway`,
  `Knot.OrderThree.numQuandleColourings_kinoshitaTerasaka_le`: the two bounds.
* `Knot.OrderThree.numQuandleColourings_lt`: the strict inequality of the two numbers.
-/

open Diagram Quandles Matrix

namespace Knot.OrderThree

/-! ### The diagram of the Conway knot -/

/-- The numbers of the arcs of the Conway diagram. -/
def conwayArc (d : conwayKnotDiagram.Dart) : Fin 11 :=
  (![![0, 3, 1, 3], ![1, 7, 2, 7], ![2, 0, 3, 0], ![3, 1, 4, 1], ![4, 9, 5, 9], ![5, 8, 6, 8],
    ![6, 2, 7, 2], ![7, 10, 8, 10], ![8, 0, 9, 0], ![9, 7, 10, 7], ![10, 5, 0, 5]] :
      Fin 11 → Fin 4 → Fin 11) d.1 d.2

/-- The darts of the Conway diagram that point along their arcs. -/
def conwayFlip (d : conwayKnotDiagram.Dart) : Bool :=
  ((![13, 6, 6, 12, 12, 6, 6, 6, 6, 6, 8] : Fin 11 → ℕ) d.1).testBit (ZMod.val d.2)

/-- The dart `(0, 0)` of the Conway diagram. -/
def conwayStart : conwayKnotDiagram.Dart :=
  ((0, 0) : Fin 11 × ZMod 4)

/-- A dart on the arc `2` of the Conway diagram. -/
def conwaySecond : conwayKnotDiagram.Dart :=
  ((1, 2) : Fin 11 × ZMod 4)

/-- The steps on the Conway diagram. -/
def conwaySteps : List (conwayKnotDiagram.Dart × Fin 11) :=
  ([((2, 0), 3), ((0, 0), 1), ((3, 0), 4), ((8, 0), 9), ((4, 0), 5), ((5, 0), 6), ((6, 0), 7),
    ((9, 0), 10)] : List ((Fin 11 × ZMod 4) × Fin 11))

/-- The colours of the arcs `2` and `8` in eight colourings of the Conway diagram with `base` at
the arc `0`. -/
def conwaySeeds : List (Entries × Entries) :=
  [((0, 4, 5), (4, 2, 0)), ((1, 2, 2), (2, 0, 0)), ((2, 0, 1), (1, 1, 4)), ((2, 0, 6), (5, 6, 3)),
    ((2, 6, 0), (4, 0, 0)), ((3, 1, 1), (2, 5, 0)), ((3, 5, 3), (4, 0, 5)), ((3, 6, 6), (1, 3, 6))]

/-- The Conway diagram has at least eight colourings with `base` at the dart `(0, 0)`. -/
theorem eight_le_card_conway :
    8 ≤ Nat.card (ColouringsAt conwayKnotDiagram conwayStart base) :=
  length_le_card_colouringsAt conwayArc conwayFlip conwaySteps conwayStart conwaySecond
    (conwaySeeds.map fun p =>
      ((((List.replicate 11 ((0, 0, 0) : Entries)).set 0 base.1).set 2 p.1).set 8 p.2))
    (by decide +kernel) (by decide +kernel)

/-! ### The diagram of the Kinoshita–Terasaka knot -/

/-- The numbers of the arcs of the Kinoshita–Terasaka diagram. -/
def kinoshitaTerasakaArc (d : kinoshitaTerasakaDiagram.Dart) : Fin 11 :=
  (![![0, 5, 1, 5], ![1, 9, 2, 9], ![2, 8, 3, 8], ![3, 6, 4, 6], ![4, 7, 5, 7], ![5, 0, 6, 0],
    ![6, 4, 7, 4], ![7, 10, 8, 10], ![8, 0, 9, 0], ![9, 7, 10, 7], ![10, 2, 0, 2]] :
      Fin 11 → Fin 4 → Fin 11) d.1 d.2

/-- The darts of the Kinoshita–Terasaka diagram that point along their arcs. -/
def kinoshitaTerasakaFlip (d : kinoshitaTerasakaDiagram.Dart) : Bool :=
  ((![7, 12, 6, 12, 12, 12, 12, 6, 6, 6, 8] : Fin 11 → ℕ) d.1).testBit (ZMod.val d.2)

/-- The first darts of the arcs. -/
def kinoshitaTerasakaRep (k : Fin 11) : kinoshitaTerasakaDiagram.Dart :=
  (![(0, 0), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2)] :
    Fin 11 → Fin 11 × ZMod 4) k

/-- The dart before a dart on its arc. -/
def kinoshitaTerasakaPred (d : kinoshitaTerasakaDiagram.Dart) : kinoshitaTerasakaDiagram.Dart :=
  (![![(0, 0), (0, 3), (0, 2), (4, 2)], ![(0, 2), (8, 2), (1, 2), (1, 1)],
    ![(10, 3), (2, 3), (2, 2), (7, 2)], ![(2, 2), (5, 2), (3, 2), (3, 1)],
    ![(6, 3), (6, 2), (4, 2), (4, 1)], ![(0, 1), (0, 0), (5, 2), (5, 1)],
    ![(3, 3), (3, 2), (6, 2), (6, 1)], ![(9, 1), (7, 3), (7, 2), (9, 2)],
    ![(2, 1), (8, 3), (8, 2), (5, 3)], ![(1, 3), (9, 3), (9, 2), (4, 3)],
    ![(7, 1), (1, 2), (8, 1), (10, 1)]] : Fin 11 → Fin 4 → Fin 11 × ZMod 4) d.1 d.2

/-- The place of a dart on its arc. -/
def kinoshitaTerasakaRank (d : kinoshitaTerasakaDiagram.Dart) : ℕ :=
  (![![0, 2, 0, 1], ![1, 1, 0, 2], ![3, 2, 0, 1], ![1, 1, 0, 2], ![3, 1, 0, 2], ![3, 1, 0, 2],
    ![3, 1, 0, 2], ![5, 2, 0, 1], ![3, 4, 0, 3], ![3, 4, 0, 3], ![3, 1, 5, 2]] :
      Fin 11 → Fin 4 → ℕ) d.1 d.2

/-- The steps on the Kinoshita–Terasaka diagram. -/
def kinoshitaTerasakaSteps : List (kinoshitaTerasakaDiagram.Dart × Fin 11) :=
  ([((0, 0), 1), ((5, 0), 6), ((8, 0), 9), ((1, 0), 2), ((2, 0), 3), ((3, 0), 4), ((6, 0), 7),
    ((9, 0), 10)] : List ((Fin 11 × ZMod 4) × Fin 11))

/-- The crossings left over by the steps. -/
def kinoshitaTerasakaChecks : List kinoshitaTerasakaDiagram.Dart :=
  ([(4, 0), (7, 0), (10, 0)] : List (Fin 11 × ZMod 4))

/-- The colours of the arcs of the Kinoshita–Terasaka diagram from two of them and `base`. -/
def kinoshitaTerasakaFill (p : Entries × Entries) : List Entries :=
  kinoshitaTerasakaSteps.foldl (step kinoshitaTerasakaArc kinoshitaTerasakaFlip)
    ((((List.replicate 11 ((0, 0, 0) : Entries)).set 0 base.1).set 5 p.1).set 8 p.2)

/-- The colours of the arcs `5` and `8` that pass the rules at the crossings left over. -/
def kinoshitaTerasakaSeeds : List (Entries × Entries) :=
  [((0, 4, 5), (5, 6, 3)), ((1, 2, 2), (5, 4, 1)), ((2, 0, 6), (2, 0, 0)), ((3, 5, 3), (0, 6, 1)),
    ((4, 3, 0), (4, 2, 0)), ((5, 1, 4), (4, 0, 5)), ((6, 6, 1), (6, 6, 1))]

/-- The rules at the crossings left over, for the colours of the arcs filled in from two. -/
def kinoshitaTerasakaPasses (p : Entries × Entries) : Bool :=
  runSteps kinoshitaTerasakaArc kinoshitaTerasakaFlip kinoshitaTerasakaSteps
    ((((List.replicate 11 ((0, 0, 0) : Entries)).set 0 base.1).set 5 p.1).set 8 p.2)
    fun L => kinoshitaTerasakaChecks.all fun d =>
      readDart kinoshitaTerasakaArc kinoshitaTerasakaFlip L (kinoshitaTerasakaDiagram.opp d) ==
        adjEntries (conjEntries
          (readDart kinoshitaTerasakaArc kinoshitaTerasakaFlip L (kinoshitaTerasakaDiagram.rot d))
          (readDart kinoshitaTerasakaArc kinoshitaTerasakaFlip L d))

/-- The search over the colours of the arcs `5` and `8`. -/
theorem mem_kinoshitaTerasakaSeeds :
    colours.all (fun x => colours.all fun y =>
      !kinoshitaTerasakaPasses (x, y) || kinoshitaTerasakaSeeds.contains (x, y)) = true := by
  decide +kernel

/-- The Kinoshita–Terasaka diagram has at most seven colourings with `base` at the dart
`(0, 0)`. -/
theorem card_kinoshitaTerasaka_le_seven :
    Nat.card (ColouringsAt kinoshitaTerasakaDiagram
      (kinoshitaTerasakaRep 0) base) ≤ 7 := by
  have hwalk : ∀ d, (d = kinoshitaTerasakaRep (kinoshitaTerasakaArc d) ∧
      kinoshitaTerasakaFlip d = true) ∨
      ((d = kinoshitaTerasakaDiagram.edge (kinoshitaTerasakaPred d) ∨
          (d = kinoshitaTerasakaDiagram.opp (kinoshitaTerasakaPred d) ∧
            kinoshitaTerasakaDiagram.isOver (kinoshitaTerasakaPred d) = true)) ∧
        kinoshitaTerasakaArc d = kinoshitaTerasakaArc (kinoshitaTerasakaPred d) ∧
        kinoshitaTerasakaFlip d = !kinoshitaTerasakaFlip (kinoshitaTerasakaPred d) ∧
        kinoshitaTerasakaRank (kinoshitaTerasakaPred d) < kinoshitaTerasakaRank d) := by
    decide +kernel
  have hsteps : stepsValid kinoshitaTerasakaArc kinoshitaTerasakaSteps [0, 5, 8] = true := by
    decide +kernel
  have hall : ∀ k : Fin 11, k ∈ kinoshitaTerasakaSteps.map Prod.snd ++ [0, 5, 8] := by
    decide +kernel
  have hchecks : ∀ d ∈ kinoshitaTerasakaChecks,
      kinoshitaTerasakaDiagram.isOver d = false := by
    decide +kernel
  let seeds (κ : ColouringsBy kinoshitaTerasakaDiagram) : Entries × Entries :=
    ((κ.1 (kinoshitaTerasakaRep 5)).1, (κ.1 (kinoshitaTerasakaRep 8)).1)
  have hfill : ∀ κ : ColouringsBy kinoshitaTerasakaDiagram, κ.1 (kinoshitaTerasakaRep 0) = base →
      ∀ d, (κ.1 d).1 = readDart kinoshitaTerasakaArc kinoshitaTerasakaFlip
        (kinoshitaTerasakaFill (seeds κ)) d := by
    intro κ h0 d
    have hC := eq_twist_of_walk kinoshitaTerasakaArc kinoshitaTerasakaFlip κ.2.1 κ.2.2
      kinoshitaTerasakaRep kinoshitaTerasakaPred kinoshitaTerasakaRank hwalk
    have hk := getD_foldl_step kinoshitaTerasakaArc kinoshitaTerasakaFlip
      (κ := κ) (C := fun k => κ.1 (kinoshitaTerasakaRep k)) hC kinoshitaTerasakaSteps [0, 5, 8]
      ((((List.replicate 11 ((0, 0, 0) : Entries)).set 0 base.1).set 5 (seeds κ).1).set 8
        (seeds κ).2) hsteps (by simp) (by
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · exact (congrArg Subtype.val h0).symm
        · rfl
        · rfl) _ (hall (kinoshitaTerasakaArc d))
    rw [hC d, val_twist, readDart]
    exact congrArg _ hk.symm
  have hmem : ∀ κ : ColouringsAt kinoshitaTerasakaDiagram
      (kinoshitaTerasakaRep 0) base,
      seeds κ.1 ∈ kinoshitaTerasakaSeeds := by
    intro κ
    have h := List.all_eq_true.1 (List.all_eq_true.1 mem_kinoshitaTerasakaSeeds _
      (val_mem_colours (κ.1.1 (kinoshitaTerasakaRep 5)))) _
      (val_mem_colours (κ.1.1 (kinoshitaTerasakaRep 8)))
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h
    refine h.elim (fun h => absurd h ?_) List.contains_iff_mem.1
    rw [Bool.not_eq_false, kinoshitaTerasakaPasses, runSteps_eq,
      ← kinoshitaTerasakaFill, List.all_eq_true]
    intro d hd
    rw [beq_iff_eq, ← hfill κ.1 κ.2, ← hfill κ.1 κ.2, ← hfill κ.1 κ.2,
      (κ.1.2.2 d).2 (hchecks d hd)]
    rfl
  have hinj : Function.Injective fun κ : ColouringsAt kinoshitaTerasakaDiagram
      (kinoshitaTerasakaRep 0) base =>
      (⟨seeds κ.1, List.mem_toFinset.2 (hmem κ)⟩ : kinoshitaTerasakaSeeds.toFinset) := by
    intro κ κ' h
    refine Subtype.ext (Subtype.ext (funext fun d => Subtype.ext ?_))
    rw [hfill κ.1 κ.2, hfill κ'.1 κ'.2, Subtype.mk.inj h]
  refine (Nat.card_le_card_of_injective _ hinj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (List.toFinset_card_le _).trans (by simp [kinoshitaTerasakaSeeds])

/-- The Conway diagram has at least 448 colourings. -/
theorem le_numQuandleColourings_conway :
    448 ≤ conwayKnotDiagram.numQuandleColourings inversion := by
  rw [numQuandleColourings_eq_mul _ rfl conwayStart]
  exact Nat.mul_le_mul_left 56 eight_le_card_conway

/-- The Kinoshita–Terasaka diagram has at most 392 colourings. -/
theorem numQuandleColourings_kinoshitaTerasaka_le :
    kinoshitaTerasakaDiagram.numQuandleColourings inversion ≤ 392 := by
  rw [numQuandleColourings_eq_mul _ rfl (kinoshitaTerasakaRep 0)]
  exact Nat.mul_le_mul_left 56 card_kinoshitaTerasaka_le_seven

/-- **The Conway diagram has more colourings than the Kinoshita–Terasaka diagram.** -/
theorem numQuandleColourings_lt :
    kinoshitaTerasakaDiagram.numQuandleColourings inversion <
      conwayKnotDiagram.numQuandleColourings inversion :=
  numQuandleColourings_kinoshitaTerasaka_le.trans_lt
    ((by norm_num : (392 : ℕ) < 448).trans_le le_numQuandleColourings_conway)

end Knot.OrderThree
