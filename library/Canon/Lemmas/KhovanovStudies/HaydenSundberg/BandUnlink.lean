/-
The band moves on the diagram of the knot of Hayden and Sundberg give unlinks.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.PlanarTable

/-!
# The band moves give unlinks of two components

Each of the two diagrams after a band move loses all seventeen crossings by ten Reidemeister
moves, each of which removes a curl or a bigon, and two circles are left.  So each has nine Fox
colourings modulo three.

## Main results

* `KhovanovStudies.HaydenSundberg.bandPD_reidemeisterEquivalent`: the unlink.
* `KhovanovStudies.HaydenSundberg.numFoxColourings_bandPD`: nine colourings modulo three.

This file contains lemmas and auxiliary definitions only.
-/

open Diagram Knot.HaydenSundberg

noncomputable section

namespace KhovanovStudies.HaydenSundberg

/-- The diagram of two circles without crossings. -/
abbrev twoCircles : PD :=
  ⟨0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0,
    PD.overOfOdd fun c => c.elim0, PD.overOfOdd_rot _, 2⟩

/-- The arcs after 1 moves on the diagram of the first band. -/
def firstFifteenArcs : Fin 15 → ZMod 4 → Fin 15 × ZMod 4 :=
  ![
    ![(4, 1), (8, 1), (11, 3), (7, 3)], ![(9, 3), (12, 3), (4, 3), (13, 3)],
    ![(14, 2), (5, 1), (9, 1), (6, 2)], ![(10, 3), (6, 3), (9, 0), (13, 2)],
    ![(8, 2), (0, 0), (13, 0), (1, 2)], ![(12, 1), (2, 1), (11, 0), (8, 0)],
    ![(10, 2), (10, 1), (2, 3), (3, 1)], ![(14, 3), (10, 0), (13, 1), (0, 3)],
    ![(5, 3), (0, 1), (4, 0), (12, 2)], ![(3, 2), (2, 2), (12, 0), (1, 0)],
    ![(7, 1), (6, 1), (6, 0), (3, 0)], ![(5, 2), (14, 1), (14, 0), (0, 2)],
    ![(9, 2), (5, 0), (8, 3), (1, 1)], ![(4, 2), (7, 2), (3, 3), (1, 3)],
    ![(11, 2), (11, 1), (2, 0), (7, 0)]]

/-- The diagram after 1 moves on the diagram of the first band. -/
abbrev firstFifteen : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 15 × ZMod 4 => firstFifteenArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        18, 34, 44, 28, 36, 48, 16, 52, 59, 22, 38, 27, 40, 24, 37, 55, 35, 1, 53, 7, 50, 10,
        45, 33, 43, 42, 8, 14, 56, 41, 54, 0, 20, 2, 17, 51, 15, 11, 49, 5, 30, 26, 25, 13, 23,
        58, 57, 3, 39, 21, 32, 6, 19, 31, 12, 4, 47, 46, 9, 29] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![0, 4, 14, 13, 0, 8, 10, 0, 0, 1, 7, 0, 8, 4, 7] : Fin 15 → Fin 15)
      0 3 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨15, fun x => firstFifteenArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 2 moves on the diagram of the first band. -/
def firstThirteenArcs : Fin 13 → ZMod 4 → Fin 13 × ZMod 4 :=
  ![
    ![(4, 1), (8, 1), (7, 0), (7, 3)], ![(9, 3), (11, 3), (4, 3), (12, 3)],
    ![(5, 2), (5, 1), (9, 1), (6, 2)], ![(10, 3), (6, 3), (9, 0), (12, 2)],
    ![(8, 2), (0, 0), (12, 0), (1, 2)], ![(11, 1), (2, 1), (2, 0), (8, 0)],
    ![(10, 2), (10, 1), (2, 3), (3, 1)], ![(0, 2), (10, 0), (12, 1), (0, 3)],
    ![(5, 3), (0, 1), (4, 0), (11, 2)], ![(3, 2), (2, 2), (11, 0), (1, 0)],
    ![(7, 1), (6, 1), (6, 0), (3, 0)], ![(9, 2), (5, 0), (8, 3), (1, 1)],
    ![(4, 2), (7, 2), (3, 3), (1, 3)]]

/-- The diagram after 2 moves on the diagram of the first band. -/
abbrev firstThirteen : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 13 × ZMod 4 => firstThirteenArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        18, 34, 29, 28, 36, 44, 16, 48, 23, 22, 38, 27, 40, 24, 37, 51, 35, 1, 49, 7, 46, 10,
        9, 33, 43, 42, 8, 14, 3, 41, 50, 0, 20, 2, 17, 47, 15, 11, 45, 5, 30, 26, 25, 13, 39,
        21, 32, 6, 19, 31, 12, 4] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![0, 4, 5, 12, 0, 8, 10, 0, 0, 1, 7, 8, 4] : Fin 13 → Fin 13)
      0 3 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨13, fun x => firstThirteenArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 3 moves on the diagram of the first band. -/
def firstElevenArcs : Fin 11 → ZMod 4 → Fin 11 × ZMod 4 :=
  ![
    ![(7, 3), (9, 3), (3, 3), (10, 3)], ![(4, 2), (4, 1), (7, 1), (5, 2)],
    ![(8, 3), (5, 3), (7, 0), (10, 2)], ![(6, 2), (10, 1), (10, 0), (0, 2)],
    ![(9, 1), (1, 1), (1, 0), (6, 0)], ![(8, 2), (8, 1), (1, 3), (2, 1)],
    ![(4, 3), (8, 0), (3, 0), (9, 2)], ![(2, 2), (1, 2), (9, 0), (0, 0)],
    ![(6, 1), (5, 1), (5, 0), (2, 0)], ![(7, 2), (4, 0), (6, 3), (0, 1)],
    ![(3, 2), (3, 1), (2, 3), (0, 3)]]

/-- The diagram after 3 moves on the diagram of the first band. -/
abbrev firstEleven : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 11 × ZMod 4 => firstElevenArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        28, 36, 12, 40, 19, 18, 30, 23, 32, 20, 29, 43, 27, 42, 41, 3, 38, 6, 5, 25, 35, 34, 4,
        10, 16, 33, 13, 39, 11, 7, 37, 1, 26, 22, 21, 9, 31, 17, 24, 2, 15, 14, 8, 0] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![3, 4, 8, 6, 6, 8, 6, 9, 6, 6, 3] : Fin 11 → Fin 11)
      6 2 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨11, fun x => firstElevenArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 4 moves on the diagram of the first band. -/
def firstNineArcs : Fin 9 → ZMod 4 → Fin 9 × ZMod 4 :=
  ![
    ![(5, 3), (7, 3), (2, 3), (8, 3)], ![(6, 3), (3, 3), (5, 0), (8, 2)],
    ![(4, 2), (8, 1), (8, 0), (0, 2)], ![(6, 2), (6, 1), (4, 0), (1, 1)],
    ![(3, 2), (6, 0), (2, 0), (7, 2)], ![(1, 2), (7, 1), (7, 0), (0, 0)],
    ![(4, 1), (3, 1), (3, 0), (1, 0)], ![(5, 2), (5, 1), (4, 3), (0, 1)],
    ![(2, 2), (2, 1), (1, 3), (0, 3)]]

/-- The diagram after 4 moves on the diagram of the first band. -/
abbrev firstNine : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 9 × ZMod 4 => firstNineArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        20, 28, 8, 32, 24, 12, 21, 35, 19, 34, 33, 3, 27, 26, 17, 6, 15, 25, 9, 31, 7, 30, 29,
        1, 18, 14, 13, 5, 23, 22, 16, 2, 11, 10, 4, 0] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![5, 1, 8, 1, 3, 1, 1, 5, 1] : Fin 9 → Fin 9)
      1 2 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨9, fun x => firstNineArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 5 moves on the diagram of the first band. -/
def firstSevenArcs : Fin 7 → ZMod 4 → Fin 7 × ZMod 4 :=
  ![
    ![(0, 1), (0, 0), (2, 3), (6, 3)], ![(5, 3), (3, 3), (4, 3), (6, 2)],
    ![(4, 2), (6, 1), (6, 0), (0, 2)], ![(5, 2), (5, 1), (4, 0), (1, 1)],
    ![(3, 2), (5, 0), (2, 0), (1, 2)], ![(4, 1), (3, 1), (3, 0), (1, 0)],
    ![(2, 2), (2, 1), (1, 3), (0, 3)]]

/-- The diagram after 5 moves on the diagram of the first band. -/
abbrev firstSeven : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 7 × ZMod 4 => firstSevenArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨7, fun x => firstSevenArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 6 moves on the diagram of the first band. -/
def firstFiveArcs : Fin 5 → ZMod 4 → Fin 5 × ZMod 4 :=
  ![
    ![(0, 1), (0, 0), (2, 3), (4, 3)], ![(1, 1), (1, 0), (3, 3), (4, 2)],
    ![(3, 2), (4, 1), (4, 0), (0, 2)], ![(3, 1), (3, 0), (2, 0), (1, 2)],
    ![(2, 2), (2, 1), (1, 3), (0, 3)]]

/-- The diagram after 6 moves on the diagram of the first band. -/
abbrev firstFive : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 5 × ZMod 4 => firstFiveArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨5, fun x => firstFiveArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 7 moves on the diagram of the first band. -/
def firstThreeArcs : Fin 3 → ZMod 4 → Fin 3 × ZMod 4 :=
  ![
    ![(0, 1), (0, 0), (0, 3), (0, 2)], ![(1, 1), (1, 0), (2, 3), (2, 2)],
    ![(2, 1), (2, 0), (1, 3), (1, 2)]]

/-- The diagram after 7 moves on the diagram of the first band. -/
abbrev firstThree : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 3 × ZMod 4 => firstThreeArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨3, fun x => firstThreeArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 8 moves on the diagram of the first band. -/
def firstTwoArcs : Fin 2 → ZMod 4 → Fin 2 × ZMod 4 :=
  ![
    ![(0, 1), (0, 0), (0, 3), (0, 2)], ![(1, 1), (1, 0), (1, 3), (1, 2)]]

/-- The diagram after 8 moves on the diagram of the first band. -/
abbrev firstTwo : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 2 × ZMod 4 => firstTwoArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨2, fun x => firstTwoArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 9 moves on the diagram of the first band. -/
def firstOneArcs : Fin 1 → ZMod 4 → Fin 1 × ZMod 4 :=
  ![
    ![(0, 1), (0, 0), (0, 3), (0, 2)]]

/-- The diagram after 9 moves on the diagram of the first band. -/
abbrev firstOne : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 1 × ZMod 4 => firstOneArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨1, fun x => firstOneArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 1⟩

/-- The arcs after 1 moves on the diagram of the second band. -/
def secondFifteenArcs : Fin 15 → ZMod 4 → Fin 15 × ZMod 4 :=
  ![
    ![(5, 1), (9, 1), (11, 3), (8, 3)], ![(10, 3), (12, 3), (5, 3), (13, 3)],
    ![(14, 2), (6, 1), (10, 1), (7, 2)], ![(14, 3), (7, 1), (7, 0), (14, 0)],
    ![(11, 2), (7, 3), (10, 0), (13, 2)], ![(9, 2), (0, 0), (13, 0), (1, 2)],
    ![(12, 1), (2, 1), (11, 0), (9, 0)], ![(3, 2), (3, 1), (2, 3), (4, 1)],
    ![(8, 1), (8, 0), (13, 1), (0, 3)], ![(6, 3), (0, 1), (5, 0), (12, 2)],
    ![(4, 2), (2, 2), (12, 0), (1, 0)], ![(6, 2), (14, 1), (4, 0), (0, 2)],
    ![(10, 2), (6, 0), (9, 3), (1, 1)], ![(5, 2), (8, 2), (4, 3), (1, 3)],
    ![(3, 3), (11, 1), (2, 0), (3, 0)]]

/-- The diagram after 1 moves on the diagram of the second band. -/
abbrev secondFifteen : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 15 × ZMod 4 => secondFifteenArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        22, 38, 44, 32, 40, 48, 20, 52, 59, 26, 42, 31, 56, 30, 29, 57, 47, 28, 41, 55, 39, 1,
        53, 7, 50, 10, 45, 37, 15, 14, 8, 18, 34, 33, 54, 0, 24, 2, 21, 51, 19, 11, 49, 5, 27,
        58, 17, 3, 43, 25, 36, 6, 23, 35, 16, 4, 12, 46, 9, 13] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![0, 5, 6, 14, 11, 0, 9, 4, 0, 0, 1, 0, 9, 5, 11] : Fin 15 → Fin 15)
      0 3 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨15, fun x => secondFifteenArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 2 moves on the diagram of the second band. -/
def secondThirteenArcs : Fin 13 → ZMod 4 → Fin 13 × ZMod 4 :=
  ![
    ![(4, 1), (7, 1), (9, 3), (6, 3)], ![(8, 3), (10, 3), (4, 3), (11, 3)],
    ![(12, 2), (5, 1), (8, 1), (12, 3)], ![(9, 2), (12, 0), (8, 0), (11, 2)],
    ![(7, 2), (0, 0), (11, 0), (1, 2)], ![(10, 1), (2, 1), (9, 0), (7, 0)],
    ![(6, 1), (6, 0), (11, 1), (0, 3)], ![(5, 3), (0, 1), (4, 0), (10, 2)],
    ![(3, 2), (2, 2), (10, 0), (1, 0)], ![(5, 2), (12, 1), (3, 0), (0, 2)],
    ![(8, 2), (5, 0), (7, 3), (1, 1)], ![(4, 2), (6, 2), (3, 3), (1, 3)],
    ![(3, 1), (9, 1), (2, 0), (2, 3)]]

/-- The diagram after 2 moves on the diagram of the second band. -/
abbrev secondThirteen : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 13 × ZMod 4 => secondThirteenArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        18, 30, 36, 24, 32, 40, 16, 44, 51, 22, 34, 48, 39, 49, 33, 47, 31, 1, 45, 7, 42, 10,
        37, 29, 26, 25, 46, 0, 20, 2, 17, 43, 15, 11, 41, 5, 23, 50, 13, 3, 35, 21, 28, 6, 19,
        27, 12, 4, 14, 38, 9, 8] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![0, 4, 5, 9, 0, 7, 0, 0, 1, 0, 7, 4, 9] : Fin 13 → Fin 13)
      0 3 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨13, fun x => secondThirteenArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 3 moves on the diagram of the second band. -/
def secondTwelveArcs : Fin 12 → ZMod 4 → Fin 12 × ZMod 4 :=
  ![
    ![(4, 1), (6, 1), (8, 3), (10, 1)], ![(7, 3), (9, 3), (4, 3), (10, 3)],
    ![(11, 2), (5, 1), (7, 1), (11, 3)], ![(8, 2), (11, 0), (7, 0), (10, 2)],
    ![(6, 2), (0, 0), (10, 0), (1, 2)], ![(9, 1), (2, 1), (8, 0), (6, 0)],
    ![(5, 3), (0, 1), (4, 0), (9, 2)], ![(3, 2), (2, 2), (9, 0), (1, 0)],
    ![(5, 2), (11, 1), (3, 0), (0, 2)], ![(7, 2), (5, 0), (6, 3), (1, 1)],
    ![(4, 2), (0, 3), (3, 3), (1, 3)], ![(3, 1), (8, 1), (2, 0), (2, 3)]]

/-- The diagram after 3 moves on the diagram of the second band. -/
abbrev secondTwelve : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 12 × ZMod 4 => secondTwelveArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        18, 26, 32, 42, 28, 36, 16, 40, 47, 22, 30, 44, 35, 45, 29, 43, 27, 1, 41, 7, 38, 10,
        33, 25, 20, 2, 17, 39, 15, 11, 37, 5, 23, 46, 13, 3, 31, 21, 24, 6, 19, 0, 12, 4, 14,
        34, 9, 8] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![0, 4, 5, 8, 0, 6, 0, 1, 0, 6, 0, 8] : Fin 12 → Fin 12)
      0 3 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨12, fun x => secondTwelveArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 4 moves on the diagram of the second band. -/
def secondTenArcs : Fin 10 → ZMod 4 → Fin 10 × ZMod 4 :=
  ![
    ![(3, 1), (5, 1), (7, 3), (9, 1)], ![(6, 3), (8, 3), (3, 3), (9, 3)],
    ![(7, 2), (6, 1), (6, 0), (9, 2)], ![(5, 2), (0, 0), (9, 0), (1, 2)],
    ![(8, 1), (7, 1), (7, 0), (5, 0)], ![(4, 3), (0, 1), (3, 0), (8, 2)],
    ![(2, 2), (2, 1), (8, 0), (1, 0)], ![(4, 2), (4, 1), (2, 0), (0, 2)],
    ![(6, 2), (4, 0), (5, 3), (1, 1)], ![(3, 2), (0, 3), (2, 3), (1, 3)]]

/-- The diagram after 4 moves on the diagram of the second band. -/
abbrev secondTen : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 10 × ZMod 4 => secondTenArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        14, 22, 28, 38, 24, 32, 12, 36, 31, 26, 25, 39, 23, 1, 37, 7, 34, 30, 29, 21, 16, 2,
        13, 35, 11, 10, 33, 5, 19, 18, 9, 3, 27, 17, 20, 6, 15, 0, 8, 4] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![3, 3, 9, 3, 5, 3, 1, 0, 1, 3] : Fin 10 → Fin 10)
      3 2 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨10, fun x => secondTenArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 5 moves on the diagram of the second band. -/
def secondEightArcs : Fin 8 → ZMod 4 → Fin 8 × ZMod 4 :=
  ![
    ![(3, 1), (4, 1), (4, 0), (7, 1)], ![(5, 3), (6, 3), (3, 3), (7, 3)],
    ![(6, 1), (5, 1), (5, 0), (7, 2)], ![(4, 2), (0, 0), (7, 0), (1, 2)],
    ![(0, 2), (0, 1), (3, 0), (6, 2)], ![(2, 2), (2, 1), (6, 0), (1, 0)],
    ![(5, 2), (2, 0), (4, 3), (1, 1)], ![(3, 2), (0, 3), (2, 3), (1, 3)]]

/-- The diagram after 5 moves on the diagram of the second band. -/
abbrev secondEight : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 8 × ZMod 4 => secondEightArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        14, 18, 17, 30, 20, 24, 12, 28, 26, 22, 21, 31, 19, 1, 29, 7, 3, 2, 13, 27, 11, 10, 25,
        5, 23, 9, 16, 6, 15, 0, 8, 4] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![3, 1, 5, 1, 3, 1, 1, 1] : Fin 8 → Fin 8)
      1 2 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨8, fun x => secondEightArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 6 moves on the diagram of the second band. -/
def secondSixArcs : Fin 6 → ZMod 4 → Fin 6 × ZMod 4 :=
  ![
    ![(2, 1), (3, 1), (3, 0), (5, 1)], ![(5, 2), (4, 3), (2, 3), (5, 3)],
    ![(3, 2), (0, 0), (5, 0), (1, 2)], ![(0, 2), (0, 1), (2, 0), (4, 2)],
    ![(4, 1), (4, 0), (3, 3), (1, 1)], ![(2, 2), (0, 3), (1, 0), (1, 3)]]

/-- The diagram after 6 moves on the diagram of the second band. -/
abbrev secondSix : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 6 × ZMod 4 => secondSixArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨6, fun x => secondSixArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 7 moves on the diagram of the second band. -/
def secondFourArcs : Fin 4 → ZMod 4 → Fin 4 × ZMod 4 :=
  ![
    ![(1, 1), (2, 1), (2, 0), (3, 3)], ![(2, 2), (0, 0), (1, 3), (1, 2)],
    ![(0, 2), (0, 1), (1, 0), (3, 2)], ![(3, 1), (3, 0), (2, 3), (0, 3)]]

/-- The diagram after 7 moves on the diagram of the second band. -/
abbrev secondFour : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 4 × ZMod 4 => secondFourArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨4, fun x => secondFourArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 8 moves on the diagram of the second band. -/
def secondTwoArcs : Fin 2 → ZMod 4 → Fin 2 × ZMod 4 :=
  ![
    ![(0, 1), (0, 0), (0, 3), (0, 2)], ![(1, 1), (1, 0), (1, 3), (1, 2)]]

/-- The diagram after 8 moves on the diagram of the second band. -/
abbrev secondTwo : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 2 × ZMod 4 => secondTwoArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨2, fun x => secondTwoArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs after 9 moves on the diagram of the second band. -/
def secondOneArcs : Fin 1 → ZMod 4 → Fin 1 × ZMod 4 :=
  ![
    ![(0, 1), (0, 0), (0, 3), (0, 2)]]

/-- The diagram after 9 moves on the diagram of the second band. -/
abbrev secondOne : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 1 × ZMod 4 => secondOneArcs x.1 x.2) :=
    ⟨by decide +kernel⟩
  ⟨1, fun x => secondOneArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 1⟩

/-- The diagram after the first band reduces to two circles by curls and bigons. -/
theorem first_reidemeisterEquivalent : (bandPD 0).ReidemeisterEquivalent twoCircles := by
  unfold bandPD
  refine .head (b := firstFifteen) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((15 : Fin 17), 0), ((3 : Fin 17), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] : Fin 15 → Fin 17), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := firstThirteen) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((14 : Fin 15), 0), ((11 : Fin 15), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] : Fin 13 → Fin 15), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := firstEleven) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((0 : Fin 13), 2), ((7 : Fin 13), 3), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12] : Fin 11 → Fin 13), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := firstNine) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((4 : Fin 11), 1), ((1 : Fin 11), 0), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 2, 3, 5, 6, 7, 8, 9, 10] : Fin 9 → Fin 11), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := firstSeven) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((7 : Fin 9), 0), ((5 : Fin 9), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 2, 3, 4, 6, 8] : Fin 7 → Fin 9), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := firstFive) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((5 : Fin 7), 1), ((3 : Fin 7), 0), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 2, 4, 6] : Fin 5 → Fin 7), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := firstThree) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((2 : Fin 5), 1), ((4 : Fin 5), 0), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 3] : Fin 3 → Fin 5), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := firstTwo) (Or.inr (Or.inl (Or.inr
    ⟨true, ((1 : Fin 3), 0), by decide +kernel, by decide +kernel,
      (![0, 2] : Fin 2 → Fin 3), fun _ => 0, by decide +kernel⟩))) ?_
  refine .head (b := firstOne) (Or.inr (Or.inl (Or.inr
    ⟨true, ((1 : Fin 2), 2), by decide +kernel, by decide +kernel,
      (![0] : Fin 1 → Fin 2), fun _ => 0, by decide +kernel⟩))) ?_
  refine .head (b := twoCircles) (Or.inr (Or.inl (Or.inr
    ⟨true, ((0 : Fin 1), 2), by decide +kernel, by decide +kernel,
      (fun c => c.elim0), fun _ => 0, by decide +kernel⟩))) ?_
  exact .refl

/-- The diagram after the second band reduces to two circles by curls and bigons. -/
theorem second_reidemeisterEquivalent : (bandPD 1).ReidemeisterEquivalent twoCircles := by
  unfold bandPD
  refine .head (b := secondFifteen) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((15 : Fin 17), 0), ((11 : Fin 17), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16] : Fin 15 → Fin 17), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := secondThirteen) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((3 : Fin 15), 1), ((7 : Fin 15), 0), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14] : Fin 13 → Fin 15), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := secondTwelve) (Or.inr (Or.inl (Or.inr
    ⟨true, ((6 : Fin 13), 0), by decide +kernel, by decide +kernel,
      (![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12] : Fin 12 → Fin 13), fun _ => 0, by decide +kernel⟩))) ?_
  refine .head (b := secondTen) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((11 : Fin 12), 2), ((2 : Fin 12), 3), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 10 → Fin 12), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := secondEight) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((7 : Fin 10), 0), ((4 : Fin 10), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 2, 3, 5, 6, 8, 9] : Fin 8 → Fin 10), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := secondSix) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((5 : Fin 8), 0), ((2 : Fin 8), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 1, 3, 4, 6, 7] : Fin 6 → Fin 8), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := secondFour) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((1 : Fin 6), 3), ((5 : Fin 6), 2), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![0, 2, 3, 4] : Fin 4 → Fin 6), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := secondTwo) (Or.inr (Or.inr (Or.inl
    ⟨Or.inr ⟨((2 : Fin 4), 0), ((0 : Fin 4), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      (![1, 3] : Fin 2 → Fin 4), fun _ => 0,
      by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := secondOne) (Or.inr (Or.inl (Or.inr
    ⟨true, ((1 : Fin 2), 0), by decide +kernel, by decide +kernel,
      (![0] : Fin 1 → Fin 2), fun _ => 0, by decide +kernel⟩))) ?_
  refine .head (b := twoCircles) (Or.inr (Or.inl (Or.inr
    ⟨true, ((0 : Fin 1), 0), by decide +kernel, by decide +kernel,
      (fun c => c.elim0), fun _ => 0, by decide +kernel⟩))) ?_
  exact .refl

/-- **Each band move turns the diagram of `J` into a diagram of the unlink of two components.** -/
theorem bandPD_reidemeisterEquivalent (i : Fin 2) :
    ∃ D : PD, D.numCrossings = 0 ∧ D.loops = 2 ∧ (bandPD i).ReidemeisterEquivalent D :=
  ⟨twoCircles, rfl, rfl, by
    revert i
    exact Fin.forall_fin_two.2 ⟨first_reidemeisterEquivalent, second_reidemeisterEquivalent⟩⟩

/-- Each diagram after a band move has nine Fox colourings modulo three. -/
theorem numFoxColourings_bandPD (i : Fin 2) : (bandPD i).numFoxColourings 3 = 9 := by
  have h : (bandPD i).ReidemeisterEquivalent twoCircles := by
    revert i
    exact Fin.forall_fin_two.2 ⟨first_reidemeisterEquivalent, second_reidemeisterEquivalent⟩
  rw [h.numFoxColourings_eq, PD.numFoxColourings]
  have e : twoCircles.FoxColouring 3 ≃ (Fin 2 → ZMod 3) :=
    { toFun := fun c => c.loop
      invFun := fun g =>
        ⟨fun d => d.1.elim0, g, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0⟩
      left_inv := fun c => PD.FoxColouring.ext (funext fun d => d.1.elim0) rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  norm_num

end KhovanovStudies.HaydenSundberg
