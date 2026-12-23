/-
The patch of a square whose projected boundary crosses itself at a corner.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Loop
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.Circle
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.CurveSteps

/-!
# The semion string on a square with a kink

Seen along `(√2, -√3, -1)` the square of the boundary plane at the origin of the lattice split
along `(1, 2, 3)` has its edges at the origin crossing next to the segment of that vertex. The loop
passes under its own edge there, so that it winds round the boundary against that crossing.

## Main definitions

* `HigherFusion.WalkerWang.kinkedLattice`: the lattice.

## Main results

* `HigherFusion.WalkerWang.kinked_loopOp`: the semion string takes the vacuum to the loop with the
  phase `i` and back with `-i`.
* `HigherFusion.WalkerWang.plaquetteLoop_kinked`: so does the loop of the square.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory

set_option synthInstance.maxSize 2000

/-- The direction `(1, 2, 3)` seen along `(√2, -√3, -1)` is good. -/
theorem isGoodDirection_kinked : IsGoodDirection ![1, 2, 3] 1 (-1) := by decide +kernel

/-- The half space lattice split along `(1, 2, 3)` and seen along `(√2, -√3, -1)`, every edge
directed along `f`. -/
noncomputable def kinkedLattice : HalfSpaceLattice :=
  latticeAlong ![1, 2, 3] 1 (-1) isGoodDirection_kinked

/-- The lines of the table of the square: at the origin the loop passes under the edge by which it
comes, at the fourth vertex under the leg. -/
def kinkedLines : List LoopLine :=
  [(Sum.inl (2, true), true, some (0, true)), (Sum.inr false, true, none),
    (Sum.inl (1, false), false, none), (Sum.inl (0, true), true, none),
    (Sum.inl (2, true), false, none), (Sum.inr true, false, none),
    (Sum.inr true, true, some (2, false)), (Sum.inl (0, false), false, none)]

/-- The cyclic orders at the eight nodes. -/
def kinkedOri (i : Fin 8) : Bool := (kinkedLines[(i : ℕ)]'i.isLt).2.1

/-- What the loop passes under at the eight nodes. -/
def kinkedRoute (i : Fin 8) : Option (Fin 3 × Bool) := (kinkedLines[(i : ℕ)]'i.isLt).2.2

/-- The orientations of the patch. -/
def kinkedBranching : {dir : Patch.Edge 8 → Patch.Dart 8 //
    (Patch.prism kinkedOri).IsBranching dir} :=
  Patch.prismBranching kinkedOri (fun i => decide (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 4))
    (fun i => decide ((i : ℕ) = 0 ∨ (3 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 6))) (by decide)

/-- The loop on the patch. -/
def kinkedCurves : PlaquetteCurves (Patch.prism kinkedOri) Unit :=
  Patch.loopCurves kinkedOri kinkedRoute

/-- The roots of the vertices of the patch. -/
def kinkedRoot (v : Bool × Fin 8) : Patch.Dart 8 :=
  (v.1, v.2, ((List.finRange 3).find? fun j =>
    decide ((Patch.prism kinkedOri).IsRoot kinkedBranching.1 (v.1, v.2, j))).getD 0)

/-- The cycle labelled `c`, with vacuum on the copy and the legs. -/
def cycleLabels {k : ℕ} (c : ℤˣ) : Patch.Edge k → ℤˣ
  | Sum.inl (false, _) => c
  | _ => 1

/-- The loop has twelve points, four of them at the two places where it passes under. -/
theorem kinkedCurves_loop :
    kinkedCurves.loop () = List.iterate kinkedCurves.next (kinkedCurves.start ()) 12 :=
  kinkedCurves.loop_eq_iterate () 12 (by decide) (by decide +kernel) (by decide +kernel)

/-- The steps of the semion string along the loop. -/
def kinkedSteps : List (LoopStep (Patch.Dart 8)) :=
  (List.iterate kinkedCurves.next (kinkedCurves.start ()) 12).flatMap fun x =>
    (if x ≠ kinkedCurves.start () ∧ x.2.1 = false ∧
        (Patch.prism kinkedOri).edge x.1 =
          (Patch.prism kinkedOri).edge (kinkedCurves.start ()).1 then
      [Sum.inr (Sum.inr (decide (kinkedBranching.1 ((Patch.prism kinkedOri).edge x.1) = x.1),
        kinkedCurves.isHigher kinkedBranching (kinkedCurves.start ()) x))]
    else []) ++ kinkedCurves.chordSteps kinkedBranching x (kinkedCurves.chord x)

/-- The semion string makes the loop from the vacuum with phase `i` and removes it with `-i`. -/
theorem kinked_loopOp (c : ℤˣ) :
    kinkedCurves.loopOp (signTheory true) (signBraiding true) kinkedBranching () (-1)
        (EuclideanSpace.single (signConfig true (cycleLabels c)) 1) =
      ((c : ℤ) * Complex.I : ℂ) •
        EuclideanSpace.single (signConfig true (cycleLabels (-c))) 1 := by
  have hV : ∀ v : Bool × Fin 8, v ∈ kinkedCurves.plaquetteVertices () ↔ v.1 = false := by
    simp only [PlaquetteCurves.plaquetteVertices, kinkedCurves_loop]
    decide +kernel
  have hon : ∀ d, Sum.inl (Sum.inl d) ∈ kinkedSteps →
      (Patch.prism kinkedOri).vert d ∈ kinkedCurves.plaquetteVertices () := by
    have h : ∀ a ∈ kinkedSteps,
        (match a with | Sum.inl (Sum.inl d) => d.1 | _ => false) = false := by decide +kernel
    exact fun d hd => (hV _).2 (h _ hd)
  have hoff : ∀ e, (∀ x ∈ kinkedCurves.loop (), x.2.1 = false →
      (Patch.prism kinkedOri).edge x.1 ≠ e) → ∀ c', cycleLabels c' e = cycleLabels c e := by
    simp only [kinkedCurves_loop]
    have hcyc : ∀ i : Fin 8, ∃ x ∈ List.iterate kinkedCurves.next (kinkedCurves.start ()) 12,
        x.2.1 = false ∧ (Patch.prism kinkedOri).edge x.1 = Sum.inl (false, i) := by decide +kernel
    rintro (⟨_ | _, i⟩ | i) h c'
    · obtain ⟨x, hx, hc, he⟩ := hcyc i
      exact absurd he (h x hx hc)
    all_goals rfl
  have hE : ∀ e : Patch.Edge 8,
      (∀ x ∈ kinkedCurves.loop (), x.2.1 = false → (Patch.prism kinkedOri).edge x.1 ≠ e) ∨
      ∃ v ∈ kinkedCurves.plaquetteVertices (),
        e = (Patch.prism kinkedOri).edge
            ((Patch.prism kinkedOri).firstLeg kinkedBranching.1 (kinkedRoot v)) ∨
        e = (Patch.prism kinkedOri).edge
            ((Patch.prism kinkedOri).secondLeg kinkedBranching.1 (kinkedRoot v)) ∨
        e = (Patch.prism kinkedOri).edge (kinkedRoot v) := by
    simp only [PlaquetteCurves.plaquetteVertices, kinkedCurves_loop]
    decide +kernel
  have key : ∀ (n : ZMod 4) (c : ℤˣ), (∀ e, (∀ x ∈ kinkedCurves.loop (), x.2.1 = false →
        (Patch.prism kinkedOri).edge x.1 ≠ e) → cycleLabels (-c) e = cycleLabels c e) →
      (∀ v, Balanced kinkedBranching (cycleLabels c) (kinkedRoot v)) →
      (∀ v, Balanced kinkedBranching (cycleLabels (-c)) (kinkedRoot v)) →
      (let out := decide (kinkedBranching.1 ((Patch.prism kinkedOri).edge
          (kinkedCurves.start ()).1) = (kinkedCurves.start ()).1)
        let e₀ := (Patch.prism kinkedOri).edge (kinkedBranching.1 ((Patch.prism kinkedOri).edge
          (kinkedCurves.start ()).1))
        let j₀ := firstJunction (-1) (cycleLabels c e₀) out
        let j := firstJunction (-1) (cycleLabels (-c) e₀) (!out)
        walkFun kinkedBranching true (-1) kinkedSteps
            (stateAt kinkedBranching kinkedRoot (cycleLabels c), j₀, j₀) =
          some ((fun v => if v.1 then stateAt kinkedBranching kinkedRoot (cycleLabels c) v
            else stateAt kinkedBranching kinkedRoot (cycleLabels (-c)) v, j, j), n)) →
      kinkedCurves.loopOp (signTheory true) (signBraiding true) kinkedBranching () (-1)
          (EuclideanSpace.single (signConfig true (cycleLabels c)) 1) =
        iPow n • EuclideanSpace.single (signConfig true (cycleLabels (-c))) 1 :=
    fun n c hout hl hl' hwalk => loopOp_single kinkedCurves kinkedBranching true (-1) () kinkedSteps
      (by rw [PlaquetteCurves.loopSteps, kinkedCurves_loop]; rfl) kinkedRoot (by decide +kernel)
      hon hE _ _ hl hl' hout ⟨hwalk, rfl, fun v hv => by simp [(hV v).1 hv]⟩
  rcases Int.units_eq_one_or c with rfl | rfl
  · rw [key 1 1 (fun e he => hoff e he _) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)]
    norm_num [iPow, show (1 : ZMod 4).val = 1 from rfl]
  · rw [key 3 (-1) (fun e he => hoff e he _) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)]
    norm_num [iPow, show (3 : ZMod 4).val = 3 from rfl, pow_succ]

/-- The patch of any loop of eight nodes with the data of the square has its phases. -/
theorem kinkedPatch_transport {k : ℕ} [NeZero k] (hk : k = 8) (ori : Fin k → Bool)
    (route : Fin k → Option (Fin 3 × Bool))
    (b : {dir : Patch.Edge k → Patch.Dart k // (Patch.prism ori).IsBranching dir})
    (fwd out : Fin k → Bool) (hb : b.1 = Patch.tail fwd out)
    (hd : ∀ i, ori i = kinkedOri (Fin.cast hk i) ∧ route i = kinkedRoute (Fin.cast hk i) ∧
      fwd i = decide (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 4) ∧
      out i = decide ((i : ℕ) = 0 ∨ (3 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 6)))
    (c : ℤˣ) :
    (Patch.loopCurves ori route).loopOp (signTheory true) (signBraiding true) b () (-1)
        (EuclideanSpace.single (signConfig true (cycleLabels c)) 1) =
      ((c : ℤ) * Complex.I : ℂ) •
        EuclideanSpace.single (signConfig true (cycleLabels (-c))) 1 := by
  subst hk
  obtain rfl : ori = kinkedOri := funext fun i => (hd i).1
  obtain rfl : route = kinkedRoute := funext fun i => (hd i).2.1
  obtain rfl : fwd = _ := funext fun i => (hd i).2.2.1
  obtain rfl : out = _ := funext fun i => (hd i).2.2.2
  obtain rfl : b = kinkedBranching := Subtype.ext hb
  exact kinked_loopOp c

/-- The loop of the square has eight nodes. -/
theorem loopLength_kinked : loopLength kinkedLattice ((0, 0, 0), 2) = 8 :=
  (loopLength_latticeAlong _).trans (by decide +kernel)

/-- The directions of the edges and of the legs at the visits of the square. -/
theorem kinkedTable_spec : ∀ j : Fin 8,
    let v : IntVisit := (intVisits ![1, 2, 3] ((0, 0, 0), 2))[(j : ℕ)]'(j.isLt.trans_eq
      (by decide +kernel))
    decide (0 < intWeight ![1, 2, 3] v.2.2.1) = decide (1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 4) ∧
      (if decide (1 ≤ ((finRotate 8).symm j : ℕ) ∧ ((finRotate 8).symm j : ℕ) ≤ 4) =
          decide (1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 4) then
        decide (0 < intWeight ![1, 2, 3] (kinkedLines[(j : ℕ)]'j.isLt).1)
      else !decide (1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 4)) =
        decide ((j : ℕ) = 0 ∨ (3 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 6)) := by
  decide +kernel

/-- On the loop of the square the semion string has these phases. -/
theorem plaquetteLoop_kinked (c : ℤˣ) :
    (plaquetteLoop kinkedLattice ((0, 0, 0), 2)).loopOp (signTheory true) (signBraiding true)
        (patchBranching kinkedLattice ((0, 0, 0), 2)) () (-1)
        (EuclideanSpace.single (signConfig true (cycleLabels c)) 1) =
      ((c : ℤ) * Complex.I : ℂ) •
        EuclideanSpace.single (signConfig true (cycleLabels (-c))) 1 := by
  have hfwd : ∀ i, visitFwd kinkedLattice ((0, 0, 0), 2) i =
      decide (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 4) := fun i => by
    simp only [visitFwd, kinkedLattice]
    rw [visit_latticeAlong (h := isGoodDirection_kinked) _ i
      (i.isLt.trans_eq (loopLength_latticeAlong _)), leaves_latticeAlong]
    exact (kinkedTable_spec (Fin.cast loopLength_kinked i)).1
  have hrot : ∀ {k : ℕ} (hk : k = 8) (i : Fin k),
      (((finRotate k).symm i : Fin k) : ℕ) = ((finRotate 8).symm (Fin.cast hk i) : ℕ) := by
    rintro k rfl i
    rfl
  refine kinkedPatch_transport loopLength_kinked _ _ _ (visitFwd kinkedLattice _)
    (visitOut kinkedLattice _) rfl (fun i => ?_) c
  obtain ⟨_, h₁, h₂, h₃⟩ := loopTable_eq (h := isGoodDirection_kinked) ((0, 0, 0), 2) kinkedLines
    (by decide +kernel) (by decide +kernel) i
  refine ⟨h₂, h₃, hfwd i, ?_⟩
  rw [visitOut, hfwd, hfwd,
    show kinkedLattice.leg (visit kinkedLattice ((0, 0, 0), 2) i) = _ from h₁,
    hrot loopLength_kinked i]
  simp only [kinkedLattice, leaves_latticeAlong]
  exact (kinkedTable_spec (Fin.cast loopLength_kinked i)).2

end HigherFusion.WalkerWang
