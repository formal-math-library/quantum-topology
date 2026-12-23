/-
The patch of the square of the boundary plane in the example lattice.
-/
import Canon.HigherFusion.WalkerWang.Patch
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.Circle
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.CurveSteps

/-!
# The semion string on the patch of a square of the boundary plane

In the example lattice the square of the boundary plane at the origin has eight nodes, and its
loop passes under the leg at the first of them. Here the eight-sided prism with this loop and
these orientations is written out.

## Main definitions

* `HigherFusion.WalkerWang.surfaceCurves`: the loop.
* `HigherFusion.WalkerWang.surfaceBranching`: the orientations.

## Main results

* `HigherFusion.WalkerWang.surface_plaquetteOp`: four entries of the semion plaquette operator.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory

set_option synthInstance.maxSize 2000

/-- The cyclic orders at the eight vertices. -/
def surfaceOri (i : Fin 8) : Bool := decide (i = 0)

/-- What the loop passes under at the eight vertices. -/
def surfaceRoute (i : Fin 8) : Option (Fin 3 × Bool) := if i = 0 then some (2, false) else none

/-- Which edges run along the loop. -/
def surfaceFwd (i : Fin 8) : Bool := decide (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 4)

/-- Which legs leave the loop. -/
def surfaceOut (i : Fin 8) : Bool :=
  decide ((i : ℕ) = 0 ∨ (3 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 6))

/-- The orientations of the patch. -/
def surfaceBranching : {dir : Patch.Edge 8 → Patch.Dart 8 //
    (Patch.prism surfaceOri).IsBranching dir} :=
  Patch.prismBranching surfaceOri surfaceFwd surfaceOut (by decide)

/-- The loop on the patch. -/
def surfaceCurves : PlaquetteCurves (Patch.prism surfaceOri) Unit :=
  Patch.loopCurves surfaceOri surfaceRoute

/-- The roots of the vertices of the patch. -/
def surfaceRoot (v : Bool × Fin 8) : Patch.Dart 8 :=
  (v.1, v.2, ((List.finRange 3).find? fun j =>
    decide ((Patch.prism surfaceOri).IsRoot surfaceBranching.1 (v.1, v.2, j))).getD 0)

/-- The labels at the edges: the copy is vacuum, `cyc` on the cycle and `leg` on the legs. -/
def surfaceLabels (cyc leg : Fin 8 → ℤˣ) : Patch.Edge 8 → ℤˣ
  | Sum.inl (false, i) => cyc i
  | Sum.inl (true, _) => 1
  | Sum.inr i => leg i

section Congruence

variable {D V E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type}
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (w : Bool)

/-- An entry of a string operator only depends on the labels next to the vertices of its curve,
if the labels off the curve agree. -/
theorem loopOp_entry_congr (p : P) (s : ℤˣ) (l₁ l₁' l₂ l₂' : E → ℤˣ)
    (hloc : ∀ d, Γ.vert d ∈ L.plaquetteVertices p →
      l₁ (Γ.edge d) = l₂ (Γ.edge d) ∧ l₁' (Γ.edge d) = l₂' (Γ.edge d))
    (hoff : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
      l₁' e = l₁ e ∧ l₂' e = l₂ e)
    (h₀ : l₁ (Γ.edge (L.start p).1) = l₂ (Γ.edge (L.start p).1) ∧
      l₁' (Γ.edge (L.start p).1) = l₂' (Γ.edge (L.start p).1)) :
    L.loopOp (signTheory w) (signBraiding w) b p s (EuclideanSpace.single (signConfig w l₁) 1)
        (signConfig w l₁') =
      L.loopOp (signTheory w) (signBraiding w) b p s (EuclideanSpace.single (signConfig w l₂) 1)
        (signConfig w l₂') := by
  have hlab : ∀ (k : E → ℤˣ) d,
      (signTheory w).dartLabel Γ (signConfig w k) d = k (Γ.edge d) := fun _ _ => rfl
  have hedge : ∀ e, Γ.edge (b.1 e) = e := b.2.1
  simp only [PlaquetteCurves.loopOp, WalkerWangTest.toEuclideanCLM_single, Matrix.of_apply,
    hlab, hedge]
  rw [if_pos ⟨fun e he => (hoff e he).1, fun _ _ => rfl⟩,
    if_pos ⟨fun e he => (hoff e he).2, fun _ _ => rfl⟩, h₀.1, h₀.2]
  refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => ?_
  refine if_congr (forall_congr' fun v => forall_congr' fun r => imp_congr_right fun hr =>
    imp_congr_right fun _ => ?_) rfl rfl
  have hrot : ∀ d, Γ.vert (Γ.rot d) = Γ.vert d := fun d =>
    ((Γ.vert_eq_iff d (Γ.rot d)).2 ⟨1, rfl⟩).symm
  have hv : ∀ d, Γ.vert d = v.1 → l₁ (Γ.edge d) = l₂ (Γ.edge d) ∧
      l₁' (Γ.edge d) = l₂' (Γ.edge d) := fun d hd => hloc d (hd ▸ v.2)
  unfold FusionTheory.IsStateAt FusionTheory.stateLabels
  simp only [hlab, (hv r hr).1, (hv r hr).2, (hv _ ((hrot r).trans hr)).1,
    (hv _ ((hrot r).trans hr)).2, (hv _ ((hrot _).trans ((hrot r).trans hr))).1,
    (hv _ ((hrot _).trans ((hrot r).trans hr))).2]
  exact Iff.rfl

end Congruence

/-- The labels of the legs of a string that comes in at the first vertex and leaves at the
fifth. -/
def throughLegs (i : Fin 8) : ℤˣ := if (i : ℕ) = 0 ∨ (i : ℕ) = 4 then -1 else 1

/-- The labels of the four edges between these two legs, on either side. -/
def firstHalf (i : Fin 8) : ℤˣ := if (i : ℕ) < 4 then -1 else 1

/-- Labels with the copy of the cycle closing up the string. -/
def closedLabels (cyc leg cop : Fin 8 → ℤˣ) : Patch.Edge 8 → ℤˣ
  | Sum.inl (false, i) => cyc i
  | Sum.inl (true, i) => cop i
  | Sum.inr i => leg i

/-- The loop has ten points. -/
theorem surfaceCurves_loop :
    surfaceCurves.loop () = List.iterate surfaceCurves.next (surfaceCurves.start ()) 10 :=
  surfaceCurves.loop_eq_iterate () 10 (by decide) (by decide +kernel) (by decide +kernel)

/-- The steps of the semion string along the loop. -/
def surfaceSteps : List (LoopStep (Patch.Dart 8)) :=
  (List.iterate surfaceCurves.next (surfaceCurves.start ()) 10).flatMap fun x =>
    (if x ≠ surfaceCurves.start () ∧ x.2.1 = false ∧
        (Patch.prism surfaceOri).edge x.1 =
          (Patch.prism surfaceOri).edge (surfaceCurves.start ()).1 then
      [Sum.inr (Sum.inr (decide (surfaceBranching.1 ((Patch.prism surfaceOri).edge x.1) = x.1),
        surfaceCurves.isHigher surfaceBranching (surfaceCurves.start ()) x))]
    else []) ++ surfaceCurves.chordSteps surfaceBranching x (surfaceCurves.chord x)

/-- The semion string takes a balanced configuration to the one with the loop added, with the
phase that the steps give. -/
theorem surface_loopOp (s : ℤˣ) (cyc leg cop : Fin 8 → ℤˣ)
    (hbal : ∀ v, Balanced surfaceBranching (closedLabels cyc leg cop) (surfaceRoot v))
    (hbal' : ∀ v, Balanced surfaceBranching (closedLabels (fun i => s * cyc i) leg cop)
      (surfaceRoot v))
    (n : ZMod 4)
    (hwalk : let out := decide (surfaceBranching.1 ((Patch.prism surfaceOri).edge
        (surfaceCurves.start ()).1) = (surfaceCurves.start ()).1)
      let e₀ := (Patch.prism surfaceOri).edge (surfaceBranching.1 ((Patch.prism surfaceOri).edge
        (surfaceCurves.start ()).1))
      let l' := closedLabels (fun i => s * cyc i) leg cop
      let j₀ := firstJunction s (closedLabels cyc leg cop e₀) out
      let j := firstJunction s (l' e₀) (!out)
      walkFun surfaceBranching true s surfaceSteps
          (stateAt surfaceBranching surfaceRoot (closedLabels cyc leg cop), j₀, j₀) =
        some ((fun v => if v.1 then stateAt surfaceBranching surfaceRoot (closedLabels cyc leg cop)
          v
          else stateAt surfaceBranching surfaceRoot l' v, j, j), n)) :
    surfaceCurves.loopOp (signTheory true) (signBraiding true) surfaceBranching () s
        (EuclideanSpace.single (signConfig true (closedLabels cyc leg cop)) 1) =
      iPow n • EuclideanSpace.single
        (signConfig true (closedLabels (fun i => s * cyc i) leg cop)) 1 := by
  have hV : ∀ v : Bool × Fin 8, v ∈ surfaceCurves.plaquetteVertices () ↔ v.1 = false := by
    simp only [PlaquetteCurves.plaquetteVertices, surfaceCurves_loop]
    decide +kernel
  have hon : ∀ d, Sum.inl (Sum.inl d) ∈ surfaceSteps →
      (Patch.prism surfaceOri).vert d ∈ surfaceCurves.plaquetteVertices () := by
    have h : ∀ a ∈ surfaceSteps,
        (match a with | Sum.inl (Sum.inl d) => d.1 | _ => false) = false := by decide +kernel
    exact fun d hd => (hV _).2 (h _ hd)
  refine loopOp_single surfaceCurves surfaceBranching true s () surfaceSteps
    (by rw [PlaquetteCurves.loopSteps, surfaceCurves_loop]; rfl) surfaceRoot (by decide +kernel)
    hon ?_ _ _ hbal hbal' ?_ ⟨hwalk, rfl, fun v hv => by simp [(hV v).1 hv]⟩
  · simp only [PlaquetteCurves.plaquetteVertices, surfaceCurves_loop]
    decide +kernel
  · simp only [surfaceCurves_loop]
    have hcyc : ∀ i : Fin 8, ∃ x ∈ List.iterate surfaceCurves.next (surfaceCurves.start ()) 10,
        x.2.1 = false ∧ (Patch.prism surfaceOri).edge x.1 = Sum.inl (false, i) := by decide +kernel
    rintro (⟨_ | _, i⟩ | i) h
    · obtain ⟨x, hx, hc, he⟩ := hcyc i
      exact absurd he (h x hx hc)
    · rfl
    · rfl

/-- The labels with vacuum on the copy have the entries of those that close up. -/
theorem surface_loopOp_entry (s : ℤˣ) (cyc cyc' leg cop : Fin 8 → ℤˣ) :
    surfaceCurves.loopOp (signTheory true) (signBraiding true) surfaceBranching () s
        (EuclideanSpace.single (signConfig true (surfaceLabels cyc leg)) 1)
        (signConfig true (surfaceLabels cyc' leg)) =
      surfaceCurves.loopOp (signTheory true) (signBraiding true) surfaceBranching () s
        (EuclideanSpace.single (signConfig true (closedLabels cyc leg cop)) 1)
        (signConfig true (closedLabels cyc' leg cop)) := by
  have hV : ∀ v : Bool × Fin 8, v ∈ surfaceCurves.plaquetteVertices () → v.1 = false := by
    simp only [PlaquetteCurves.plaquetteVertices, surfaceCurves_loop]
    decide +kernel
  have hcyc : ∀ i : Fin 8, ∃ x ∈ List.iterate surfaceCurves.next (surfaceCurves.start ()) 10,
      x.2.1 = false ∧ (Patch.prism surfaceOri).edge x.1 = Sum.inl (false, i) := by decide +kernel
  have hin : ∀ d : Patch.Dart 8, d.1 = false →
      ∀ i, (Patch.prism surfaceOri).edge d ≠ Sum.inl (true, i) := by decide +kernel
  refine loopOp_entry_congr surfaceCurves surfaceBranching true () s _ _ _ _ (fun d hd => ?_)
    (fun e he => ?_) ?_
  · have hne := hin d (hV _ hd)
    generalize (Patch.prism surfaceOri).edge d = e at hne
    rcases e with ⟨_ | _, i⟩ | i
    exacts [⟨rfl, rfl⟩, absurd rfl (hne i), ⟨rfl, rfl⟩]
  · rw [surfaceCurves_loop] at he
    rcases e with ⟨_ | _, i⟩ | i
    · obtain ⟨x, hx, hc, hx'⟩ := hcyc i
      exact absurd hx' (he x hx hc)
    all_goals exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Four entries of the semion plaquette operator of the patch: it keeps the vacuum with weight
`1/2`, makes the loop from it with weight `1/2`, and takes a string through the first half of the
square to the second half with the weight `-i/2` and back with `i/2`. -/
theorem surface_plaquetteOp :
    let E := fun (cyc cyc' leg : Fin 8 → ℤˣ) =>
      surfaceCurves.plaquetteOp (signTheory true) (signBraiding true) surfaceBranching ()
        (EuclideanSpace.single (signConfig true (surfaceLabels cyc leg)) 1)
        (signConfig true (surfaceLabels cyc' leg))
    E (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1 / 2 ∧
      E (fun _ => 1) (fun _ => -1) (fun _ => 1) = 1 / 2 ∧
      E firstHalf (fun i => -firstHalf i) throughLegs = -Complex.I / 2 ∧
      E (fun i => -firstHalf i) firstHalf throughLegs = Complex.I / 2 := by
  intro E
  have hsum : ∀ (cyc cyc' leg cop : Fin 8 → ℤˣ), E cyc cyc' leg = 1 / 2 *
      (surfaceCurves.loopOp (signTheory true) (signBraiding true) surfaceBranching () 1
          (EuclideanSpace.single (signConfig true (closedLabels cyc leg cop)) 1)
          (signConfig true (closedLabels cyc' leg cop)) +
        surfaceCurves.loopOp (signTheory true) (signBraiding true) surfaceBranching () (-1)
          (EuclideanSpace.single (signConfig true (closedLabels cyc leg cop)) 1)
          (signConfig true (closedLabels cyc' leg cop))) := fun cyc cyc' leg cop => by
    rw [← surface_loopOp_entry, ← surface_loopOp_entry]
    simp [E, PlaquetteCurves.plaquetteOp, qdim_signTheory, UnitsInt.univ,
      show (1 : ℤˣ) ≠ -1 by decide, one_add_one_eq_two]
    ring
  have hne : ∀ l l' : Patch.Edge 8 → ℤˣ, l ≠ l' →
      (signConfig true l : (z : Patch.Edge 8 ⊕ Bool × Fin 8) →
        (signTheory true).SiteBasis (Patch.prism surfaceOri) z) ≠ signConfig true l' :=
    fun l l' h e => h (funext fun x => by
      have h' := congrArg (fun c : (z : Patch.Edge 8 ⊕ Bool × Fin 8) →
        (signTheory true).SiteBasis (Patch.prism surfaceOri) z =>
          (signTheory true).dartLabel (Patch.prism surfaceOri) c (surfaceBranching.1 x)) e
      have h'' : l ((Patch.prism surfaceOri).edge (surfaceBranching.1 x)) =
          l' ((Patch.prism surfaceOri).edge (surfaceBranching.1 x)) := h'
      rwa [surfaceBranching.2.1 x] at h'')
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum _ _ _ fun _ => 1,
      surface_loopOp 1 _ _ _ (by decide +kernel) (by decide +kernel) 0 (by decide +kernel),
      surface_loopOp (-1) _ _ _ (by decide +kernel) (by decide +kernel) 0 (by decide +kernel)]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    rw [if_pos (congrArg _ (by decide +kernel)), if_neg (hne _ _ (by decide +kernel))]
    simp [iPow]
  · rw [hsum _ _ _ fun _ => 1,
      surface_loopOp 1 _ _ _ (by decide +kernel) (by decide +kernel) 0 (by decide +kernel),
      surface_loopOp (-1) _ _ _ (by decide +kernel) (by decide +kernel) 0 (by decide +kernel)]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    rw [if_neg (hne _ _ (by decide +kernel)), if_pos (congrArg _ (by decide +kernel))]
    simp [iPow]
  · rw [hsum _ _ _ firstHalf,
      surface_loopOp 1 _ _ _ (by decide +kernel) (by decide +kernel) 0 (by decide +kernel),
      surface_loopOp (-1) _ _ _ (by decide +kernel) (by decide +kernel) 3 (by decide +kernel)]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    rw [if_neg (hne _ _ (by decide +kernel)), if_pos (congrArg _ (by decide +kernel))]
    norm_num [iPow, show (3 : ZMod 4).val = 3 from rfl, pow_succ]
    ring
  · rw [hsum _ _ _ firstHalf,
      surface_loopOp 1 _ _ _ (by decide +kernel) (by decide +kernel) 0 (by decide +kernel),
      surface_loopOp (-1) _ _ _ (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    rw [if_neg (hne _ _ (by decide +kernel)), if_pos (congrArg _ (by decide +kernel))]
    norm_num [iPow, show (1 : ZMod 4).val = 1 from rfl]
    ring

end HigherFusion.WalkerWang
