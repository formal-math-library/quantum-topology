/-
The loop with the vacuum label on the patch of a plaquette.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Canon.Lemmas.FusionTheory.WalkerWang.VacuumString
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.RegularSystems

/-!
# The loop with the vacuum label

The loop of a patch runs along each edge of its cycle once, so it is a regular plaquette system
and its string with the vacuum label is the identity on the configurations admissible at the
vertices of the loop, in every lattice, theory and braiding.

## Main definitions

* `HigherFusion.WalkerWang.Patch.loopSystem`: the loop as a plaquette system.

## Main results

* `HigherFusion.WalkerWang.loopOp_one_plaquetteLoop`: the loop with the vacuum label.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures FusionTheory

set_option synthInstance.maxSize 2000

namespace Patch

variable {k : ℕ} [NeZero k] (ori : Fin k → Bool) (route : Fin k → Option (Fin 3 × Bool))

/-- A side through which the loop comes into a vertex: the middle before it or a corner at which
it changes its sheet, going down at the first and up at the second. -/
def isEntry : Option (Fin 3 × Fin 3) → Side → Bool
  | _, (j, false, top) => top && decide (j = 0)
  | none, (_, true, _) => false
  | some (x, y), (j, true, top) => if top then decide (j = y) else decide (j = x)

set_option synthInstance.maxSize 2000 in
/-- Where the chord from an entry leaves a vertex through a middle it is the one ahead, and
otherwise the side across the corner is an entry. -/
theorem isEntry_partner : ∀ (o : Bool) (r : Option (Fin 3 × Bool)) (x : Side),
    isEntry (dips o r) x = true → let y := partner (dips o r) x
    if y.2.1 then isEntry (dips o r) (y.1, true, !y.2.2) = true
    else y.1 = 1 ∧ y.2.2 = true := by
  decide

/-- The loop comes into each hexagon through an entry. -/
theorem isEntry_iterate (n : ℕ) :
    let x := (fun y => joinPoint (chord ori route y))^[n] (startPoint ori route)
    isEntry (dips (ori x.1.2.1) (route x.1.2.1)) (x.1.2.2, x.2.1, x.2.2.1) = true := by
  induction n with
  | zero => simp [startPoint, isEntry]
  | succ n ih =>
    intro z
    have hz : z = joinPoint (chord ori route
        ((fun y => joinPoint (chord ori route y))^[n] (startPoint ori route))) :=
      Function.iterate_succ_apply' _ _ _
    clear_value z
    subst hz
    generalize (fun y => joinPoint (chord ori route y))^[n] (startPoint ori route) = x at ih ⊢
    have h := isEntry_partner _ _ _ ih
    obtain ⟨h₁, h₂, h₃⟩ := next_sides ori route x
    dsimp only at h h₁ h₂ h₃ ⊢
    set y := partner (dips (ori x.1.2.1) (route x.1.2.1)) (x.1.2.2, x.2.1, x.2.2.1)
    have key : ∀ (d : Dart k) (c t : Bool),
        d = (if y.2.1 then (x.1.1, x.1.2.1, y.1) else flipFun (x.1.1, x.1.2.1, y.1)) → c = y.2.1 →
        (t = if y.2.1 then !y.2.2 else y.2.2) →
          isEntry (dips (ori d.2.1) (route d.2.1)) (d.2.2, c, t) = true := by
      rintro _ _ _ rfl rfl rfl
      cases hy : y.2.1
      · simp only [hy, Bool.false_eq_true, if_false] at h ⊢
        simp [flipFun, h.1, h.2, isEntry]
      · simp only [hy, if_true] at h ⊢
        exact h
    exact key _ _ _ h₁ h₂ h₃

/-- The loop of a patch as a plaquette system. -/
def loopSystem : (prism ori).PlaquetteSystem Unit where
  trivalent := (loopCurves ori route).trivalent
  mid := midCount
  corner := cornerCount ori route
  chord := chord ori route
  start _ := startPoint ori route
  chord_chord := (loopCurves ori route).chord_chord
  chord_ne := (loopCurves ori route).chord_ne
  chord_vert := (loopCurves ori route).chord_vert
  chord_sheet := (loopCurves ori route).chord_sheet
  noncrossing := (loopCurves ori route).noncrossing
  start_mid := (loopCurves ori route).start_mid
  cover := (loopCurves ori route).cover
  once _ m n := by
    intro x y hx hy he
    have hxs := (onSide_point ori route x).1
    have hys := (onSide_point ori route y).1
    have hxe : isEntry (dips (ori x.1.2.1) (route x.1.2.1)) (x.1.2.2, x.2.1, x.2.2.1) = true :=
      isEntry_iterate ori route m
    have hye : isEntry (dips (ori y.1.2.1) (route y.1.2.1)) (y.1.2.2, y.2.1, y.2.2.1) = true :=
      isEntry_iterate ori route n
    simp only [hx] at hxe
    simp only [hy] at hye
    simp only [isEntry, Bool.and_eq_true, decide_eq_true_eq] at hxe hye
    refine sidePoint_ext ori route ?_ (hx.trans hy.symm) (hxe.1.trans hye.1.symm)
    simp only [prism, edgeOf, hxe.2, hye.2, if_true, Sum.inl.injEq, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq] at he
    exact Prod.ext (hxs.trans hys.symm) (Prod.ext he.2 (hxe.2.trans hye.2.symm))

end Patch

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding) (P : Plaquette)

open scoped Classical in
/-- **The loop with the vacuum label is the identity**: on the patch it fixes every configuration
admissible at the vertices of the loop and vanishes on the others. -/
theorem loopOp_one_plaquetteLoop :
    (plaquetteLoop S P).loopOp T (mirrorBraiding B) (patchBranching S P) () T.one =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun c :
        (y : Patch.Edge (loopLength S P) ⊕ (Bool × Fin (loopLength S P))) →
          T.SiteBasis (Patch.prism (visitOri S P)) y =>
        if ∀ v ∈ (plaquetteLoop S P).plaquetteVertices (),
          T.IsAdmissibleAt (Patch.prism (visitOri S P)) (patchBranching S P).1 c v
        then (1 : ℂ) else 0) := by
  set L := Patch.loopSystem (visitOri S P) fun i => S.route (visit S P i)
  have h : plaquetteLoop S P = ofSystem L := rfl
  rw [h, RegularModel.loopOp_ofSystem,
    walkerWangLoopOp_one (mirrorBraiding B) L.trivalent]
  rfl

end HigherFusion.WalkerWang
