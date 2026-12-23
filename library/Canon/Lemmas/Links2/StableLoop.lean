/-
Iterated suspensions of loops in the spaces of a spectrum.
-/
import Canon.Published2.StableLoop

/-!
# Iterated suspensions of loops

* `suspend_suspendLoop`: suspending once and then `j` times is suspending `j + 1` times.  The two
  loops have dimensions `m + 1 + j` and `m + (j + 1)`, so the statement is about properties of
  loops.
* `loopClass`: the class of a loop in the homotopy group.
* `bonding_loopClass`: the bonding maps of the colimit `π_n X` are given by the iterated
  suspensions.
* `suspend_homotopic`, `mapLoop_suspend`: homotopies and maps of spectra commute with suspension.
-/

universe u

open CategoryTheory

namespace Published2.StableLoop

variable {X Y : SequentialSpectrum.{u}} {k m : ℕ}

/-- Suspending once and then `j` times is suspending `j + 1` times. -/
theorem suspend_suspendLoop (P : ∀ k m, GenLoop (Fin m) (X.space k) (X.base k) → Prop)
    (γ : GenLoop (Fin m) (X.space k) (X.base k)) (j : ℕ) :
    P _ _ (suspend (X.suspendLoop k m γ) j) ↔ P _ _ (suspend γ (j + 1)) := by
  induction j generalizing P with
  | zero => exact .rfl
  | succ j ih => exact ih fun k m δ => P (k + 1) (m + 1) (X.suspendLoop k m δ)

/-- The class of a loop in the homotopy group of a level. -/
def loopClass (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    HomotopyGroup (Fin m) (X.space k) (X.base k) :=
  Quotient.mk _ γ

/-- Two loops have the same class exactly when they are homotopic. -/
theorem loopClass_eq_iff {γ δ : GenLoop (Fin m) (X.space k) (X.base k)} :
    loopClass γ = loopClass δ ↔ GenLoop.Homotopic γ δ :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Every class is the class of a loop. -/
theorem loopClass_surjective (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    ∃ γ : GenLoop (Fin m) (X.space k) (X.base k), loopClass γ = x :=
  Quotient.exists_rep x

/-- The bonding maps of the colimit that defines `π_n X` are given by the iterated suspensions. -/
theorem bonding_loopClass (P : ∀ k m, HomotopyGroup (Fin m) (X.space k) (X.base k) → Prop)
    (a b i : ℕ) (γ : GenLoop (Fin (a + 2 + i)) (X.space (b + i)) (X.base (b + i))) (j : ℕ) :
    P _ _ (X.bonding a b i (i + j) (Nat.le_add_right i j) (loopClass γ)) ↔
      P _ _ (loopClass (suspend γ j)) := by
  induction j generalizing P with
  | zero => exact iff_of_eq (congrArg (P _ _) (X.bonding_self a b i _))
  | succ j ih =>
    exact (iff_of_eq (congrArg (P _ _) (X.bonding_succ a b (Nat.le_add_right i j) _))).trans
      (ih fun k m x => P (k + 1) (m + 1) (Quotient.map (X.suspendLoop k m)
        (fun _ _ h => X.suspendLoop_homotopic k m h) x))

/-- The iterated suspensions of homotopic loops are homotopic. -/
theorem suspend_homotopic {γ δ : GenLoop (Fin m) (X.space k) (X.base k)}
    (h : GenLoop.Homotopic γ δ) (j : ℕ) : GenLoop.Homotopic (suspend γ j) (suspend δ j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact X.suspendLoop_homotopic _ _ ih

/-- The iterated suspensions of a constant loop are constant. -/
theorem suspend_const (j : ℕ) :
    suspend (GenLoop.const : GenLoop (Fin m) (X.space k) (X.base k)) j = GenLoop.const := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (X.suspendLoop _ _) ih).trans (X.suspendLoop_const _ _)

/-- Maps of spectra commute with iterated suspensions. -/
theorem mapLoop_suspend (f : X ⟶ Y) (γ : GenLoop (Fin m) (X.space k) (X.base k)) (j : ℕ) :
    f.mapLoop (k + j) (suspend γ j) = suspend (f.mapLoop k γ) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact (f.mapLoop_suspendLoop _ _ _).trans (congrArg (Y.suspendLoop _ _) ih)

end Published2.StableLoop
