import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Simplices
import Canon.Lemmas.Links2.Proofs.LongManifold.Cylinder

/-!
# Families of long manifolds with cuts in the proofs

The proofs have their own families of long manifolds with cuts,
`CobordismProgram.LongManifold.LongCuts`. They ask that two cuts agree for all parameters or for
none, where the official families have two cuts that agree on an open set. The extended simplex is
connected, so the families are the same, and so are their pullbacks, the selections of cuts and the
families that are products near their cuts.

## Main definitions

* `Published2.Links.LongManifold.longCutsEquiv`: the families of the proofs are the official ones.

## Main results

* `Published2.Links.LongManifold.longCutsEquiv_spatial`,
  `Published2.Links.LongManifold.longCutsEquiv_reindex`,
  `Published2.Links.LongManifold.isStraight_longCutsEquiv_iff`
-/

open Bundle CobordismProgram HigherBord

namespace Published2.Links.LongManifold

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d p q l m : ℕ}

/-- The families of long manifolds with cuts of the proofs are the official ones, for all
structures, dimensions, numbers of cuts and parameters: the graph and the cuts are kept. -/
def longCutsEquiv : CobordismProgram.LongManifold.LongCuts F E d p l ≃
    Published2.LongManifold.LongCuts F E d p l where
  toFun A :=
    { graph := A.graph
      isFamily := A.isFamily
      cut := A.cuts
      isSmooth_cut := A.isSmooth_cuts
      monotone_cut := fun _ _ h s => A.monotone_cuts s h
      isOpen_cut_eq := fun i j => by
        rcases A.eq_or_ne i j with h | h
        · simp [h]
        · simp [h]
      isTransverseAt := fun i z hz h => A.regular i (graphParam z) z hz
        (Prod.ext (funext fun k => Subsingleton.elim 0 k ▸ h) rfl) }
  invFun W :=
    { graph := W.graph
      isFamily := W.isFamily
      cuts := W.cut
      isSmooth_cuts := W.isSmooth_cut
      monotone_cuts := fun s _ _ h => W.monotone_cut h s
      eq_or_ne := fun i j => by
        rcases le_total i j with h | h
        · exact (W.cut_eq_or_lt h).imp congrFun fun h s => (h s).ne
        · exact (W.cut_eq_or_lt h).imp (fun h s => (congrFun h s).symm) fun h s => (h s).ne'
      regular := fun j s z hz h => W.isTransverseAt j z hz
        ((congrFun (congrArg Prod.fst h) 0).trans
          (congrArg (W.cut j) (congrArg Prod.snd h).symm)) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pullbacks of families of long manifolds with cuts agree. -/
theorem longCutsEquiv_spatial (f : Fin (m + 1) → Fin (l + 1))
    (A : CobordismProgram.LongManifold.LongCuts F E d p l) :
    longCutsEquiv (A.spatial f) = (longCutsEquiv A).spatial f :=
  rfl

/-- Selections of cuts agree. -/
theorem longCutsEquiv_reindex (g : Fin (q + 1) →o Fin (p + 1))
    (A : CobordismProgram.LongManifold.LongCuts F E d p l) :
    longCutsEquiv (A.reindex g) = (longCutsEquiv A).reindex g :=
  rfl

/-- A family is a product near its cuts for the proofs exactly when it is so officially. -/
theorem isStraight_longCutsEquiv_iff {A : CobordismProgram.LongManifold.LongCuts F E d p l} :
    A.IsStraight ↔ (longCutsEquiv A).IsStraight :=
  forall_congr' fun _ => isCylindricalAt_iff

end Published2.Links.LongManifold
