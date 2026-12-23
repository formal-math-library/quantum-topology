import Canon.InfinityCat.TensorPairing

/-!
# The left modules `N ⊗ m` of pairs

A left `A`-module `N` in a symmetric monoidal infinity-category and an object `m` of a module over
it, over a set with a marked point for each, form a pair.  The left `A`-module `N ⊗ m` arises from
the limit `(c, A, …, A, N, m)` when `N` acts on `m` (Lurie, *Higher algebra*, Construction 4.8.4.4).

## Main definitions

* `InfinityCat.pairingPairs`: the pairs `(N, m)`.
* `InfinityCat.IsPairingFamily`: left modules in the module are the `N ⊗ m`.
* `InfinityCat.pairingPairs.IsTensor`: a map of pairs has the values `N ⊗ m`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}}

section Pairs

variable (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The pairs of a left `A`-module in `q` and an object of the module. -/
noncomputable abbrev pairingPairs : SSet.{u} :=
  modulePairs (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A) s r

namespace pairingPairs

/-- The left module in `q`. -/
noncomputable def module : pairingPairs q s r A ⟶ algebraModules q A :=
  bilinearDomain.fstVar _ _ s r

/-- The object of the module. -/
noncomputable def object : pairingPairs q s r A ⟶ M :=
  bilinearDomain.sndVar _ _ s r

/-- The set with two marked points. -/
noncomputable def set : pairingPairs q s r A ⟶ NMarked.{u} (Fin 2) :=
  bilinearDomain.toBase _ _ s r

end pairingPairs

end Pairs

variable {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- The left modules `P` in the module are *the family* `N ⊗ m` of left modules `N` in `q` and
objects `m` of the module over the sets `t`: they lie over merging the two marked points, keep the
edges of `N`, and arise from the limits `(c, A, …, A, N, m)` when `N` acts on `m`. -/
def IsPairingFamily (h : IsCommutativeModule q s r) {K : SSet.{u}} (N : K ⟶ algebraModules q A)
    (m : K ⟶ M) (t : K ⟶ NMarked.{u} (Fin 2)) (P : K ⟶ leftModuleFamily q s r A) : Prop :=
  (P ≫ leftModuleFamily.toBase q s r A = t ≫ NMarked.relabel NMarked.keepBoth ∧
      P ≫ leftModuleFamily.toAlgebra q s r A = N ≫ leftModuleFamily.toAlgebra q _ _ A ∧
      (NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ snd _ _ =
        (NDelta.{u} 1 ◁ N) ≫ algebraModules.evaluation q A ≫ snd _ _) ∧
    ∃ F, IsLimitFamily h N m t F ∧
      HasCoCartesianEdges s r F
        ((NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _)
        ((NDelta.{u} 1 ◁ t) ≫
          nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.mergePromoted))
        ((NDelta.{u} 1 ◁ N) ≫ algebraModules.markedEdge q A)

/-- The map `P` of pairs `(N, m)` to the left modules in the module has the values `N ⊗ m`. -/
abbrev pairingPairs.IsTensor (h : IsCommutativeModule q s r)
    (P : pairingPairs q s r A ⟶ leftModuleFamily q s r A) : Prop :=
  IsPairingFamily h (module q s r A) (object q s r A) (set q s r A) P

end InfinityCat
