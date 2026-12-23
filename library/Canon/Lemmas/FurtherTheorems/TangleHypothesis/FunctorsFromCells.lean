import Canon.Lemmas.Checks.FunctorSpace.Diagrams
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.CellIndices
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.NatDelooping

/-!
# Functors out of the walking cells

The functors from a walking cell to an `(∞, n)`-category are the cells of that shape.  In particular
there is one functor from the walking arrow of the first of two directions to the double delooping
of the natural numbers, and in the second direction only its identity goes from it to itself.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_evalAt_cell`
* `FurtherTheorems.TangleHypothesis.card_π₀_coherentHom_arrow_natDelooping`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  InfinityCat

namespace FurtherTheorems.TangleHypothesis

variable {n : ℕ}

/-- **The functors out of a walking cell** to an `(∞, n)`-category are its cells, by evaluation at
the generating cell. -/
theorem isWeakEquivalence_evalAt_cell {C : NUpleSimplicialSpace.{0} n} (hC : IsCompleteNFoldSegal C)
    (k : Fin n → SimplexCategory) : IsWeakEquivalence (coherentHom.evalAt (𝟭 _)
      (F := (NUpleSimplicialSpace.cell.{0} n).obj k) (G := C) (op k)
        (ULift.up (Quot.mk _ (𝟙 k)))) := by
  let π := fst ((NUpleSimplicialSpace.cell.{0} n).obj k)
    (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))
  let α := π ≫ Functor.whiskerRight (cellToCorepresented (op k)) discrete
  have hα (l : (Fin n → SimplexCategory)ᵒᵖ) : IsIso (α.app l) :=
    IsIso.comp_isIso' (inferInstanceAs (IsIso (π.app l)))
      (Functor.map_isIso discrete ((cellToCorepresented (op k)).app l))
  refine (HigherFusion.coherentNat.isWeakEquivalence_precomp α
    (fun l => isWeakEquivalence_of_isIso _) fun l => hC.2.1 l.unop).of_comp_left ?_
  exact (congrArg IsWeakEquivalence (coherentNat.precomp_evalAt α (op k) _)).mpr
    (isWeakEquivalence_evalAt_toCells (fun l => hC.2.1 l.unop) hC.1.2 (op k))

/-- In the second direction there is one class of arrows between the functors from the walking arrow
of the first direction to the double delooping of the natural numbers. -/
theorem card_π₀_coherentHom_arrow_natDelooping : Nat.card (SSet.π₀ ((coherentHom (𝟭 _)
    ((NUpleSimplicialSpace.cell.{0} 2).obj ![⦋1⦌, ⦋0⦌]) (natDelooping 2)).obj
      (op ![⦋0⦌, ⦋1⦌]))) = 1 := by
  let X := coherentHom (𝟭 _) ((NUpleSimplicialSpace.cell.{0} 2).obj ![⦋1⦌, ⦋0⦌]) (natDelooping 2)
  have hC := isCompleteNFoldSegal_natDelooping 2
  have hX : IsCompleteNFoldSegal X := Checks.FunctorSpace.isCompleteNFoldSegal_diagrams hC _
  have key : ∀ {K K₀ : Fin 2 → SimplexCategory} (_ : K = ![⦋0⦌, ⦋1⦌]) (_ : K₀ = zeroIndex 2)
      (g : K ⟶ K₀), IsWeakEquivalence (X.map g.op) →
        Nat.card (SSet.π₀ (X.obj (op ![⦋0⦌, ⦋1⦌]))) = 1 := by
    rintro _ _ rfl rfl g hg
    have h0 : DeltaN.numCells ((headIndex 2 0).obj ![⦋1⦌, ⦋0⦌]) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 1) rfl
    refine (Nat.card_congr (Equiv.ofBijective _ hg.bijective_mapπ₀)).symm.trans
      ((Nat.card_congr (Equiv.ofBijective _
        (isWeakEquivalence_evalAt_cell hC _).bijective_mapπ₀)).trans
          (Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨SSet.π₀.mk (zeroTuple (𝟭 _) (op _))⟩⟩))
    obtain ⟨x, rfl⟩ := x.mk_surjective
    obtain ⟨y, rfl⟩ := y.mk_surjective
    exact congrArg SSet.π₀.mk (funext fun j => (Fin.cast h0 j).elim0)
  refine key (funext fun i => ?_) (funext fun i => ?_) _ (hX.1.2 0 (fun _ => ⦋0⦌) ![⦋0⦌, ⦋1⦌])
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl

end FurtherTheorems.TangleHypothesis
