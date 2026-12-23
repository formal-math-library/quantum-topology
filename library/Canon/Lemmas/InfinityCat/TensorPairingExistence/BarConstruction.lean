import Canon.Lemmas.InfinityCat.TensorPairingExistence.CoCartesianEdges
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Existence
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Uniqueness
import Canon.Lemmas.FurtherNotions.ModuleTensor.Swap

/-!
# The pairing on the bar construction

The left modules `N ⊗ m` over the bar construction of a module and the left modules in `q` are those
over all pairs, restricted to it.  So the balanced value of a functor of pairs with the values
`N ⊗ m` is the pairing of left modules with objects.  The pairing exists, and it is unique up to
natural equivalence (Lurie, *Higher algebra*, Construction 4.8.4.4 and Remark 4.8.4.5).

## Main results

* `InfinityCat.pairingPairs.IsTensor.isTensorPairing`
* `InfinityCat.IsCommutativeModule.nonempty_tensorPairing`
* `InfinityCat.IsTensorPairing.areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K L V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {h : IsCommutativeModule q s r}

/-- Natural limit squares can be taken along a map of parameters. -/
theorem HasLimitSquares.precomp {F G : K ⟶ M}
    {φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V} (hF : HasLimitSquares h F G φ e) (w : L ⟶ K) :
    HasLimitSquares h (w ≫ F) (w ≫ G) (w ≫ φ) (w ≫ e) := by
  obtain ⟨ε, hε, rfl, rfl, rfl, rfl⟩ := hF
  exact ⟨w ≫ ε, fun x => hε _, Category.assoc _ _ _, Category.assoc _ _ _, Category.assoc _ _ _,
    Category.assoc _ _ _⟩

variable {N : K ⟶ algebraModules q A} {m : K ⟶ M} {t : K ⟶ NMarked.{u} (Fin 2)}

/-- The limits `(c, A, …, A, N, m)` restrict along a map of parameters. -/
theorem IsLimitFamily.precomp {F : NDelta.{u} 1 ⊗ K ⟶ M} (hF : IsLimitFamily h N m t F)
    (w : L ⟶ K) : IsLimitFamily h (w ≫ N) (w ≫ m) (w ≫ t) ((NDelta.{u} 1 ◁ w) ≫ F) := by
  obtain ⟨G, hFG, hG⟩ := hF
  refine ⟨(NDelta.{u} 1 ◁ w) ≫ G, (congrArg₂ (HasLimitSquares h _ _)
      (whiskerLeft_comp_assoc _ w t _).symm (whiskerLeft_comp_assoc _ w N _).symm).mp
    (hFG.precomp (NDelta.{u} 1 ◁ w)), (congrArg₂ (HasLimitSquares h _ _)
      (whiskerLeft_comp_assoc _ w t _).symm (whiskerLeft_comp_assoc _ w N _).symm).mp ?_⟩
  have := hG.precomp (NDelta.{u} 1 ◁ w)
  rwa [whiskerLeft_snd_assoc] at this

/-- The left modules `N ⊗ m` restrict along a map of parameters. -/
theorem IsPairingFamily.precomp {P : K ⟶ leftModuleFamily q s r A} (hP : IsPairingFamily h N m t P)
    (w : L ⟶ K) : IsPairingFamily h (w ≫ N) (w ≫ m) (w ≫ t) (w ≫ P) := by
  obtain ⟨⟨hb, ha, he⟩, F, hF, hFP⟩ := hP
  refine ⟨⟨?_, ?_, ?_⟩, (NDelta.{u} 1 ◁ w) ≫ F, hF.precomp w, ?_⟩
  · rw [Category.assoc, hb, Category.assoc]
  · rw [Category.assoc, ha, Category.assoc]
  · rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, he]
  · exact (congrArg₂ (HasCoCartesianEdges s r _ _)
      (whiskerLeft_comp_assoc _ w t _).symm (whiskerLeft_comp_assoc _ w N _).symm).mp
        (whiskerLeft_comp_assoc _ w P _ ▸ hFP.precomp (NDelta.{u} 1 ◁ w))

variable {Q Q' : pairingBar q s r A h.comp_eq ⟶
  (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u})}

/-- A pairing is got from the left modules `N ⊗ m` by letting all points act. -/
theorem isTensorPairing_iff : IsTensorPairing h A Q ↔
    ∃ P, IsPairingFamily h (pairingBar.module A h.comp_eq) (pairingBar.object A h.comp_eq)
        (pairingBar.set A h.comp_eq) P ∧
      FurtherNotions.IsTransportToFibre (leftModuleFamily.toBase q s r A)
        (pairingBar.interval A h.comp_eq ▷ Δ[1] ≫ NMarked.absorbSteps) P Q :=
  exists_congr fun _ => (and_assoc (b := ∃ _, _)).symm

/-- **The balanced value of a functor of pairs with the values `N ⊗ m` is the pairing.** -/
theorem pairingPairs.IsTensor.isTensorPairing {P : pairingPairs q s r A ⟶ leftModuleFamily q s r A}
    (hP : IsTensor h P) (hQ : modulePairs.IsBalancedValue q _ _ s r
      (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra_comp q _ _ A) h.comp_eq P Q) :
    IsTensorPairing h A Q := by
  obtain ⟨j, G, ⟨hm, hN, ht⟩, hG⟩ := hQ
  refine isTensorPairing_iff.2 ⟨j ≫ P, ?_, G, hG⟩
  have := hP.precomp j
  rwa [pairingPairs.module, pairingPairs.object, pairingPairs.set, hm, hN, ht] at this

/-- **The pairing exists.** -/
theorem IsCommutativeModule.nonempty_tensorPairing (h : IsCommutativeModule q s r)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) : Nonempty (TensorPairing q s r A) := by
  obtain ⟨P, hP⟩ := pairingPairs.exists_isTensor A h
  obtain ⟨Q, hQ⟩ := FurtherNotions.bilinearDomain.exists_isBalancedValue h.comp_eq
    (leftModuleFamily.toAlgebra_comp q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (leftModuleFamily.isCoCartesianFibration_toBase A h)
    (P := FurtherNotions.bilinearDomain.swap _ _ _ _ ≫ P) (by
      rw [Category.assoc, hP.1.1, pairingPairs.set, FurtherNotions.bilinearDomain.swap_toBase_assoc,
        FurtherNotions.NMarked.relabel_otherPoint_keepBoth])
  exact ⟨⟨h, P, ⟨Q, hQ.of_swap, hP.isTensorPairing hQ.of_swap⟩, hP.1.2.1, hP.1.1,
    hP.isCoCartesianEdge_map h⟩⟩

/-- **The pairing is unique up to natural equivalence.** -/
theorem IsTensorPairing.areNaturallyEquivalent (hQ : IsTensorPairing h A Q)
    (hQ' : IsTensorPairing h A Q') : AreNaturallyEquivalent Q Q' := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨P, hP, hPQ⟩ := isTensorPairing_iff.1 hQ
  obtain ⟨P', hP', hPQ'⟩ := isTensorPairing_iff.1 hQ'
  exact hPQ.areNaturallyEquivalent (leftModuleFamily.isCoCartesianFibration_toBase A h) hPQ'
    (hP.areNaturallyEquivalentOver hP')

end InfinityCat
